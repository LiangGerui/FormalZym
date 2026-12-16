"""
FormalZym v6.5.0 Unified Enzymology, Sequence/3Di Codec, Formal End-Chemistry & Mature-Chain Coordinate Kernel.

Eliminates cross-generation V5/V6 data contract drift by serving as the zero-torch single source of truth for:
  1. Strict duplicate-key-rejecting UTF-8 JSON parser (`strict_json_loads`) and
     authoritative non-boolean finite float parser (`parse_finite_float`).
  2. 20 canonical amino-acid, Foldseek 3Di, and SaProt 440-token joint `AA#3Di` codecs.
  3. Canonical 4-segment IUBMB EC validation (`is_canonical_4seg_ec`), strict 9-family DNA-acting
     enzyme EC allowlists, paired `3.2.2.-` validation, and non-DNA contaminant exclusions
     (`EXCLUDED_NON_DNA_EC_PREFIXES`, `is_excluded_non_dna_ec`, `audit_dna_enzyme_row_ecs`).
  4. Formal terminal end-chemistry & substrate/product topology contracts
     (`FAMILY_FORMAL_END_CHEMISTRY_SPECS`) across all 9 DNA-acting enzyme families for
     v6.5.0 compositional pathway verification.
  5. Mature-chain precursor trimming (`Signal` / `Propeptide` / `Chain` boundaries) with
     1-based coordinate shifting and residue verification across active sites, ligand-binding
     ranges, disulfide bonds, and experimental mutations.
  6. PDB B-factor `[0, 1]` vs `[0, 100]` automatic pLDDT scale normalization.
  7. Canonical `GLZym` (`梁格瑞 / Gerui Liang`) identity system prompt constants.
"""

from __future__ import annotations

import json
import math
import re
from types import MappingProxyType
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple, Union


def _unique_json_object_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    obj: Dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key: {key!r}")
        obj[key] = value
    return obj


def _reject_nonstandard_json_constant(constant: str) -> Any:
    raise ValueError(f"Non-standard JSON constant: {constant}")


def strict_json_loads(raw: Union[str, bytes, bytearray, memoryview]) -> Any:
    """Strict UTF-8 JSON parser rejecting duplicate object keys and non-standard NaN/Infinity constants."""
    if isinstance(raw, (bytes, bytearray, memoryview)):
        text = bytes(raw).decode("utf-8", errors="strict")
    elif isinstance(raw, str):
        text = raw
    else:
        raise TypeError(f"Unsupported JSON buffer type: {type(raw).__name__}")
    return json.loads(
        text,
        object_pairs_hook=_unique_json_object_pairs,
        parse_constant=_reject_nonstandard_json_constant,
    )


_NUMERIC_MISSING_OR_NONFINITE_TOKENS: frozenset[str] = frozenset(
    {
        "",
        "-",
        "na",
        "n/a",
        "nan",
        "+nan",
        "-nan",
        "none",
        "null",
        "nd",
        "inf",
        "+inf",
        "-inf",
        "infinity",
        "+infinity",
        "-infinity",
    }
)
_LEADING_UNIT_FLOAT_RE = re.compile(
    r"^[~<>=\s]*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)(?!\.?\d)"
)


def _is_boolean_scalar(val: Any) -> bool:
    if isinstance(val, bool):
        return True
    dtype = getattr(val, "dtype", None)
    if dtype is not None and getattr(dtype, "kind", None) == "b":
        return True
    return type(val).__name__ == "bool_"


def pick_first_present_field(row: Mapping[str, Any], keys: Sequence[str]) -> Tuple[bool, Any]:
    """Return `(True, value)` for the first key in `keys` present in `row` with a non-None,
    non-blank value, preserving exact `0`, `0.0`, `'0.0'`, and `False` without boolean short-circuiting.
    """
    for key in keys:
        if key not in row:
            continue
        val = row[key]
        if val is None:
            continue
        if isinstance(val, str) and not val.strip():
            continue
        return True, val
    return False, None


def parse_finite_float(val: Any, *, allow_unit_suffix: bool = False) -> Optional[float]:
    """Single authoritative finite float parser strictly rejecting `bool`, `NaN`, and `±Inf`.

    When `allow_unit_suffix=False` (default), requires the entire input scalar/string to parse
    as a finite floating-point number. When `allow_unit_suffix=True`, also extracts a leading
    finite numeric token from experimental strings carrying comparator prefixes, thousand
    separators, or trailing physical units (e.g., `'37.0 C'`, `'1.2e-3 mM'`, `'< 0.05'`).
    """
    if val is None or _is_boolean_scalar(val) or isinstance(val, (bytes, bytearray, memoryview)):
        return None
    if isinstance(val, (int, float)):
        try:
            f = float(val)
        except (TypeError, ValueError, OverflowError):
            return None
        if not math.isfinite(f):
            return None
        return 0.0 if f == 0.0 else f
    if isinstance(val, str):
        s = val.strip()
        if not s or s.lower() in _NUMERIC_MISSING_OR_NONFINITE_TOKENS:
            return None
        try:
            f = float(s)
            if math.isfinite(f):
                return 0.0 if f == 0.0 else f
            return None
        except (ValueError, OverflowError):
            if not allow_unit_suffix:
                return None
        text = s.replace(",", "")
        m = _LEADING_UNIT_FLOAT_RE.match(text)
        if not m:
            return None
        try:
            f = float(m.group(1))
        except (ValueError, OverflowError):
            return None
        if not math.isfinite(f):
            return None
        return 0.0 if f == 0.0 else f
    ndim = getattr(val, "ndim", None)
    if ndim is not None and ndim != 0:
        return None
    try:
        f = float(val)
    except (TypeError, ValueError, OverflowError):
        return None
    if not math.isfinite(f):
        return None
    return 0.0 if f == 0.0 else f



STANDARD_AA = "ACDEFGHIKLMNPQRSTVWY"
STANDARD_AA_SET = frozenset(STANDARD_AA)
AA_SET = STANDARD_AA_SET
EXTENDED_AA_SET = STANDARD_AA_SET | frozenset("BXZJUO")
AA_SPECIAL_TOKENS: List[str] = [f"<aa_{ch}>" for ch in STANDARD_AA]
STRUCTURAL_SPECIAL_TOKENS: List[str] = [
    "<seq>", "</seq>",
    "<mut>", "</mut>",
    "<site>", "</site>",
    "<ec>", "</ec>",
]
ALL_BIO_SPECIAL_TOKENS: List[str] = STRUCTURAL_SPECIAL_TOKENS + AA_SPECIAL_TOKENS

FOLDSEEK_3DI_ALPHABET = "acdefghiklmnpqrstvwy"
SAPROT_3DI_ALLOWED_SET = frozenset(FOLDSEEK_3DI_ALPHABET + "#")
CHAIN_OF_STRUCTURE_TOKENS: List[str] = ["<struct_3di>", "</struct_3di>"]

AA_3TO1: Dict[str, str] = {
    "ALA": "A", "CYS": "C", "ASP": "D", "GLU": "E", "PHE": "F",
    "GLY": "G", "HIS": "H", "ILE": "I", "LYS": "K", "LEU": "L",
    "MET": "M", "ASN": "N", "PRO": "P", "GLN": "Q", "ARG": "R",
    "SER": "S", "THR": "T", "VAL": "V", "TRP": "W", "TYR": "Y",
}

FAMILY_PRIORITY_ORDER: Tuple[str, ...] = (
    "dna_polymerases_rt",
    "recombinases_crispr",
    "dna_topoisomerases",
    "dna_helicases",
    "dna_ligases",
    "dna_methyltransferases",
    "dna_repair_glycosylases",
    "dna_kinases_phosphatases_deaminases",
    "nucleases_dnase",
)

FAMILY_EC_PREFIXES: Dict[str, Tuple[str, ...]] = {
    "nucleases_dnase": (
        "3.1.11.", "3.1.12.", "3.1.21.", "3.1.22.", "3.1.25.", "3.1.30.", "3.1.31.",
    ),
    "dna_polymerases_rt": (
        "2.7.7.7", "2.7.7.49", "2.7.7.31", "2.7.7.101", "2.7.7.102",
    ),
    "dna_ligases": (
        "6.5.1.1", "6.5.1.2", "6.5.1.6", "6.5.1.7",
    ),
    "dna_topoisomerases": (
        "5.6.2.1", "5.6.2.2", "5.99.1.2", "5.99.1.3",
    ),
    "dna_helicases": (
        "5.6.2.3", "5.6.2.4", "3.6.4.12",
    ),
    "dna_methyltransferases": (
        "2.1.1.37", "2.1.1.72", "2.1.1.113",
    ),
    "dna_repair_glycosylases": (
        "3.2.2.17", "3.2.2.20", "3.2.2.21", "3.2.2.23",
        "3.2.2.27", "3.2.2.28", "3.2.2.29", "3.2.2.31",
        "4.1.99.3", "4.2.99.18",
    ),
    "dna_kinases_phosphatases_deaminases": (
        "2.7.1.78", "3.1.3.32", "3.5.4.38",
    ),
    "recombinases_crispr": (),
}

FAMILY_FORMAL_END_CHEMISTRY_SPECS: Mapping[str, Mapping[str, Any]] = MappingProxyType(
    {
        "nucleases_dnase": MappingProxyType(
            {
                "family_id": "nucleases_dnase",
                "substrate_topology": "intact_dsDNA",
                "product_topology": "nicked_or_cleaved_dsDNA",
                "requires_5p_end": "any_5p",
                "produces_5p_end": "5p_PO4",
                "requires_3p_end": "any_3p",
                "produces_3p_end": "3p_OH",
                "cofactor_reaction": "H2O -> hydrolytic_P_O3p_cleavage (Mg2+/Mn2+/Ca2+/Zn2+)",
                "thermodynamic_reversible": False,
                "ec_prefixes": FAMILY_EC_PREFIXES["nucleases_dnase"],
                "divalent_metals": ("Mg2+", "Mn2+", "Ca2+", "Zn2+"),
            }
        ),
        "dna_polymerases_rt": MappingProxyType(
            {
                "family_id": "dna_polymerases_rt",
                "substrate_topology": "primed_or_gapped_DNA",
                "product_topology": "extended_or_nicked_dsDNA",
                "requires_5p_end": "any_5p",
                "produces_5p_end": "5p_PO4",
                "requires_3p_end": "3p_OH",
                "produces_3p_end": "3p_OH",
                "cofactor_reaction": "dNTP -> dNMP_incorporated + PPi (two-metal Mg2+/Mn2+)",
                "thermodynamic_reversible": False,
                "ec_prefixes": FAMILY_EC_PREFIXES["dna_polymerases_rt"],
                "divalent_metals": ("Mg2+", "Mn2+"),
            }
        ),
        "dna_ligases": MappingProxyType(
            {
                "family_id": "dna_ligases",
                "substrate_topology": "nicked_or_cleaved_dsDNA",
                "product_topology": "intact_dsDNA",
                "requires_5p_end": "5p_PO4",
                "produces_5p_end": "intact_phosphodiester",
                "requires_3p_end": "3p_OH",
                "produces_3p_end": "intact_phosphodiester",
                "cofactor_reaction": "ATP -> AMP + PPi | NAD+ -> AMP + NMN+ (Mg2+)",
                "thermodynamic_reversible": False,
                "ec_prefixes": FAMILY_EC_PREFIXES["dna_ligases"],
                "divalent_metals": ("Mg2+",),
            }
        ),
        "dna_topoisomerases": MappingProxyType(
            {
                "family_id": "dna_topoisomerases",
                "substrate_topology": "supercoiled_or_catenated_dsDNA",
                "product_topology": "relaxed_intact_dsDNA",
                "requires_5p_end": "intact_phosphodiester",
                "produces_5p_end": "intact_phosphodiester",
                "requires_3p_end": "intact_phosphodiester",
                "produces_3p_end": "intact_phosphodiester",
                "cofactor_reaction": "phosphotyrosyl_transesterification (Type_I) | ATP + H2O -> ADP + Pi (Type_II, Mg2+)",
                "thermodynamic_reversible": True,
                "ec_prefixes": FAMILY_EC_PREFIXES["dna_topoisomerases"],
                "divalent_metals": ("Mg2+",),
            }
        ),
        "dna_helicases": MappingProxyType(
            {
                "family_id": "dna_helicases",
                "substrate_topology": "intact_dsDNA",
                "product_topology": "unwound_ssDNA_fork",
                "requires_5p_end": "any_5p",
                "produces_5p_end": "any_5p",
                "requires_3p_end": "any_3p",
                "produces_3p_end": "3p_OH",
                "cofactor_reaction": "ATP + H2O -> ADP + Pi (Mg2+)",
                "thermodynamic_reversible": False,
                "ec_prefixes": FAMILY_EC_PREFIXES["dna_helicases"],
                "divalent_metals": ("Mg2+",),
            }
        ),
        "dna_methyltransferases": MappingProxyType(
            {
                "family_id": "dna_methyltransferases",
                "substrate_topology": "unmethylated_or_hemimethylated_dsDNA",
                "product_topology": "methylated_intact_dsDNA",
                "requires_5p_end": "intact_phosphodiester",
                "produces_5p_end": "intact_phosphodiester",
                "requires_3p_end": "intact_phosphodiester",
                "produces_3p_end": "intact_phosphodiester",
                "cofactor_reaction": "SAM -> SAH + methylated_nucleobase_C5_N6_N4",
                "thermodynamic_reversible": False,
                "ec_prefixes": FAMILY_EC_PREFIXES["dna_methyltransferases"],
                "divalent_metals": ("Zn2+",),
            }
        ),
        "dna_repair_glycosylases": MappingProxyType(
            {
                "family_id": "dna_repair_glycosylases",
                "substrate_topology": "lesion_mismatch_dsDNA",
                "product_topology": "abasic_or_lyase_incised_dsDNA",
                "requires_5p_end": "intact_phosphodiester",
                "produces_5p_end": "5p_PO4",
                "requires_3p_end": "intact_phosphodiester",
                "produces_3p_end": "3p_PUA_or_PO4",
                "cofactor_reaction": "H2O -> free_damaged_base | Schiff_base_beta_elimination | hv_FADH-",
                "thermodynamic_reversible": False,
                "ec_prefixes": FAMILY_EC_PREFIXES["dna_repair_glycosylases"],
                "divalent_metals": ("Mg2+", "Zn2+", "Fe-S"),
            }
        ),
        "dna_kinases_phosphatases_deaminases": MappingProxyType(
            {
                "family_id": "dna_kinases_phosphatases_deaminases",
                "substrate_topology": "ssDNA_or_nicked_dsDNA",
                "product_topology": "end_healed_or_deaminated_DNA",
                "requires_5p_end": "5p_OH",
                "produces_5p_end": "5p_PO4",
                "requires_3p_end": "3p_PO4",
                "produces_3p_end": "3p_OH",
                "cofactor_reaction": "ATP -> ADP (5p_kinase, Mg2+) | H2O -> Pi (3p_phosphatase, Mg2+) | H2O -> NH3 (deaminase, Zn2+)",
                "thermodynamic_reversible": False,
                "ec_prefixes": FAMILY_EC_PREFIXES["dna_kinases_phosphatases_deaminases"],
                "divalent_metals": ("Mg2+", "Zn2+"),
            }
        ),
        "recombinases_crispr": MappingProxyType(
            {
                "family_id": "recombinases_crispr",
                "substrate_topology": "pam_rloop_dsDNA_sgrna_or_recombination_site_dsDNA",
                "product_topology": "double_strand_break_or_recombined_dsDNA",
                "requires_5p_end": "intact_phosphodiester",
                "produces_5p_end": "5p_PO4",
                "requires_3p_end": "intact_phosphodiester",
                "produces_3p_end": "3p_OH",
                "cofactor_reaction": "sgRNA/crRNA + H2O -> RuvC_HNH_dsDNA_cleavage (Mg2+/Mn2+) | phosphotyrosyl_phosphoseryl_strand_exchange",
                "thermodynamic_reversible": False,
                "ec_prefixes": FAMILY_EC_PREFIXES["recombinases_crispr"],
                "divalent_metals": ("Mg2+", "Mn2+"),
            }
        ),
    }
)

VALID_DNA_ENZYME_EC_PREFIXES: Tuple[str, ...] = tuple(
    sorted({p for prefs in FAMILY_EC_PREFIXES.values() for p in prefs})
)

VALID_DNA_ENZYME_WILDCARD_ECS: Tuple[str, ...] = ("3.1.-.-", "3.5.4.-", "3.6.4.-")
ALLOWED_COUPLED_NUCLEIC_EC_PREFIXES: Tuple[str, ...] = (
    "3.1.26.4", "3.1.3.34", "3.1.4.1", "4.6.1.22", "3.6.1.15", "2.7.7.6",
)
ALLOWED_PARENT_WILDCARD_ECS: Tuple[str, ...] = (
    "2.1.1.-", "2.7.7.-", "3.1.21.-", "3.1.22.-", "3.5.4.-", "3.6.4.-", "4.2.99.-", "5.6.2.-", "6.5.1.-",
)

EXCLUDED_NON_DNA_EC_PREFIXES: Tuple[str, ...] = (
    "3.2.2.22",  # 28S rRNA N-glycosylase / ricin RIPs
    "3.2.2.24",  # ADP-ribosyl-[dinitrogen reductase] hydrolase DraG
    "3.5.4.33",  # tRNA-specific adenosine deaminase TadA (wild-type RNA-only)
    "3.6.4.13",  # RNA helicase (legacy EC)
    "5.6.2.5",   # RNA 5'-3' helicase (UPF1/MOV10/eIF4A)
    "5.6.2.6",   # RNA 3'-5' helicase
    "5.6.2.7",   # DEAD-box RNA helicase
    "2.7.7.48",  # RNA-directed RNA polymerase
    "3.4.23",    # Retroviral aspartic protease / Gag-Pol polyprotein
    "3.4.23.1",  # Pepsin A / aspartic endopeptidase
    "2.7.4",     # Nucleoside-phosphate / NDP metabolic kinases
    "2.7.11",    # Protein-serine/threonine kinases
    "3.1.1",     # Carboxylic-ester / lipid hydrolases
)

HETEROLOGOUS_NON_NUCLEIC_EC_PREFIXES: Tuple[str, ...] = (
    "1.", "2.2.1.", "2.2.", "2.3.", "2.4.", "2.5.", "2.6.", "2.8.", "2.9.",
    "2.7.2.", "2.7.3.", "2.7.4.", "2.7.8.", "2.7.9.",
    "2.7.10.", "2.7.11.", "2.7.12.", "2.7.13.", "2.7.14.",
    "3.1.1.", "3.1.2.",
    "3.1.4.3", "3.1.4.4", "3.1.4.11", "3.1.4.12", "3.1.4.14", "3.1.4.16", "3.1.4.17",
    "3.1.4.35", "3.1.4.37", "3.1.4.45", "3.1.4.46", "3.1.4.50", "3.1.4.52", "3.1.4.53", "3.1.4.55", "3.1.4.-",
    "3.1.6.", "3.1.7.", "3.1.8.", "3.2.1.", "3.2.2.24", "3.3.", "3.4.",
    "3.5.1.", "3.5.2.", "3.5.3.", "3.7.", "3.8.",
    "4.1.1.", "4.1.2.", "4.1.3.", "4.2.1.", "4.2.2.", "4.2.3.", "4.3.", "4.4.",
    "5.1.", "5.2.", "5.3.", "5.4.", "5.5.", "5.6.1.",
    "6.1.", "6.2.", "6.3.", "6.4.", "6.6.",
)

APPROVED_DNA_REPAIR_GLYCOSYLASE_4SEG_ECS: frozenset[str] = frozenset(
    FAMILY_EC_PREFIXES["dna_repair_glycosylases"]
)

CANONICAL_4SEG_EC_RE = re.compile(
    r"^[1-7](?:"
    r"\.[1-9]\d*\.[1-9]\d*\.(?:[1-9]\d*|n[1-9]\d*|-)"
    r"|\.[1-9]\d*\.-(?:\.-)"
    r"|\.-\.-\.-"
    r")$"
)
_EC_PREFIX_STRIP_RE = re.compile(r"^(?:EC\s*[:：=#-]?\s*)", flags=re.IGNORECASE)
_EC_XML_TAG_RE = re.compile(r"<ec>(.*?)</ec>", flags=re.IGNORECASE | re.DOTALL)
_EXPLICIT_MSG_EC_RE = re.compile(
    r"(?<![A-Za-z0-9_])EC\s*[:：=#-]?\s*([0-9]+(?:\.(?:n?\d+|\*|\?|-)){1,5}\.?)(?!\.[0-9A-Za-z_*?-]|[A-Za-z0-9_*?])",
    flags=re.IGNORECASE,
)
_BARE_MSG_EC_RE = re.compile(
    r"(?<![A-Za-z0-9_.])([1-7]\.(?:\d+|-|\*|\?)(?:\.(?:n?\d+|-|\*|\?)){2,4})(?!\.[0-9A-Za-z_*?-]|[A-Za-z0-9_*?])"
)
_EC_PLACEHOLDERS = frozenset({"", "n/a", "na", "none", "unknown", "unassigned", "unassigned ec"})


def ec_matches_prefix(ec_val: str, prefix: str) -> bool:
    """Exact segment-boundary EC prefix match (`e == p or e.startswith(p + '.')`)."""
    p = str(prefix or "").strip().rstrip(".")
    e = str(ec_val or "").strip().rstrip(".")
    if not p or not e:
        return False
    return e == p or e.startswith(p + ".")


def is_canonical_4seg_ec(ec: Any) -> bool:
    """Return True iff `ec` is a canonical 4-segment IUBMB EC string in classes 1..7."""
    if not isinstance(ec, str):
        return False
    s = ec.strip()
    if not s or "*" in s or "?" in s or s.startswith(".") or s.endswith("."):
        return False
    return bool(CANONICAL_4SEG_EC_RE.fullmatch(s))


def is_excluded_non_dna_ec(ec: Any, *, include_heterologous: bool = False) -> bool:
    """Return True if `ec` matches any prefix in `EXCLUDED_NON_DNA_EC_PREFIXES`
    (and optionally `HETEROLOGOUS_NON_NUCLEIC_EC_PREFIXES`).
    """
    if not isinstance(ec, str):
        return False
    s = _EC_PREFIX_STRIP_RE.sub("", ec.strip()).strip()
    if not s:
        return False
    if any(ec_matches_prefix(s, excl) for excl in EXCLUDED_NON_DNA_EC_PREFIXES):
        return True
    if include_heterologous and any(ec_matches_prefix(s, het) for het in HETEROLOGOUS_NON_NUCLEIC_EC_PREFIXES):
        return True
    return False


def _matches_positive_dna_ec(ec_tok: str) -> bool:
    return (
        any(ec_matches_prefix(ec_tok, p) for p in VALID_DNA_ENZYME_EC_PREFIXES)
        or ec_tok in VALID_DNA_ENZYME_WILDCARD_ECS
    )


def is_paired_dna_glycosylase_322_wildcard(ec_token: str, peer_ecs: Sequence[str]) -> bool:
    """Return True ONLY when `ec_token.strip() == '3.2.2.-'`, `len(peer_ecs) >= 2`,
    every element `p` in `peer_ecs` satisfies canonical 4-segment IUBMB syntax
    `is_canonical_4seg_ec(p)` with zero excluded/heterologous prefixes, and at least one
    non-`'3.2.2.-'` peer is an approved 4-segment DNA glycosylase/AP-lyase EC.
    """
    if not isinstance(ec_token, str) or ec_token.strip() != "3.2.2.-":
        return False
    if isinstance(peer_ecs, (str, bytes)) or not isinstance(peer_ecs, Sequence) or len(peer_ecs) < 2:
        return False

    cleaned_peers: List[str] = []
    for raw_p in peer_ecs:
        if not isinstance(raw_p, str):
            return False
        p = raw_p.strip()
        if not is_canonical_4seg_ec(p):
            return False
        if is_excluded_non_dna_ec(p, include_heterologous=True):
            return False
        cleaned_peers.append(p)

    has_approved_partner = False
    for p in cleaned_peers:
        if p == "3.2.2.-":
            continue
        if ec_matches_prefix(p, "3.2.2") and p not in APPROVED_DNA_REPAIR_GLYCOSYLASE_4SEG_ECS:
            return False
        if p in APPROVED_DNA_REPAIR_GLYCOSYLASE_4SEG_ECS:
            has_approved_partner = True
        elif not (
            _matches_positive_dna_ec(p)
            or any(ec_matches_prefix(p, c) for c in ALLOWED_COUPLED_NUCLEIC_EC_PREFIXES)
            or p in ALLOWED_PARENT_WILDCARD_ECS
        ):
            return False
    return has_approved_partner


def is_valid_or_coupled_dna_ec(
    ec_tok: str,
    peer_ecs: Optional[Sequence[str]] = None,
    *,
    allow_parent_wildcard: bool = True,
) -> bool:
    """Return True if a canonical 4-segment EC belongs to the 9-family DNA allowlist,
    coupled nucleic-acid domain allowlist, or valid paired wildcard rules.
    """
    if not is_canonical_4seg_ec(ec_tok) or is_excluded_non_dna_ec(ec_tok, include_heterologous=True):
        return False
    if _matches_positive_dna_ec(ec_tok):
        return True
    if any(ec_matches_prefix(ec_tok, p) for p in ALLOWED_COUPLED_NUCLEIC_EC_PREFIXES):
        return True
    if allow_parent_wildcard:
        if ec_tok in ALLOWED_PARENT_WILDCARD_ECS:
            return True
        if peer_ecs is not None and is_paired_dna_glycosylase_322_wildcard(ec_tok, peer_ecs):
            return True
    return False


def _split_dirty_ec_candidates(raw_item: str) -> List[str]:
    out: List[str] = []
    for chunk in re.split(r"[;,|]+", raw_item):
        c = _EC_PREFIX_STRIP_RE.sub("", chunk.strip()).strip()
        if not c or c.lower() in _EC_PLACEHOLDERS:
            continue
        for sp in c.split():
            tok = _EC_PREFIX_STRIP_RE.sub("", sp.strip()).strip()
            if tok and tok.lower() not in _EC_PLACEHOLDERS:
                out.append(tok)
    return out


def extract_all_ecs_from_row(row: Mapping[str, Any]) -> List[str]:
    """Extract normalized 4-segment/candidate EC tokens from `ec_numbers`, `ec_number`, and `messages`."""
    found: List[str] = []
    seen: Set[str] = set()

    def _push(tok: str) -> None:
        t = tok.strip()
        if t and t.lower() not in _EC_PLACEHOLDERS and t not in seen:
            seen.add(t)
            found.append(t)

    for key in ("ec_numbers", "ec_number"):
        val = row.get(key)
        if isinstance(val, str):
            for sub in _split_dirty_ec_candidates(val):
                _push(sub)
        elif isinstance(val, (list, tuple, set)):
            for item in val:
                if isinstance(item, str):
                    for sub in _split_dirty_ec_candidates(item):
                        _push(sub)
                elif item is not None:
                    _push(str(item))

    msgs = row.get("messages")
    if isinstance(msgs, Sequence) and not isinstance(msgs, (str, bytes)):
        blob = "\n".join(str(m.get("content") or "") for m in msgs if isinstance(m, Mapping))
        for m_xml in _EC_XML_TAG_RE.finditer(blob):
            inner = m_xml.group(1).strip()
            if inner.lower() not in _EC_PLACEHOLDERS:
                for sub in _split_dirty_ec_candidates(inner):
                    _push(sub)
        for m_exp in _EXPLICIT_MSG_EC_RE.finditer(blob):
            _push(m_exp.group(1))
        for m_bare in _BARE_MSG_EC_RE.finditer(blob):
            _push(m_bare.group(1))
    return found


def _classify_excluded_ec_reason(ec_tok: str) -> Optional[str]:
    if ec_matches_prefix(ec_tok, "3.2.2.22"):
        return "rrna_n_glycosylase_ec_3_2_2_22"
    if ec_matches_prefix(ec_tok, "3.5.4.33"):
        return "trna_deaminase_ec_3_5_4_33"
    if ec_matches_prefix(ec_tok, "3.4.23"):
        return "uncleaved_gag_pol_polyprotein"
    if any(ec_matches_prefix(ec_tok, p) for p in ("5.6.2.5", "5.6.2.6", "5.6.2.7", "3.6.4.13")):
        return "pure_rna_helicase"
    for excl in EXCLUDED_NON_DNA_EC_PREFIXES:
        if ec_matches_prefix(ec_tok, excl):
            return f"excluded_non_dna_ec_{excl}"
    return None


def audit_dna_enzyme_row_ecs(row: Mapping[str, Any]) -> Optional[str]:
    """Fail-closed 4-segment EC & non-DNA contaminant gate across `ec_numbers`, `ec_number`, and `messages`."""
    raw_explicit_malformed = False
    for key in ("ec_numbers", "ec_number"):
        val = row.get(key)
        if val is None:
            continue
        if key == "ec_numbers":
            items: Sequence[Any] = val if isinstance(val, (list, tuple)) else [val]
            raw_explicit_malformed = raw_explicit_malformed or not isinstance(val, (list, tuple))
        elif isinstance(val, str):
            items = [val] if val.strip() else []
        elif isinstance(val, (list, tuple)):
            items = val
        else:
            raw_explicit_malformed = True
            items = [val]
        if any(not isinstance(it, str) or not it.strip() or not is_canonical_4seg_ec(it.strip()) for it in items):
            raw_explicit_malformed = True

    all_ecs = extract_all_ecs_from_row(row)

    for tok in all_ecs:
        if "*" in tok or "?" in tok:
            return "wildcard_star_ec_rejected"
        excl_reason = _classify_excluded_ec_reason(tok)
        if excl_reason is not None:
            return excl_reason
        stem = re.sub(r"(?:\.(?:-|n?\*|\?))+$", "", tok.strip()).rstrip(".")
        if stem and (ec_matches_prefix(stem, "3.2.2.22") or ec_matches_prefix("3.2.2.22", stem)):
            if not is_paired_dna_glycosylase_322_wildcard(tok, all_ecs):
                return "rrna_n_glycosylase_ec_3_2_2_22"
        if stem and (ec_matches_prefix(stem, "3.4.23") or ec_matches_prefix("3.4.23", stem)):
            return "uncleaved_gag_pol_polyprotein"
        if (("-" in tok) or (len(tok.split(".")) < 4)) and tok not in ALLOWED_PARENT_WILDCARD_ECS and tok != "3.1.-.-":
            if not is_paired_dna_glycosylase_322_wildcard(tok, all_ecs):
                for excl in EXCLUDED_NON_DNA_EC_PREFIXES:
                    if stem and (ec_matches_prefix(stem, excl) or ec_matches_prefix(excl, stem)):
                        return _classify_excluded_ec_reason(excl) or f"excluded_broad_ec_conflict_{excl}"

    if raw_explicit_malformed:
        return "truncated_or_malformed_ec_number"

    for tok in all_ecs:
        if not is_canonical_4seg_ec(tok):
            return "truncated_or_malformed_ec_number"

    if not all_ecs:
        return None

    has_het = any(ec_matches_prefix(e, p) for e in all_ecs for p in HETEROLOGOUS_NON_NUCLEIC_EC_PREFIXES)
    has_dna = any(
        _matches_positive_dna_ec(e) or is_paired_dna_glycosylase_322_wildcard(e, all_ecs)
        for e in all_ecs
    )
    if has_het:
        return "dual_ec_heterologous_contaminant" if has_dna else "non_dna_enzyme_ec"
    if not has_dna:
        return "non_dna_enzyme_ec"
    if len(all_ecs) >= 2:
        if not all(is_valid_or_coupled_dna_ec(e, all_ecs, allow_parent_wildcard=True) for e in all_ecs):
            return (
                "unreviewed_dual_ec_contaminant"
                if row.get("reviewed") is False
                else "dual_ec_heterologous_contaminant"
            )
    return None


_AA_TAG_RE = re.compile(r"<aa_([ACDEFGHIKLMNPQRSTVWY])>")
_SEQ_TAG_RE = re.compile(r"</?seq>", flags=re.IGNORECASE)
_MUT_TOKEN_RE = re.compile(r"^([ACDEFGHIKLMNPQRSTVWY])(\d+)([ACDEFGHIKLMNPQRSTVWY])$")


def is_valid_protein_sequence(
    seq: Any,
    min_len: int = 30,
    max_len: int = 10000,
    *,
    strict_20aa: bool = True,
    normalize_case_whitespace: bool = True,
    max_ambiguous_fraction: float = 0.02,
) -> bool:
    if not isinstance(seq, str) or not seq:
        return False
    s = re.sub(r"\s+", "", seq).upper() if normalize_case_whitespace else seq
    n = len(s)
    if not (min_len <= n <= max_len):
        return False
    if strict_20aa:
        return set(s).issubset(AA_SET)
    if not set(s).issubset(EXTENDED_AA_SET):
        return False
    ambig = sum(1 for ch in s if ch not in AA_SET)
    return (ambig / n) <= max_ambiguous_fraction


def is_valid_3di_sequence(
    seq_3di: Any,
    expected_len: Optional[int] = None,
    *,
    allow_mask: bool = True,
) -> bool:
    """Validate raw `.strip()` Foldseek 3Di string directly without laundering invalid chars into `'#'`."""
    if not isinstance(seq_3di, str):
        return False
    s = seq_3di.strip().lower()
    if not s:
        return False
    if expected_len is not None and len(s) != expected_len:
        return False
    allowed = SAPROT_3DI_ALLOWED_SET if allow_mask else frozenset(FOLDSEEK_3DI_ALPHABET)
    return all(ch in allowed for ch in s) and any(ch != "#" for ch in s)


def encode_aa_sequence(seq: str, use_aa_tokens: bool = True, *, wrap_seq_tags: bool = True) -> str:
    clean = seq.strip().upper()
    if not all(ch in AA_SET for ch in clean):
        bad = sorted({ch for ch in clean if ch not in AA_SET})
        raise ValueError(f"Non-standard amino acid characters found: {bad}")
    body = "".join(f"<aa_{ch}>" for ch in clean) if use_aa_tokens else clean
    return f"<seq>{body}</seq>" if wrap_seq_tags else body


def decode_aa_sequence(encoded: str, *, strict: bool = True) -> str:
    text = (encoded or "").strip()
    m = re.search(r"<seq>(.*?)</seq>", text, flags=re.DOTALL)
    inner = _SEQ_TAG_RE.sub("", m.group(1) if m else text).strip()
    if "<aa_" in inner:
        letters = _AA_TAG_RE.findall(inner)
        if strict:
            remainder = _AA_TAG_RE.sub("", inner).strip()
            if remainder:
                raise ValueError(f"Unexpected non-tag characters inside <aa_X> sequence: {remainder!r}")
        return "".join(letters)
    if not strict:
        return re.sub(r"[^ACDEFGHIKLMNPQRSTVWY]", "", inner.upper())
    cleaned = re.sub(r"\s+", "", inner).upper()
    if not all(ch in AA_SET for ch in cleaned):
        bad = sorted({ch for ch in cleaned if ch not in AA_SET})
        raise ValueError(f"Non-canonical characters in decoded protein sequence: {bad}")
    return cleaned


def encode_saprot_combined_sequence(aa_seq: str, struct_3di: str) -> str:
    aa = (aa_seq or "").strip().upper()
    s3 = (struct_3di or "").strip().lower()
    if len(aa) != len(s3):
        raise ValueError(f"SaProt length mismatch: len(aa)={len(aa)} vs len(3di)={len(s3)}")
    if not all(ch in AA_SET for ch in aa):
        bad_aa = sorted({ch for ch in aa if ch not in AA_SET})
        raise ValueError(f"Non-standard amino acids in encode_saprot_combined_sequence: {bad_aa}")
    if not all(ch in SAPROT_3DI_ALLOWED_SET for ch in s3):
        bad_3di = sorted({ch for ch in s3 if ch not in SAPROT_3DI_ALLOWED_SET})
        raise ValueError(f"Invalid 3Di characters in encode_saprot_combined_sequence: {bad_3di}")
    return "".join(f"{a}{b}" for a, b in zip(aa, s3))


def decode_saprot_combined_sequence(saprot_seq: str) -> Tuple[str, str]:
    s = re.sub(r"\s+", "", (saprot_seq or "").strip())
    if len(s) % 2 != 0:
        raise ValueError(f"SaProt combined sequence must have even length, got {len(s)}")
    aa_chars: List[str] = []
    s3_chars: List[str] = []
    for i in range(0, len(s), 2):
        raw_a, raw_b = s[i], s[i + 1]
        if raw_a not in AA_SET or raw_b not in SAPROT_3DI_ALLOWED_SET:
            raise ValueError(
                f"Invalid SaProt token pair {s[i:i+2]!r} at index {i}: "
                "expected uppercase canonical AA at even index and lowercase Foldseek 3Di or '#' at odd index"
            )
        aa_chars.append(raw_a)
        s3_chars.append(raw_b)
    return "".join(aa_chars), "".join(s3_chars)


def apply_residual_mutations(wt_seq: str, mut_spec: Sequence[str] | str) -> str:
    wt = decode_aa_sequence(wt_seq) if ("<seq>" in wt_seq or "<aa_" in wt_seq) else wt_seq.strip().upper()
    if isinstance(mut_spec, str):
        inner = re.sub(r"</?mut>", "", mut_spec).strip()
        if not inner or inner.upper() in {"WT", "NONE"}:
            return wt
        tokens = [t.strip() for t in re.split(r"[,;\s/]+", inner) if t.strip()]
    else:
        tokens = [str(t).strip() for t in mut_spec if str(t).strip()]
    chars = list(wt)
    seen_pos: set[int] = set()
    for tok in tokens:
        m = _MUT_TOKEN_RE.match(tok.upper())
        if not m:
            raise ValueError(f"Malformed mutation code: {tok!r}")
        wt_aa, pos_s, mut_aa = m.group(1), m.group(2), m.group(3)
        pos = int(pos_s)
        if not (1 <= pos <= len(chars)):
            raise ValueError(f"Mutation {tok} out of 1-based bounds [1, {len(chars)}]")
        if pos in seen_pos:
            raise ValueError(f"Conflicting duplicate mutation position {pos} in {tokens}")
        if chars[pos - 1] != wt_aa:
            raise ValueError(f"WT mismatch for {tok}: seq[{pos}]={chars[pos - 1]!r} != {wt_aa!r}")
        seen_pos.add(pos)
        chars[pos - 1] = mut_aa
    return "".join(chars)


def compute_residual_diff(wt_seq: str, mut_seq: str) -> List[str]:
    if len(wt_seq) != len(mut_seq):
        raise ValueError(f"Equal-length sequences required for positional residual diff: {len(wt_seq)} vs {len(mut_seq)}")
    diffs: List[str] = []
    for idx, (a, b) in enumerate(zip(wt_seq.upper(), mut_seq.upper()), 1):
        if a != b:
            diffs.append(f"{a}{idx}{b}")
    return diffs


def compute_mature_chain_bounds(
    sequence: str,
    features: Optional[Sequence[Mapping[str, Any]]] = None,
    *,
    signal_peptide_end: Optional[int] = None,
    propeptide_ranges: Optional[Sequence[Tuple[int, int]]] = None,
    chain_ranges: Optional[Sequence[Tuple[int, int]]] = None,
    min_mature_len: int = 50,
) -> Tuple[int, int]:
    """
    Compute 1-based inclusive `(mature_start, mature_end)` boundaries from either
    UniProt JSON `features` or columnar Parquet `signal_peptide_end` / `propeptide` / `chain`
    annotations. Never truncates catalytic domains below `min_mature_len`.
    """
    seq_len = len(sequence)
    if seq_len == 0:
        return 1, 0

    sig_end = (
        int(signal_peptide_end)
        if (
            signal_peptide_end is not None
            and not isinstance(signal_peptide_end, bool)
            and 0 < int(signal_peptide_end) < seq_len
        )
        else 0
    )
    n_propep_end = 0
    c_propep_start: Optional[int] = None
    chains: List[Tuple[int, int]] = []

    if features:
        for ft in features:
            ftype = str(ft.get("type") or "")
            loc = ft.get("location") or {}
            st = (loc.get("start") or {}).get("value") if isinstance(loc, Mapping) else ft.get("start")
            en = (loc.get("end") or {}).get("value") if isinstance(loc, Mapping) else ft.get("end")
            if st is None or en is None or isinstance(st, bool) or isinstance(en, bool):
                continue
            st_i, en_i = int(st), int(en)
            if not (1 <= st_i <= en_i <= seq_len):
                continue
            if ftype in ("Signal", "Signal peptide", "Transit peptide") and st_i == 1 and en_i < seq_len:
                sig_end = max(sig_end, en_i)
            elif ftype == "Propeptide":
                if st_i == 1 or (sig_end > 0 and st_i <= sig_end + 1):
                    n_propep_end = max(n_propep_end, en_i)
                elif en_i == seq_len and st_i > seq_len // 2:
                    c_propep_start = st_i if c_propep_start is None else min(c_propep_start, st_i)
            elif ftype == "Chain":
                chains.append((st_i, en_i))

    if propeptide_ranges:
        for st_i, en_i in propeptide_ranges:
            if not (1 <= st_i <= en_i <= seq_len):
                continue
            if st_i == 1 or (sig_end > 0 and st_i <= sig_end + 1):
                n_propep_end = max(n_propep_end, en_i)
            elif en_i == seq_len and st_i > seq_len // 2:
                c_propep_start = st_i if c_propep_start is None else min(c_propep_start, st_i)

    if chain_ranges:
        for st_i, en_i in chain_ranges:
            if 1 <= st_i <= en_i <= seq_len:
                chains.append((int(st_i), int(en_i)))

    if sig_end > 0 and features:
        for ft in features:
            if str(ft.get("type") or "") == "Propeptide":
                loc = ft.get("location") or {}
                st = (loc.get("start") or {}).get("value") if isinstance(loc, Mapping) else ft.get("start")
                en = (loc.get("end") or {}).get("value") if isinstance(loc, Mapping) else ft.get("end")
                if st is not None and en is not None and not isinstance(st, bool) and not isinstance(en, bool):
                    st_i, en_i = int(st), int(en)
                    if 1 <= st_i <= sig_end + 1 and en_i < seq_len:
                        n_propep_end = max(n_propep_end, en_i)

    prefix_cut = max(sig_end, n_propep_end)
    if prefix_cut == 0 and c_propep_start is None:
        return 1, seq_len

    mature_start = prefix_cut + 1 if prefix_cut > 0 else 1
    mature_end = (c_propep_start - 1) if c_propep_start is not None else seq_len

    matching_chains = [
        (st, en) for (st, en) in chains
        if st >= mature_start and en <= seq_len and (en - st + 1) >= min_mature_len
    ]
    if matching_chains:
        matching_chains.sort(key=lambda x: (x[0] - mature_start, -(x[1] - x[0])))
        mature_start, mature_end = matching_chains[0]

    if mature_end - mature_start + 1 < min_mature_len:
        return 1, seq_len
    return mature_start, mature_end


def apply_mature_chain_cleavage_and_shift(
    sequence: str,
    *,
    struct_3di: Optional[str] = None,
    features: Optional[Sequence[Mapping[str, Any]]] = None,
    signal_peptide_end: Optional[int] = None,
    propeptide_ranges: Optional[Sequence[Tuple[int, int]]] = None,
    chain_ranges: Optional[Sequence[Tuple[int, int]]] = None,
    active_sites: Optional[Sequence[Mapping[str, Any]]] = None,
    binding_sites: Optional[Sequence[Mapping[str, Any]]] = None,
    min_mature_len: int = 50,
) -> Dict[str, Any]:
    """
    Trim precursor sequence (and synchronized `struct_3di` when present) to mature chain
    `[mature_start..mature_end]` and shift 1-based residue annotations by `offset = mature_start - 1`,
    verifying residue identity `mature_seq[new_pos - 1] == aa` when `aa` is annotated.
    """
    st, en = compute_mature_chain_bounds(
        sequence,
        features=features,
        signal_peptide_end=signal_peptide_end,
        propeptide_ranges=propeptide_ranges,
        chain_ranges=chain_ranges,
        min_mature_len=min_mature_len,
    )
    mature_seq = sequence[st - 1 : en]
    mature_3di = (
        struct_3di[st - 1 : en]
        if (isinstance(struct_3di, str) and len(struct_3di) == len(sequence))
        else struct_3di
    )
    offset = st - 1

    def _shift_sites(items: Optional[Sequence[Mapping[str, Any]]]) -> List[Dict[str, Any]]:
        if not items:
            return []
        shifted: List[Dict[str, Any]] = []
        for item in items:
            pos = item.get("pos") if item.get("pos") is not None else item.get("position")
            start_p = item.get("start")
            end_p = item.get("end")
            entry = dict(item)
            if pos is not None:
                new_p = int(pos) - offset
                if not (1 <= new_p <= len(mature_seq)):
                    continue
                aa = str(entry.get("aa") or "").strip().upper()
                if len(aa) == 1 and mature_seq[new_p - 1] != aa:
                    continue
                entry["pos"] = new_p
                if "position" in entry:
                    entry["position"] = new_p
                shifted.append(entry)
            elif start_p is not None and end_p is not None:
                ns, ne = int(start_p) - offset, int(end_p) - offset
                if 1 <= ns <= ne <= len(mature_seq):
                    entry["start"] = ns
                    entry["end"] = ne
                    shifted.append(entry)
        return shifted

    return {
        "mature_sequence": mature_seq,
        "mature_struct_3di": mature_3di,
        "mature_start": st,
        "mature_end": en,
        "coordinate_offset": offset,
        "was_trimmed": (st > 1 or en < len(sequence)),
        "active_sites": _shift_sites(active_sites),
        "binding_sites": _shift_sites(binding_sites),
    }


def parse_pdb_chains_with_plddt(pdb_text: str) -> List[Dict[str, Any]]:
    """
    Parse CA chains and per-residue pLDDT from PDB ATOM lines, automatically normalizing
    `[0.0, 1.0]` fractional B-factors (e.g., ESMFold / ESMAtlas) to `[0.0, 100.0]` pLDDT scale.
    """
    by_chain: Dict[str, List[Tuple[str, str, float]]] = {}
    seen_res: set[Tuple[str, str]] = set()
    for line in pdb_text.splitlines():
        if not line.startswith("ATOM  "):
            continue
        atom_name = line[12:16].strip()
        if atom_name != "CA":
            continue
        res3 = line[17:20].strip().upper()
        aa1 = AA_3TO1.get(res3)
        if not aa1:
            continue
        chain_id = (line[21:22].strip() or "A")
        res_uid = f"{line[22:27].strip()}"
        if (chain_id, res_uid) in seen_res:
            continue
        seen_res.add((chain_id, res_uid))
        bfac_str = line[60:66].strip()
        parsed_bfac = parse_finite_float(bfac_str)
        bfac = 0.0 if parsed_bfac is None else parsed_bfac
        by_chain.setdefault(chain_id, []).append((res_uid, aa1, bfac))

    chains: List[Dict[str, Any]] = []
    for cid, residues in by_chain.items():
        if not residues:
            continue
        seq = "".join(r[1] for r in residues)
        raw_vals = [r[2] for r in residues]
        max_v = max(raw_vals)
        scale = 100.0 if (0.0 < max_v <= 1.25) else 1.0
        plddts = [min(100.0, max(0.0, v * scale)) for v in raw_vals]
        chains.append({
            "chain_id": cid,
            "sequence": seq,
            "plddt_per_residue": plddts,
            "mean_plddt": sum(plddts) / len(plddts),
        })
    return chains
