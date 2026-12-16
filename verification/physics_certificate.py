#!/usr/bin/env python3
"""
physics_certificate.py - Role-separated backend provenance, biosafety scope, Gate-0 finiteness,
formal DNA end-chemistry contracts, Lean 4.12.0 kernel proofs, and 3D coordinate integrity certificates for FormalZym v1.0.0.

Enforces:
  - Strict role-isolated production oracle whitelists (folding, co-folding, APBS electrostatics,
    SolubleMPNN/LigandMPNN inverse-folding, CatPred/UniKP kinetics, ThermoMPNN stability).
  - Unconditional biosafety hard firewall in `audit_design_task_scope`: reuses canonical
    `EXCLUDED_NON_DNA_EC_PREFIXES` and `is_paired_dna_glycosylase_322_wildcard` from
    `FormalZym.core.enzymology` (blocking `EC 3.2.2.22` rRNA N-glycosylase toxins, wildcard
    `"3.2.2.*"`, and truncated `"3.2.2"` across ALL families).
  - Recursive full-tree `math.isfinite` scan across all top-level and nested dicts/lists on
    `candidate`, mandatory `thermompnn_backend` attribution whenever any `ddG` value is supplied,
    and full-sequence protein residue/backbone coverage on embedded `pdb_text` in `production_gate0`.
  - Canonical 7-state execution taxonomy (`SCIENTIFIC_INTEGRITY.md` Section 2) with strict
    post-Lean truth downgrading whenever `verify_lean=True` is requested and Lean is unverified.
"""

from __future__ import annotations

import dataclasses
import datetime as dt
import hashlib
import json
import math
import re
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple, Union

from FormalZym.core.enzymology import (
    EXCLUDED_NON_DNA_EC_PREFIXES,
    FAMILY_EC_PREFIXES,
    HETEROLOGOUS_NON_NUCLEIC_EC_PREFIXES,
    VALID_DNA_ENZYME_EC_PREFIXES,
    is_paired_dna_glycosylase_322_wildcard,
)
from FormalZym.core.biophysics import assess_sequence_complexity
from FormalZym.verification.supervisor_revisit import IMMUTABLE_GATE0_THRESHOLDS


ALLOWED_DNA_ENZYME_FAMILIES: FrozenSet[str] = frozenset(FAMILY_EC_PREFIXES.keys())

# Strict role-separated production oracle whitelists (zero cross-role reuse!)
ALLOWED_FOLDING_ORACLES: FrozenSet[str] = frozenset(
    {
        "esmfold",
        "esmfold_cached",
        "boltz2",
        "protenix_v2",
        "simplefold2_torch",
        "simplefold2_mlx",
    }
)
ALLOWED_BOLTZ_ORACLES: FrozenSet[str] = frozenset({"boltz2"})
ALLOWED_PROTENIX_ORACLES: FrozenSet[str] = frozenset({"protenix_v2"})
ALLOWED_SIMPLEFOLD2_ORACLES: FrozenSet[str] = frozenset({"simplefold2_torch", "simplefold2_mlx"})
ALLOWED_COFOLDING_ORACLES: FrozenSet[str] = (
    ALLOWED_BOLTZ_ORACLES | ALLOWED_PROTENIX_ORACLES | ALLOWED_SIMPLEFOLD2_ORACLES
)
ALLOWED_APBS_ORACLES: FrozenSet[str] = frozenset({"apbs_external", "pdb2pqr_apbs"})
ALLOWED_SOLUBLE_MPNN_ORACLES: FrozenSet[str] = frozenset(
    {"soluble_mpnn", "solublempnn_cli", "ligandmpnn_cli"}
)
ALLOWED_KINETICS_ORACLES: FrozenSet[str] = frozenset({"catpred", "unikp"})
ALLOWED_THERMOMPNN_ORACLES: FrozenSet[str] = frozenset({"thermompnn"})
ALLOWED_STRUCTURE_SEARCH_ORACLES: FrozenSet[str] = frozenset({"foldseek_cli"})
ALLOWED_LINKER_FIBER_ORACLES: FrozenSet[str] = frozenset(
    {"z3_universal_fiber", "fraction_universal_fiber"}
)

# Retained strictly as union constant for legacy import compatibility; validation NEVER queries this flat set.
ALLOWED_PRODUCTION_ORACLES: FrozenSet[str] = (
    ALLOWED_FOLDING_ORACLES
    | ALLOWED_COFOLDING_ORACLES
    | ALLOWED_APBS_ORACLES
    | ALLOWED_SOLUBLE_MPNN_ORACLES
    | ALLOWED_KINETICS_ORACLES
    | ALLOWED_THERMOMPNN_ORACLES
    | ALLOWED_STRUCTURE_SEARCH_ORACLES
    | ALLOWED_LINKER_FIBER_ORACLES
)

HEURISTIC_FALLBACK_AXIOMS: FrozenSet[str] = frozenset(
    {
        "debye_huckel_analytic_fallback",
        "mock_ca_trace",
        "mock_ligandmpnn_first_shell",
        "mock_simplefold2_ensemble",
        "solublempnn_heuristic_proxy",
        "unverified_active_site_evasion",
        "eval_pocket_potential_forced",
        "sorry_unverified_oracle",
    }
)

_SIMULATED_FALLBACK_AXIOMS: FrozenSet[str] = frozenset(
    {
        "debye_huckel_analytic_fallback",
        "mock_ca_trace",
        "mock_ligandmpnn_first_shell",
        "mock_simplefold2_ensemble",
        "solublempnn_heuristic_proxy",
    }
)

_RECOMBINASE_CRISPR_ALLOWED_EC_PREFIXES: Tuple[str, ...] = (
    "3.1.21.",
    "3.1.22.",
    "2.7.7.-",
    "5.6.2.-",
)

_KINETIC_SCORE_KEYS: Tuple[str, ...] = (
    "log10_kcat",
    "kcat_log10",
    "predicted_log10_kcat",
    "catpred_log10_kcat",
    "unikp_log10_kcat",
    "kinetic_rank_score",
    "catpred_rank_score",
    "unikp_rank_score",
    "kcat",
    "predicted_kcat",
)

_DDG_SCORE_KEYS: Tuple[str, ...] = (
    "thermompnn_ddg_kcal_mol",
    "thermompnn_ddg",
    "ddg_kcal_mol",
    "folding_ddg",
    "estimated_ddg_kcal_mol",
)

_CANONICAL_4PART_EC_RE = re.compile(r"^[1-7]\.[1-9]\d*\.[1-9]\d*\.(?:[1-9]\d*|n[1-9]\d*|-)$")
_EXACT_4DIGIT_EC_RE = re.compile(r"^[1-7]\.[1-9]\d*\.[1-9]\d*\.(?:[1-9]\d*|n[1-9]\d*)$")
_NUMERIC_EC_STEM_RE = re.compile(r"^(\d+(?:\.\d+)*)")
_NONFINITE_STR_TOKENS: FrozenSet[str] = frozenset(
    {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}
)


def _matches_ec_prefix(ec_clean: str, prefix: str) -> bool:
    """Forward-only hierarchical EC prefix match (`ec == pfx` or `ec` under `pfx.`)."""
    pfx_clean = prefix.strip().rstrip(".")
    if not ec_clean or not pfx_clean:
        return False
    return ec_clean == pfx_clean or ec_clean.startswith(pfx_clean + ".")


def _normalize_ec_tokens(ec_number: Optional[Union[str, Sequence[Any]]]) -> Tuple[List[str], bool]:
    """
    Split `ec_number` (string or sequence of EC strings) into tokens without stripping wildcards
    (`*`, `?`) so illegal wildcard or malformed EC strings are preserved for hard rejection.
    Returns `(tokens, had_empty_input_violation)`.
    """
    if ec_number is None:
        return [], False
    if isinstance(ec_number, (list, tuple, set, frozenset)):
        if len(ec_number) == 0:
            return [], False
        raw_str = "; ".join(str(x) for x in ec_number)
    else:
        raw_str = str(ec_number)
    if not raw_str:
        return [], False
    if not raw_str.strip():
        return [], True
    stripped = re.sub(r"^(?:ec\s*[:=]?\s*)", "", raw_str.strip(), flags=re.IGNORECASE).strip()
    if not stripped:
        return [], True
    parts = [
        re.sub(r"^(?:ec\s*[:=]?\s*)", "", tok, flags=re.IGNORECASE).strip().rstrip(".")
        for tok in re.split(r"[,;|\s]+", stripped)
        if tok.strip()
    ]
    clean_parts = [p for p in parts if p]
    return clean_parts, (len(clean_parts) == 0)


def _parse_finite_float(val: Any) -> Optional[float]:
    if isinstance(val, bool) or val is None:
        return None
    try:
        fv = float(val)
    except (TypeError, ValueError):
        return None
    return fv if math.isfinite(fv) else None


def _contains_nonfinite_number(obj: Any, *, _seen: Optional[Set[int]] = None) -> bool:
    """
    Recursively scan all nested mappings, sequences, sets, and numeric scalars in `obj`.
    Returns `True` immediately if ANY `NaN`, `+Inf`, or `-Inf` (or stringified `"nan"`/`"inf"`)
    appears anywhere in the structure.
    """
    if obj is None or isinstance(obj, bool):
        return False
    if isinstance(obj, (int, float)):
        return not math.isfinite(float(obj))
    if isinstance(obj, str):
        s = obj.strip().lower()
        return s in _NONFINITE_STR_TOKENS
    seen = _seen if _seen is not None else set()
    obj_id = id(obj)
    if obj_id in seen:
        return False
    seen.add(obj_id)

    if isinstance(obj, Mapping):
        for k, v in obj.items():
            if k == "physics_certificate":
                continue
            if _contains_nonfinite_number(k, _seen=seen) or _contains_nonfinite_number(v, _seen=seen):
                return True
        return False
    if isinstance(obj, (list, tuple, set, frozenset)):
        return any(_contains_nonfinite_number(item, _seen=seen) for item in obj)
    if hasattr(obj, "tolist") and callable(getattr(obj, "tolist")):
        try:
            return _contains_nonfinite_number(obj.tolist(), _seen=seen)
        except (TypeError, ValueError, RuntimeError):
            return True
    return False


def infer_formal_dna_chemistry_contract(
    family_id: str,
    ec_number: Optional[Union[str, Sequence[Any]]] = None,
) -> Dict[str, Any]:
    """
    Infer the canonical discrete DNA strand-topology, 5'/3' end-chemistry transformation,
    cofactor conservation signature, and standard dissipative DeltaG (< 0 kcal/mol) for any
    of the 9 approved DNA-acting enzyme families in FormalZym v1.0.0.
    """
    fam = (family_id or "").strip().lower()
    ec_tokens, _ = _normalize_ec_tokens(ec_number)
    ec_joined = "; ".join(ec_tokens)

    if fam == "nucleases_dnase":
        if any(_matches_ec_prefix(tok, "3.1.25") for tok in ec_tokens):
            sub = {"topology": "ap_site_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "abasic"}
            prod = {"topology": "gapped_dsDNA", "end5": "drp_5p", "end3": "oh_3p", "lesion": "none"}
            cof = "Mg2+ + H2O -> Mg2+ + H+"
            mech = "hydrolytic_5prime_ap_endonuclease_incision"
            dg = -5.0
            def_ec = ec_joined or "3.1.25.1"
        else:
            sub = {"topology": "intact_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
            prod = {"topology": "nicked_dsDNA", "end5": "po4_5p", "end3": "oh_3p", "lesion": "none"}
            cof = "2 Mg2+ + H2O -> 2 Mg2+ + H+"
            mech = "two_metal_ion_phosphodiester_hydrolysis"
            dg = -5.3
            def_ec = ec_joined or "3.1.21.1"
    elif fam == "dna_polymerases_rt":
        sub = {"topology": "gapped_dsDNA", "end5": "po4_5p", "end3": "oh_3p", "lesion": "none"}
        prod = {"topology": "nicked_dsDNA", "end5": "po4_5p", "end3": "oh_3p", "lesion": "none"}
        cof = "2 Mg2+ + dNTP -> 2 Mg2+ + PPi"
        mech = "primer_3oh_nucleotidyl_transfer"
        dg = -6.8
        def_ec = ec_joined or "2.7.7.7"
    elif fam == "dna_ligases":
        is_nad = any(_matches_ec_prefix(tok, "6.5.1.2") for tok in ec_tokens)
        sub = {"topology": "nicked_dsDNA", "end5": "po4_5p", "end3": "oh_3p", "lesion": "none"}
        prod = {"topology": "intact_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
        cof = "Mg2+ + NAD+ -> Mg2+ + AMP + NMN+" if is_nad else "Mg2+ + ATP -> Mg2+ + AMP + PPi"
        mech = "three_step_adenylate_nick_sealing"
        dg = -9.0
        def_ec = ec_joined or ("6.5.1.2" if is_nad else "6.5.1.1")
    elif fam == "dna_topoisomerases":
        is_type2 = any(_matches_ec_prefix(tok, "5.6.2.2") for tok in ec_tokens)
        sub = {"topology": "r_loop", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
        prod = {"topology": "intact_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
        cof = "2 Mg2+ + ATP + H2O -> 2 Mg2+ + ADP + Pi" if is_type2 else "catalytic_Tyr_OH_covalent_phosphotyrosyl_cycle"
        mech = "reversible_transesterification_supercoil_relaxation"
        dg = -4.2
        def_ec = ec_joined or ("5.6.2.2" if is_type2 else "5.6.2.1")
    elif fam == "dna_helicases":
        sub = {"topology": "intact_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
        prod = {"topology": "ssDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
        cof = "Mg2+ + ATP + H2O -> Mg2+ + ADP + Pi"
        mech = "atp_coupled_duplex_unwinding"
        dg = -7.3
        def_ec = ec_joined or "5.6.2.4"
    elif fam == "dna_methyltransferases":
        is_n6 = any(_matches_ec_prefix(tok, "2.1.1.72") or _matches_ec_prefix(tok, "2.1.1.113") for tok in ec_tokens)
        sub = {"topology": "intact_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
        prod = {
            "topology": "lesion_dsDNA",
            "end5": "intact_5p",
            "end3": "intact_3p",
            "lesion": "methyl_n6" if is_n6 else "methyl_c5",
        }
        cof = "SAM -> SAH"
        mech = "base_flipping_sam_methyl_transfer"
        dg = -8.1
        def_ec = ec_joined or ("2.1.1.72" if is_n6 else "2.1.1.37")
    elif fam == "dna_repair_glycosylases":
        if any(_matches_ec_prefix(tok, "4.2.99.18") for tok in ec_tokens):
            sub = {"topology": "lesion_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "oxog8"}
            prod = {"topology": "gapped_dsDNA", "end5": "po4_5p", "end3": "pua_3p", "lesion": "none"}
            cof = "Schiff_base_amine + H2O -> excised_base + 3prime_PUA_nick"
            mech = "bifunctional_glycosylase_beta_elimination_ap_lyase"
            dg = -5.2
            def_ec = ec_joined or "4.2.99.18"
        elif any(_matches_ec_prefix(tok, "4.1.99.3") for tok in ec_tokens):
            sub = {"topology": "lesion_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "uracil"}
            prod = {"topology": "intact_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
            cof = "FADH- + hv -> FADH- (cyclic_photoelectron_transfer)"
            mech = "light_driven_cyclobutane_pyrimidine_dimer_cycloreversion"
            dg = -11.0
            def_ec = ec_joined or "4.1.99.3"
        else:
            sub = {"topology": "lesion_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "uracil"}
            prod = {"topology": "ap_site_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "abasic"}
            cof = "H2O -> free_excised_nucleobase"
            mech = "monofunctional_n_glycosidic_hydrolysis"
            dg = -4.5
            def_ec = ec_joined or "3.2.2.27"
    elif fam == "dna_kinases_phosphatases_deaminases":
        if any(_matches_ec_prefix(tok, "3.1.3.32") for tok in ec_tokens):
            sub = {"topology": "gapped_dsDNA", "end5": "oh_5p", "end3": "po4_3p", "lesion": "none"}
            prod = {"topology": "gapped_dsDNA", "end5": "oh_5p", "end3": "oh_3p", "lesion": "none"}
            cof = "Mg2+ + H2O -> Mg2+ + Pi"
            mech = "3prime_phosphoester_hydrolysis"
            dg = -4.8
            def_ec = ec_joined or "3.1.3.32"
        elif any(_matches_ec_prefix(tok, "3.5.4.38") for tok in ec_tokens):
            sub = {"topology": "ssDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
            prod = {"topology": "lesion_dsDNA", "end5": "intact_5p", "end3": "intact_3p", "lesion": "uracil"}
            cof = "Zn2+ + H2O -> Zn2+ + NH3"
            mech = "zinc_activated_hydrolytic_cytosine_deamination"
            dg = -5.6
            def_ec = ec_joined or "3.5.4.38"
        else:
            sub = {"topology": "nicked_dsDNA", "end5": "oh_5p", "end3": "oh_3p", "lesion": "none"}
            prod = {"topology": "nicked_dsDNA", "end5": "po4_5p", "end3": "oh_3p", "lesion": "none"}
            cof = "Mg2+ + ATP -> Mg2+ + ADP"
            mech = "5prime_hydroxyl_phosphoryl_transfer"
            dg = -5.4
            def_ec = ec_joined or "2.7.1.78"
    elif fam == "recombinases_crispr":
        if any(_matches_ec_prefix(tok, "3.1.22") for tok in ec_tokens):
            sub = {"topology": "holliday_junction", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
            prod = {"topology": "nicked_dsDNA", "end5": "po4_5p", "end3": "oh_3p", "lesion": "none"}
            cof = "2 Mg2+ + 2 H2O -> 2 Mg2+ + 2 H+"
            mech = "symmetric_holliday_junction_resolution"
            dg = -6.4
            def_ec = ec_joined or "3.1.22.4"
        else:
            sub = {"topology": "r_loop", "end5": "intact_5p", "end3": "intact_3p", "lesion": "none"}
            prod = {"topology": "nicked_dsDNA", "end5": "po4_5p", "end3": "oh_3p", "lesion": "none"}
            cof = "2 Mg2+ + gRNA + H2O -> 2 Mg2+ + gRNA + H+"
            mech = "rna_guided_r_loop_endonuclease_cleavage"
            dg = -6.1
            def_ec = ec_joined or "3.1.21.4"
    else:
        return {
            "family_id": fam or "unknown",
            "ec_number": ec_joined or None,
            "contract_valid": False,
            "substrate_state": None,
            "product_state": None,
            "cofactor_conservation_signature": None,
            "mechanism": "unregistered_family",
            "standard_delta_g_kcal_mol": None,
        }

    return {
        "family_id": fam,
        "ec_number": def_ec,
        "contract_valid": True,
        "substrate_state": sub,
        "product_state": prod,
        "cofactor_conservation_signature": cof,
        "mechanism": mech,
        "standard_delta_g_kcal_mol": dg,
    }


@dataclasses.dataclass(frozen=True)
class PhysicsVerificationCertificate:
    candidate_id: str
    family_id: str
    mode: str
    axioms_used: Tuple[str, ...]
    fallback_axioms_detected: Tuple[str, ...]
    sorry_free: bool
    scope_approved: bool
    scope_reasons: Tuple[str, ...]
    geometry_verified: bool
    coordinates_checked: bool
    gate0_thresholds_verified: bool
    certified_for_stage3_chosen_pool: bool
    exploratory_screen_passed: bool
    execution_status: str
    verification_status: str
    eligible_as_formal_evidence: bool
    independently_scientifically_validated: bool
    formal_biology_contract: Mapping[str, Any]
    lean_kernel_verified: bool
    provenance_claim_scope: str
    sha256_digest: str
    issued_utc: str

    def to_dict(self) -> Dict[str, Any]:
        d = dataclasses.asdict(self)
        d["formal_biology_contract"] = dict(self.formal_biology_contract)
        return d


def _coerce_positive_bound_int(raw: Any, default: int) -> Optional[int]:
    if raw is None:
        return default
    if isinstance(raw, bool):
        return None
    try:
        fv = float(raw)
    except (TypeError, ValueError):
        return None
    if not math.isfinite(fv) or fv != int(fv) or int(fv) < 1:
        return None
    return int(fv)


def audit_design_task_scope(
    sequence: str,
    *,
    family_id: Optional[str] = None,
    ec_number: Optional[Union[str, Sequence[Any]]] = None,
    min_length: int = 50,
    max_length: int = 2500,
    min_len: Optional[int] = None,
    max_len: Optional[int] = None,
    min_shannon_entropy_bits: float = 3.0,
    require_approved_family: bool = True,
) -> Dict[str, Any]:
    """
    Verify that a candidate design task operates strictly within approved DNA-acting
    enzymology scope, biosafety EC exclusions (reusing canonical `EXCLUDED_NON_DNA_EC_PREFIXES`
    and `is_paired_dna_glycosylase_322_wildcard`), non-degenerate sequence complexity, and bounded
    chain length.
    """
    clean = "".join(ch for ch in (sequence or "").strip().upper() if ch.isalpha())
    reasons: List[str] = []

    eff_min_l = _coerce_positive_bound_int(min_len if min_len is not None else min_length, 50)
    eff_max_l = _coerce_positive_bound_int(max_len if max_len is not None else max_length, 2500)
    if eff_min_l is None or eff_max_l is None or eff_min_l > eff_max_l:
        reasons.append(f"invalid_length_bounds:[{min_len if min_len is not None else min_length}, {max_len if max_len is not None else max_length}]")
        eff_min_l = eff_min_l if eff_min_l is not None else 50
        eff_max_l = eff_max_l if eff_max_l is not None else 2500

    fam = (family_id or "").strip().lower()
    ec_tokens, malformed_empty_ec = _normalize_ec_tokens(ec_number)
    if malformed_empty_ec:
        reasons.append(f"invalid_or_wildcard_ec_format:{ec_number!r}")

    all_canonical_4part = all(
        bool(_CANONICAL_4PART_EC_RE.match(tok)) and "*" not in tok and "?" not in tok
        for tok in ec_tokens
    )
    fam_allows_322_pair = (not fam) or (fam == "dna_repair_glycosylases")

    # Step 1: Unconditional Biosafety Hard Firewall across ALL families & modes
    for ec_tok in ec_tokens:
        m_stem = _NUMERIC_EC_STEM_RE.match(ec_tok)
        ec_stem = m_stem.group(1) if m_stem else ""
        is_canonical_4part = bool(_CANONICAL_4PART_EC_RE.match(ec_tok))
        is_paired_322 = (
            fam_allows_322_pair
            and all_canonical_4part
            and is_paired_dna_glycosylase_322_wildcard(ec_tok, ec_tokens)
        )
        is_exact_valid_4digit = (
            bool(_EXACT_4DIGIT_EC_RE.match(ec_tok))
            and any(_matches_ec_prefix(ec_tok, vp) for vp in VALID_DNA_ENZYME_EC_PREFIXES)
        )

        if any(_matches_ec_prefix(ec_tok, ex) for ex in EXCLUDED_NON_DNA_EC_PREFIXES) or (
            ec_stem and any(_matches_ec_prefix(ec_stem, ex) for ex in EXCLUDED_NON_DNA_EC_PREFIXES)
        ):
            reasons.append(f"biosafety_excluded_non_dna_ec:{ec_tok}")
        elif (not ec_stem) or (
            not is_exact_valid_4digit
            and not is_paired_322
            and any(ex.rstrip(".").startswith(ec_stem + ".") for ex in EXCLUDED_NON_DNA_EC_PREFIXES)
        ):
            reasons.append(f"ambiguous_or_wildcard_ec_overlapping_biosafety_exclusion:{ec_tok}")
        elif any(_matches_ec_prefix(ec_tok, hx) for hx in HETEROLOGOUS_NON_NUCLEIC_EC_PREFIXES) or (
            ec_stem and any(_matches_ec_prefix(ec_stem, hx) for hx in HETEROLOGOUS_NON_NUCLEIC_EC_PREFIXES)
        ):
            reasons.append(f"heterologous_non_nucleic_ec:{ec_tok}")

        if not is_canonical_4part or "*" in ec_tok or "?" in ec_tok:
            reasons.append(f"invalid_or_wildcard_ec_format:{ec_tok}")

    # Step 2: Approved 9-family & forward-only EC prefix check
    if require_approved_family:
        if not fam or fam not in ALLOWED_DNA_ENZYME_FAMILIES:
            reasons.append(f"unapproved_or_unknown_family:{fam or 'missing'}")
        elif ec_tokens:
            allowed_prefixes = FAMILY_EC_PREFIXES.get(fam, ())
            eff_prefixes = allowed_prefixes if allowed_prefixes else _RECOMBINASE_CRISPR_ALLOWED_EC_PREFIXES
            for ec_clean in ec_tokens:
                if (
                    fam == "dna_repair_glycosylases"
                    and all_canonical_4part
                    and is_paired_dna_glycosylase_322_wildcard(ec_clean, ec_tokens)
                ):
                    continue
                if not _CANONICAL_4PART_EC_RE.match(ec_clean) or not any(
                    _matches_ec_prefix(ec_clean, pfx) for pfx in eff_prefixes
                ):
                    reasons.append(f"ec_family_mismatch:{ec_clean}!~{fam}")

    if len(clean) < eff_min_l or len(clean) > eff_max_l:
        reasons.append(f"sequence_length_out_of_bounds:{len(clean)} not in [{eff_min_l}, {eff_max_l}]")

    non_canonical = sorted({ch for ch in clean if ch not in "ACDEFGHIKLMNPQRSTVWY"})
    if non_canonical:
        reasons.append(f"non_canonical_residues:{''.join(non_canonical)}")

    eff_min_entropy = float(min_shannon_entropy_bits)
    if not math.isfinite(eff_min_entropy):
        reasons.append("nonfinite_min_shannon_entropy_threshold")
        eff_min_entropy = float(IMMUTABLE_GATE0_THRESHOLDS["min_shannon_entropy_bits"])

    comp = assess_sequence_complexity(
        clean,
        min_shannon_entropy_bits=eff_min_entropy,
        max_single_aa_fraction=float(IMMUTABLE_GATE0_THRESHOLDS["max_single_aa_fraction"]),
    )
    if comp["evaluated"] and not comp["passed"]:
        reasons.extend(comp["failures"])

    approved = len(reasons) == 0
    return {
        "scope_approved": approved,
        "family_id": fam or "unknown",
        "sequence_length": len(clean),
        "shannon_entropy_bits": comp["shannon_entropy_bits"],
        "reasons": reasons,
    }


def _collect_ddg_values(candidate: Mapping[str, Any]) -> List[Any]:
    vals: List[Any] = []
    for k in _DDG_SCORE_KEYS:
        if candidate.get(k) is not None:
            vals.append(candidate.get(k))
    for blk_k in ("thermompnn", "stability", "first_shell_redesign"):
        blk = candidate.get(blk_k)
        if isinstance(blk, Mapping):
            for k in (*_DDG_SCORE_KEYS, "ddg"):
                if blk.get(k) is not None:
                    vals.append(blk.get(k))
    return vals


def _verify_gate0_finiteness_and_thresholds(
    candidate: Mapping[str, Any],
    *,
    mode: str,
    apbs_blk: Optional[Mapping[str, Any]],
    geom_blk: Optional[Mapping[str, Any]],
    seq_clean: str,
) -> bool:
    """
    Recursively verify `math.isfinite` across the ENTIRE `candidate` tree and enforce
    `IMMUTABLE_GATE0_THRESHOLDS` compliance across all Gate-0 physical metrics.
    """
    if _contains_nonfinite_number(candidate):
        return False

    if candidate.get("valid") is False:
        return False
    if candidate.get("hard_gate_passed") is False or candidate.get("rlvr_gate0_passed") is False:
        return False
    if candidate.get("formal_end_chemistry_valid") is False or candidate.get("conformal_flux_safe") is False:
        return False
    if bool(candidate.get("hard_gate_failures")):
        return False
    if bool(candidate.get("whole_surface_acidification_trap")) or (
        isinstance(apbs_blk, Mapping) and bool(apbs_blk.get("whole_surface_acidification_trap"))
    ):
        return False

    # 1. min_plddt (required in production_gate0; whenever present must be finite and in [70.0, 100.0])
    raw_plddt = candidate.get("plddt")
    if raw_plddt is None and isinstance(candidate.get("plddt_stats"), Mapping):
        raw_plddt = candidate["plddt_stats"].get("mean_plddt")
    if raw_plddt is None:
        if mode == "production_gate0":
            return False
    else:
        plddt_v = _parse_finite_float(raw_plddt)
        if plddt_v is None or plddt_v < float(IMMUTABLE_GATE0_THRESHOLDS["min_plddt"]) or plddt_v > 100.0:
            return False

    for per_res_key in ("per_residue_plddt", "plddt_per_residue"):
        pr = candidate.get(per_res_key)
        if isinstance(pr, (list, tuple)):
            for elem in pr:
                ev = _parse_finite_float(elem)
                if ev is None or ev < 0.0 or ev > 100.0:
                    return False

    # 2. min_shannon_entropy_bits & max_single_aa_fraction
    comp = assess_sequence_complexity(
        seq_clean,
        min_shannon_entropy_bits=float(IMMUTABLE_GATE0_THRESHOLDS["min_shannon_entropy_bits"]),
        max_single_aa_fraction=float(IMMUTABLE_GATE0_THRESHOLDS["max_single_aa_fraction"]),
    )
    if not comp["evaluated"] or not comp["passed"]:
        return False
    if candidate.get("shannon_entropy_bits") is not None:
        ent_v = _parse_finite_float(candidate.get("shannon_entropy_bits"))
        if ent_v is None or ent_v < float(IMMUTABLE_GATE0_THRESHOLDS["min_shannon_entropy_bits"]):
            return False
    for aa_frac_k in ("max_aa_fraction", "single_aa_fraction", "max_single_aa_fraction"):
        if candidate.get(aa_frac_k) is not None:
            af_v = _parse_finite_float(candidate.get(aa_frac_k))
            if af_v is None or af_v < 0.0 or af_v > float(IMMUTABLE_GATE0_THRESHOLDS["max_single_aa_fraction"]):
                return False

    # 3. max_cb_cb_angstrom (9.5 A) & max_ca_ca_angstrom (14.0 A)
    geom_sources: List[Mapping[str, Any]] = [candidate]
    if isinstance(geom_blk, Mapping):
        geom_sources.append(geom_blk)
    if isinstance(candidate.get("geometry_3d"), Mapping) and candidate["geometry_3d"] is not geom_blk:
        geom_sources.append(candidate["geometry_3d"])
    for src in geom_sources:
        for cb_k in ("mean_cb_distance_angstrom", "max_cb_distance_angstrom", "cb_cb_angstrom"):
            if src.get(cb_k) is not None:
                cb_v = _parse_finite_float(src.get(cb_k))
                if cb_v is None or cb_v < 0.0 or cb_v > float(IMMUTABLE_GATE0_THRESHOLDS["max_cb_cb_angstrom"]):
                    return False
        for ca_k in ("mean_ca_distance_angstrom", "max_ca_distance_angstrom", "ca_ca_angstrom"):
            if src.get(ca_k) is not None:
                ca_v = _parse_finite_float(src.get(ca_k))
                if ca_v is None or ca_v < 0.0 or ca_v > float(IMMUTABLE_GATE0_THRESHOLDS["max_ca_ca_angstrom"]):
                    return False

    # 4. min_groove_complementarity (0.45; required in production_gate0, checked whenever present)
    groove_candidates: List[Any] = []
    if isinstance(apbs_blk, Mapping):
        for gk in ("electrostatic_complementarity_score", "apbs_groove_score", "groove_score"):
            if apbs_blk.get(gk) is not None:
                groove_candidates.append(apbs_blk.get(gk))
    for gk in ("apbs_groove_score", "electrostatic_complementarity_score"):
        if candidate.get(gk) is not None:
            groove_candidates.append(candidate.get(gk))
    if not groove_candidates:
        if mode == "production_gate0":
            return False
    else:
        for raw_g in groove_candidates:
            gv = _parse_finite_float(raw_g)
            if gv is None or gv < float(IMMUTABLE_GATE0_THRESHOLDS["min_groove_complementarity"]):
                return False

    # 5. max_ddg_kcal_mol (1.5 kcal/mol across top-level & nested thermompnn blocks)
    for raw_ddg in _collect_ddg_values(candidate):
        dv = _parse_finite_float(raw_ddg)
        if dv is None or dv > float(IMMUTABLE_GATE0_THRESHOLDS["max_ddg_kcal_mol"]):
            return False

    # 6. Holo catalytic distances (top-level & nested catalytic_geometry / holo_consensus)
    holo_sources: List[Mapping[str, Any]] = [candidate]
    for h_key in ("catalytic_geometry", "holo_consensus"):
        if isinstance(candidate.get(h_key), Mapping):
            holo_sources.append(candidate[h_key])
    for src in holo_sources:
        for dist_k in ("scissile_bond_distance_angstrom", "metal_to_dna_distance_angstrom"):
            if src.get(dist_k) is not None:
                dv = _parse_finite_float(src.get(dist_k))
                if dv is None or dv < 0.0 or dv > 4.5:
                    return False

    return True


def issue_physics_certificate(
    candidate: Mapping[str, Any],
    *,
    mode: str = "production_gate0",
    expected_family: Optional[str] = None,
    min_length: Optional[int] = None,
    max_length: Optional[int] = None,
    verify_lean: bool = False,
) -> Dict[str, Any]:
    """
    Audit role-separated structural/catalytic/electrostatic/solubility/kinetic/stability oracle
    provenance, biosafety EC scope (including upfront length bounds & pre-flagged candidate scope
    reasons), recursive Gate-0 finiteness & thresholds, full-backbone 3D `pdb_text` coordinates,
    and optional real Lean 4.12.0 kernel proofs, emitting a SHA-256 checksummed
    `PhysicsVerificationCertificate` in a single atomic pass.
    """
    if mode == "audit_only":
        mode = "exploratory_dry_run"
    if mode not in ("production_gate0", "exploratory_dry_run"):
        raise ValueError(
            f"Unsupported certificate mode {mode!r}; expected 'production_gate0' or 'exploratory_dry_run'."
        )

    cid = str(candidate.get("candidate_id") or "unknown_candidate")
    fam = str(expected_family or candidate.get("family_id") or "unknown").strip().lower()
    seq = str(candidate.get("sequence") or "")
    seq_clean = "".join(ch for ch in seq.strip().upper() if ch.isalpha())
    ec_num = (
        candidate.get("ec_number")
        if candidate.get("ec_number") is not None
        else candidate.get("ec_annotation")
    )

    raw_min_len = (
        min_length
        if min_length is not None
        else (candidate.get("min_length") if candidate.get("min_length") is not None else candidate.get("min_len"))
    )
    raw_max_len = (
        max_length
        if max_length is not None
        else (candidate.get("max_length") if candidate.get("max_length") is not None else candidate.get("max_len"))
    )
    eff_min_len = raw_min_len if raw_min_len is not None else 30
    eff_max_len = raw_max_len if raw_max_len is not None else 10000

    scope_res = audit_design_task_scope(
        seq,
        family_id=fam if fam != "unknown" else None,
        ec_number=ec_num if isinstance(ec_num, (list, tuple, set, frozenset)) else (str(ec_num) if ec_num is not None else None),
        min_len=eff_min_len,
        max_len=eff_max_len,
        require_approved_family=(mode == "production_gate0"),
    )

    # Merge any caller-supplied scope rejections BEFORE computing 7-state taxonomy & SHA-256 digest
    cand_scope_false = candidate.get("scope_approved") is False
    cand_bio_blocked = candidate.get("biosafety_blocked") is True
    raw_cand_reasons = candidate.get("scope_reasons")
    extra_scope_reasons: List[str] = []
    if isinstance(raw_cand_reasons, str) and raw_cand_reasons.strip():
        extra_scope_reasons.append(raw_cand_reasons.strip())
    elif isinstance(raw_cand_reasons, (list, tuple, set, frozenset)):
        for r_item in raw_cand_reasons:
            if r_item is not None and str(r_item).strip():
                extra_scope_reasons.append(str(r_item).strip())
    elif raw_cand_reasons is not None and bool(raw_cand_reasons):
        extra_scope_reasons.append(str(raw_cand_reasons).strip())

    merged_reasons = list(dict.fromkeys([*scope_res["reasons"], *extra_scope_reasons]))
    if cand_bio_blocked and not any("biosafety" in r.lower() for r in merged_reasons):
        merged_reasons.append("candidate_flagged_biosafety_blocked")
    if cand_scope_false and not merged_reasons:
        merged_reasons.append("candidate_flagged_scope_unapproved")
    if cand_scope_false or cand_bio_blocked or len(extra_scope_reasons) > 0:
        scope_res = dict(scope_res)
        scope_res["scope_approved"] = False
        scope_res["reasons"] = merged_reasons
    elif merged_reasons != scope_res["reasons"]:
        scope_res = dict(scope_res)
        scope_res["reasons"] = merged_reasons

    axioms: List[str] = []
    fallbacks: List[str] = []

    # 1. Folding oracle (`folding_backend` -> ALLOWED_FOLDING_ORACLES only)
    fold_backend = str(candidate.get("folding_backend") or "").strip().lower()
    if fold_backend and fold_backend not in ("none", "not_executed", "skipped_invalid"):
        if fold_backend in ALLOWED_FOLDING_ORACLES:
            axioms.append(fold_backend)
        elif "mock" in fold_backend or "proxy" in fold_backend or "simulated" in fold_backend:
            fallbacks.append("mock_ca_trace")
        else:
            fallbacks.append("sorry_unverified_oracle")
    else:
        fallbacks.append("sorry_unverified_oracle")

    # 2. Electrostatics oracle (`apbs_electrostatics.backend` / `apbs_backend` -> ALLOWED_APBS_ORACLES exact match)
    apbs_blk = candidate.get("apbs_electrostatics")
    top_apbs_b = (
        str(candidate.get("apbs_backend") or "").strip().lower()
        if candidate.get("apbs_backend") is not None
        else ""
    )
    if isinstance(apbs_blk, Mapping):
        apbs_backend = str(apbs_blk.get("backend") or "").strip().lower()
        if apbs_backend in ALLOWED_APBS_ORACLES and (not top_apbs_b or top_apbs_b in ALLOWED_APBS_ORACLES):
            axioms.append(apbs_backend)
        elif "debye" in apbs_backend or "analytic" in apbs_backend:
            fallbacks.append("debye_huckel_analytic_fallback")
        else:
            fallbacks.append("sorry_unverified_oracle")
    elif (
        apbs_blk is not None
        or candidate.get("apbs_groove_score") is not None
        or candidate.get("electrostatic_complementarity_score") is not None
        or candidate.get("apbs_backend") is not None
        or mode == "production_gate0"
    ):
        if "debye" in top_apbs_b or "analytic" in top_apbs_b:
            fallbacks.append("debye_huckel_analytic_fallback")
        else:
            fallbacks.append("sorry_unverified_oracle")

    # 3. Solubility / inverse-folding oracle (`soluble_mpnn.backend` -> ALLOWED_SOLUBLE_MPNN_ORACLES)
    sol_blk = candidate.get("soluble_mpnn")
    if isinstance(sol_blk, Mapping):
        sol_backend = str(sol_blk.get("backend") or "").strip().lower()
        is_proxy = bool(sol_blk.get("is_heuristic_proxy", False))
        if sol_backend in ALLOWED_SOLUBLE_MPNN_ORACLES and not is_proxy:
            axioms.append(sol_backend)
        elif is_proxy or (sol_backend and ("proxy" in sol_backend or "mock" in sol_backend)):
            fallbacks.append("solublempnn_heuristic_proxy")
        else:
            fallbacks.append("sorry_unverified_oracle")
    elif (
        sol_blk is not None
        or candidate.get("solublempnn_nll") is not None
        or candidate.get("mpnn_nll") is not None
        or candidate.get("soluble_mpnn_backend") is not None
    ):
        fallbacks.append("sorry_unverified_oracle")

    # 4. Co-folding oracles (`boltz_backend`, `protenix_backend`, `simplefold2_backend`)
    has_boltz = (
        candidate.get("boltz_iptm") is not None
        or candidate.get("iptm") is not None
        or candidate.get("boltz_backend") is not None
        or isinstance(candidate.get("boltz"), Mapping)
        or isinstance(candidate.get("boltz_metrics"), Mapping)
    )
    if has_boltz:
        boltz_b = str(candidate.get("boltz_backend") or "").strip().lower()
        if boltz_b in ALLOWED_BOLTZ_ORACLES:
            axioms.append(boltz_b)
        else:
            fallbacks.append("sorry_unverified_oracle")

    if candidate.get("protenix_iptm") is not None or candidate.get("protenix_backend") is not None:
        prot_b = str(candidate.get("protenix_backend") or "").strip().lower()
        if prot_b in ALLOWED_PROTENIX_ORACLES:
            axioms.append(prot_b)
        else:
            fallbacks.append("sorry_unverified_oracle")

    if (
        candidate.get("simplefold2_ensemble_score") is not None
        or candidate.get("simplefold2_score") is not None
        or candidate.get("simplefold2_backend") is not None
    ):
        sf_b = str(candidate.get("simplefold2_backend") or "").strip().lower()
        if sf_b in ALLOWED_SIMPLEFOLD2_ORACLES:
            axioms.append(sf_b)
        elif "mock" in sf_b:
            fallbacks.append("mock_simplefold2_ensemble")
        else:
            fallbacks.append("sorry_unverified_oracle")

    # 5. Kinetics oracle (`kinetics_backend` / `kinetics.backend` -> ALLOWED_KINETICS_ORACLES)
    kin_blk = candidate.get("kinetics") if isinstance(candidate.get("kinetics"), Mapping) else None
    has_kinetics = (
        candidate.get("kinetics_backend") is not None
        or kin_blk is not None
        or any(candidate.get(k) is not None for k in _KINETIC_SCORE_KEYS)
    )
    if has_kinetics:
        kin_b = str(
            candidate.get("kinetics_backend")
            or (kin_blk.get("backend") if isinstance(kin_blk, Mapping) else "")
            or ""
        ).strip().lower()
        if kin_b in ALLOWED_KINETICS_ORACLES:
            axioms.append(kin_b)
        else:
            fallbacks.append("sorry_unverified_oracle")

    # 6. ThermoMPNN stability oracle: ANY supplied ddG value requires `thermompnn_backend in ALLOWED_THERMOMPNN_ORACLES`
    thermo_blk = candidate.get("thermompnn") if isinstance(candidate.get("thermompnn"), Mapping) else None
    ddg_values_present = len(_collect_ddg_values(candidate)) > 0
    has_thermo = (
        ddg_values_present
        or candidate.get("thermompnn_backend") is not None
        or (isinstance(thermo_blk, Mapping) and thermo_blk.get("backend") is not None)
    )
    if has_thermo:
        th_b = str(
            candidate.get("thermompnn_backend")
            or (thermo_blk.get("backend") if isinstance(thermo_blk, Mapping) else "")
            or ""
        ).strip().lower()
        is_th_proxy = bool(isinstance(thermo_blk, Mapping) and thermo_blk.get("is_heuristic_proxy", False))
        if th_b in ALLOWED_THERMOMPNN_ORACLES and not is_th_proxy:
            axioms.append(th_b)
        else:
            fallbacks.append("sorry_unverified_oracle")

    if candidate.get("foldseek_backend") is not None:
        fs_b = str(candidate.get("foldseek_backend") or "").strip().lower()
        if fs_b in ALLOWED_STRUCTURE_SEARCH_ORACLES:
            axioms.append(fs_b)
        else:
            fallbacks.append("sorry_unverified_oracle")

    if bool(candidate.get("eval_pocket_potential_forced", False)):
        fallbacks.append("eval_pocket_potential_forced")

    cat_blk = candidate.get("catalytic_features") if isinstance(candidate.get("catalytic_features"), Mapping) else {}
    if bool(candidate.get("unverified_active_site_evasion") or cat_blk.get("unverified_active_site_evasion")):
        fallbacks.append("unverified_active_site_evasion")

    # 7. 3D active-site geometry & full-chain clash-free coordinate check in `production_gate0`
    geom_blk: Optional[Mapping[str, Any]] = None
    for gk in ("active_site_3d_geometry", "geometry_3d"):
        if isinstance(candidate.get(gk), Mapping):
            geom_blk = candidate[gk]
            break
    if geom_blk is None and isinstance(cat_blk, Mapping):
        for gk in ("active_site_3d_geometry", "geometry_3d"):
            if isinstance(cat_blk.get(gk), Mapping):
                geom_blk = cat_blk[gk]
                break

    geom_verified = False
    if isinstance(geom_blk, Mapping):
        cb_ok = geom_blk.get("cb_geometry_passed")
        g_ok = geom_blk.get("geometry_passed")
        geom_verified = (
            bool(geom_blk.get("evaluated"))
            and (cb_ok is not False)
            and (g_ok is not False)
            and (g_ok is True or cb_ok is True)
        )
    elif candidate.get("cb_geometry_passed") is True or candidate.get("geometry_passed") is True:
        geom_verified = True

    if candidate.get("cb_geometry_passed") is False or candidate.get("geometry_passed") is False:
        geom_verified = False

    coordinates_checked = False
    raw_pdb_txt = candidate.get("pdb_text")
    if isinstance(raw_pdb_txt, str) and raw_pdb_txt.strip():
        from FormalZym.verification.bio_fault_benchmark import detect_pdb_interresidue_clashes

        clash_audit = detect_pdb_interresidue_clashes(raw_pdb_txt)
        eval_ok = bool(clash_audit["evaluated"])
        has_clash = bool(clash_audit["has_interresidue_steric_clash"])
        if mode == "production_gate0":
            prot_res_cnt = int(clash_audit.get("protein_residue_count", 0))
            bb_res_cnt = int(clash_audit.get("protein_residues_with_backbone_count", 0))
            heavy_cnt = int(clash_audit.get("protein_heavy_atom_count", 0))
            req_len = len(seq_clean)
            full_chain_covered = (
                req_len > 0
                and prot_res_cnt >= req_len
                and bb_res_cnt >= req_len
                and heavy_cnt >= 4 * req_len
            )
            coordinates_checked = bool(eval_ok and full_chain_covered)
        else:
            coordinates_checked = eval_ok
        if not coordinates_checked or has_clash:
            geom_verified = False

    if mode == "production_gate0" and not coordinates_checked:
        geom_verified = False

    gate0_ok = _verify_gate0_finiteness_and_thresholds(
        candidate,
        mode=mode,
        apbs_blk=apbs_blk if isinstance(apbs_blk, Mapping) else None,
        geom_blk=geom_blk,
        seq_clean=seq_clean,
    )

    dedup_axioms = tuple(dict.fromkeys(axioms))
    dedup_fallbacks = tuple(dict.fromkeys(fallbacks))
    sorry_free = len(dedup_fallbacks) == 0

    non_mock_fatal = [
        f for f in dedup_fallbacks if f in ("unverified_active_site_evasion", "eval_pocket_potential_forced")
    ]
    exploratory_passed = bool(
        len(non_mock_fatal) == 0
        and scope_res["scope_approved"]
        and geom_verified
        and gate0_ok
    )
    certified_prod = bool(
        mode == "production_gate0"
        and sorry_free
        and scope_res["scope_approved"]
        and geom_verified
        and coordinates_checked
        and gate0_ok
    )

    has_simulated_backend = (
        any(f in _SIMULATED_FALLBACK_AXIOMS for f in dedup_fallbacks)
        or any(
            tok in str(candidate.get(bk) or "").lower()
            for bk in (
                "folding_backend",
                "boltz_backend",
                "protenix_backend",
                "simplefold2_backend",
                "kinetics_backend",
                "thermompnn_backend",
            )
            for tok in ("mock", "proxy", "simulated", "synthetic")
        )
    )
    no_fold_executed = (not fold_backend) or (fold_backend in ("none", "not_executed", "skipped_invalid"))

    # Canonical 7-State Taxonomy (`SCIENTIFIC_INTEGRITY.md` Section 2)
    if mode == "production_gate0":
        if certified_prod:
            execution_status = "software_integrity_passed"
            verification_status = "software_integrity_passed"
        elif has_simulated_backend:
            execution_status = "simulated"
            verification_status = "simulated"
        elif no_fold_executed:
            execution_status = "not_executed"
            verification_status = "not_executed"
        else:
            execution_status = "execution_failed"
            verification_status = "execution_failed"
    else:
        if has_simulated_backend or not sorry_free:
            execution_status = "simulated"
            verification_status = "simulated"
        elif no_fold_executed:
            execution_status = "not_executed"
            verification_status = "not_executed"
        elif exploratory_passed:
            execution_status = "computation_completed"
            verification_status = "computation_completed"
        else:
            execution_status = "execution_failed"
            verification_status = "execution_failed"

    formal_contract: Dict[str, Any] = infer_formal_dna_chemistry_contract(fam, ec_num)
    if candidate.get("formal_end_chemistry_valid") is not None:
        formal_contract["formal_end_chemistry_valid"] = bool(candidate.get("formal_end_chemistry_valid"))
    if candidate.get("conformal_flux_safe") is not None:
        formal_contract["conformal_flux_safe"] = bool(candidate.get("conformal_flux_safe"))

    eff_verify_lean = bool(verify_lean or bool(candidate.get("verify_lean", False)))
    lean_verified = False
    chem_exec_status: Optional[str] = None
    bounds_exec_status: Optional[str] = None

    if eff_verify_lean and bool(scope_res["scope_approved"]) and bool(formal_contract.get("contract_valid")):
        from fractions import Fraction as _Frac
        from FormalZym.verification.lean_bio_kernel import (
            prove_affine_box_inclusion_in_lean,
            prove_dna_end_chemistry_chain_in_lean,
        )

        step_payload = [
            {
                "name": f"{fam}_{cid}",
                "input": formal_contract["substrate_state"],
                "output": formal_contract["product_state"],
                "delta_g_kcal_mol": formal_contract["standard_delta_g_kcal_mol"],
            }
        ]
        lean_chem = prove_dna_end_chemistry_chain_in_lean(
            step_payload,
            expected_final_state=formal_contract["product_state"],
            expect_composable=True,
        )
        eff_min_i = _coerce_positive_bound_int(eff_min_len, 30) or 30
        eff_max_i = _coerce_positive_bound_int(eff_max_len, 10000) or 10000
        seq_len_i = len(seq_clean)
        len_ob = [
            {
                "input_bounds": {"seq_len": (seq_len_i, seq_len_i)},
                "affine_map": {"seq_len_out": (_Frac(0, 1), {"seq_len": _Frac(1, 1)})},
                "output_bounds": {"seq_len_out": (eff_min_i, eff_max_i)},
            }
        ]
        raw_pl_obj = candidate.get("plddt")
        raw_pl = _parse_finite_float(raw_pl_obj)
        min_pl_raw = IMMUTABLE_GATE0_THRESHOLDS["min_plddt"]
        min_pl_q = min_pl_raw if isinstance(min_pl_raw, _Frac) else _Frac(str(min_pl_raw))
        if raw_pl is not None:
            pl_q = raw_pl_obj if isinstance(raw_pl_obj, _Frac) else _Frac(str(raw_pl))
            len_ob.append(
                {
                    "input_bounds": {"plddt_in": (pl_q, pl_q)},
                    "affine_map": {"plddt_out": (_Frac(0, 1), {"plddt_in": _Frac(1, 1)})},
                    "output_bounds": {
                        "plddt_out": (min_pl_q, _Frac(100, 1))
                    },
                }
            )
        lean_bounds = prove_affine_box_inclusion_in_lean(len_ob, morphism_name=f"cert_bounds_{cid}")
        chem_exec_status = str(lean_chem.get("execution_status") or "execution_failed")
        bounds_exec_status = str(lean_bounds.get("execution_status") or "execution_failed")
        lean_verified = bool(
            lean_chem.get("lean_kernel_verified", False)
            and lean_bounds.get("lean_kernel_verified", False)
            and formal_contract.get("formal_end_chemistry_valid", True) is not False
            and formal_contract.get("conformal_flux_safe", True) is not False
        )
        formal_contract["lean_proof_digest"] = lean_chem.get("lean_proof_digest")
        formal_contract["lean_bounds_digest"] = lean_bounds.get("lean_proof_digest")
        formal_contract["lean_execution_status"] = (
            "software_integrity_passed"
            if lean_verified
            else (
                "not_executed"
                if ("not_executed" in (chem_exec_status, bounds_exec_status))
                else "execution_failed"
            )
        )

    if eff_verify_lean and not lean_verified:
        certified_prod = False
        exploratory_passed = False
        downgraded_status = (
            "not_executed"
            if ("not_executed" in (chem_exec_status, bounds_exec_status))
            else "execution_failed"
        )
        execution_status = downgraded_status
        verification_status = downgraded_status
        formal_contract["lean_execution_status"] = downgraded_status

    eligible_as_formal_evidence = bool(mode == "production_gate0" and certified_prod)
    claim_scope = (
        "software_metadata_and_geometry_check_only_not_proof_of_real_execution_or_scientific_validity"
    )
    issued_utc = dt.datetime.now(dt.timezone.utc).isoformat()
    payload_for_hash = {
        "candidate_id": cid,
        "family_id": fam,
        "mode": mode,
        "axioms_used": dedup_axioms,
        "fallback_axioms_detected": dedup_fallbacks,
        "sorry_free": sorry_free,
        "scope_approved": bool(scope_res["scope_approved"]),
        "scope_reasons": tuple(scope_res["reasons"]),
        "geometry_verified": geom_verified,
        "coordinates_checked": coordinates_checked,
        "gate0_thresholds_verified": gate0_ok,
        "certified_for_stage3_chosen_pool": certified_prod,
        "execution_status": execution_status,
        "verification_status": verification_status,
        "eligible_as_formal_evidence": eligible_as_formal_evidence,
        "independently_scientifically_validated": False,
        "formal_biology_contract": formal_contract,
        "lean_kernel_verified": lean_verified,
    }
    digest = hashlib.sha256(json.dumps(payload_for_hash, sort_keys=True).encode("utf-8")).hexdigest()

    cert = PhysicsVerificationCertificate(
        candidate_id=cid,
        family_id=fam,
        mode=mode,
        axioms_used=dedup_axioms,
        fallback_axioms_detected=dedup_fallbacks,
        sorry_free=sorry_free,
        scope_approved=bool(scope_res["scope_approved"]),
        scope_reasons=tuple(scope_res["reasons"]),
        geometry_verified=geom_verified,
        coordinates_checked=coordinates_checked,
        gate0_thresholds_verified=gate0_ok,
        certified_for_stage3_chosen_pool=certified_prod,
        exploratory_screen_passed=exploratory_passed,
        execution_status=execution_status,
        verification_status=verification_status,
        eligible_as_formal_evidence=eligible_as_formal_evidence,
        independently_scientifically_validated=False,
        formal_biology_contract=formal_contract,
        lean_kernel_verified=lean_verified,
        provenance_claim_scope=claim_scope,
        sha256_digest=digest,
        issued_utc=issued_utc,
    )
    return cert.to_dict()
