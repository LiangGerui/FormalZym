#!/usr/bin/env python3
"""
biophysics.py - Pure First-Principles Biophysical & Sequence-Complexity Gate Primitives for FormalZym.

Provides standalone, LLM-decoupled structural and physicochemical evaluators used by
`FormalZym.verification.physics_certificate` and `FormalZym.verification.bio_fault_benchmark`:
  - Amino-acid compositional complexity & anti-homopolymer / anti-Ala-decoy guards (`assess_sequence_complexity`),
  - Catalytic site residue verification, PROSITE motif anchoring, and 3D active-site Cbeta-Cbeta / Calpha-Calpha
    pocket geometry (`parse_site_residue_positions`, `compute_active_site_3d_geometry`, `assess_catalytic_features`),
  - Screened Poisson-Boltzmann / external `pdb2pqr` + `apbs` DNA-binding groove electrostatic complementarity
    and whole-surface acidification trap detection (`compute_apbs_dna_groove_electrostatics`),
  - Multi-physics Gate-0 designability & physical consistency evaluator (`compute_designability_reward`,
    `compute_multiphysics_rlvr_reward`).
"""

from __future__ import annotations

import collections
import math
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple, Union
import warnings

import numpy as np
import yaml

from FormalZym.core.enzymology import (
    AA_3TO1,
    FAMILY_EC_PREFIXES,
    decode_aa_sequence,
    strict_json_loads,
)

_AA_TAG_RE = re.compile(r"<aa_([ACDEFGHIKLMNPQRSTVWY])>")


def strip_aa_token_tags(text: str) -> str:
    """Convert `<aa_M><aa_A>...` tokens back to compact 1-letter amino acids (`MA...`)."""
    return _AA_TAG_RE.sub(r"\1", text)



def parse_site_residue_positions(
    site_annotation: Optional[str],
    sequence: Optional[str] = None,
    *,
    max_range_span: int = 16,
) -> Dict[str, Any]:
    """
    Parse `<site>` catalytic and metal/cofactor-binding annotations into structured 1-indexed
    residue positions (handling both point residues like `H58(proton acceptor)` / `D55[Mg2+]`
    and binding-site intervals like `G288-S295[ATP]`).

    When `sequence` is provided, cross-verifies residue identities against `sequence[pos - 1]`
    and separates `verified_positions` from `all_cited_positions`.
    """
    if not site_annotation or not site_annotation.strip():
        return {
            "active_site_tokens": [],
            "binding_site_tokens": [],
            "all_cited_positions": [],
            "verified_positions": [],
            "catalytic_anchor_positions": [],
            "pocket_positions": [],
        }

    text = site_annotation.strip()
    clean_seq = ""
    if sequence:
        clean_seq = (
            decode_aa_sequence(sequence)
            if ("<seq>" in sequence or "<aa_" in sequence)
            else re.sub(r"\s+", "", sequence).upper()
        )
    seq_len = len(clean_seq)

    active_tokens: List[str] = []
    binding_tokens: List[str] = []
    catalytic_anchors: List[int] = []
    all_positions: List[int] = []
    verified_positions: List[int] = []
    seen_all: set[int] = set()
    seen_ver: set[int] = set()
    seen_cat: set[int] = set()

    def _record_pos(pos: int, expected_aa: Optional[str], is_catalytic: bool) -> None:
        if pos < 1:
            return
        if seq_len > 0 and pos > seq_len:
            return
        if pos not in seen_all:
            seen_all.add(pos)
            all_positions.append(pos)
        aa_ok = True
        if seq_len > 0 and expected_aa is not None:
            aa_ok = clean_seq[pos - 1] == expected_aa
        if aa_ok and pos not in seen_ver:
            seen_ver.add(pos)
            verified_positions.append(pos)
        if is_catalytic and aa_ok and pos not in seen_cat:
            seen_cat.add(pos)
            catalytic_anchors.append(pos)

    # Split into pipe-delimited clauses (`ActiveSites: ... | BindingSites: ...`) when present
    clauses = [c.strip() for c in text.split("|") if c.strip()]
    for clause in clauses:
        clause_l = clause.lower()
        is_active_clause = "activesite" in clause_l or "catalytic" in clause_l
        is_binding_clause = "bindingsite" in clause_l or "[" in clause

        # 1. Binding-site ranges such as `G288-S295[ATP]` or `K120..T126`
        for m_rng in re.finditer(
            r"\b([ACDEFGHIKLMNPQRSTVWY])(\d+)\s*(?:-|\.\.)\s*([ACDEFGHIKLMNPQRSTVWY])(\d+)(?:\[[^\]]*\])?",
            clause,
        ):
            aa_s, p_s_str, aa_e, p_e_str = m_rng.group(1), m_rng.group(2), m_rng.group(3), m_rng.group(4)
            p_s, p_e = int(p_s_str), int(p_e_str)
            tok = m_rng.group(0)
            binding_tokens.append(tok)
            _record_pos(p_s, aa_s, is_catalytic=is_active_clause)
            _record_pos(p_e, aa_e, is_catalytic=is_active_clause)
            if p_s < p_e and (p_e - p_s) <= max_range_span:
                for mid_p in range(p_s + 1, p_e):
                    _record_pos(mid_p, None, is_catalytic=False)

        # Remove matched ranges before scanning point tokens so endpoints aren't double-counted as tokens
        clause_no_rng = re.sub(
            r"\b[ACDEFGHIKLMNPQRSTVWY]\d+\s*(?:-|\.\.)\s*[ACDEFGHIKLMNPQRSTVWY]\d+(?:\[[^\]]*\])?",
            " ",
            clause,
        )
        for m_pt in re.finditer(r"\b([ACDEFGHIKLMNPQRSTVWY])(\d+)\b", clause_no_rng):
            aa_ch, pos_str = m_pt.group(1), m_pt.group(2)
            pos = int(pos_str)
            tok = f"{aa_ch}{pos}"
            if is_active_clause or (not is_binding_clause):
                if tok not in active_tokens:
                    active_tokens.append(tok)
                _record_pos(pos, aa_ch, is_catalytic=True)
            else:
                if tok not in binding_tokens:
                    binding_tokens.append(tok)
                _record_pos(pos, aa_ch, is_catalytic=False)

    pocket_positions = sorted(verified_positions if verified_positions else all_positions)
    return {
        "active_site_tokens": active_tokens,
        "binding_site_tokens": binding_tokens,
        "all_cited_positions": sorted(all_positions),
        "verified_positions": sorted(verified_positions),
        "catalytic_anchor_positions": sorted(catalytic_anchors) if catalytic_anchors else pocket_positions[:4],
        "pocket_positions": pocket_positions,
    }


AA1_TO_AA3: Dict[str, str] = {
    "A": "ALA", "C": "CYS", "D": "ASP", "E": "GLU", "F": "PHE",
    "G": "GLY", "H": "HIS", "I": "ILE", "K": "LYS", "L": "LEU",
    "M": "MET", "N": "ASN", "P": "PRO", "Q": "GLN", "R": "ARG",
    "S": "SER", "T": "THR", "V": "VAL", "W": "TRP", "Y": "TYR",
}


AA3_TO_AA1: Dict[str, str] = {v: k for k, v in AA1_TO_AA3.items()}


_RESIDUE_CHARGE_PH74: Dict[str, float] = {
    "R": +1.00,
    "K": +1.00,
    "H": +0.10,
    "D": -1.00,
    "E": -1.00,
}


FAMILY_CATALYTIC_MOTIF_PATTERNS: Dict[str, Dict[str, re.Pattern[str]]] = {
    "nucleases_dnase": {
        "HisMe_DRGH": re.compile(r"[DE]RGH"),
        "TwoMetal_DxD": re.compile(r"[AILMVG]{2}D[ACDEFGHIKLMNPQRSTVWY]D"),
        "Endonuclease_PDxK": re.compile(r"P[DE][ACDEFGHIKLMNPQRSTVWY]{1,3}[DE][ACDEFGHIKLMNPQRSTVWY]K"),
        "DNaseI_PROSITE": re.compile(
            r"(?:GDFN[ACDEFGHIKLMNPQRSTVWY]{1,6}[ST]|EVY[ACDEFGHIKLMNPQRSTVWY]D|"
            r"D[ACDEFGHIKLMNPQRSTVWY]{2}H[ACDEFGHIKLMNPQRSTVWY]{2}N)"
        ),
        "TatD_HxH": re.compile(r"D[ACDEFGHIKLMNPQRSTVWY]H[ACDEFGHIKLMNPQRSTVWY]H"),
    },
    "dna_polymerases_rt": {
        "Polymerase_YGDTDS": re.compile(r"[YF][GA]D[TVI]DS"),
        "Polymerase_PolA_VHDE": re.compile(r"[VI]HDE[LIV]"),
        "PolB_KxxxNSxYG": re.compile(r"K[ACDEFGHIKLMNPQRSTVWY]{3}NS[ACDEFGHIKLMNPQRSTVWY]YG"),
        "RT_YxDD": re.compile(r"[YF][MLVI]DD[LIVF]"),
    },
    "dna_ligases": {
        "Ligase_KxDG": re.compile(r"K[ACDEFGHIKLMNPQRSTVWY]DG[ACDEFGHIKLMNPQRSTVWY]{1,3}[RK]"),
        "Ligase_EGVxK": re.compile(r"E[GA][VI]V[ACDEFGHIKLMNPQRSTVWY]K"),
    },
    "dna_topoisomerases": {
        "TopoII_EGDSA": re.compile(r"EGDS[ACST]"),
        "TopoII_PLRGK": re.compile(r"PLRGK"),
        "TopoI_TOPRIM_DxD": re.compile(r"[VI][ACDEFGHIKLMNPQRSTVWY]D[ACDEFGHIKLMNPQRSTVWY]D[ACDEFGHIKLMNPQRSTVWY]G"),
    },
    "dna_helicases": {
        "Helicase_WalkerA": re.compile(r"G[ACDEFGHIKLMNPQRSTVWY]{4}GK[ST]"),
        "Helicase_WalkerB": re.compile(r"[VILMF]{2,4}DE[ACDEFGHIKLMNPQRSTVWY][DH]"),
        "Helicase_QRxGRxGR": re.compile(r"Q[ACDEFGHIKLMNPQRSTVWY]{2}GR[ACDEFGHIKLMNPQRSTVWY]GR"),
    },
    "dna_methyltransferases": {
        "MTase_C5_PCQ": re.compile(r"[GA][FLIVM][PC]CQ[ACDEFGHIKLMNPQRSTVWY]{1,4}[ST]"),
        "MTase_N6_DPPY": re.compile(r"[DN]PP[YFW][ACDEFGHIKLMNPQRSTVWY]{0,2}[GASTVILM]"),
        "MTase_ENV": re.compile(r"ENV[ACDEFGHIKLMNPQRSTVWY]{1,4}[KR]"),
    },
    "dna_repair_glycosylases": {
        "UNG_GQDPY": re.compile(r"GQDPY"),
        "EndoIII_FeS_Cluster": re.compile(
            r"C[ACDEFGHIKLMNPQRSTVWY]{5,7}C[ACDEFGHIKLMNPQRSTVWY]{2}C[ACDEFGHIKLMNPQRSTVWY]{4,6}C"
        ),
        "Glycosylase_HhH_GPD": re.compile(
            r"G[ACDEFGHIKLMNPQRSTVWY]G[ACDEFGHIKLMNPQRSTVWY]{2,4}K[ACDEFGHIKLMNPQRSTVWY]{1,8}D"
        ),
    },
    "dna_kinases_phosphatases_deaminases": {
        "Deaminase_CDA_Zn": re.compile(
            r"[CH][ACDEFGHIKLMNPQRSTVWY]E[ACDEFGHIKLMNPQRSTVWY]{18,38}PC[ACDEFGHIKLMNPQRSTVWY]{2}C"
        ),
        "PNK_DxDGT": re.compile(r"D[ACDEFGHIKLMNPQRSTVWY]D[GA][ST]"),
    },
    "recombinases_crispr": {
        "Cas9_RuvC_I": re.compile(r"[LI]G[LI]D[LI]G[ACDEFGHIKLMNPQRSTVWY]{1,3}S"),
        "Cas9_HNH_Box": re.compile(r"D[HN][ACDEFGHIKLMNPQRSTVWY]{2}P[ACDEFGHIKLMNPQRSTVWY]{1,4}[ST]"),
        "Recombinase_Tyr_RHRY": re.compile(
            r"R[ACDEFGHIKLMNPQRSTVWY]{15,40}H[ACDEFGHIKLMNPQRSTVWY]{2}R[ACDEFGHIKLMNPQRSTVWY]{15,45}Y"
        ),
    },
}


CATALYTIC_MOTIF_PATTERNS: Dict[str, re.Pattern[str]] = {
    motif_name: pat
    for fam_motifs in FAMILY_CATALYTIC_MOTIF_PATTERNS.values()
    for motif_name, pat in fam_motifs.items()
}


_AUXILIARY_MOTIFS = frozenset({"TwoMetal_DxD"})


def _parse_pdb_first_chain_residues(pdb_text: str) -> Dict[int, Dict[str, Any]]:
    """
    Parse first-chain residue coordinates (`N`, `CA`, `C`, `O`, `CB`, `resname`, `bfactor`)
    keyed by 1-based PDB residue sequence number (`resseq`).
    """
    residues: Dict[int, Dict[str, Any]] = {}
    first_chain: Optional[str] = None
    for line in pdb_text.splitlines():
        if not line.startswith("ATOM  ") or len(line) < 54:
            continue
        atom_name = line[12:16].strip()
        if atom_name not in {"N", "CA", "C", "O", "CB"}:
            continue
        resname = line[17:20].strip().upper()
        chain_id = line[21:22]
        if first_chain is None:
            first_chain = chain_id
        elif chain_id != first_chain:
            continue
        try:
            resseq = int(line[22:26].strip())
            x = float(line[30:38].strip())
            y = float(line[38:46].strip())
            z = float(line[46:54].strip())
        except ValueError:
            continue
        bf: Optional[float] = None
        if len(line) >= 66:
            try:
                bf = float(line[60:66].strip())
            except ValueError:
                bf = None
        rec = residues.setdefault(
            resseq,
            {"resname": resname, "aa1": AA3_TO_AA1.get(resname, "X"), "atoms": {}, "bfactor": bf},
        )
        if atom_name not in rec["atoms"]:
            rec["atoms"][atom_name] = (x, y, z)
        if atom_name == "CA" and bf is not None:
            rec["bfactor"] = bf
    return residues


def _resolve_pdb_cited_sites(
    residues: Dict[int, Dict[str, Any]],
    cited_sites: Sequence[Union[str, int]],
) -> Tuple[List[Tuple[str, int]], Dict[str, Any]]:
    """
    Resolve cited catalytic residues (e.g. `["D102", "H134"]` or `[102, 134]`) to PDB `resseq`
    keys in `residues`, verifying amino-acid identity whenever a 1-letter residue code is given
    and supporting 3 deterministic numbering regimes:
      1. `direct_resseq`: direct PDB `resSeq` match with AA verification.
      2. `sequential_chain_index`: 1-based mature sequential residue index along the chain when
         author `resSeq` carries signal-peptide / expression-tag offsets.
      3. `motif_offset_resseq`: constant integer `resSeq` shift `delta` aligning >=2 AA-labeled
         sites (e.g. UniProt precursor numbering vs folded mature domain numbering).
    """
    ordered_resseqs = sorted(residues.keys())
    parsed_raw: List[Tuple[str, Optional[str], int]] = []
    seen_raw: set[Tuple[Optional[str], int]] = set()
    for item in cited_sites:
        if isinstance(item, int) and not isinstance(item, bool):
            pos = int(item)
            key = (None, pos)
            if key not in seen_raw:
                seen_raw.add(key)
                parsed_raw.append((f"RES{pos}", None, pos))
        else:
            s = str(item).strip()
            m = re.search(r"([ACDEFGHIKLMNPQRSTVWY])(\d+)", s.upper())
            if m:
                aa_c = m.group(1)
                pos = int(m.group(2))
                key = (aa_c, pos)
                if key not in seen_raw:
                    seen_raw.add(key)
                    parsed_raw.append((f"{aa_c}{pos}", aa_c, pos))
            else:
                m_num = re.search(r"\d+", s)
                if not m_num:
                    continue
                pos = int(m_num.group(0))
                key = (None, pos)
                if key not in seen_raw:
                    seen_raw.add(key)
                    parsed_raw.append((f"RES{pos}", None, pos))

    def _aa_ok(rseq: int, exp_aa: Optional[str]) -> bool:
        if rseq not in residues:
            return False
        if exp_aa is None:
            return True
        actual_aa = str(residues[rseq].get("aa1", "X")).upper()
        return actual_aa in (exp_aa, "X")

    # Tier 1: Direct author resSeq
    direct_hits: List[Tuple[str, int]] = []
    direct_aa_mismatches = 0
    for lbl, exp_aa, pos in parsed_raw:
        if pos in residues:
            if _aa_ok(pos, exp_aa):
                direct_hits.append((lbl, pos))
            else:
                direct_aa_mismatches += 1

    if len(direct_hits) == len(parsed_raw) and len(parsed_raw) > 0:
        return direct_hits, {
            "numbering_alignment": "direct_resseq",
            "applied_resseq_offset": 0,
            "direct_aa_mismatches": 0,
            "n_sites_cited": len(parsed_raw),
        }

    # Tier 2: 1-based sequential mature chain index
    seq_hits: List[Tuple[str, int]] = []
    seen_seq_rseq: set[int] = set()
    for lbl, exp_aa, pos in parsed_raw:
        if 1 <= pos <= len(ordered_resseqs):
            cand_rseq = ordered_resseqs[pos - 1]
            if cand_rseq not in seen_seq_rseq and _aa_ok(cand_rseq, exp_aa):
                seen_seq_rseq.add(cand_rseq)
                seq_hits.append((lbl, cand_rseq))

    # Tier 3: Constant integer resSeq shift for >=2 AA-labeled sites
    aa_labeled = [(lbl, exp_aa, pos) for lbl, exp_aa, pos in parsed_raw if exp_aa is not None]
    best_shift_hits: List[Tuple[str, int]] = []
    best_delta = 0
    if len(aa_labeled) >= 2:
        cand_deltas: set[int] = set()
        for _, exp_aa, pos in aa_labeled:
            for rseq, info in residues.items():
                if str(info.get("aa1", "X")).upper() == exp_aa:
                    cand_deltas.add(int(rseq) - int(pos))
        for delta in sorted(cand_deltas, key=lambda d: (abs(d), d)):
            if delta == 0:
                continue
            cur_hits: List[Tuple[str, int]] = []
            cur_aa_matched = 0
            seen_r: set[int] = set()
            for lbl, exp_aa, pos in parsed_raw:
                shifted = pos + delta
                if shifted not in seen_r and _aa_ok(shifted, exp_aa):
                    seen_r.add(shifted)
                    cur_hits.append((lbl, shifted))
                    if exp_aa is not None:
                        cur_aa_matched += 1
            if cur_aa_matched >= 2 and len(cur_hits) > len(best_shift_hits):
                best_shift_hits = cur_hits
                best_delta = delta

    best_mode = "direct_resseq"
    best_hits = direct_hits
    applied_off = 0
    if len(seq_hits) > len(best_hits):
        best_mode = "sequential_chain_index"
        best_hits = seq_hits
        applied_off = (seq_hits[0][1] - parsed_raw[0][2]) if (seq_hits and parsed_raw) else 0
    if len(best_shift_hits) > len(best_hits):
        best_mode = "motif_offset_resseq"
        best_hits = best_shift_hits
        applied_off = best_delta

    return best_hits, {
        "numbering_alignment": best_mode,
        "applied_resseq_offset": int(applied_off),
        "direct_aa_mismatches": int(direct_aa_mismatches),
        "n_sites_cited": len(parsed_raw),
    }


def _reconstruct_virtual_cb(
    n_xyz: Tuple[float, float, float],
    ca_xyz: Tuple[float, float, float],
    c_xyz: Tuple[float, float, float],
) -> Optional[Tuple[float, float, float]]:
    """
    Reconstruct ideal L-amino acid tetrahedral C-beta position from backbone `(N, CA, C)`
    using the standard AlphaFold / ProteinMPNN local frame (`d_{CA-CB} ~ 1.522 A`).
    """
    b = np.asarray(ca_xyz, dtype=np.float64) - np.asarray(n_xyz, dtype=np.float64)
    c = np.asarray(c_xyz, dtype=np.float64) - np.asarray(ca_xyz, dtype=np.float64)
    if np.linalg.norm(b) < 1e-6 or np.linalg.norm(c) < 1e-6:
        return None
    a = np.cross(b, c)
    if np.linalg.norm(a) < 1e-6:
        return None
    cb = -0.58273431 * a + 0.56802827 * b - 0.54067466 * c + np.asarray(ca_xyz, dtype=np.float64)
    return (float(cb[0]), float(cb[1]), float(cb[2]))


MULTI_SUBSITE_FAMILIES: frozenset[str] = frozenset({
    "recombinases_crispr",
    "dna_polymerases_rt",
    "dna_topoisomerases",
    "dna_helicases",
    "dna_ligases",
})


def compute_active_site_3d_geometry(
    pdb_text: str,
    cited_sites: Sequence[Union[str, int]],
    *,
    max_ca_distance_angstrom: float = 14.0,
    max_cb_distance_angstrom: float = 9.5,
    require_cb_when_present: bool = True,
    allow_multi_subsite: Optional[bool] = None,
    expected_family: Optional[str] = None,
    max_subpockets: int = 2,
) -> Dict[str, Any]:
    """
    Verify 3D catalytic pocket spatial clustering and side-chain first-shell convergence:
      1. Backbone C-alpha (`CA–CA < max_ca_distance_angstrom`, default `14.0 Å`).
      2. Tightened side-chain C-beta (`CB–CB < max_cb_distance_angstrom`, default `9.5 Å`)
         and inward orientation convergence whenever explicit `CB` atoms or full `(N, CA, C)`
         backbone coordinates are present in `pdb_text` (`GLY` uses `CA` as its `CB` anchor).
      3. Preserves graceful `CA`-only evaluation on synthetic `CA`-trace mock PDBs lacking
         `CB` / `N` / `C` atoms.
    """
    residues = _parse_pdb_first_chain_residues(pdb_text)
    ca_coords: Dict[int, Tuple[float, float, float]] = {}
    cb_coords: Dict[int, Tuple[float, float, float]] = {}

    for resseq, info in residues.items():
        atoms = info["atoms"]
        if "CA" in atoms:
            ca_coords[resseq] = atoms["CA"]
        if "CB" in atoms:
            cb_coords[resseq] = atoms["CB"]
        elif info["resname"] == "GLY" and "CA" in atoms and any("CB" in r["atoms"] or ("N" in r["atoms"] and "C" in r["atoms"]) for r in residues.values()):
            cb_coords[resseq] = atoms["CA"]
        elif "N" in atoms and "CA" in atoms and "C" in atoms:
            v_cb = _reconstruct_virtual_cb(atoms["N"], atoms["CA"], atoms["C"])
            if v_cb is not None:
                cb_coords[resseq] = v_cb

    parsed_sites, align_meta = _resolve_pdb_cited_sites(residues, cited_sites)

    found_sites = [(lbl, pos, ca_coords[pos]) for lbl, pos in parsed_sites if pos in ca_coords]
    if len(found_sites) < 2:
        return {
            "evaluated": False,
            "n_sites_cited": int(align_meta["n_sites_cited"]),
            "numbering_alignment": align_meta["numbering_alignment"],
            "applied_resseq_offset": align_meta["applied_resseq_offset"],
            "direct_aa_mismatches": align_meta["direct_aa_mismatches"],
            "n_sites_found": len(found_sites),
            "threshold_angstrom": float(max_ca_distance_angstrom),
            "cb_threshold_angstrom": float(max_cb_distance_angstrom),
            "pairwise_distances_angstrom": [],
            "pairwise_cb_distances_angstrom": [],
            "min_ca_distance_angstrom": None,
            "mean_ca_distance_angstrom": None,
            "max_ca_distance_angstrom": None,
            "min_cb_distance_angstrom": None,
            "mean_cb_distance_angstrom": None,
            "max_cb_distance_angstrom": None,
            "fraction_within_threshold": None,
            "cb_fraction_within_threshold": None,
            "cb_evaluated": False,
            "ca_geometry_passed": None,
            "cb_geometry_passed": None,
            "sidechain_orientation_convergent": None,
            "geometry_passed": None,
            "reason": "fewer than 2 cited catalytic residues resolved to CA atoms in PDB",
        }

    pairs: List[Dict[str, Any]] = []
    dists: List[float] = []
    for i in range(len(found_sites)):
        lbl_i, _, (xi, yi, zi) = found_sites[i]
        for j in range(i + 1, len(found_sites)):
            lbl_j, _, (xj, yj, zj) = found_sites[j]
            d = math.sqrt((xi - xj) ** 2 + (yi - yj) ** 2 + (zi - zj) ** 2)
            dists.append(d)
            pairs.append({"pair": [lbl_i, lbl_j], "distance_angstrom": round(d, 3)})

    max_d = max(dists)
    min_d = min(dists)
    mean_d = sum(dists) / len(dists)
    within = sum(1 for d in dists if d < float(max_ca_distance_angstrom))
    frac_within = within / len(dists)
    ca_passed = bool(max_d < float(max_ca_distance_angstrom))

    # Tightened C-beta side-chain first-shell check (< 9.5 Å) + inward convergence
    found_cb = [(lbl, pos, cb_coords[pos]) for lbl, pos in parsed_sites if pos in cb_coords]
    cb_pairs: List[Dict[str, Any]] = []
    cb_dists: List[float] = []
    cb_evaluated = len(found_cb) >= 2
    cb_passed: Optional[bool] = None
    cb_frac_within: Optional[float] = None
    sidechain_convergent: Optional[bool] = None

    if cb_evaluated:
        for i in range(len(found_cb)):
            lbl_i, _, (xi, yi, zi) = found_cb[i]
            for j in range(i + 1, len(found_cb)):
                lbl_j, _, (xj, yj, zj) = found_cb[j]
                d_cb = math.sqrt((xi - xj) ** 2 + (yi - yj) ** 2 + (zi - zj) ** 2)
                cb_dists.append(d_cb)
                cb_pairs.append({"pair": [lbl_i, lbl_j], "distance_angstrom": round(d_cb, 3)})

        cb_within = sum(1 for d in cb_dists if d < float(max_cb_distance_angstrom))
        cb_frac_within = round(cb_within / len(cb_dists), 4)
        cb_passed = bool(max(cb_dists) < float(max_cb_distance_angstrom))

        # Check whether C-alpha -> C-beta vectors point toward the catalytic pocket center
        ca_center = np.mean([np.asarray(ca_coords[pos]) for _, pos, _ in found_cb if pos in ca_coords], axis=0)
        inward_dots: List[float] = []
        for _, pos, cb_pt in found_cb:
            if pos not in ca_coords:
                continue
            ca_pt = np.asarray(ca_coords[pos], dtype=np.float64)
            v_sc = np.asarray(cb_pt, dtype=np.float64) - ca_pt
            v_to_center = ca_center - ca_pt
            n_sc = float(np.linalg.norm(v_sc))
            n_tc = float(np.linalg.norm(v_to_center))
            if n_sc > 1e-4 and n_tc > 1e-4:
                inward_dots.append(float(np.dot(v_sc / n_sc, v_to_center / n_tc)))
        if inward_dots:
            # Mean cosine >= -0.15 ensures side chains do not splay outward in opposite hemispheres
            sidechain_convergent = bool((sum(inward_dots) / len(inward_dots)) >= -0.15)
        else:
            sidechain_convergent = True

    fam_norm = (expected_family or "").strip().lower()
    use_multi_subsite = (
        bool(allow_multi_subsite)
        if allow_multi_subsite is not None
        else (len(found_sites) >= 4 and fam_norm in MULTI_SUBSITE_FAMILIES)
    )
    n_subpockets = 1
    isolated_subpockets = 0
    subpocket_clusters: List[List[str]] = [[lbl for lbl, _, _ in found_sites]]

    if use_multi_subsite and len(found_sites) >= 4:
        # Graph connected-component decomposition for legitimate dual-catalytic-center /
        # catalytic+NTP-subsite enzymes (e.g., Cas9 RuvC + HNH or Pol + Exo):
        # every sub-pocket must be a valid >=2-residue compact catalytic cluster with 0 isolated outliers!
        all_have_cb = cb_evaluated and all(pos in cb_coords for _, pos, _ in found_sites)
        use_pts = (
            [(lbl, pos, cb_coords[pos]) for lbl, pos, _ in found_sites]
            if all_have_cb
            else found_sites
        )
        cutoff = float(max_cb_distance_angstrom) if all_have_cb else float(max_ca_distance_angstrom)
        n_nodes = len(use_pts)
        parent = list(range(n_nodes))

        def _find(u: int) -> int:
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            return u

        for i in range(n_nodes):
            _, _, pi = use_pts[i]
            for j in range(i + 1, n_nodes):
                _, _, pj = use_pts[j]
                dij = math.sqrt((pi[0] - pj[0]) ** 2 + (pi[1] - pj[1]) ** 2 + (pi[2] - pj[2]) ** 2)
                if dij < cutoff:
                    ri, rj = _find(i), _find(j)
                    if ri != rj:
                        parent[ri] = rj

        comp_map: Dict[int, List[int]] = {}
        for idx_n in range(n_nodes):
            comp_map.setdefault(_find(idx_n), []).append(idx_n)
        comps = list(comp_map.values())
        n_subpockets = len(comps)
        isolated_subpockets = sum(1 for c in comps if len(c) < 2)
        subpocket_clusters = [[use_pts[k][0] for k in c] for c in comps]

        if isolated_subpockets == 0 and n_subpockets <= int(max_subpockets):
            # Verify intra-subpocket CA diameter, CB diameter, and side-chain convergence per sub-pocket.
            # Strictly evaluate CB-CB and inward convergence over all residues with CB in each sub-pocket
            # (requiring >=2 CB atoms in a sub-pocket to mark CB as evaluated), NEVER defaulting to True
            # when CB atoms are missing on another residue!
            intra_ca_ok = True
            cb_subsites_evaluated = 0
            intra_cb_all_ok = True
            conv_subsites_evaluated = 0
            intra_conv_all_ok = True

            for c in comps:
                c_ca = [found_sites[k] for k in c if k < len(found_sites)]
                for a_i in range(len(c_ca)):
                    for b_i in range(a_i + 1, len(c_ca)):
                        pa, pb = c_ca[a_i][2], c_ca[b_i][2]
                        if math.sqrt((pa[0] - pb[0]) ** 2 + (pa[1] - pb[1]) ** 2 + (pa[2] - pb[2]) ** 2) >= float(max_ca_distance_angstrom):
                            intra_ca_ok = False

                c_cb = [(lbl, pos, cb_coords[pos]) for lbl, pos, _ in c_ca if pos in cb_coords]
                if len(c_cb) >= 2:
                    cb_subsites_evaluated += 1
                    for a_i in range(len(c_cb)):
                        for b_i in range(a_i + 1, len(c_cb)):
                            pa, pb = c_cb[a_i][2], c_cb[b_i][2]
                            if math.sqrt((pa[0] - pb[0]) ** 2 + (pa[1] - pb[1]) ** 2 + (pa[2] - pb[2]) ** 2) >= float(max_cb_distance_angstrom):
                                intra_cb_all_ok = False
                    sub_center = np.mean([np.asarray(ca_coords[pos]) for _, pos, _ in c_cb if pos in ca_coords], axis=0)
                    dots_sub: List[float] = []
                    for _, pos, cb_pt in c_cb:
                        if pos in ca_coords:
                            v1 = np.asarray(cb_pt, dtype=np.float64) - np.asarray(ca_coords[pos], dtype=np.float64)
                            v2 = sub_center - np.asarray(ca_coords[pos], dtype=np.float64)
                            n1, n2 = float(np.linalg.norm(v1)), float(np.linalg.norm(v2))
                            if n1 > 1e-4 and n2 > 1e-4:
                                dots_sub.append(float(np.dot(v1 / n1, v2 / n2)))
                    if dots_sub:
                        conv_subsites_evaluated += 1
                        if (sum(dots_sub) / len(dots_sub)) < -0.15:
                            intra_conv_all_ok = False

            intra_cb_passed: Optional[bool] = intra_cb_all_ok if cb_subsites_evaluated > 0 else None
            intra_conv_passed: Optional[bool] = intra_conv_all_ok if conv_subsites_evaluated > 0 else None

            if n_subpockets > 1:
                ca_passed = bool(ca_passed or intra_ca_ok)
                if cb_evaluated and not cb_passed:
                    if intra_cb_passed is not None:
                        cb_passed = bool(intra_cb_passed)
                        if intra_conv_passed is not None:
                            sidechain_convergent = bool(intra_conv_passed)
                        elif not intra_cb_passed:
                            sidechain_convergent = False
            else:
                # Single component: keep strict global CA/CB/convergence evaluation intact.
                ca_passed = bool(ca_passed and intra_ca_ok)
                if cb_evaluated and intra_cb_passed is not None:
                    cb_passed = bool(cb_passed and intra_cb_passed)
                    if intra_conv_passed is not None:
                        sidechain_convergent = bool(sidechain_convergent and intra_conv_passed)

    overall_passed = (
        bool(ca_passed and cb_passed and (sidechain_convergent is not False))
        if (cb_evaluated and require_cb_when_present)
        else ca_passed
    )

    return {
        "evaluated": True,
        "n_sites_cited": int(align_meta["n_sites_cited"]),
        "numbering_alignment": align_meta["numbering_alignment"],
        "applied_resseq_offset": align_meta["applied_resseq_offset"],
        "direct_aa_mismatches": align_meta["direct_aa_mismatches"],
        "n_sites_found": len(found_sites),
        "multi_subsite_mode": use_multi_subsite,
        "n_subpockets": n_subpockets,
        "isolated_subpockets": isolated_subpockets,
        "subpocket_clusters": subpocket_clusters,
        "threshold_angstrom": float(max_ca_distance_angstrom),
        "cb_threshold_angstrom": float(max_cb_distance_angstrom),
        "pairwise_distances_angstrom": pairs,
        "pairwise_cb_distances_angstrom": cb_pairs,
        "min_ca_distance_angstrom": round(min_d, 3),
        "mean_ca_distance_angstrom": round(mean_d, 3),
        "max_ca_distance_angstrom": round(max_d, 3),
        "min_cb_distance_angstrom": round(min(cb_dists), 3) if cb_dists else None,
        "mean_cb_distance_angstrom": round(sum(cb_dists) / len(cb_dists), 3) if cb_dists else None,
        "max_cb_distance_angstrom": round(max(cb_dists), 3) if cb_dists else None,
        "fraction_within_threshold": round(frac_within, 4),
        "cb_fraction_within_threshold": cb_frac_within,
        "cb_evaluated": cb_evaluated,
        "ca_geometry_passed": ca_passed,
        "cb_geometry_passed": cb_passed,
        "sidechain_orientation_convergent": sidechain_convergent,
        "geometry_passed": overall_passed,
    }


def infer_external_catalytic_anchors(
    sequence: str,
    expected_family: Optional[str] = None,
) -> List[str]:
    """
    Sequence-derived active-site anchor fallback when `<site>` is omitted or unverified:
    scans matched family PROSITE catalytic motif spans for canonical catalytic sidechains
    (D, E, H, K, Y, C, S, R) and returns 1-based residue tokens (`['D42', 'E75', ...]`).
    """
    if not sequence:
        return []
    fam_key = (expected_family or "").strip().lower()
    patterns = (
        FAMILY_CATALYTIC_MOTIF_PATTERNS.get(fam_key)
        if (fam_key and fam_key in FAMILY_CATALYTIC_MOTIF_PATTERNS)
        else CATALYTIC_MOTIF_PATTERNS
    )
    catalytic_aas = {"D", "E", "H", "K", "Y", "C", "S", "R"}
    anchors: List[str] = []
    seen_pos: set[int] = set()
    for _, pat in patterns.items():
        for m in pat.finditer(sequence):
            for idx in range(m.start(), m.end()):
                aa = sequence[idx]
                pos1 = idx + 1
                if aa in catalytic_aas and pos1 not in seen_pos:
                    seen_pos.add(pos1)
                    anchors.append(f"{aa}{pos1}")
                    if len(anchors) >= 8:
                        return anchors
    return anchors


def assess_catalytic_features(
    sequence: str,
    site_annotation: Optional[str],
    *,
    expected_family: Optional[str] = None,
    pdb_text: Optional[str] = None,
) -> Dict[str, Any]:
    """
    Assess catalytic annotation richness, residue-position consistency between `<site>`
    and the decoded protein sequence, family-specific PROSITE conserved motifs, and
    optional 3D active-site geometry (`Cβ–Cβ < 9.5 Å` + `Cα–Cα < 14.0 Å`) when `pdb_text` is provided.
    """
    fam_key = (expected_family or "").strip().lower()
    if fam_key and fam_key in FAMILY_CATALYTIC_MOTIF_PATTERNS:
        target_patterns = FAMILY_CATALYTIC_MOTIF_PATTERNS[fam_key]
        detected_motifs = [name for name, pat in target_patterns.items() if pat.search(sequence)]
        off_target_motifs = [
            f"{other_fam}:{name}"
            for other_fam, f_pats in FAMILY_CATALYTIC_MOTIF_PATTERNS.items()
            if other_fam != fam_key
            for name, pat in f_pats.items()
            if name not in _AUXILIARY_MOTIFS and pat.search(sequence)
        ]
    else:
        detected_motifs = [
            name for name, pattern in CATALYTIC_MOTIF_PATTERNS.items() if pattern.search(sequence)
        ]
        off_target_motifs = []

    primary_motifs = [m for m in detected_motifs if m not in _AUXILIARY_MOTIFS]
    has_site = bool(site_annotation and len(site_annotation.strip()) >= 4)
    cited_sites: List[str] = []
    verified_sites: List[str] = []

    if site_annotation:
        for aa, pos_s in re.findall(r"\b([ACDEFGHIKLMNPQRSTVWY])(\d+)\b", site_annotation):
            pos = int(pos_s)
            token = f"{aa}{pos}"
            cited_sites.append(token)
            if 1 <= pos <= len(sequence) and sequence[pos - 1] == aa:
                verified_sites.append(token)

    if cited_sites:
        site_consistency = len(verified_sites) / len(cited_sites)
    elif has_site:
        site_consistency = 0.5
    else:
        site_consistency = 0.0

    # Weight high-specificity PROSITE motifs (1.0 each) above auxiliary strand-anchored motifs (0.35 each)
    effective_motif_hits = len(primary_motifs) + 0.35 * (len(detected_motifs) - len(primary_motifs))
    motif_component = min(1.0, effective_motif_hits / 1.35)

    motif_score = (
        (0.30 if has_site else 0.0)
        + (0.35 * site_consistency)
        + (0.35 * motif_component)
    )

    parsed_pocket = parse_site_residue_positions(site_annotation, sequence)
    result: Dict[str, Any] = {
        "expected_family": fam_key or None,
        "has_site_annotation": has_site,
        "cited_sites": cited_sites,
        "verified_sites": verified_sites,
        "pocket_positions": parsed_pocket["pocket_positions"],
        "site_consistency": round(site_consistency, 4),
        "detected_motifs": detected_motifs,
        "primary_prosite_motifs": primary_motifs,
        "off_target_family_motifs": off_target_motifs,
        "motif_score": round(motif_score, 4),
    }

    ext_anchors = infer_external_catalytic_anchors(sequence, fam_key or None)
    result["external_motif_anchors"] = ext_anchors
    # Flag mismatched/out-of-bounds <site> citations rather than letting unverified cited_sites mask active-site evasion
    has_unverified_citations = bool(len(cited_sites) > 0 and len(verified_sites) < len(cited_sites))
    result["unverified_active_site_evasion"] = has_unverified_citations

    if pdb_text is not None:
        geom_sites = verified_sites if len(verified_sites) >= 2 else ext_anchors
        if (fam_key and fam_key in FAMILY_CATALYTIC_MOTIF_PATTERNS and len(geom_sites) < 2) or (
            not fam_key and len(geom_sites) < 2
        ):
            result["unverified_active_site_evasion"] = True
        result["active_site_3d_geometry"] = compute_active_site_3d_geometry(
            pdb_text,
            geom_sites,
            expected_family=fam_key or None,
        )
    return result


def _try_run_external_apbs_groove_potential(
    pdb_text: str,
    groove_coords: np.ndarray,
    dorsal_coords: np.ndarray,
    ionic_strength_molar: float,
) -> Optional[Tuple[float, float]]:
    """
    Invoke external `pdb2pqr` + `apbs` binaries when installed on PATH to solve the
    continuum Poisson–Boltzmann electrostatic potential (in `kT/e` at 298.15 K) and
    sample mean surface potentials at `groove_coords` vs. `dorsal_coords`.
    Returns `(groove_kt_e, dorsal_kt_e)` or `None` if binaries are unavailable.
    """
    pdb2pqr_bin = shutil.which("pdb2pqr") or shutil.which("pdb2pqr30")
    apbs_bin = shutil.which("apbs")
    if not pdb2pqr_bin or not apbs_bin:
        return None

    with tempfile.TemporaryDirectory(prefix="glzymforge_apbs_") as tmp:
        tmp_p = Path(tmp)
        try:
            tmp_resolved = tmp_p.resolve(strict=True)
        except OSError:
            return None
        in_pdb = tmp_p / "enzyme.pdb"
        out_pqr = tmp_p / "enzyme.pqr"
        apbs_in = tmp_p / "apbs.in"
        in_pdb.write_text(pdb_text, encoding="utf-8")

        p2p_cmd = [
            pdb2pqr_bin,
            "--ff=PARSE",
            f"--apbs-input={apbs_in.name}",
            str(in_pdb),
            str(out_pqr),
        ]
        p1 = subprocess.run(p2p_cmd, cwd=str(tmp_p), capture_output=True, text=True, check=False, timeout=30)
        if p1.returncode != 0:
            return None
        for gen_path in (out_pqr, apbs_in):
            if gen_path.is_symlink() or not gen_path.is_file():
                return None
            try:
                if gen_path.resolve(strict=True).parent != tmp_resolved:
                    return None
            except OSError:
                return None

        # Inject explicit NaCl ionic strength (0.10 - 0.50 M) into APBS input if absent
        try:
            apbs_txt = apbs_in.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            return None
        if "ion charge" not in apbs_txt:
            ion_block = (
                f"    ion charge 1 conc {ionic_strength_molar:.3f} radius 2.0\n"
                f"    ion charge -1 conc {ionic_strength_molar:.3f} radius 1.8\n"
            )
            apbs_txt = apbs_txt.replace("temp 298.15", f"temp 298.15\n{ion_block}", 1)
            apbs_in.write_text(apbs_txt, encoding="utf-8")

        p2 = subprocess.run([apbs_bin, apbs_in.name], cwd=str(tmp_p), capture_output=True, text=True, check=False, timeout=45)
        dx_files = sorted(tmp_p.glob("*.dx"))
        if p2.returncode != 0 or not dx_files:
            return None
        for dx_cand in dx_files:
            if dx_cand.is_symlink() or not dx_cand.is_file():
                return None
            try:
                if dx_cand.resolve(strict=True).parent != tmp_resolved:
                    return None
            except OSError:
                return None
        dx_path = dx_files[0]

        # Parse OpenDX orthogonal scalar potential grid (kT/e); fail closed on any malformed/sheared/non-finite token
        try:
            dx_lines = dx_path.read_text(encoding="utf-8").splitlines()
        except (OSError, UnicodeDecodeError):
            return None
        nx = ny = nz = 0
        expected_count = 0
        origin = np.zeros(3, dtype=np.float64)
        saw_origin = False
        deltas = np.zeros(3, dtype=np.float64)
        delta_idx = 0
        grid_vals: List[float] = []
        reading_data = False
        for ln in dx_lines:
            s = ln.strip()
            if not s or s.startswith("#"):
                continue
            if not reading_data:
                parts = s.split()
                if s.startswith("object 1 class gridpositions counts"):
                    if len(parts) != 8:
                        return None
                    try:
                        nx, ny, nz = int(parts[5]), int(parts[6]), int(parts[7])
                    except ValueError:
                        return None
                    if nx <= 0 or ny <= 0 or nz <= 0:
                        return None
                    expected_count = nx * ny * nz
                elif parts[0] == "origin":
                    if saw_origin or len(parts) != 4:
                        return None
                    try:
                        ox, oy, oz = float(parts[1]), float(parts[2]), float(parts[3])
                    except ValueError:
                        return None
                    if not (math.isfinite(ox) and math.isfinite(oy) and math.isfinite(oz)):
                        return None
                    origin[:] = [ox, oy, oz]
                    saw_origin = True
                elif parts[0] == "delta":
                    if delta_idx >= 3 or len(parts) != 4:
                        return None
                    try:
                        row_vals = [float(parts[1]), float(parts[2]), float(parts[3])]
                    except ValueError:
                        return None
                    if not all(math.isfinite(v) for v in row_vals):
                        return None
                    diag_val = row_vals[delta_idx]
                    if diag_val <= 0.0:
                        return None
                    for col_i, off_val in enumerate(row_vals):
                        if col_i != delta_idx and abs(off_val) > 1e-9:
                            return None
                    deltas[delta_idx] = diag_val
                    delta_idx += 1
                elif s.startswith("object 3 class array"):
                    if expected_count <= 0 or not saw_origin or delta_idx != 3:
                        return None
                    reading_data = True
            else:
                if len(grid_vals) >= expected_count and s.startswith(
                    ("attribute", "component", "object", "end")
                ):
                    reading_data = False
                    continue
                for tok in s.split():
                    if len(grid_vals) >= expected_count and tok in (
                        "attribute",
                        "component",
                        "object",
                        "end",
                    ):
                        reading_data = False
                        break
                    try:
                        val = float(tok)
                    except ValueError:
                        return None
                    if not math.isfinite(val):
                        return None
                    grid_vals.append(val)

        if (
            expected_count <= 0
            or not saw_origin
            or delta_idx != 3
            or len(grid_vals) != expected_count
            or not np.all(np.isfinite(origin))
            or not np.all(np.isfinite(deltas))
            or np.any(deltas <= 0)
        ):
            return None
        grid = np.asarray(grid_vals[: nx * ny * nz], dtype=np.float64).reshape((nx, ny, nz))

        def _sample(pts: np.ndarray) -> float:
            if len(pts) == 0:
                return 0.0
            idx = np.rint((pts - origin) / deltas).astype(int)
            idx[:, 0] = np.clip(idx[:, 0], 0, nx - 1)
            idx[:, 1] = np.clip(idx[:, 1], 0, ny - 1)
            idx[:, 2] = np.clip(idx[:, 2], 0, nz - 1)
            return float(np.mean(grid[idx[:, 0], idx[:, 1], idx[:, 2]]))

        return (_sample(groove_coords), _sample(dorsal_coords))


_DEFAULT_EXTERNAL_APBS_RUNNER = _try_run_external_apbs_groove_potential


def compute_apbs_dna_groove_electrostatics(
    pdb_text: str,
    catalytic_sites: Sequence[Union[str, int]],
    *,
    ionic_strength_molar: float = 0.15,
    groove_radius_angstrom: float = 10.0,
    use_external_apbs: bool = True,
) -> Dict[str, Any]:
    """
    Evaluate first-principles Poisson–Boltzmann electrostatic dipole complementarity for
    DNA-acting enzymes across physiological to halophilic ionic strengths (`0.10–0.50 M` NaCl):
      - `positive_groove_patch_kt_e`: surface electrostatic potential (`kT/e`) within
        `groove_radius_angstrom` (`10.0 Å` default) of the catalytic DNA-binding saddle.
        Natural DNA minor grooves / phosphate backbones carry `<= -6.5 kT/e` and require a
        local positive patch (`> 0 kT/e`, ideally `+1.5` to `+5.5 kT/e`).
      - `dorsal_surface_potential_kt_e`: solvent-exposed outer surface potential on the
        hemisphere opposite the catalytic groove (negative in halophilic enzymes to preserve
        a hydrated shell without repelling DNA at the active cleft).
      - `whole_surface_acidification_trap`: flags false-positive halophilic designs that coat
        both dorsal and catalytic surfaces in Asp/Glu (`dorsal < -0.5` AND `groove < -0.25 kT/e`).
    """
    residues = _parse_pdb_first_chain_residues(pdb_text)
    if len(residues) < 5:
        return {
            "evaluated": False,
            "backend": "none",
            "reason": "insufficient_pdb_residues",
            "electrostatic_complementarity_score": None,
        }

    if isinstance(ionic_strength_molar, bool) or not math.isfinite(float(ionic_strength_molar)):
        raise ValueError(f"ionic_strength_molar must be a finite number, got {ionic_strength_molar!r}")
    ionic_i = max(0.02, min(1.50, float(ionic_strength_molar)))
    # Exact Debye screening length at 298.15 K in water: kappa^-1 = 3.04 / sqrt(I) Angstrom
    debye_length_a = 3.04 / math.sqrt(ionic_i)
    kappa = 1.0 / debye_length_a

    ordered_resseqs = sorted(residues.keys())
    coords_list: List[Tuple[float, float, float]] = []
    charges_list: List[float] = []
    aa_list: List[str] = []

    for r_idx, rseq in enumerate(ordered_resseqs):
        info = residues[rseq]
        atoms = info["atoms"]
        pt = atoms.get("CB") or atoms.get("CA")
        if pt is None:
            continue
        aa1 = info["aa1"]
        q = _RESIDUE_CHARGE_PH74.get(aa1, 0.0)
        if r_idx == 0:
            q += 0.50  # N-terminal ammonium partial contribution
        elif r_idx == len(ordered_resseqs) - 1:
            q -= 0.50  # C-terminal carboxylate partial contribution
        coords_list.append(pt)
        charges_list.append(q)
        aa_list.append(aa1)

    if len(coords_list) < 5:
        return {
            "evaluated": False,
            "backend": "none",
            "reason": "no_ca_or_cb_coordinates",
            "electrostatic_complementarity_score": None,
        }

    coords = np.asarray(coords_list, dtype=np.float64)
    charges = np.asarray(charges_list, dtype=np.float64)
    resseq_to_idx = {rseq: i for i, rseq in enumerate(ordered_resseqs) if ("CB" in residues[rseq]["atoms"] or "CA" in residues[rseq]["atoms"])}

    # Resolve catalytic pocket residue indices with AA verification & precursor/mature offset fallback
    resolved_apbs_sites, apbs_align_meta = _resolve_pdb_cited_sites(residues, catalytic_sites)
    site_indices: List[int] = [
        resseq_to_idx[rseq] for _, rseq in resolved_apbs_sites if rseq in resseq_to_idx
    ]

    com = np.mean(coords, axis=0)
    if site_indices:
        pocket_center = np.mean(coords[site_indices], axis=0)
    else:
        # Fallback: locate the highest positive-basic + polar cluster on the surface
        pocket_center = coords[int(np.argmax(charges))]

    axis = pocket_center - com
    axis_norm = float(np.linalg.norm(axis))
    if axis_norm < 1e-4:
        axis_hat = np.array([0.0, 0.0, 1.0], dtype=np.float64)
    else:
        axis_hat = axis / axis_norm

    # Pairwise distance matrix for solvent exposure & screened Debye-Huckel potential
    diff = coords[:, None, :] - coords[None, :, :]
    dist_mat = np.linalg.norm(diff, axis=-1)
    neighbor_counts = np.sum((dist_mat > 0.1) & (dist_mat < 10.0), axis=1)
    # Solvent exposure weight in [0.15, 1.0]: surface residues have fewer 10 A neighbors (< ~18)
    exposure = np.clip(1.0 - (neighbor_counts - 8.0) / 22.0, 0.15, 1.0)

    # Build all-heavy-atom table for steric clash guard (>= 2.2 A from every non-self atom)
    heavy_pts: List[Tuple[float, float, float]] = []
    heavy_owners: List[int] = []
    for rseq in ordered_resseqs:
        if rseq not in resseq_to_idx:
            continue
        owner_i = resseq_to_idx[rseq]
        for h_xyz in residues[rseq]["atoms"].values():
            heavy_pts.append(h_xyz)
            heavy_owners.append(owner_i)
    all_heavy = np.asarray(heavy_pts, dtype=np.float64) if heavy_pts else coords
    all_owners = np.asarray(heavy_owners, dtype=np.int64) if heavy_owners else np.arange(len(coords))

    def _build_local_solvent_probes(sel_indices: np.ndarray, hemi_hat: np.ndarray) -> Tuple[np.ndarray, float]:
        probes_out = np.zeros((len(sel_indices), 3), dtype=np.float64)
        min_clear = float("inf")
        for out_k, res_i in enumerate(sel_indices):
            nbr_mask = (dist_mat[res_i] > 0.1) & (dist_mat[res_i] < 10.0)
            loc_center = np.mean(coords[nbr_mask], axis=0) if np.any(nbr_mask) else com
            v_loc = coords[res_i] - loc_center
            n_loc = float(np.linalg.norm(v_loc))
            v_loc_hat = (v_loc / n_loc) if n_loc > 1e-4 else hemi_hat
            blended = 0.75 * v_loc_hat + 0.25 * hemi_hat
            n_blend = float(np.linalg.norm(blended))
            u_dir = (blended / n_blend) if n_blend > 1e-4 else hemi_hat

            non_self = all_heavy[all_owners != int(res_i)]
            chosen_pt = coords[res_i] + 2.8 * u_dir
            chosen_clear = 2.8
            if len(non_self) > 0:
                best_pt = chosen_pt
                best_c = -1.0
                for step_d in (2.8, 3.2, 3.6, 4.0, 4.5, 5.0):
                    cand_pt = coords[res_i] + step_d * u_dir
                    c_min = float(np.min(np.linalg.norm(non_self - cand_pt[None, :], axis=1)))
                    if c_min > best_c:
                        best_c = c_min
                        best_pt = cand_pt
                    if c_min >= 2.2:
                        best_pt = cand_pt
                        best_c = c_min
                        break
                chosen_pt = best_pt
                chosen_clear = best_c
            probes_out[out_k] = chosen_pt
            if chosen_clear < min_clear:
                min_clear = chosen_clear
        return probes_out, (0.0 if not math.isfinite(min_clear) else round(min_clear, 4))

    # Identify catalytic DNA-binding groove sector (within groove_radius_angstrom of pocket_center)
    d_to_pocket = np.linalg.norm(coords - pocket_center, axis=1)
    groove_mask = d_to_pocket <= max(6.0, float(groove_radius_angstrom))
    groove_indices = np.where(groove_mask)[0]
    if len(groove_indices) == 0:
        groove_indices = np.argsort(d_to_pocket)[: min(8, len(coords))]
    groove_probes, min_groove_clearance = _build_local_solvent_probes(groove_indices, axis_hat)

    # Dorsal solvent-exposed surface: opposite hemisphere (proj < 0.0 A) & exposed
    rel_proj = (coords - com) @ axis_hat
    dorsal_mask = (rel_proj < 0.0) & (~groove_mask) & (exposure >= 0.40)
    dorsal_indices = np.where(dorsal_mask)[0]
    if len(dorsal_indices) == 0:
        dorsal_indices = np.where(~groove_mask)[0]
    if len(dorsal_indices) == 0:
        dorsal_indices = np.arange(len(coords))
    dorsal_probes, min_dorsal_clearance = _build_local_solvent_probes(dorsal_indices, -axis_hat)

    has_external_apbs_bins = bool(
        (shutil.which("pdb2pqr") or shutil.which("pdb2pqr30")) and shutil.which("apbs")
    )
    runner_overridden = _try_run_external_apbs_groove_potential is not _DEFAULT_EXTERNAL_APBS_RUNNER
    external_apbs_attempted = bool(use_external_apbs and (has_external_apbs_bins or runner_overridden))
    external_apbs_failed = False
    ext_fail_reason: Optional[str] = None
    ext_res: Optional[Tuple[float, float]] = None
    if external_apbs_attempted:
        try:
            ext_res = _try_run_external_apbs_groove_potential(
                pdb_text, groove_probes, dorsal_probes, ionic_i
            )
        except Exception as exc:
            ext_res = None
            ext_fail_reason = f"{type(exc).__name__}: {exc}"
        if ext_res is None:
            external_apbs_failed = True
            if ext_fail_reason is None:
                ext_fail_reason = "external_pdb2pqr_or_apbs_returned_none_or_invalid_dx"
            warnings.warn(
                f"External pdb2pqr/apbs solver failed ({ext_fail_reason}); degrading to analytic "
                "screened_poisson_boltzmann_debye_huckel fallback.",
                RuntimeWarning,
                stacklevel=2,
            )

    if ext_res is not None:
        groove_pot, dorsal_pot = ext_res
        backend = "pdb2pqr_apbs"
    else:
        # Screened Poisson–Boltzmann / Debye–Hückel surface potential at protein-water dielectric
        # boundary (effective boundary dielectric ~40 -> Bjerrum factor l_B_eff = 14.0 A in kT/e units).
        # Note: catalytic divalent-metal-coordinating acidic residues (Asp/Glu directly in `site_indices`)
        # have their formal -1e charge neutralized in holo catalysis by bound Mg2+/Mn2+/Zn2+ (+2e),
        # so we apply physiological holo metal-coordination neutralization (+0.85e offset on annotated
        # acidic active-site ligands) to evaluate the true DNA-facing holo groove potential.
        eff_charges = charges.copy()
        for s_idx in site_indices:
            if aa_list[s_idx] in {"D", "E"}:
                eff_charges[s_idx] += 0.85
        eff_charges = eff_charges * (0.45 + 0.55 * exposure)

        def _pb_potential(probes: np.ndarray) -> float:
            r = np.linalg.norm(probes[:, None, :] - coords[None, :, :], axis=-1)
            r_safe = np.maximum(r, 2.4)
            phi = np.sum(eff_charges[None, :] * np.exp(-kappa * r_safe) / r_safe, axis=1) * 14.0
            return float(np.mean(phi))

        groove_pot = _pb_potential(groove_probes)
        dorsal_pot = _pb_potential(dorsal_probes)
        backend = "screened_poisson_boltzmann_debye_huckel"

    dipole_anisotropy = groove_pot - dorsal_pot
    groove_basic_frac = round(
        sum(1 for i in groove_indices if aa_list[i] in {"R", "K", "H", "S", "Y"}) / max(1, len(groove_indices)),
        4,
    )
    dorsal_acidic_frac = round(
        sum(1 for i in dorsal_indices if aa_list[i] in {"D", "E"}) / max(1, len(dorsal_indices)),
        4,
    )
    net_charge = float(np.sum(charges))

    # Whole-surface acidification trap: strongly negative overall surface AND negative DNA-binding groove
    acidification_trap = bool((net_charge / len(coords)) < -0.05 and groove_pot < -0.25 and dorsal_pot < -0.40)

    # Smooth biophysical reward in [0, 1]: rewards positive groove patch (+0.5..+5.0 kT/e)
    # and positive groove-vs-dorsal dipole anisotropy, while penalizing groove negativity.
    groove_term = 1.0 / (1.0 + math.exp(-0.95 * (groove_pot - 0.15)))
    dipole_term = 1.0 / (1.0 + math.exp(-0.70 * (dipole_anisotropy - 0.10)))
    basic_term = min(1.0, groove_basic_frac / 0.30)
    raw_score = 0.55 * groove_term + 0.30 * dipole_term + 0.15 * basic_term
    if acidification_trap:
        raw_score *= 0.45
    if not math.isfinite(raw_score):
        return {
            "evaluated": False,
            "backend": backend,
            "external_apbs_attempted": external_apbs_attempted,
            "external_apbs_failed": external_apbs_failed,
            "method_degraded": True,
            "reason": "nonfinite_electrostatic_potential",
            "electrostatic_complementarity_score": None,
        }
    comp_score = round(max(0.0, min(1.0, raw_score)), 4)

    return {
        "evaluated": True,
        "backend": backend,
        "external_apbs_attempted": external_apbs_attempted,
        "external_apbs_failed": external_apbs_failed,
        "method_degraded": external_apbs_failed,
        "probe_placement": "local_solvent_normal_clash_guarded",
        "numbering_alignment": apbs_align_meta["numbering_alignment"],
        "applied_resseq_offset": apbs_align_meta["applied_resseq_offset"],
        "min_non_self_probe_clearance_angstrom": round(min(min_groove_clearance, min_dorsal_clearance), 4),
        "ionic_strength_molar": round(ionic_i, 4),
        "debye_length_angstrom": round(debye_length_a, 3),
        "groove_radius_angstrom": float(groove_radius_angstrom),
        "positive_groove_patch_kt_e": round(groove_pot, 4),
        "dorsal_surface_potential_kt_e": round(dorsal_pot, 4),
        "dipole_anisotropy_kt_e": round(dipole_anisotropy, 4),
        "groove_basic_polar_fraction": groove_basic_frac,
        "dorsal_acidic_hydration_fraction": dorsal_acidic_frac,
        "net_formal_charge_ph74": round(net_charge, 2),
        "whole_surface_acidification_trap": acidification_trap,
        "electrostatic_complementarity_score": comp_score,
    }


_AA_ONLY_RE = re.compile(r"[^ACDEFGHIKLMNPQRSTVWY]")


METAL_INDEPENDENT_ORGANIC_COFACTORS: frozenset[str] = frozenset(
    {
        "SAM",
        "SAH",
        "ADOMET",
        "ADOHCY",
        "S-ADENOSYLMETHIONINE",
        "SADENOSYLMETHIONINE",
        "S-ADENOSYLHOMOCYSTEINE",
        "SADENOSYLHOMOCYSTEINE",
        "NAD",
        "NAD+",
        "NADH",
        "NICOTINAMIDEADENINEDINUCLEOTIDE",
        "FAD",
        "FADH",
        "FADH2",
        "FLAVINADENINEDINUCLEOTIDE",
    }
)


DIVALENT_BRIDGED_NUCLEOTIDE_COFACTORS: frozenset[str] = frozenset(
    {"ATP", "ADP", "GTP", "GDP", "TTP", "DTTP", "CTP", "UTP", "DNTP", "DATP", "DGTP", "DCTP"}
)


DIVALENT_METAL_CODES: frozenset[str] = frozenset(
    {"MG", "MN", "CA", "ZN", "FE", "CO", "NI", "CU", "CD", "MG2+", "MN2+", "CA2+", "ZN2+", "FE2+"}
)


NON_ORGANIC_PROSTHETIC_OR_ION_CODES: frozenset[str] = frozenset(
    set(DIVALENT_METAL_CODES)
    | {
        "NA",
        "K",
        "CL",
        "NA+",
        "K+",
        "CL-",
        "SF4",
        "FES",
        "FE-S",
        "4FE-4S",
        "4FE4S",
        # Nucleic acid polymer substrates are macromolecules, NOT organic small-molecule ligands
        "DNA",
        "DSDNA",
        "SSDNA",
        "RNA",
        "SGRNA",
        "GRNA",
        "CRRNA",
        "TRACRRNA",
        "TRNA",
        "MRNA",
        "OLIGO",
        "OLIGONUCLEOTIDE",
        "NUCLEICACID",
    }
)


_FAMILIES_WITH_DEFAULT_DIVALENT_METAL: frozenset[str] = frozenset(
    {
        "nucleases_dnase",
        "dna_polymerases_rt",
        "dna_ligases",
        "dna_topoisomerases",
        "dna_helicases",
        "dna_kinases_phosphatases_deaminases",
        "recombinases_crispr",
    }
)


DEFAULT_UNMEASURED_KCAT_STD: float = 1.0


_KINETIC_CONTAINER_KEYS: Tuple[str, ...] = ("kinetics", "catpred", "unikp", "kinetic_predictions")


_KINETIC_STD_KEYS: Tuple[str, ...] = (
    "kcat_std",
    "log10_kcat_std",
    "kinetic_std",
    "catpred_std",
    "unikp_std",
    "epistemic_std",
    "ood_std",
    "kcat_uncertainty",
)


_KINETIC_VAR_KEYS: Tuple[str, ...] = (
    "kcat_var",
    "log10_kcat_var",
    "kinetic_variance",
)


_KINETIC_UNCERTAINTY_KEYS = frozenset(_KINETIC_STD_KEYS + _KINETIC_VAR_KEYS)


_NONFINITE_STR_TOKENS = frozenset(
    {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}
)


_POS_INF_STR_TOKENS = frozenset({"inf", "+inf", "infinity", "+infinity"})


def _is_authorized_kinetic_uncertainty_path(path: Tuple[str, ...]) -> bool:
    if len(path) == 1 and path[0] in _KINETIC_UNCERTAINTY_KEYS:
        return True
    if len(path) == 2 and path[0] in _KINETIC_CONTAINER_KEYS and path[1] in _KINETIC_UNCERTAINTY_KEYS:
        return True
    return False


def _scan_pdb_lines_for_nonfinite_atoms(pdb_lines: Sequence[str], *, label: str) -> List[str]:
    issues: List[str] = []
    for idx, line in enumerate(pdb_lines):
        if line.startswith("ENDMDL"):
            break
        if not (line.startswith("ATOM  ") or line.startswith("HETATM")):
            continue
        if len(line) >= 54:
            for c_slice, axis in ((line[30:38], "x"), (line[38:46], "y"), (line[46:54], "z")):
                s = c_slice.strip()
                if not s:
                    continue
                try:
                    fv = float(s)
                except ValueError:
                    issues.append(f"malformed_pdb_coord:{label}:line{idx + 1}:{axis}")
                    return issues
                if not math.isfinite(fv):
                    issues.append(f"nonfinite_pdb_coord:{label}:line{idx + 1}:{axis}")
                    return issues
        if len(line) >= 66:
            bf_s = line[60:66].strip()
            if bf_s:
                try:
                    bf_v = float(bf_s)
                except ValueError:
                    issues.append(f"malformed_pdb_bfactor:{label}:line{idx + 1}")
                    return issues
                if not math.isfinite(bf_v):
                    issues.append(f"nonfinite_pdb_bfactor:{label}:line{idx + 1}")
                    return issues
    return issues


def _scan_candidate_numeric_integrity(candidate: Mapping[str, Any]) -> List[str]:
    """
    Recursively scan all top-level and nested dict/list/array numeric fields of `candidate`.
    Any `NaN`, non-finite physical metric (`±Inf`), negative kinetic uncertainty (`kcat_std < 0`
    or `kcat_var < 0`), or corrupt/non-finite PDB coordinate/B-factor is recorded immediately.
    Only `+Inf` on authorized kinetic uncertainty fields (`kcat_std` / `kcat_var`) is permitted
    as infinite OOD epistemic uncertainty (`lim_{sigma -> +inf} 1 / (1 + sigma) = 0.0`).
    """
    issues: List[str] = []
    seen: set[int] = set()

    def _walk(obj: Any, path: Tuple[str, ...]) -> None:
        if obj is None or isinstance(obj, bool):
            return
        if isinstance(obj, (int, float)):
            fv = float(obj)
            path_s = ".".join(path) if path else "<root>"
            if math.isnan(fv):
                issues.append(f"nonfinite_nan:{path_s}")
                return
            if _is_authorized_kinetic_uncertainty_path(path):
                if fv < 0.0:
                    issues.append(f"invalid_negative_kinetic_uncertainty:{path_s}")
                return
            if not math.isfinite(fv):
                issues.append(f"nonfinite_inf:{path_s}")
            return
        if isinstance(obj, str):
            tok = obj.strip().lower()
            if tok in _NONFINITE_STR_TOKENS:
                if _is_authorized_kinetic_uncertainty_path(path) and tok in _POS_INF_STR_TOKENS:
                    return
                path_s = ".".join(path) if path else "<root>"
                issues.append(f"nonfinite_token:{path_s}")
            return

        oid = id(obj)
        if oid in seen:
            return
        seen.add(oid)

        if isinstance(obj, Mapping):
            for k, v in obj.items():
                ks = str(k)
                if ks == "physics_certificate":
                    continue
                if isinstance(k, (int, float)) and not isinstance(k, bool) and not math.isfinite(float(k)):
                    issues.append(f"nonfinite_key:{'.'.join(path)}")
                _walk(v, path + (ks,))
            return
        if isinstance(obj, (list, tuple, set, frozenset)):
            for idx, item in enumerate(obj):
                _walk(item, path + (f"[{idx}]",))
            return
        if hasattr(obj, "tolist") and callable(getattr(obj, "tolist")):
            try:
                _walk(obj.tolist(), path)
            except (TypeError, ValueError, RuntimeError):
                path_s = ".".join(path) if path else "<root>"
                issues.append(f"unreadable_array:{path_s}")

    _walk(candidate, ())

    pdb_text = candidate.get("pdb_text")
    if isinstance(pdb_text, str) and pdb_text.strip():
        issues.extend(_scan_pdb_lines_for_nonfinite_atoms(pdb_text.splitlines(), label="pdb_text"))

    pdb_path = candidate.get("pdb_path")
    if isinstance(pdb_path, (str, Path)) and str(pdb_path).strip():
        p = Path(pdb_path)
        if p.is_file():
            try:
                pdb_disk_text = p.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                issues.append(f"corrupt_pdb_path:{type(exc).__name__}")
            else:
                issues.extend(_scan_pdb_lines_for_nonfinite_atoms(pdb_disk_text.splitlines(), label="pdb_path"))

    return issues


def _extract_per_residue_plddt_from_pdb(pdb_path: Union[str, Path]) -> Optional[List[float]]:
    """Read per-residue CA B-factors from a UTF-8 PDB file, auto-normalizing 0-1 vs 0-100 scale."""
    p = Path(pdb_path)
    if not p.is_file():
        return None
    ca_vals: List[float] = []
    all_vals: List[float] = []
    for line in p.read_text(encoding="utf-8").splitlines():
        if not line.startswith("ATOM  ") or len(line) < 66:
            continue
        bf_str = line[60:66].strip()
        if not bf_str:
            continue
        try:
            bf = float(bf_str)
        except ValueError:
            continue
        if not math.isfinite(bf):
            return None
        all_vals.append(bf)
        if line[12:16].strip() == "CA":
            ca_vals.append(bf)
    raw = ca_vals if ca_vals else all_vals
    if not raw:
        return None
    if max(raw) <= 1.0:
        return [v * 100.0 for v in raw]
    return raw


def _extract_per_residue_plddt(candidate: Dict[str, Any]) -> Optional[List[float]]:
    """Extract normalized 0-100 per-residue pLDDT values from a candidate dict or its PDB."""
    raw = (
        candidate.get("per_residue_plddt")
        or candidate.get("plddt_per_residue")
        or (candidate.get("plddt_stats") or {}).get("per_residue_plddt")
    )
    if raw is not None and len(raw) > 0:
        vals = [float(x) for x in raw]
        if any(not math.isfinite(v) for v in vals):
            return None
        if max(vals) <= 1.0:
            vals = [v * 100.0 for v in vals]
        return vals

    pdb_path = candidate.get("pdb_path")
    if pdb_path:
        return _extract_per_residue_plddt_from_pdb(pdb_path)
    return None


def _extract_boltz_iptm(candidate: Dict[str, Any]) -> Optional[float]:
    """Extract optional Boltz-2 / AF3 interface pTM (ipTM) score clamped to [0.0, 1.0]."""
    for key in ("boltz_iptm", "iptm"):
        val = candidate.get(key)
        if val is not None:
            fval = float(val)
            if math.isfinite(fval):
                return max(0.0, min(1.0, fval))
    boltz_block = candidate.get("boltz") or candidate.get("boltz_metrics")
    if isinstance(boltz_block, dict):
        for key in ("boltz_iptm", "iptm", "complex_iptm"):
            val = boltz_block.get(key)
            if val is not None:
                fval = float(val)
                if math.isfinite(fval):
                    return max(0.0, min(1.0, fval))
    return None


def _extract_kinetic_predictions(candidate: Dict[str, Any]) -> Dict[str, Any]:
    """
    Extract optional CatPred / UniKP kinetic predictions and OOD epistemic uncertainty (`kcat_std`)
    from top-level keys or nested `kinetics` / `catpred` / `unikp` / `kinetic_predictions` blocks.
    Preserves `+Inf` uncertainty (`u(+Inf) = 0.0`), flags `NaN`/`-Inf`/negative uncertainty or
    non-finite kinetic predictions as `invalid_kinetic_input=True`, and distinguishes omitted
    uncertainty (`kcat_std is None`) from measured zero variance (`kcat_std == 0.0`).
    """
    sources: List[Dict[str, Any]] = [candidate]
    for blk_key in _KINETIC_CONTAINER_KEYS:
        blk = candidate.get(blk_key)
        if isinstance(blk, dict):
            sources.append(blk)

    invalid_kinetic_input = False

    def _first_strict_finite(keys: Tuple[str, ...], *, require_positive: bool = False) -> Optional[float]:
        nonlocal invalid_kinetic_input
        found: Optional[float] = None
        for src in sources:
            for k in keys:
                val = src.get(k)
                if val is None:
                    continue
                if isinstance(val, bool):
                    invalid_kinetic_input = True
                    continue
                try:
                    fval = float(val)
                except (TypeError, ValueError):
                    invalid_kinetic_input = True
                    continue
                if not math.isfinite(fval):
                    invalid_kinetic_input = True
                    continue
                if require_positive and fval < 0.0:
                    invalid_kinetic_input = True
                    continue
                if found is None:
                    found = fval
        return found

    def _extract_uncertainty(keys: Tuple[str, ...], *, is_variance: bool = False) -> Optional[float]:
        nonlocal invalid_kinetic_input
        found: Optional[float] = None
        saw_pos_inf = False
        for src in sources:
            for k in keys:
                val = src.get(k)
                if val is None:
                    continue
                if isinstance(val, bool):
                    invalid_kinetic_input = True
                    continue
                try:
                    fval = float(val)
                except (TypeError, ValueError):
                    invalid_kinetic_input = True
                    continue
                if math.isnan(fval) or fval < 0.0:
                    invalid_kinetic_input = True
                    continue
                if math.isinf(fval):
                    # fval >= 0.0 already checked above -> +Inf
                    saw_pos_inf = True
                    continue
                if found is None:
                    found = math.sqrt(fval) if is_variance else fval
        if saw_pos_inf:
            return math.inf
        return found

    rank_score = _first_strict_finite(
        ("kinetic_rank_score", "catpred_rank_score", "unikp_rank_score", "kcat_rank_score", "soft_rank_score")
    )
    log10_kcat = _first_strict_finite(
        ("log10_kcat", "kcat_log10", "predicted_log10_kcat", "catpred_log10_kcat", "unikp_log10_kcat")
    )
    if log10_kcat is None:
        raw_kcat = _first_strict_finite(("kcat", "predicted_kcat"), require_positive=True)
        if raw_kcat is not None and raw_kcat > 0.0:
            log10_kcat = math.log10(max(1e-6, raw_kcat))

    wt_log10_kcat = _first_strict_finite(("wt_log10_kcat", "ref_log10_kcat", "baseline_log10_kcat"))
    if wt_log10_kcat is None:
        raw_wt_kcat = _first_strict_finite(("wt_kcat", "ref_kcat"), require_positive=True)
        if raw_wt_kcat is not None and raw_wt_kcat > 0.0:
            wt_log10_kcat = math.log10(max(1e-6, raw_wt_kcat))

    kcat_std = _extract_uncertainty(_KINETIC_STD_KEYS, is_variance=False)
    kcat_var_std = _extract_uncertainty(_KINETIC_VAR_KEYS, is_variance=True)
    if kcat_std is None:
        kcat_std = kcat_var_std
    elif kcat_var_std is not None and math.isinf(kcat_var_std):
        kcat_std = math.inf

    return {
        "present": bool(rank_score is not None or log10_kcat is not None or invalid_kinetic_input),
        "rank_score": max(0.0, min(1.0, rank_score)) if rank_score is not None else None,
        "log10_kcat": log10_kcat,
        "wt_log10_kcat": wt_log10_kcat,
        "kcat_std": kcat_std,
        "kcat_std_unmeasured": kcat_std is None and not invalid_kinetic_input,
        "invalid_kinetic_input": invalid_kinetic_input,
    }


MAX_KINETIC_BONUS_CAP: float = 0.08


def compute_uncertainty_aware_kinetic_bonus(
    candidate: Dict[str, Any],
    *,
    gate0_passed: bool,
    kinetic_bonus_weight: float = 0.08,
    max_kinetic_bonus: float = MAX_KINETIC_BONUS_CAP,
) -> Dict[str, Any]:
    """
    V5 Uncertainty-Aware Kinetic Reward (CatPred / UniKP soft rank bonus with OOD variance downweighting):
      - Soft kinetic rank score `s in [0, 1]` (direct `kinetic_rank_score` or bounded sigmoid over
        `log10_kcat` relative to optional `wt_log10_kcat`).
      - Epistemic OOD variance downweighting: `u = 1 / (1 + kcat_std)` with exact limit `u(+Inf) = 0.0`
        and conservative default `DEFAULT_UNMEASURED_KCAT_STD = 1.0` (`u = 0.5`) when `kcat_std` is omitted.
      - Any `NaN`, `-Inf`, or negative `kcat_std < 0` yields `u = 0.0, kinetic_bonus = 0.0`.
      - Strictly capped bonus `<= 0.08` (`min(0.08, max_kinetic_bonus)`).
      - Strictly gated behind Gate 0 (`valid and hard_gate_passed`): whenever 3D catalytic geometry,
        acidification trap, or sequence-complexity hard gates fail, kinetic bonus is strictly `0.0`
        so noisy kinetic predictions can NEVER override 3D catalytic physics!
    """
    kinfo = _extract_kinetic_predictions(candidate)
    if not kinfo["present"]:
        return {
            "present": False,
            "kinetic_score": None,
            "log10_kcat": None,
            "kcat_std": None,
            "kcat_ood_infinite_uncertainty": False,
            "uncertainty_weight": None,
            "gate0_passed": bool(gate0_passed),
            "gated_out_by_gate0": False,
            "invalid_kinetic_input": False,
            "kinetic_bonus": 0.0,
        }

    if kinfo.get("invalid_kinetic_input"):
        return {
            "present": True,
            "kinetic_score": 0.0,
            "log10_kcat": None,
            "kcat_std": None,
            "kcat_ood_infinite_uncertainty": False,
            "uncertainty_weight": 0.0,
            "gate0_passed": False,
            "gated_out_by_gate0": True,
            "invalid_kinetic_input": True,
            "kinetic_bonus": 0.0,
        }

    if kinfo["rank_score"] is not None:
        soft_score = float(kinfo["rank_score"])
    else:
        lk = float(kinfo["log10_kcat"])
        if kinfo["wt_log10_kcat"] is not None:
            z = max(-30.0, min(30.0, 1.2 * (lk - float(kinfo["wt_log10_kcat"]))))
        else:
            z = max(-30.0, min(30.0, 0.8 * (lk - 0.5)))
        soft_score = 1.0 / (1.0 + math.exp(-z))

    raw_std = kinfo["kcat_std"]
    if raw_std is None:
        k_std = DEFAULT_UNMEASURED_KCAT_STD
    else:
        k_std = float(raw_std)

    if math.isnan(k_std) or k_std < 0.0:
        u_weight = 0.0
    elif math.isinf(k_std):
        u_weight = 0.0
    else:
        u_weight = 1.0 / (1.0 + k_std)

    is_ood_inf = bool(math.isinf(k_std) and k_std > 0.0)
    k_std_out: Optional[float] = None if is_ood_inf else (round(k_std, 4) if math.isfinite(k_std) else None)
    cap = min(MAX_KINETIC_BONUS_CAP, max(0.0, float(max_kinetic_bonus)))
    eff_w = min(cap, max(0.0, float(kinetic_bonus_weight)))

    if not gate0_passed:
        return {
            "present": True,
            "kinetic_score": round(soft_score, 4),
            "log10_kcat": round(float(kinfo["log10_kcat"]), 4) if kinfo["log10_kcat"] is not None else None,
            "kcat_std": k_std_out,
            "kcat_ood_infinite_uncertainty": is_ood_inf,
            "uncertainty_weight": round(u_weight, 4),
            "gate0_passed": False,
            "gated_out_by_gate0": True,
            "invalid_kinetic_input": False,
            "kinetic_bonus": 0.0,
        }

    bonus = min(cap, eff_w * soft_score * u_weight)
    return {
        "present": True,
        "kinetic_score": round(soft_score, 4),
        "log10_kcat": round(float(kinfo["log10_kcat"]), 4) if kinfo["log10_kcat"] is not None else None,
        "kcat_std": k_std_out,
        "kcat_ood_infinite_uncertainty": is_ood_inf,
        "uncertainty_weight": round(u_weight, 4),
        "gate0_passed": True,
        "gated_out_by_gate0": False,
        "invalid_kinetic_input": False,
        "kinetic_bonus": round(bonus, 6),
    }


def _extract_affinity_probability(candidate: Dict[str, Any]) -> Optional[float]:
    """Extract optional Boltz-2 binary binding affinity probability if present."""
    for key in (
        "affinity_probability_binary",
        "boltz_affinity_probability_binary",
        "boltz_affinity_prob",
        "binding_probability",
    ):
        val = candidate.get(key)
        if val is not None and not isinstance(val, bool):
            fval = float(val)
            return max(0.0, min(1.0, fval)) if math.isfinite(fval) else None
    for block_key in ("boltz", "boltz_metrics", "affinity", "boltz_affinity"):
        block = candidate.get(block_key)
        if isinstance(block, dict):
            for key in ("affinity_probability_binary", "binding_probability", "prob"):
                val = block.get(key)
                if val is not None and not isinstance(val, bool):
                    fval = float(val)
                    return max(0.0, min(1.0, fval)) if math.isfinite(fval) else None
    return None


def _extract_apbs_groove_score(candidate: Dict[str, Any]) -> Optional[float]:
    """Extract optional PDB2PQR/APBS DNA-binding groove electrostatic complementarity score."""
    for key in (
        "apbs_groove_score",
        "electrostatic_complementarity_score",
        "electrostatic_groove_score",
        "positive_groove_score",
    ):
        val = candidate.get(key)
        if val is not None and not isinstance(val, bool):
            fval = float(val)
            return max(0.0, min(1.0, fval)) if math.isfinite(fval) else None
    for block_key in ("apbs_electrostatics", "apbs", "apbs_metrics", "electrostatics"):
        block = candidate.get(block_key)
        if isinstance(block, dict):
            for key in (
                "electrostatic_complementarity_score",
                "apbs_groove_score",
                "groove_score",
                "positive_groove_score",
            ):
                val = block.get(key)
                if val is not None and not isinstance(val, bool):
                    fval = float(val)
                    return max(0.0, min(1.0, fval)) if math.isfinite(fval) else None
    return None


def _extract_whole_surface_acidification_trap(candidate: Dict[str, Any]) -> bool:
    """Detect whether a candidate triggered the halophilic whole-surface acidification trap."""
    if candidate.get("whole_surface_acidification_trap") is True:
        return True
    for block_key in ("apbs_electrostatics", "apbs", "apbs_metrics", "electrostatics"):
        block = candidate.get(block_key)
        if isinstance(block, dict) and block.get("whole_surface_acidification_trap") is True:
            return True
    return False


def _extract_3d_geometry_info(candidate: Dict[str, Any]) -> Dict[str, Any]:
    """
    Extract 3D catalytic-pocket geometry diagnostics (`cb_geometry_passed`, `geometry_passed`,
    and continuous `compactness_score` in [0, 1]) while remaining 100% compatible with
    simplified candidate dicts that omit `geometry_3d` / `active_site_3d_geometry`.
    """
    top_cb = candidate.get("cb_geometry_passed")
    top_geom = candidate.get("geometry_passed")

    geom_block: Optional[Dict[str, Any]] = None
    for key in ("geometry_3d", "active_site_3d_geometry"):
        blk = candidate.get(key)
        if isinstance(blk, dict):
            geom_block = blk
            break
    if geom_block is None and isinstance(candidate.get("catalytic_features"), dict):
        cf = candidate["catalytic_features"]
        for key in ("geometry_3d", "active_site_3d_geometry"):
            blk = cf.get(key)
            if isinstance(blk, dict):
                geom_block = blk
                break

    if geom_block is None and top_cb is None and top_geom is None:
        return {
            "evaluated": False,
            "cb_geometry_passed": None,
            "geometry_passed": None,
            "explicit_failed": False,
            "compactness_score": None,
        }

    cb_passed = top_cb if top_cb is not None else (geom_block.get("cb_geometry_passed") if geom_block else None)
    geom_passed = top_geom if top_geom is not None else (geom_block.get("geometry_passed") if geom_block else None)

    block_eval = geom_block.get("evaluated") if geom_block is not None else None
    evaluated = bool(
        block_eval is True
        or (
            block_eval is not False
            and (
                cb_passed is not None
                or geom_passed is not None
                or (
                    geom_block is not None
                    and (
                        geom_block.get("mean_cb_distance_angstrom") is not None
                        or geom_block.get("max_cb_distance_angstrom") is not None
                        or geom_block.get("mean_ca_distance_angstrom") is not None
                        or geom_block.get("max_ca_distance_angstrom") is not None
                    )
                )
            )
        )
    )

    if not evaluated:
        return {
            "evaluated": False,
            "cb_geometry_passed": cb_passed,
            "geometry_passed": geom_passed,
            "explicit_failed": False,
            "compactness_score": None,
        }

    explicit_failed = bool(cb_passed is False or geom_passed is False)
    if explicit_failed:
        return {
            "evaluated": True,
            "cb_geometry_passed": cb_passed,
            "geometry_passed": geom_passed,
            "explicit_failed": True,
            "compactness_score": 0.0,
        }

    compactness: Optional[float] = None
    if geom_block is not None:
        d_cb = (
            geom_block.get("mean_cb_distance_angstrom")
            if geom_block.get("mean_cb_distance_angstrom") is not None
            else geom_block.get("max_cb_distance_angstrom")
        )
        d_ca = (
            geom_block.get("mean_ca_distance_angstrom")
            if geom_block.get("mean_ca_distance_angstrom") is not None
            else geom_block.get("max_ca_distance_angstrom")
        )
        for _dk in (
            "mean_cb_distance_angstrom",
            "max_cb_distance_angstrom",
            "mean_ca_distance_angstrom",
            "max_ca_distance_angstrom",
            "cb_fraction_within_threshold",
            "fraction_within_threshold",
        ):
            _dv = geom_block.get(_dk)
            if _dv is not None and (isinstance(_dv, bool) or not math.isfinite(float(_dv))):
                return {
                    "evaluated": True,
                    "cb_geometry_passed": False,
                    "geometry_passed": False,
                    "explicit_failed": True,
                    "compactness_score": 0.0,
                }
        conv_ok = geom_block.get("sidechain_orientation_convergent") is not False
        conv_mult = 1.0 if conv_ok else 0.5
        if d_cb is not None:
            d_cb_f = float(d_cb)
            tight = max(0.0, min(1.0, (11.5 - d_cb_f) / 7.5)) if math.isfinite(d_cb_f) else 0.0
            frac = geom_block.get("cb_fraction_within_threshold")
            if frac is None:
                frac = geom_block.get("fraction_within_threshold")
            frac_raw = float(frac) if frac is not None else 1.0
            frac_f = max(0.0, min(1.0, frac_raw)) if math.isfinite(frac_raw) else 0.0
            compactness = round((0.65 * tight + 0.35 * frac_f) * conv_mult, 4) if math.isfinite(d_cb_f) else 0.0
        elif d_ca is not None:
            d_ca_f = float(d_ca)
            tight = max(0.0, min(1.0, (16.0 - d_ca_f) / 10.5)) if math.isfinite(d_ca_f) else 0.0
            frac = geom_block.get("fraction_within_threshold")
            frac_raw = float(frac) if frac is not None else 1.0
            frac_f = max(0.0, min(1.0, frac_raw)) if math.isfinite(frac_raw) else 0.0
            compactness = round((0.65 * tight + 0.35 * frac_f) * conv_mult, 4) if math.isfinite(d_ca_f) else 0.0

    if compactness is None and (cb_passed is True or geom_passed is True):
        compactness = 0.85

    return {
        "evaluated": True,
        "cb_geometry_passed": cb_passed,
        "geometry_passed": geom_passed,
        "explicit_failed": False,
        "compactness_score": compactness,
    }


def _extract_candidate_clean_sequence(candidate: Dict[str, Any]) -> str:
    """Extract canonical 1-letter protein sequence from `sequence` or `<seq>` / `<aa_X>` generation."""
    raw_seq = str(candidate.get("sequence") or "").strip()
    if raw_seq:
        if "<aa_" in raw_seq or "<seq>" in raw_seq.lower():
            raw_seq = decode_aa_sequence(raw_seq)
        return _AA_ONLY_RE.sub("", raw_seq.upper())

    for key in ("raw_generation", "raw_output"):
        txt = candidate.get(key)
        if isinstance(txt, str) and ("<seq>" in txt.lower() or "<aa_" in txt):
            return _AA_ONLY_RE.sub("", decode_aa_sequence(txt).upper())
    return ""


def assess_sequence_complexity(
    sequence: str,
    *,
    min_shannon_entropy_bits: float = 3.0,
    max_single_aa_fraction: float = 0.30,
    max_homopolymer_repeat: int = 7,
) -> Dict[str, Any]:
    """
    Evaluate amino-acid compositional complexity to block degenerate ESMFold/Boltz reward-hacking
    decoys (such as poly-Alanine alpha-helices, low-entropy repeats, or homopolymer runs).
    """
    clean = _AA_ONLY_RE.sub("", (sequence or "").upper())
    n = len(clean)
    if n == 0:
        return {
            "evaluated": False,
            "length": 0,
            "shannon_entropy_bits": None,
            "dominant_aa": None,
            "max_aa_fraction": None,
            "max_homopolymer_run": 0,
            "passed": True,
            "failures": [],
        }

    counts = collections.Counter(clean)
    entropy = -sum((cnt / n) * math.log2(cnt / n) for cnt in counts.values() if cnt > 0)
    dom_aa, dom_cnt = max(counts.items(), key=lambda kv: (kv[1], kv[0]))
    max_frac = dom_cnt / float(n)

    max_run = 1
    cur_run = 1
    for i in range(1, n):
        if clean[i] == clean[i - 1]:
            cur_run += 1
            if cur_run > max_run:
                max_run = cur_run
        else:
            cur_run = 1

    failures: List[str] = []
    if (not math.isfinite(entropy)) or entropy < float(min_shannon_entropy_bits):
        failures.append("low_shannon_entropy")
    if (not math.isfinite(max_frac)) or max_frac > float(max_single_aa_fraction):
        failures.append("excessive_single_aa_fraction")
    if max_run >= int(max_homopolymer_repeat):
        failures.append("homopolymer_repeat_run")

    return {
        "evaluated": True,
        "length": n,
        "shannon_entropy_bits": round(entropy, 4),
        "dominant_aa": dom_aa,
        "max_aa_fraction": round(max_frac, 4),
        "max_homopolymer_run": int(max_run),
        "passed": len(failures) == 0,
        "failures": failures,
    }


def _collect_cofactor_tokens_from_value(val: Any) -> List[str]:
    if val is None:
        return []
    if isinstance(val, dict):
        return [str(k).strip().upper() for k, v in val.items() if v]
    if isinstance(val, (list, tuple, set)):
        out: List[str] = []
        for item in val:
            out.extend(_collect_cofactor_tokens_from_value(item))
        return out
    s = str(val).strip().upper()
    if not s:
        return []
    return [tok.strip("[](){} ") for tok in re.split(r"[,;|/\s]+", s) if tok.strip("[](){} ")]


def _resolve_organic_affinity_eligibility(candidate: Dict[str, Any]) -> Tuple[bool, str]:
    """
    Enforce Boltz-2 physical domain boundary for `affinity_probability_binary`:
      - ONLY eligible as a mild auxiliary reward when the candidate binds a genuine organic
        small-molecule cofactor WITHOUT divalent-metal (Mg2+/Mn2+) direct coordination blindness
        (e.g., SAM/AdoMet in DNA methyltransferases, NAD+ in NAD-dependent ligases, FAD in
        photolyases, or an explicit metal-free organic ligand).
      - Pure DNA-binding / divalent-metal-only enzyme families (nucleases, base-excision
        glycosylases, Cas9/recombinases) and Mg2+-chelated nucleotide complexes (Mg2+-ATP)
        return `(False, reason)` and NEVER lose points when `affinity_probability_binary` is absent!
    """
    if candidate.get("has_metal_free_organic_cofactor") is True:
        return True, "explicit_metal_free_organic_cofactor"
    if (
        candidate.get("has_metal_free_organic_cofactor") is False
        or candidate.get("divalent_metal_coordination_risk") is True
    ):
        return False, "explicit_divalent_metal_blindness_guard"

    ligand_tokens: List[str] = []
    for key in ("organic_cofactors", "ligands", "cofactors", "cofactor"):
        ligand_tokens.extend(_collect_cofactor_tokens_from_value(candidate.get(key)))

    ion_tokens: List[str] = []
    ion_tokens.extend(_collect_cofactor_tokens_from_value(candidate.get("ions")))

    # Inspect `<site>` Cofactors / bracketed `[LIG]` annotations
    ann_sources = [
        str(candidate.get("site_annotation") or ""),
        str(candidate.get("raw_generation") or ""),
        str(candidate.get("raw_output") or ""),
    ]
    ann_blob = " | ".join(x for x in ann_sources if x)
    for m_cof in re.finditer(r"Cofactors?\s*:\s*([^|\n<]+)", ann_blob, re.IGNORECASE):
        ligand_tokens.extend(_collect_cofactor_tokens_from_value(m_cof.group(1)))
    for m_br in re.finditer(r"\[([A-Za-z0-9\+\-]+)\]", ann_blob):
        ligand_tokens.append(m_br.group(1).strip().upper())

    all_tokens = {t.upper() for t in (ligand_tokens + ion_tokens) if t}
    compact_tokens = {re.sub(r"[\s_\-()+]+", "", t) for t in all_tokens}

    # 1) Direct metal-independent organic small-molecule cofactor (SAM/AdoMet, SAH, NAD+, FAD)
    if (all_tokens & METAL_INDEPENDENT_ORGANIC_COFACTORS) or (compact_tokens & METAL_INDEPENDENT_ORGANIC_COFACTORS):
        return True, "metal_independent_organic_cofactor"

    fam_id = str(candidate.get("family_id") or "").strip().lower()
    if fam_id == "dna_methyltransferases" and not (all_tokens & DIVALENT_BRIDGED_NUCLEOTIDE_COFACTORS):
        if "ADOMET" in ann_blob.upper() or "SAM" in ann_blob.upper() or not ligand_tokens:
            return True, "methyltransferase_sam_cofactor"

    # Check if any explicit custom organic small molecule (not ion, not SF4, not nucleotide) was passed in `organic_cofactors` or `ligands`
    explicit_ligs = set(
        _collect_cofactor_tokens_from_value(candidate.get("organic_cofactors"))
        + _collect_cofactor_tokens_from_value(candidate.get("ligands"))
    )
    custom_organic = {
        t
        for t in explicit_ligs
        if t
        and t not in NON_ORGANIC_PROSTHETIC_OR_ION_CODES
        and re.sub(r"[\s_\-()+]+", "", t) not in NON_ORGANIC_PROSTHETIC_OR_ION_CODES
        and t not in DIVALENT_BRIDGED_NUCLEOTIDE_COFACTORS
        and re.sub(r"[\s_\-()+]+", "", t) not in DIVALENT_BRIDGED_NUCLEOTIDE_COFACTORS
        and re.sub(r"[\d\+\-]+", "", t) not in DIVALENT_METAL_CODES
    }
    has_divalent = bool(
        (all_tokens & DIVALENT_METAL_CODES)
        or any(re.sub(r"[\d\+\-]+", "", t) in {"MG", "MN", "CA", "ZN", "FE", "CO", "NI", "CU", "CD"} for t in all_tokens)
    )
    if custom_organic and not candidate.get("divalent_metal_coordination_risk"):
        return True, "custom_organic_small_molecule_cofactor"

    # 2) Nucleotide polyphosphates (ATP/ADP/GTP/TTP): guard against Mg2+/Mn2+ coordination blindness!
    has_nucleotide = bool(
        (all_tokens & DIVALENT_BRIDGED_NUCLEOTIDE_COFACTORS)
        or (compact_tokens & DIVALENT_BRIDGED_NUCLEOTIDE_COFACTORS)
    )
    if has_nucleotide:
        explicit_empty_ions = (
            "ions" in candidate
            and candidate["ions"] is not None
            and len(_collect_cofactor_tokens_from_value(candidate["ions"])) == 0
        )
        if has_divalent or (not explicit_empty_ions and fam_id in _FAMILIES_WITH_DEFAULT_DIVALENT_METAL) or not explicit_empty_ions:
            return False, "nucleotide_cofactor_with_divalent_metal_coordination_blindness"
        return True, "explicit_metal_free_nucleotide_ligand"

    return False, "no_organic_small_molecule_cofactor"


def score_soluble_mpnn_compatibility(
    sequence: str,
    pdb_path: Optional[Union[str, Path]] = None,
    *,
    explicit_nll: Optional[float] = None,
) -> Dict[str, Any]:
    """
    Term 2 Anti-Hallucination Backbone-Sequence Compatibility (SolubleMPNN / LigandMPNN):
    Penalizes hollow poly-Alanine / low-packing helix decoys and inside-out hydrophobic-surface folds.
    Uses explicit `solublempnn_nll` / `mpnn_nll` when provided; when `pdb_path` exists on disk,
    invokes `solublempnn` CLI (`--score_only 1`) if installed or computes 3D Cbeta/Calpha burial
    vs solvent-exposure polarity partitioning directly from PDB coordinates.
    """
    import shutil
    import subprocess
    import tempfile

    seq = _AA_ONLY_RE.sub("", (sequence or "").upper())
    if explicit_nll is not None:
        if isinstance(explicit_nll, bool):
            return {
                "evaluated": True,
                "backend": "invalid_nonfinite_mpnn_nll",
                "mpnn_nll": None,
                "score": 0.0,
                "nonfinite_input": True,
            }
        try:
            nll_raw = float(explicit_nll)
        except (TypeError, ValueError):
            nll_raw = math.nan
        if not math.isfinite(nll_raw):
            return {
                "evaluated": True,
                "backend": "invalid_nonfinite_mpnn_nll",
                "mpnn_nll": None,
                "score": 0.0,
                "nonfinite_input": True,
            }
        nll = max(0.2, nll_raw)
        score = max(0.0, min(1.0, (2.8 - nll) / 1.9))
        return {"evaluated": True, "backend": "explicit_mpnn_nll", "mpnn_nll": round(nll, 4), "score": round(score, 4)}
    if not seq:
        return {"evaluated": False, "backend": "empty", "mpnn_nll": None, "score": 0.0}

    n = len(seq)
    counts = {aa: seq.count(aa) for aa in "ACDEFGHIKLMNPQRSTVWY"}
    ala_frac = counts["A"] / float(n)
    hydro_set = frozenset("VILFWMY")
    polar_set = frozenset("DEKRHNQST")
    hydro_branched = (counts["V"] + counts["I"] + counts["L"] + counts["F"] + counts["W"] + counts["M"]) / float(n)
    polar_charged = sum(counts[a] for a in "DEKRHNQST") / float(n)

    cli_error_reason: Optional[str] = None
    pdb_parse_error: Optional[str] = None
    pdb_file = Path(pdb_path) if pdb_path else None
    if pdb_file is not None and pdb_file.is_file():
        sol_bin = shutil.which("solublempnn")
        if sol_bin:
            try:
                with tempfile.TemporaryDirectory(prefix="glzym_solmpnn_") as td:
                    proc = subprocess.run(
                        [sol_bin, "--pdb_path", str(pdb_file), "--score_only", "1", "--out_folder", td],
                        capture_output=True,
                        text=True,
                        timeout=60,
                        check=False,
                    )
                    m_nll = re.search(r"(?:score|nll)\s*[=:]\s*([0-9]+(?:\.[0-9]+)?)", proc.stdout, re.IGNORECASE)
                    if proc.returncode == 0 and m_nll:
                        cli_nll = max(0.2, float(m_nll.group(1)))
                        cli_sc = max(0.0, min(1.0, (2.8 - cli_nll) / 1.9))
                        return {
                            "evaluated": True,
                            "backend": "solublempnn_cli",
                            "pdb_evaluated": True,
                            "mpnn_nll": round(cli_nll, 4),
                            "alanine_fraction": round(ala_frac, 4),
                            "branched_core_fraction": round(hydro_branched, 4),
                            "score": round(cli_sc, 4),
                        }
                    cli_error_reason = (
                        f"solublempnn_cli_exit_{proc.returncode}: {(proc.stderr or proc.stdout or '').strip()[:160]}"
                    )
            except (subprocess.SubprocessError, OSError, ValueError) as exc:
                cli_error_reason = f"{type(exc).__name__}: {exc}"

        seen_res: Dict[Tuple[str, str, str], Tuple[str, Tuple[float, float, float]]] = {}
        aa3_map = {
            "ALA": "A", "CYS": "C", "ASP": "D", "GLU": "E", "PHE": "F",
            "GLY": "G", "HIS": "H", "ILE": "I", "LYS": "K", "LEU": "L",
            "MET": "M", "ASN": "N", "PRO": "P", "GLN": "Q", "ARG": "R",
            "SER": "S", "THR": "T", "VAL": "V", "TRP": "W", "TYR": "Y",
        }
        try:
            for ln in pdb_file.read_text(encoding="utf-8").splitlines():
                if ln.startswith("ENDMDL"):
                    break
                if not ln.startswith("ATOM  ") or len(ln) < 54:
                    continue
                aname = ln[12:16].strip()
                if aname not in ("CB", "CA"):
                    continue
                if ln[16:17] not in (" ", "A", "1"):
                    continue
                aa1 = aa3_map.get(ln[17:20].strip().upper())
                if not aa1:
                    continue
                rkey = (ln[21:22], ln[22:26], ln[26:27])
                xyz = (float(ln[30:38]), float(ln[38:46]), float(ln[46:54]))
                if not all(math.isfinite(coord) for coord in xyz):
                    return {
                        "evaluated": True,
                        "backend": "invalid_nonfinite_pdb_coordinates",
                        "pdb_evaluated": False,
                        "mpnn_nll": None,
                        "score": 0.0,
                        "nonfinite_input": True,
                        "pdb_parse_error": "Non-finite atom coordinates in PDB",
                    }
                if rkey not in seen_res or aname == "CB":
                    seen_res[rkey] = (aa1, xyz)
        except (OSError, ValueError) as exc:
            pdb_parse_error = f"{type(exc).__name__}: {exc}"
            seen_res = {}

        res_coords = list(seen_res.values())
        if len(res_coords) >= 12:
            import numpy as _np

            pts = _np.asarray([c[1] for c in res_coords], dtype=_np.float64)
            aas = [c[0] for c in res_coords]
            dmat = _np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=-1)
            neighbors_10a = _np.sum((dmat > 1e-3) & (dmat <= 10.0), axis=1)
            q_buried = float(_np.percentile(neighbors_10a, 65))
            q_surface = float(_np.percentile(neighbors_10a, 35))
            buried_idx = [i for i, cnt in enumerate(neighbors_10a) if cnt >= max(q_buried, 1.0)]
            surf_idx = [i for i, cnt in enumerate(neighbors_10a) if cnt <= q_surface]
            buried_hydro = sum(1 for i in buried_idx if aas[i] in hydro_set) / float(max(1, len(buried_idx)))
            surface_polar = sum(1 for i in surf_idx if aas[i] in polar_set) / float(max(1, len(surf_idx)))
            ala_pen = max(0.0, (ala_frac - 0.16) / 0.22)
            core_pack = min(1.0, (0.55 * hydro_branched / 0.22) + 0.45 * min(1.0, buried_hydro / 0.35))
            sol_bal = 0.50 * max(0.0, 1.0 - abs(polar_charged - 0.46) / 0.30) + 0.50 * min(1.0, surface_polar / 0.48)
            score_3d = max(0.0, min(1.0, (0.48 * core_pack + 0.37 * sol_bal + 0.15) * (1.0 - 0.75 * min(1.0, ala_pen))))
            est_nll_3d = round(2.8 - 1.9 * score_3d, 4)
            res_3d: Dict[str, Any] = {
                "evaluated": True,
                "backend": "solublempnn_3d_burial_proxy",
                "is_heuristic_proxy": True,
                "pdb_evaluated": True,
                "mpnn_nll": None,
                "proxy_estimated_nll": est_nll_3d,
                "alanine_fraction": round(ala_frac, 4),
                "branched_core_fraction": round(hydro_branched, 4),
                "buried_hydrophobic_fraction": round(buried_hydro, 4),
                "surface_polar_fraction": round(surface_polar, 4),
                "score": round(score_3d, 4),
            }
            if cli_error_reason is not None:
                res_3d["solublempnn_cli_error"] = cli_error_reason
            return res_3d

    ala_pen = max(0.0, (ala_frac - 0.16) / 0.22)
    core_pack = min(1.0, hydro_branched / 0.22)
    sol_bal = max(0.0, 1.0 - abs(polar_charged - 0.46) / 0.30)
    proxy_score = max(0.0, min(1.0, (0.45 * core_pack + 0.35 * sol_bal + 0.20) * (1.0 - 0.75 * min(1.0, ala_pen))))
    est_nll = round(2.8 - 1.9 * proxy_score, 4)
    res_1d: Dict[str, Any] = {
        "evaluated": True,
        "backend": "solublempnn_biophysical_proxy",
        "is_heuristic_proxy": True,
        "pdb_evaluated": False,
        "mpnn_nll": None,
        "proxy_estimated_nll": est_nll,
        "alanine_fraction": round(ala_frac, 4),
        "branched_core_fraction": round(hydro_branched, 4),
        "score": round(proxy_score, 4),
    }
    if cli_error_reason is not None:
        res_1d["solublempnn_cli_error"] = cli_error_reason
    if pdb_parse_error is not None:
        res_1d["pdb_parse_error"] = pdb_parse_error
    return res_1d


def score_thermompnn_stability(
    candidate: Mapping[str, Any],
    *,
    explicit_ddg: Optional[float] = None,
) -> Dict[str, Any]:
    """
    Term 3 Rapid Thermodynamic Folding Stability (ThermoMPNN / ThermoMPNN-D):
    Maps folding `ddG` (`kcal/mol`, negative = stabilizing) onto a bounded `[0.0, 1.0]` reward
    centered at `0.5` (`ddG = 0.0`), reaching `~0.88` at `ddG = -2.0 kcal/mol` and `< 0.15` on
    destabilizing `ddG >= +1.8 kcal/mol`.
    """
    raw_ddg: Optional[float] = None
    nonfinite_ddg = False
    if explicit_ddg is not None:
        try:
            fv = float(explicit_ddg)
        except (TypeError, ValueError):
            fv = math.nan
        if math.isfinite(fv):
            raw_ddg = fv
        else:
            nonfinite_ddg = True
    else:
        for k in ("thermompnn_ddg", "thermompnn_ddg_kcal_mol", "ddg_kcal_mol", "folding_ddg"):
            v = candidate.get(k)
            if v is not None and not isinstance(v, bool):
                try:
                    fv = float(v)
                except (TypeError, ValueError):
                    nonfinite_ddg = True
                    continue
                if math.isfinite(fv):
                    raw_ddg = fv
                    break
                nonfinite_ddg = True
    if nonfinite_ddg and raw_ddg is None:
        return {"evaluated": True, "ddg_kcal_mol": None, "score": 0.0, "nonfinite_ddg": True}
    if raw_ddg is None:
        return {"evaluated": False, "ddg_kcal_mol": None, "score": None}
    z = max(-20.0, min(20.0, -1.0 * float(raw_ddg)))
    sc = 1.0 / (1.0 + math.exp(-z))
    return {"evaluated": True, "ddg_kcal_mol": round(float(raw_ddg), 4), "score": round(sc, 4)}


def compute_multiphysics_rlvr_reward(candidate: Dict[str, Any]) -> Dict[str, Any]:
    """
    5-Term Anti-Reward-Hacking Multi-Physics RLVR Stack (v6.2 SOTA Upgrade):
      - Gate 0 (Multiplicative Hard Gate): 3D Cbeta catalytic geometry + anti-acidification + complexity + Ala-decoy check
      - Term 1 (0.25): Monomeric ESMFold (`0.7 * plddt/100 + 0.3 * ptm`)
      - Term 2 (0.20): SolubleMPNN / LigandMPNN inverse-folding compatibility (`score_soluble_mpnn_compatibility`)
      - Term 3 (0.20): ThermoMPNN-D folding stability (`score_thermompnn_stability`, neutral 0.5 fallback if unmeasured)
      - Term 4 (0.20): Protenix-v2 / Boltz-2 holo metal-DNA co-folding (`protenix_iptm` / `boltz_iptm` + `< 4.5 A` gate)
      - Term 5 (0.15): APBS DNA-groove electrostatics + uncertainty-downweighted CatPred kinetic rank
    """
    base_diag = compute_designability_reward(candidate)
    seq = _extract_candidate_clean_sequence(candidate)
    pre_sol = candidate.get("soluble_mpnn")
    if (
        isinstance(pre_sol, Mapping)
        and pre_sol.get("evaluated") is True
        and pre_sol.get("score") is not None
        and not isinstance(pre_sol.get("score"), bool)
        and math.isfinite(float(pre_sol["score"]))
    ):
        sol = dict(pre_sol)
        sol["score"] = max(0.0, min(1.0, float(sol["score"])))
    else:
        sol = score_soluble_mpnn_compatibility(
            seq,
            pdb_path=candidate.get("pdb_path"),
            explicit_nll=candidate.get("solublempnn_nll") if candidate.get("solublempnn_nll") is not None else candidate.get("mpnn_nll"),
        )
    thermo = score_thermompnn_stability(candidate)

    t1_eval = bool(
        candidate.get("plddt") is not None
        or candidate.get("ptm") is not None
        or candidate.get("per_residue_plddt") is not None
        or candidate.get("pdb_path") is not None
        or float(base_diag.get("plddt", 0.0)) > 0.0
        or float(base_diag.get("ptm", 0.0)) > 0.0
    )
    t1_esmfold: Optional[float] = (
        0.70 * (float(base_diag["plddt"]) / 100.0) + 0.30 * float(base_diag["ptm"])
        if t1_eval
        else None
    )
    t2_eval = bool(seq)
    t2_soluble: Optional[float] = float(sol["score"]) if t2_eval else None
    t3_eval = bool(thermo.get("evaluated")) and (thermo.get("score") is not None)
    t3_thermo: Optional[float] = float(thermo["score"]) if t3_eval else None

    p_iptm = candidate.get("protenix_iptm")
    b_iptm = base_diag.get("boltz_iptm")
    holo_nonfinite = False
    holo_vals: List[float] = []
    for _hx in (p_iptm, b_iptm):
        if _hx is not None:
            _hf = float(_hx)
            if math.isfinite(_hf):
                holo_vals.append(max(0.0, min(1.0, _hf)))
            else:
                holo_nonfinite = True
    t4_eval = len(holo_vals) > 0
    t4_holo: Optional[float] = (sum(holo_vals) / len(holo_vals)) if t4_eval else (0.0 if holo_nonfinite else None)
    scissile_d = candidate.get("scissile_bond_distance_angstrom")
    metal_d = candidate.get("metal_to_dna_distance_angstrom")
    rlvr_gate0_passed = True
    if scissile_d is not None:
        if (not math.isfinite(float(scissile_d))) or float(scissile_d) < 0.0 or float(scissile_d) > 4.5:
            rlvr_gate0_passed = False
    if metal_d is not None:
        if (not math.isfinite(float(metal_d))) or float(metal_d) < 0.0 or float(metal_d) > 4.5:
            rlvr_gate0_passed = False
    nonfinite_detected = bool(
        base_diag.get("nonfinite_metric_detected")
        or holo_nonfinite
        or bool(thermo.get("nonfinite_ddg"))
        or bool(sol.get("nonfinite_input"))
    )
    if nonfinite_detected:
        rlvr_gate0_passed = False
    holo_dist_failed = not rlvr_gate0_passed

    apbs_s = base_diag.get("apbs_groove_score")
    apbs_eval = apbs_s is not None
    kin_eval = bool(_extract_kinetic_predictions(candidate)["present"])
    kin_comp = min(1.0, float(base_diag.get("kinetic_bonus", 0.0)) / MAX_KINETIC_BONUS_CAP)
    if apbs_eval and kin_eval:
        t5_elec_kin: Optional[float] = 0.70 * float(apbs_s) + 0.30 * kin_comp
        t5_nom_w = 0.15
    elif apbs_eval:
        t5_elec_kin = float(apbs_s)
        t5_nom_w = 0.105
    elif kin_eval:
        t5_elec_kin = kin_comp
        t5_nom_w = 0.045
    else:
        t5_elec_kin = None
        t5_nom_w = 0.0

    # Strictly renormalize weights over ACTUALLY evaluated physical terms — never re-injecting
    # monomeric pLDDT into unmeasured ThermoMPNN or 1D motif regex into unmeasured holo/APBS terms.
    nominal_pairs: List[Tuple[str, Optional[float], float]] = [
        ("t1_esmfold", t1_esmfold, 0.25),
        ("t2_soluble_mpnn", t2_soluble, 0.20),
        ("t3_thermompnn", t3_thermo, 0.20),
        ("t4_holo_cofold", t4_holo, 0.20),
        ("t5_apbs_kinetics", t5_elec_kin, t5_nom_w),
    ]
    active_terms = [(k, float(val), w) for k, val, w in nominal_pairs if val is not None and w > 0.0]
    total_active_w = sum(w for _, _, w in active_terms)
    if total_active_w > 0.0:
        effective_weights = {k: w / total_active_w for k, _, w in active_terms}
        raw_five = sum(effective_weights[k] * val for k, val, _ in active_terms)
    else:
        effective_weights = {}
        raw_five = float(base_diag["reward"])

    _ala_f = float(sol.get("alanine_fraction", 0.0))
    _br_f = float(sol.get("branched_core_fraction", 1.0))
    ala_decoy = (not math.isfinite(_ala_f)) or (not math.isfinite(_br_f)) or (_ala_f > 0.28 and _br_f < 0.12)
    gate0_ok = bool(
        not nonfinite_detected
        and rlvr_gate0_passed
        and base_diag["valid"]
        and base_diag["hard_gate_passed"]
        and not holo_dist_failed
        and not ala_decoy
        and math.isfinite(raw_five)
    )

    if nonfinite_detected or not base_diag["valid"] or not math.isfinite(raw_five):
        final_r = 0.0
    else:
        final_r = raw_five if gate0_ok else raw_five * 0.15
    return {
        **base_diag,
        "nonfinite_metric_detected": nonfinite_detected,
        "hard_gate_passed": False if nonfinite_detected else base_diag["hard_gate_passed"],
        "reward": 0.0 if nonfinite_detected else base_diag["reward"],
        "rlvr_reward": round(final_r, 6),
        "rlvr_gate0_passed": gate0_ok,
        "evaluated_rlvr_terms": [k for k, _, _ in active_terms],
        "effective_rlvr_weights": {k: round(w, 6) for k, w in effective_weights.items()},
        "rlvr_terms": {
            "t1_esmfold": round(t1_esmfold, 4) if t1_esmfold is not None else None,
            "t2_soluble_mpnn": round(t2_soluble, 4) if t2_soluble is not None else None,
            "t3_thermompnn": round(t3_thermo, 4) if t3_thermo is not None else None,
            "t4_holo_cofold": round(t4_holo, 4) if t4_holo is not None else None,
            "t5_apbs_kinetics": round(t5_elec_kin, 4) if t5_elec_kin is not None else None,
        },
        "soluble_mpnn": sol,
        "thermompnn": thermo,
    }


def compute_designability_reward(
    candidate: Dict[str, Any],
    *,
    boltz_iptm_bonus_weight: float = 0.15,
    apbs_groove_bonus_weight: float = 0.10,
    geometry_bonus_weight: float = 0.10,
    affinity_bonus_weight: float = 0.05,
    kinetic_bonus_weight: float = 0.08,
    max_kinetic_bonus: float = MAX_KINETIC_BONUS_CAP,
    hard_gate_penalty_factor: float = 0.15,
    min_shannon_entropy_bits: float = 3.0,
    max_single_aa_fraction: float = 0.30,
    max_homopolymer_repeat: int = 7,
    low_conf_threshold: float = 70.0,
    high_conf_threshold: float = 80.0,
) -> Dict[str, Any]:
    """
    Compute composite Stage 3 multi-physics designability reward, anti-reward-hacking
    hard gates, V5 uncertainty-aware kinetic bonus, and ResiDPO per-residue confidence diagnostics.

    Multi-physics fusion formula:
      base_reward     = 0.50 * (plddt / 100.0) + 0.25 * ptm + 0.25 * motif_score
      boltz_bonus     = boltz_iptm_bonus_weight * clamp(boltz_iptm, 0, 1)     (when present)
      apbs_bonus      = apbs_groove_bonus_weight * apbs_groove_score          (when present)
      geometry_bonus  = geometry_bonus_weight * geometry_compactness_score    (when 3D evaluated)
      affinity_bonus  = affinity_bonus_weight * affinity_probability_binary   (ONLY when an
                        eligible metal-independent organic small-molecule cofactor is present;
                        0.0 without penalty when absent or on pure DNA/divalent-metal families!)
      kinetic_bonus   = min(0.08, kinetic_bonus_weight * kinetic_score / (1 + kcat_std))
                        (STRICTLY gated behind Gate 0: valid and hard_gate_passed!)
      raw_reward      = base_reward + boltz_bonus + apbs_bonus + geometry_bonus + affinity_bonus + kinetic_bonus

    Hard Gate (`hard_gate_passed`):
      False (multiplying `raw_reward` by `hard_gate_penalty_factor = 0.15` and zeroing `kinetic_bonus`) if ANY of:
        1. 3D pocket geometry explicitly failed (`cb_geometry_passed is False` or `geometry_passed is False`)
        2. `whole_surface_acidification_trap is True`
        3. Sequence Shannon entropy `< 3.0 bits`, single-AA fraction `> 0.30`, or homopolymer run `>= 7`
      Simplified dicts omitting `geometry_3d` / `apbs_electrostatics` pass cleanly with 0 penalty.
    """
    integrity_issues = _scan_candidate_numeric_integrity(candidate)
    is_valid = bool(candidate.get("valid", True))

    per_res = _extract_per_residue_plddt(candidate)
    per_res_rounded: Optional[List[float]] = None
    low_conf_frac: Optional[float] = None
    high_conf_frac: Optional[float] = None
    n_res_scored = 0

    if per_res:
        n_res_scored = len(per_res)
        per_res_rounded = [round(float(v), 2) for v in per_res]
        low_conf_frac = round(sum(1 for v in per_res if v < low_conf_threshold) / n_res_scored, 4)
        high_conf_frac = round(sum(1 for v in per_res if v >= high_conf_threshold) / n_res_scored, 4)
    else:
        pct_ge_80 = (candidate.get("plddt_stats") or {}).get("pct_plddt_ge_80")
        if pct_ge_80 is not None and not isinstance(pct_ge_80, bool) and math.isfinite(float(pct_ge_80)):
            high_conf_frac = round(float(pct_ge_80) / 100.0, 4)

    raw_plddt = candidate.get("plddt")
    if raw_plddt is None:
        raw_plddt = (candidate.get("plddt_stats") or {}).get("mean_plddt")
    if raw_plddt is None and per_res:
        raw_plddt = sum(per_res) / len(per_res)
    nonfinite_metrics: List[str] = ["nonfinite_metric_detected", *integrity_issues] if integrity_issues else []
    if raw_plddt is not None:
        plddt = float(raw_plddt)
        if not math.isfinite(plddt):
            nonfinite_metrics.append("nonfinite_plddt")
            plddt = 0.0
    else:
        plddt = 0.0
    # Normalize 0-1 scalar pLDDT to 0-100 even when per_residue_plddt is also provided
    if 0.0 < plddt <= 1.0:
        plddt *= 100.0

    raw_ptm = candidate.get("ptm")
    if raw_ptm is not None:
        ptm = float(raw_ptm)
        if not math.isfinite(ptm):
            nonfinite_metrics.append("nonfinite_ptm")
            ptm = 0.0
    else:
        ptm = 0.0

    for _nf_key in (
        "boltz_iptm",
        "iptm",
        "protenix_iptm",
        "apbs_groove_score",
        "electrostatic_complementarity_score",
        "affinity_probability_binary",
        "scissile_bond_distance_angstrom",
        "metal_to_dna_distance_angstrom",
        "thermompnn_ddg",
        "thermompnn_ddg_kcal_mol",
        "ddg_kcal_mol",
    ):
        _nf_val = candidate.get(_nf_key)
        if _nf_val is not None and not isinstance(_nf_val, bool):
            try:
                if not math.isfinite(float(_nf_val)):
                    nonfinite_metrics.append(f"nonfinite_{_nf_key}")
            except (TypeError, ValueError):
                nonfinite_metrics.append(f"nonfinite_{_nf_key}")

    clean_seq = _extract_candidate_clean_sequence(candidate)

    if "motif_score" in candidate and candidate["motif_score"] is not None:
        motif_score = float(candidate["motif_score"])
        if not math.isfinite(motif_score):
            nonfinite_metrics.append("nonfinite_motif_score")
            motif_score = 0.0
    else:
        cat_feat = candidate.get("catalytic_features")
        if isinstance(cat_feat, dict) and cat_feat.get("motif_score") is not None:
            _cm = float(cat_feat["motif_score"])
            if math.isfinite(_cm):
                motif_score = _cm
            else:
                nonfinite_metrics.append("nonfinite_nested_motif_score")
                motif_score = 0.0
        elif is_valid and clean_seq:
            fam_raw = str(candidate.get("family_id") or "").strip()
            exp_fam = fam_raw if (fam_raw and fam_raw.lower() != "unknown") else None
            cat = assess_catalytic_features(
                clean_seq,
                candidate.get("site_annotation"),
                expected_family=exp_fam,
            )
            motif_score = float(cat["motif_score"])
        else:
            motif_score = 0.0

    boltz_iptm = _extract_boltz_iptm(candidate)
    affinity_prob = _extract_affinity_probability(candidate)
    apbs_groove = _extract_apbs_groove_score(candidate)
    acidification_trap = _extract_whole_surface_acidification_trap(candidate)
    geom_info = _extract_3d_geometry_info(candidate)
    seq_comp = assess_sequence_complexity(
        clean_seq,
        min_shannon_entropy_bits=min_shannon_entropy_bits,
        max_single_aa_fraction=max_single_aa_fraction,
        max_homopolymer_repeat=max_homopolymer_repeat,
    )
    affinity_eligible, affinity_reason = _resolve_organic_affinity_eligibility(candidate)

    boltz_bonus = (
        round(float(boltz_iptm_bonus_weight) * max(0.0, min(1.0, boltz_iptm)), 6)
        if boltz_iptm is not None
        else 0.0
    )
    apbs_bonus = round(float(apbs_groove_bonus_weight) * max(0.0, min(1.0, apbs_groove)), 6) if apbs_groove is not None else 0.0
    geom_compact = geom_info["compactness_score"]
    geometry_bonus = (
        round(float(geometry_bonus_weight) * float(geom_compact), 6)
        if (geom_compact is not None and not geom_info["explicit_failed"])
        else 0.0
    )
    affinity_bonus = (
        round(float(affinity_bonus_weight) * max(0.0, min(1.0, affinity_prob)), 6)
        if (affinity_eligible and affinity_prob is not None)
        else 0.0
    )

    cat_feat_dict = candidate.get("catalytic_features") if isinstance(candidate.get("catalytic_features"), dict) else {}
    unverified_evasion = bool(
        candidate.get("unverified_active_site_evasion")
        or cat_feat_dict.get("unverified_active_site_evasion")
    )

    hard_gate_failures: List[str] = list(nonfinite_metrics)
    if unverified_evasion:
        hard_gate_failures.append("unverified_active_site_evasion")
    if geom_info["explicit_failed"]:
        hard_gate_failures.append("3d_pocket_geometry_failed")
    if acidification_trap:
        hard_gate_failures.append("whole_surface_acidification_trap")
    if seq_comp["evaluated"] and not seq_comp["passed"]:
        hard_gate_failures.extend(seq_comp["failures"])

    hard_gate_passed = len(hard_gate_failures) == 0
    gate0_passed = bool(is_valid and hard_gate_passed)
    kinetic_info = compute_uncertainty_aware_kinetic_bonus(
        candidate,
        gate0_passed=gate0_passed,
        kinetic_bonus_weight=kinetic_bonus_weight,
        max_kinetic_bonus=max_kinetic_bonus,
    )
    if kinetic_info.get("invalid_kinetic_input") and "nonfinite_metric_detected" not in hard_gate_failures:
        hard_gate_failures.insert(0, "nonfinite_metric_detected")
        hard_gate_failures.append("invalid_kinetic_input")
        hard_gate_passed = False
        gate0_passed = False
    kinetic_bonus = float(kinetic_info["kinetic_bonus"]) if gate0_passed else 0.0
    nonfinite_detected = bool(len(nonfinite_metrics) > 0 or kinetic_info.get("invalid_kinetic_input"))

    base_reward = 0.50 * (plddt / 100.0) + 0.25 * ptm + 0.25 * motif_score
    raw_unpenalized = base_reward + boltz_bonus + apbs_bonus + geometry_bonus + affinity_bonus + kinetic_bonus

    if not is_valid or nonfinite_detected or not math.isfinite(raw_unpenalized):
        total_reward = 0.0
    elif not hard_gate_passed:
        total_reward = raw_unpenalized * float(hard_gate_penalty_factor)
    else:
        total_reward = raw_unpenalized

    return {
        "reward": round(total_reward, 6),
        "nonfinite_metric_detected": nonfinite_detected,
        "nonfinite_metric_reasons": list(integrity_issues),
        "raw_unpenalized_reward": round(raw_unpenalized if is_valid else 0.0, 6),
        "base_reward": round(base_reward if is_valid else 0.0, 6),
        "plddt": round(plddt, 4),
        "ptm": round(ptm, 4),
        "motif_score": round(motif_score, 4),
        "boltz_iptm": round(boltz_iptm, 4) if boltz_iptm is not None else None,
        "boltz_bonus": round(boltz_bonus if is_valid else 0.0, 6),
        "apbs_groove_score": round(apbs_groove, 4) if apbs_groove is not None else None,
        "apbs_bonus": round(apbs_bonus if is_valid else 0.0, 6),
        "geometry_compactness_score": geom_compact,
        "geometry_bonus": round(geometry_bonus if is_valid else 0.0, 6),
        "cb_geometry_passed": geom_info["cb_geometry_passed"],
        "geometry_passed": geom_info["geometry_passed"],
        "whole_surface_acidification_trap": acidification_trap,
        "affinity_probability_binary": round(affinity_prob, 4) if affinity_prob is not None else None,
        "affinity_eligible": affinity_eligible,
        "affinity_eligibility_reason": affinity_reason,
        "affinity_bonus": round(affinity_bonus if is_valid else 0.0, 6),
        "kinetic_score": kinetic_info["kinetic_score"],
        "log10_kcat": kinetic_info["log10_kcat"],
        "kcat_std": kinetic_info["kcat_std"],
        "kcat_ood_infinite_uncertainty": bool(kinetic_info.get("kcat_ood_infinite_uncertainty", False)),
        "kinetic_uncertainty_weight": kinetic_info["uncertainty_weight"],
        "kinetic_gate0_passed": kinetic_info["gate0_passed"],
        "kinetic_gated_out_by_gate0": kinetic_info["gated_out_by_gate0"],
        "kinetic_bonus": round(kinetic_bonus if gate0_passed else 0.0, 6),
        "shannon_entropy_bits": seq_comp["shannon_entropy_bits"],
        "max_aa_fraction": seq_comp["max_aa_fraction"],
        "max_homopolymer_run": seq_comp["max_homopolymer_run"],
        "hard_gate_passed": hard_gate_passed,
        "hard_gate_failures": hard_gate_failures,
        "hard_gate_penalty_factor": float(hard_gate_penalty_factor) if not hard_gate_passed else 1.0,
        "per_residue_plddt": per_res_rounded,
        "low_conf_frac": low_conf_frac,
        "high_conf_frac": high_conf_frac,
        "n_residues_scored": n_res_scored,
        "valid": is_valid,
    }
