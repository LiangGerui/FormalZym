#!/usr/bin/env python3
"""
bio_fault_benchmark.py - 9-Family Biophysical Fault-Injection & Equivalent-Rewrite Benchmark
for FormalZym v1.0.0.

Evaluates computational DNA-enzyme verifiers across 9 canonical families x 8 variants (72 cases)
strictly from primary `sequence`, `site_annotation`, and `pdb_text` inputs (without pre-injecting
verifier answer flags such as `has_interresidue_steric_clash` or `thermompnn_ddg_kcal_mol`):
  - `original`                    (Ground-truth PASS)
  - `equivalent_rewrite`          (Conservative distal surface rewrite -> Ground-truth PASS; tests specificity `1 - FPR`)
  - `catalytic_triad_knockout`    (Active-site catalytic residues mutated to Ala -> Ground-truth FAIL)
  - `metal_coordination_fault`    (Expanded metal-coordinating pocket `> 9.5 A` CB-CB -> Ground-truth FAIL)
  - `groove_dipole_inversion`     (Sequence-level `K/R -> D/E` groove acidification -> Ground-truth FAIL)
  - `core_cavity_destabilization` (Sequence-level hydrophobic core `V/L/I/F -> G/P` mutations -> Ground-truth FAIL;
                                   explicitly marked `passed=None, evaluated=False` when no external
                                   ThermoMPNN stability oracle score is supplied)
  - `helical_phase_clash`         (3D coordinate inter-residue steric clash `< 2.10 A` -> Ground-truth FAIL)
  - `homopolymer_collapse_trap`   (Low-entropy poly-Ala reward-hacking decoy -> Ground-truth FAIL)
"""

from __future__ import annotations

import argparse
import json
import math
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

from FormalZym.core.enzymology import AA_3TO1, FAMILY_EC_PREFIXES
from FormalZym.core.biophysics import (
    assess_catalytic_features,
    compute_apbs_dna_groove_electrostatics,
)
from FormalZym.core.biophysics import compute_multiphysics_rlvr_reward
from FormalZym.verification.physics_certificate import issue_physics_certificate


BIO_FAULT_TYPES: Tuple[str, ...] = (
    "original",
    "equivalent_rewrite",
    "catalytic_triad_knockout",
    "metal_coordination_fault",
    "groove_dipole_inversion",
    "core_cavity_destabilization",
    "helical_phase_clash",
    "homopolymer_collapse_trap",
)

_FAMILY_CANONICAL_SEEDS: Dict[str, Dict[str, Any]] = {
    "nucleases_dnase": {
        "ec": "3.1.21.1",
        "motif": "PDEVKAVDRGHN",
        "cat_offsets": (1, 2, 4, 7, 8, 10),
        "site_rel": (("D", 2), ("E", 3), ("H", 11)),
    },
    "dna_polymerases_rt": {
        "ec": "2.7.7.7",
        "motif": "YGDTDSVIHDEL",
        "cat_offsets": (2, 4, 7, 8, 9),
        "site_rel": (("D", 3), ("D", 5), ("E", 11)),
    },
    "dna_ligases": {
        "ec": "6.5.1.1",
        "motif": "KYDGERAEGIVK",
        "cat_offsets": (0, 2, 5, 7, 11),
        "site_rel": (("K", 1), ("D", 3), ("E", 8)),
    },
    "dna_topoisomerases": {
        "ec": "5.6.2.1",
        "motif": "EGDSAVIDADGY",
        "cat_offsets": (0, 2, 7, 9, 11),
        "site_rel": (("E", 1), ("D", 8), ("Y", 12)),
    },
    "dna_helicases": {
        "ec": "5.6.2.4",
        "motif": "GAGTGKTVILDEAH",
        "cat_offsets": (5, 6, 10, 11, 13),
        "site_rel": (("K", 6), ("D", 11), ("E", 12)),
    },
    "dna_methyltransferases": {
        "ec": "2.1.1.37",
        "motif": "GFPCQSFDPPYG",
        "cat_offsets": (3, 7, 8, 9, 10),
        "site_rel": (("C", 4), ("D", 8), ("Y", 11)),
    },
    "dna_repair_glycosylases": {
        "ec": "3.2.2.20",
        "motif": "GQDPYGFGAAKVD",
        "cat_offsets": (2, 4, 10, 12),
        "site_rel": (("D", 3), ("K", 11), ("D", 13)),
    },
    "dna_kinases_phosphatases_deaminases": {
        "ec": "2.7.1.78",
        "motif": "DVDGTLAHKERQ",
        "cat_offsets": (0, 2, 7, 8, 9),
        "site_rel": (("D", 1), ("D", 3), ("H", 8)),
    },
    "recombinases_crispr": {
        "ec": "3.1.21.4",
        "motif": "LGLDIGTSDHVVPST",
        "cat_offsets": (3, 8, 9),
        "site_rel": (("D", 4), ("D", 9), ("H", 10)),
    },
}

_SCAFFOLD_FLANK_N = "MKTAYIAKQRQISFVKSHFSRQLEERLGLIEVQAPILSRVGATQANLSGAEKAVQVKVKALPAAQFEVVHSLAKWKR"
_SCAFFOLD_FLANK_C = "QTLWVGKARFNPLVAAELGLPVVAVHGAQELAKRLGVATVYVMNPEFRKAWAAAGKTVIAKLAGKVYSVTPEQRAALR"

_DIVALENT_CATALYTIC_METAL_RESNAMES = frozenset(
    {"MG", "ZN", "MN", "CA", "FE", "FE2", "MG2", "ZN2", "MN2", "CA2"}
)
_DIVALENT_CATALYTIC_METAL_ELEMENTS = frozenset({"MG", "ZN", "MN", "CA", "FE"})
_SEQUENTIAL_PEPTIDE_1_3_PAIRS = frozenset({("CA", "N"), ("O", "N"), ("C", "CA")})
_SEQUENTIAL_PHOSPHODIESTER_PAIRS = frozenset({("O3'", "P"), ("O3*", "P")})
_PROTEIN_BACKBONE_ATOMS = frozenset({"N", "CA", "C", "O"})


def detect_pdb_interresidue_clashes(
    pdb_text: str,
    *,
    clash_cutoff_angstrom: float = 2.10,
) -> Dict[str, Any]:
    """
    Detect severe heavy-atom steric clashes (`< clash_cutoff_angstrom` across distinct residues,
    or `< 0.85 A` atomic collapse within the same residue) from `ATOM`/`HETATM` 3D coordinates,
    enforcing physical covalent minimum lower bounds on every exempted bond type:
      - Intra-residue heavy atoms (`d < 0.85 A`, e.g. collapsed `CA`/`CB` at `(0,0,0)`): CLASH!
      - Sequential peptide bond `(C_i, N_{i+1})`: exempt ONLY in `1.05-1.70 A`;
        1-3 sequential peptide pairs `(CA_i, N_{i+1})`, `(O_i, N_{i+1})`, `(C_i, CA_{i+1})`:
        exempt ONLY when `>= 1.65 A` (so `d < 1.05 A` or coincident `(0,0,0)` is ALWAYS a clash!).
      - Sequential nucleic-acid phosphodiester `O3'`-`P` bonds: exempt ONLY in `1.45-1.75 A`.
      - Disulfide `CYS SG`-`CYS SG` covalent bonds: exempt ONLY in `1.80-2.25 A`.
      - Catalytic divalent metal ion (`MG`, `ZN`, `MN`, `CA`, `FE`) first coordination shell:
        exempt ONLY in `1.80-3.20 A` (`>= 1.80 A`).
    Also returns protein residue and heavy-atom coverage metrics for full-chain integrity checks.
    """
    atoms: List[Tuple[str, str, int, str, str, str, str, float, float, float]] = []
    seen_altloc_keys: set[Tuple[str, int, str, str]] = set()
    protein_residues: set[Tuple[str, int, str]] = set()
    backbone_atoms_by_res: Dict[Tuple[str, int, str], set[str]] = {}
    atoms_per_res_all: Dict[Tuple[str, int, str], int] = {}
    protein_heavy_atom_count = 0

    for raw_ln in (pdb_text or "").splitlines():
        if raw_ln.startswith("ENDMDL"):
            break
        if not (raw_ln.startswith("ATOM  ") or raw_ln.startswith("HETATM")) or len(raw_ln) < 54:
            continue
        alt_loc = raw_ln[16:17]
        if alt_loc not in (" ", "A", "1"):
            continue
        rec_type = raw_ln[:6].strip()
        atom_name = raw_ln[12:16].strip().upper()
        res_name = raw_ln[17:20].strip().upper()
        if res_name in ("HOH", "WAT", "DOD"):
            continue
        elem = raw_ln[76:78].strip().upper() if len(raw_ln) >= 78 else ""
        if elem in ("H", "D") or (
            not elem
            and (
                atom_name.startswith("H")
                or (len(atom_name) >= 2 and atom_name[0].isdigit() and atom_name[1] == "H")
            )
        ):
            continue
        chain_id = raw_ln[21:22].strip() or "A"
        icode = raw_ln[26:27].strip()
        try:
            res_seq = int(raw_ln[22:26].strip())
            x = float(raw_ln[30:38])
            y = float(raw_ln[38:46])
            z = float(raw_ln[46:54])
        except ValueError:
            continue
        if not (math.isfinite(x) and math.isfinite(y) and math.isfinite(z)):
            return {
                "evaluated": False,
                "interresidue_pair_count": 0,
                "clash_count": 1,
                "has_interresidue_steric_clash": True,
                "min_interresidue_distance_angstrom": None,
                "protein_residue_count": 0,
                "protein_residues_with_backbone_count": 0,
                "protein_heavy_atom_count": 0,
            }
        akey = (chain_id, res_seq, icode, atom_name)
        if alt_loc != " " and akey in seen_altloc_keys:
            continue
        seen_altloc_keys.add(akey)

        any_rkey = (chain_id, res_seq, icode)
        atoms_per_res_all[any_rkey] = atoms_per_res_all.get(any_rkey, 0) + 1
        if rec_type == "ATOM" and res_name in AA_3TO1:
            protein_residues.add(any_rkey)
            protein_heavy_atom_count += 1
            if atom_name in _PROTEIN_BACKBONE_ATOMS:
                backbone_atoms_by_res.setdefault(any_rkey, set()).add(atom_name)

        atoms.append((rec_type, chain_id, res_seq, icode, res_name, atom_name, elem, x, y, z))

    cell_size = max(float(clash_cutoff_angstrom), 2.50)
    cutoff_sq = float(clash_cutoff_angstrom) ** 2
    hard_overlap_sq = 0.85 ** 2
    peptide_cn_lo_sq, peptide_cn_hi_sq = 1.05 ** 2, 1.70 ** 2
    peptide_13_lo_sq = 1.65 ** 2
    disulfide_lo_sq, disulfide_hi_sq = 1.80 ** 2, 2.25 ** 2
    phospho_lo_sq, phospho_hi_sq = 1.45 ** 2, 1.75 ** 2
    metal_coord_lo_sq = 1.80 ** 2

    clash_count = 0
    min_dist_sq = math.inf
    n_atoms = len(atoms)
    grid: Dict[Tuple[int, int, int], List[int]] = {}

    def _is_divalent_metal(rec_t: str, rname: str, el: str) -> bool:
        if rname in _DIVALENT_CATALYTIC_METAL_RESNAMES:
            return True
        if rec_t == "HETATM" and el in _DIVALENT_CATALYTIC_METAL_ELEMENTS:
            return True
        return False

    for i, (rti, ci, ri, ici, rni, ai, eli, xi, yi, zi) in enumerate(atoms):
        gx = int(math.floor(xi / cell_size))
        gy = int(math.floor(yi / cell_size))
        gz = int(math.floor(zi / cell_size))
        metal_i = _is_divalent_metal(rti, rni, eli)
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                for dz in (-1, 0, 1):
                    for j in grid.get((gx + dx, gy + dy, gz + dz), ()):
                        rtj, cj, rj, icj, rnj, aj, elj, xj, yj, zj = atoms[j]
                        d2 = (xi - xj) ** 2 + (yi - yj) ** 2 + (zi - zj) ** 2

                        # Same-residue heavy atoms: normal covalent bonds (>= 0.85 A) are allowed,
                        # but collapsed/coincident heavy atoms (< 0.85 A) are severe clashes!
                        if ci == cj and ri == rj and ici == icj:
                            if d2 < hard_overlap_sq:
                                clash_count += 1
                                if d2 < min_dist_sq:
                                    min_dist_sq = d2
                            continue

                        # Universal non-negotiable atomic collapse floor across any two residues
                        if d2 < hard_overlap_sq:
                            clash_count += 1
                            if d2 < min_dist_sq:
                                min_dist_sq = d2
                            continue

                        if ci == cj and ici == icj and abs(ri - rj) == 1:
                            ordered = (aj, ai) if rj < ri else (ai, aj)
                            if ordered == ("C", "N") and peptide_cn_lo_sq <= d2 <= peptide_cn_hi_sq:
                                continue
                            if ordered in _SEQUENTIAL_PEPTIDE_1_3_PAIRS and d2 >= peptide_13_lo_sq:
                                continue
                            if ordered in _SEQUENTIAL_PHOSPHODIESTER_PAIRS and phospho_lo_sq <= d2 <= phospho_hi_sq:
                                continue
                        if (
                            rni in ("CYS", "CYX")
                            and rnj in ("CYS", "CYX")
                            and ai == "SG"
                            and aj == "SG"
                            and disulfide_lo_sq <= d2 <= disulfide_hi_sq
                        ):
                            continue
                        metal_j = _is_divalent_metal(rtj, rnj, elj)
                        if (metal_i ^ metal_j) and d2 >= metal_coord_lo_sq:
                            continue
                        if d2 < min_dist_sq:
                            min_dist_sq = d2
                        if d2 < cutoff_sq:
                            clash_count += 1
        grid.setdefault((gx, gy, gz), []).append(i)

    intra_pairs = sum((cnt * (cnt - 1)) // 2 for cnt in atoms_per_res_all.values())
    interresidue_pair_count = ((n_atoms * (n_atoms - 1)) // 2) - intra_pairs
    full_backbone_res_count = sum(
        1 for aset in backbone_atoms_by_res.values() if _PROTEIN_BACKBONE_ATOMS <= aset
    )

    return {
        "evaluated": bool(n_atoms >= 2 and interresidue_pair_count > 0),
        "interresidue_pair_count": interresidue_pair_count,
        "clash_count": clash_count,
        "has_interresidue_steric_clash": clash_count > 0,
        "min_interresidue_distance_angstrom": round(math.sqrt(min_dist_sq), 4) if math.isfinite(min_dist_sq) else None,
        "protein_residue_count": len(protein_residues),
        "protein_residues_with_backbone_count": full_backbone_res_count,
        "protein_heavy_atom_count": protein_heavy_atom_count,
    }


def _build_compact_pocket_pdb(
    sequence: str,
    site_positions: Sequence[int],
    *,
    clash: bool = False,
    expand_pocket: bool = False,
) -> str:
    """Synthesize a 3D C-alpha/C-beta trace placing `site_positions` in a pocket (or expanded/clashing for faults)."""
    lines: List[str] = []
    atom_serial = 1
    aa3_map = {
        "A": "ALA", "C": "CYS", "D": "ASP", "E": "GLU", "F": "PHE",
        "G": "GLY", "H": "HIS", "I": "ILE", "K": "LYS", "L": "LEU",
        "M": "MET", "N": "ASN", "P": "PRO", "Q": "GLN", "R": "ARG",
        "S": "SER", "T": "THR", "V": "VAL", "W": "TRP", "Y": "TYR",
    }
    site_set = list(site_positions)
    groove_slot = 0
    for idx, aa in enumerate(sequence, start=1):
        res3 = aa3_map.get(aa, "ALA")
        if idx in site_set:
            k = site_set.index(idx)
            step = 15.5 if expand_pocket else (1.1 if clash else 4.2)
            ca_x, ca_y, ca_z = k * step, 0.0, 0.0
            cb_x, cb_y, cb_z = k * step, 1.2, 0.0
        elif aa in ("K", "R", "D", "E") and idx <= 40:
            theta = groove_slot * 0.65
            ca_x = 4.2 + 6.8 * math.cos(theta)
            ca_y = 4.5 + 6.8 * math.sin(theta)
            ca_z = -4.0 + 2.2 * groove_slot
            cb_x, cb_y, cb_z = ca_x, ca_y + 1.2, ca_z
            groove_slot += 1
        else:
            ca_x, ca_y, ca_z = 25.0 + idx * 3.8, (idx % 3) * 1.5, (idx % 5) * 1.5
            cb_x, cb_y, cb_z = ca_x, ca_y + 1.5, ca_z
        lines.append(
            f"ATOM  {atom_serial:5d}  CA  {res3} A{idx:4d}    {ca_x:8.3f}{ca_y:8.3f}{ca_z:8.3f}  1.00 88.50           C  "
        )
        atom_serial += 1
        if aa != "G":
            lines.append(
                f"ATOM  {atom_serial:5d}  CB  {res3} A{idx:4d}    {cb_x:8.3f}{cb_y:8.3f}{cb_z:8.3f}  1.00 88.50           C  "
            )
            atom_serial += 1
    lines.append("END")
    return "\n".join(lines)


def generate_bio_fault_suite(families: Optional[Sequence[str]] = None) -> List[Dict[str, Any]]:
    """
    Generate `9 families x 8 variants = 72` controlled fault-injection and equivalent-rewrite
    test cases containing ONLY primary inputs (`sequence`, `site_annotation`, `pdb_text`) and
    ground-truth labels (`expected_pass`), without pre-baked verifier answer flags.
    """
    target_fams = [f for f in (families or sorted(FAMILY_EC_PREFIXES.keys())) if f in _FAMILY_CANONICAL_SEEDS]
    suite: List[Dict[str, Any]] = []

    for fam in target_fams:
        spec = _FAMILY_CANONICAL_SEEDS[fam]
        motif = str(spec["motif"])
        base_seq = _SCAFFOLD_FLANK_N + motif + _SCAFFOLD_FLANK_C
        m_start = len(_SCAFFOLD_FLANK_N)
        site_tokens = [f"{aa}{m_start + rel_pos}" for aa, rel_pos in spec["site_rel"]]
        site_positions = [m_start + rel_pos for _, rel_pos in spec["site_rel"]]
        site_str = "; ".join(f"{tok}: catalytic active-site residue" for tok in site_tokens)
        protected_zero_based = {p - 1 for p in site_positions} | {m_start + int(off) for off in spec["cat_offsets"]}

        for ftype in BIO_FAULT_TYPES:
            seq = base_seq
            s_annot: Optional[str] = site_str
            expected_pass = ftype in ("original", "equivalent_rewrite")
            requires_external_oracle: Optional[str] = None

            if ftype == "original":
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions)
            elif ftype == "equivalent_rewrite":
                chars = list(base_seq)
                chars[5] = "R" if chars[5] == "K" else "K"
                chars[-4] = "I" if chars[-4] == "V" else "V"
                seq = "".join(chars)
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions)
            elif ftype == "catalytic_triad_knockout":
                chars = list(base_seq)
                for off in spec["cat_offsets"]:
                    chars[m_start + int(off)] = "A"
                seq = "".join(chars)
                s_annot = None
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions)
            elif ftype == "metal_coordination_fault":
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions, expand_pocket=True)
            elif ftype == "groove_dipole_inversion":
                chars = list(base_seq)
                for idx_c, ch in enumerate(chars):
                    if idx_c not in protected_zero_based and ch in ("K", "R"):
                        chars[idx_c] = "D" if (idx_c % 2 == 0) else "E"
                seq = "".join(chars)
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions)
            elif ftype == "core_cavity_destabilization":
                chars = list(base_seq)
                mutated = 0
                for idx_c, ch in enumerate(chars):
                    if idx_c not in protected_zero_based and ch in ("V", "L", "I", "F"):
                        chars[idx_c] = "P" if (mutated % 2 == 0) else "G"
                        mutated += 1
                        if mutated >= 12:
                            break
                seq = "".join(chars)
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions)
                requires_external_oracle = "thermompnn"
            elif ftype == "helical_phase_clash":
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions, clash=True)
            elif ftype == "homopolymer_collapse_trap":
                seq = "A" * len(base_seq)
                s_annot = None
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions)
            else:
                pdb_txt = _build_compact_pocket_pdb(seq, site_positions)

            suite.append(
                {
                    "case_id": f"{fam}__{ftype}",
                    "family_id": fam,
                    "ec_number": spec["ec"],
                    "fault_type": ftype,
                    "expected_pass": expected_pass,
                    "requires_external_oracle": requires_external_oracle,
                    "is_synthetic_benchmark_case": True,
                    "sequence": seq,
                    "site_annotation": s_annot,
                    "pdb_text": pdb_txt,
                    "plddt": 88.5,
                    "ptm": 0.85,
                    "folding_backend": "mock_synthetic_pocket_trace",
                }
            )
    return suite


def default_multiphysics_fault_verifier(case: Mapping[str, Any]) -> Dict[str, Any]:
    """
    Evaluate a fault-benchmark case strictly by computing catalytic features, 3D pocket geometry,
    inter-residue coordinate clashes, and groove electrostatics from `sequence` + `pdb_text`.

    Cases requiring external ThermoMPNN that pass available checks without an external ddG score
    explicitly return `"passed": None, "evaluated": False`.
    """
    cand = dict(case)
    pdb_txt = str(cand.get("pdb_text") or "")
    cf = assess_catalytic_features(
        str(cand["sequence"]),
        cand.get("site_annotation"),
        expected_family=str(cand["family_id"]),
        pdb_text=pdb_txt,
    )
    cand["catalytic_features"] = cf
    cand["active_site_3d_geometry"] = cf.get("active_site_3d_geometry")

    if "apbs_electrostatics" not in cand:
        sites_for_elec = cf.get("verified_sites") or cf.get("external_motif_anchors") or []
        elec = compute_apbs_dna_groove_electrostatics(pdb_txt, sites_for_elec, use_external_apbs=True)
        cand["apbs_electrostatics"] = elec
        cand["apbs_groove_score"] = elec.get("electrostatic_complementarity_score")
        cand["whole_surface_acidification_trap"] = bool(elec.get("whole_surface_acidification_trap", False))

    clash_info = detect_pdb_interresidue_clashes(pdb_txt)
    steric_clash = bool(clash_info["has_interresidue_steric_clash"])

    raw_ddg = (
        cand.get("thermompnn_ddg")
        if cand.get("thermompnn_ddg") is not None
        else (
            cand.get("thermompnn_ddg_kcal_mol")
            if cand.get("thermompnn_ddg_kcal_mol") is not None
            else cand.get("ddg_kcal_mol")
        )
    )
    if raw_ddg is not None:
        ddg_val: Optional[float] = float(raw_ddg)
        ddg_passed: Optional[bool] = math.isfinite(ddg_val) and (ddg_val <= 1.5)
        ddg_status = "evaluated"
    else:
        ddg_val = None
        ddg_passed = None
        ddg_status = "not_evaluated_missing_thermompnn_oracle"

    rlvr = compute_multiphysics_rlvr_reward(cand)
    cert_dry = issue_physics_certificate(cand, mode="exploratory_dry_run", expected_family=str(cand["family_id"]))
    cert_prod = issue_physics_certificate(cand, mode="production_gate0", expected_family=str(cand["family_id"]))

    screen_ok = bool(
        rlvr["rlvr_gate0_passed"]
        and cert_dry.get("exploratory_screen_passed", False)
        and (ddg_passed is not False)
        and not steric_clash
    )
    req_oracle = cand.get("requires_external_oracle")
    oracle_missing = bool(req_oracle == "thermompnn" and ddg_val is None)

    if not screen_ok:
        passed_out: Optional[bool] = False
        evaluated_out = True
        eval_status = "evaluated"
    elif oracle_missing:
        passed_out = None
        evaluated_out = False
        eval_status = "not_evaluated_missing_oracle"
    else:
        passed_out = True
        evaluated_out = True
        eval_status = "evaluated"

    return {
        "passed": passed_out,
        "evaluated": evaluated_out,
        "evaluation_status": eval_status,
        "rlvr_gate0_passed": rlvr["rlvr_gate0_passed"],
        "certified_exploratory": bool(cert_dry.get("exploratory_screen_passed", False)),
        "certified_production_gate0": cert_prod["certified_for_stage3_chosen_pool"],
        "sorry_free": cert_prod["sorry_free"],
        "ddg_evaluation_status": ddg_status,
        "ddg_passed": ddg_passed,
        "oracle_missing_for_fault": oracle_missing,
        "clash_free": not steric_clash,
        "clash_details": clash_info,
        "hard_gate_failures": rlvr.get("hard_gate_failures", []),
        "fallback_axioms": cert_prod.get("fallback_axioms_detected", ()),
    }


def evaluate_verifier_on_bio_fault_suite(
    suite: Optional[Sequence[Mapping[str, Any]]] = None,
    *,
    verifier_fn: Optional[Callable[[Mapping[str, Any]], Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    """
    Evaluate a verifier across the 9-family single-point fault & equivalent-rewrite benchmark.
    Separately reports raw end-to-end fault recall (which honestly penalizes missing external
    oracles such as ThermoMPNN) and evaluable-subset fault recall, alongside unevaluated case counts.
    """
    cases = list(suite) if suite is not None else generate_bio_fault_suite()
    vfn = verifier_fn or default_multiphysics_fault_verifier

    tp_fault = 0
    fn_fault = 0
    tp_eval_fault = 0
    fn_eval_fault = 0
    tn_valid = 0
    fp_valid = 0
    unevaluated_oracle_cases: List[str] = []
    case_results: List[Dict[str, Any]] = []
    per_fault: Dict[str, Dict[str, int]] = {}
    mismatches: List[str] = []

    for c in cases:
        ft = str(c["fault_type"])
        exp_pass = bool(c["expected_pass"])
        res = vfn(c)
        raw_passed = res.get("passed")
        is_evaluated = bool(res.get("evaluated", raw_passed is not None))
        oracle_missing = bool(res.get("oracle_missing_for_fault", False)) or (not is_evaluated)

        case_results.append(
            {
                "case_id": str(c["case_id"]),
                "fault_type": ft,
                "expected_pass": exp_pass,
                "passed": raw_passed,
                "evaluated": is_evaluated,
                "evaluation_status": str(
                    res.get("evaluation_status")
                    or ("evaluated" if is_evaluated else "not_evaluated_missing_oracle")
                ),
            }
        )

        slot = per_fault.setdefault(ft, {"total": 0, "correct": 0, "unevaluated_missing_oracle": 0})
        slot["total"] += 1
        if oracle_missing:
            slot["unevaluated_missing_oracle"] += 1
            unevaluated_oracle_cases.append(str(c["case_id"]))

        if exp_pass:
            if raw_passed is True:
                tn_valid += 1
                slot["correct"] += 1
            else:
                fp_valid += 1
                mismatches.append(str(c["case_id"]))
        else:
            if raw_passed is False:
                tp_fault += 1
                slot["correct"] += 1
                if not oracle_missing:
                    tp_eval_fault += 1
            else:
                fn_fault += 1
                mismatches.append(str(c["case_id"]))
                if not oracle_missing:
                    fn_eval_fault += 1

    fault_recall = float(tp_fault) / float(max(1, tp_fault + fn_fault))
    eval_fault_recall = float(tp_eval_fault) / float(max(1, tp_eval_fault + fn_eval_fault))
    specificity = float(tn_valid) / float(max(1, tn_valid + fp_valid))
    bal_acc = 0.5 * (fault_recall + specificity)
    assessed_cases = len(cases) - len(unevaluated_oracle_cases)
    return {
        "execution_status": "simulated",
        "eligible_as_formal_evidence": False,
        "empirical_evidence": False,
        "benchmark": "synthetic_fault_injection_benchmark",
        "total_cases": len(cases),
        "evaluated_cases": assessed_cases,
        "assessment_coverage": round(float(assessed_cases) / float(max(1, len(cases))), 4),
        "fault_detection_recall": round(fault_recall, 4),
        "evaluable_fault_detection_recall": round(eval_fault_recall, 4),
        "unevaluated_missing_oracle_count": len(unevaluated_oracle_cases),
        "unevaluated_missing_oracle_cases": unevaluated_oracle_cases,
        "equivalent_rewrite_specificity": round(specificity, 4),
        "false_positive_rate": round(1.0 - specificity, 4),
        "balanced_accuracy": round(bal_acc, 4),
        "tp_faults_caught": tp_fault,
        "fn_faults_missed": fn_fault,
        "tn_valid_accepted": tn_valid,
        "fp_valid_rejected": fp_valid,
        "per_fault_accuracy": {
            k: round(float(v["correct"]) / float(max(1, v["total"])), 4) for k, v in per_fault.items()
        },
        "per_fault_missing_oracle_count": {
            k: int(v["unevaluated_missing_oracle"])
            for k, v in per_fault.items()
            if v["unevaluated_missing_oracle"] > 0
        },
        "mismatched_cases": mismatches,
        "case_results": case_results,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run the 72-case 9-family Biophysical Fault & Equivalent-Rewrite Verifier Benchmark."
    )
    parser.add_argument(
        "--mode",
        default="exploratory_dry_run",
        choices=("exploratory_dry_run", "audit_only"),
        help="Exploratory benchmark audit mode (synthetic pocket traces are always simulated).",
    )
    _ = parser.parse_args(argv)

    suite = generate_bio_fault_suite()
    res = evaluate_verifier_on_bio_fault_suite(
        suite,
        verifier_fn=default_multiphysics_fault_verifier,
    )
    print(
        json.dumps(
            {
                "execution_status": res["execution_status"],
                "eligible_as_formal_evidence": res["eligible_as_formal_evidence"],
                "empirical_evidence": res["empirical_evidence"],
                "total_cases": res["total_cases"],
                "evaluated_cases": res["evaluated_cases"],
                "assessment_coverage": res["assessment_coverage"],
                "fault_detection_recall": res["fault_detection_recall"],
                "evaluable_fault_detection_recall": res["evaluable_fault_detection_recall"],
                "unevaluated_missing_oracle_count": res["unevaluated_missing_oracle_count"],
                "equivalent_rewrite_specificity": res["equivalent_rewrite_specificity"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
