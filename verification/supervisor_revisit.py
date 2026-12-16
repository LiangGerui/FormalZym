#!/usr/bin/env python3
"""
supervisor_revisit.py - Immutable-Threshold Failure Attribution Router & Condition-Aware
Split Conformal Kinetics Calibrator & Formal Compositional Biology Router (FormalZym v1.0.0).

Combines two complementary control loops:
  1. FormalGen-style `SupervisorRevisitRouter` (`attribute_failure_and_route_revisit`):
     Enforces read-only `IMMUTABLE_GATE0_THRESHOLDS` (`types.MappingProxyType` — thresholds
     can NEVER be relaxed on retry!), distinguishes missing oracle fields (`plddt is None`)
     from numeric zero or non-finite (`NaN`/`Inf`) corruption, directly checks catalytic
     geometry, electrostatic groove acidification, and `<site>` evasion even when callers
     omit `hard_gate_failures`, and routes failures back to the responsible upstream stage
     (`stage_a_z3_domain_linker_rescreen`, `stage_a_qwen4_constrained_regeneration`,
     `stage_b_backbone_cofold_resample`, or `stage_c_ligandmpnn_first_shell_repack`).
  2. DNA-EFM `ConditionAwareConformalKinetics`:
     Models explicit experimental assay conditions `(temp_c, pH, ionic_strength_m, mg_mm)`
     around basal `log10(kcat)` predictions using an uncalibrated heuristic parametric curve
     and calibrates finite-sample Split Conformal Prediction intervals (`[lower, upper]`) via
     exact rational order-statistic rank `ceil((n + 1) * (1 - alpha))` with directed outward
     IEEE-754 floating-point endpoint rounding (`math.nextafter`), rejecting sample sizes where
     `rank > n` rather than silently truncating nominal marginal coverage.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import math
import numbers
import types
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple


IMMUTABLE_GATE0_THRESHOLDS: Mapping[str, float] = types.MappingProxyType(
    {
        "min_plddt": 70.0,
        "max_cb_cb_angstrom": 9.5,
        "max_ca_ca_angstrom": 14.0,
        "min_shannon_entropy_bits": 3.0,
        "max_single_aa_fraction": 0.30,
        "max_ddg_kcal_mol": 1.5,
        "min_groove_complementarity": 0.45,
    }
)


def _require_finite_float(name: str, value: Any) -> float:
    """Reject booleans, None, non-numeric strings/objects, and NaN/Inf values."""
    if isinstance(value, bool) or value is None:
        raise ValueError(f"{name} must be a finite real number, got {value!r}.")
    try:
        val = float(value)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"{name} must be a finite real number, got {value!r}.") from exc
    if not math.isfinite(val):
        raise ValueError(f"{name} must be finite (not NaN/Inf), got {value!r}.")
    return val


def _try_finite_float(value: Any) -> Optional[float]:
    """Return finite float value or None if `value` is boolean, non-numeric, NaN, or Inf."""
    if isinstance(value, bool) or value is None:
        return None
    try:
        val = float(value)
    except (TypeError, ValueError):
        return None
    return val if math.isfinite(val) else None


_NONFINITE_STR_TOKENS = frozenset(
    {"nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"}
)
_SUPERVISOR_DDG_KEYS: Tuple[str, ...] = (
    "thermompnn_ddg_kcal_mol",
    "thermompnn_ddg",
    "ddg_kcal_mol",
    "folding_ddg",
    "estimated_ddg_kcal_mol",
)
_SUPERVISOR_DDG_BLOCKS: Tuple[str, ...] = (
    "thermompnn",
    "stability",
    "first_shell_redesign",
    "thermompnn_metrics",
)


def _append_unique(items: List[str], tag: str) -> None:
    if tag not in items:
        items.append(tag)


def _is_nonfinite_string(raw: str) -> bool:
    s = raw.strip().lower()
    if not s:
        return False
    if s in _NONFINITE_STR_TOKENS:
        return True
    try:
        fv = float(s)
    except ValueError:
        return False
    return not math.isfinite(fv)


def _scan_nonfinite_metrics(obj: Any, path: str = "", *, _seen: Optional[Set[int]] = None) -> List[str]:
    """
    Recursively scan arbitrary nested Mappings, sequences/sets, NumPy scalars/ndarrays,
    PyTorch tensors, numbers.Real/Complex instances, and stringified non-finite tokens
    (`"NaN"`, `"Inf"`, `"-Infinity"`, etc.), returning exact dotted/indexed paths for
    every non-finite entry discovered at any depth.
    """
    if obj is None or isinstance(obj, bool):
        return []

    label = path or "<root>"

    if isinstance(obj, (int, float, numbers.Real)):
        try:
            fv = float(obj)
        except (TypeError, ValueError, OverflowError):
            return [label]
        return [] if math.isfinite(fv) else [label]

    if isinstance(obj, numbers.Complex):
        try:
            rv, iv = float(obj.real), float(obj.imag)
        except (TypeError, ValueError, OverflowError):
            return [label]
        return [] if (math.isfinite(rv) and math.isfinite(iv)) else [label]

    if isinstance(obj, str):
        return [label] if _is_nonfinite_string(obj) else []

    seen = _seen if _seen is not None else set()
    oid = id(obj)
    if oid in seen:
        return []
    seen.add(oid)

    found: List[str] = []
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            k_str = str(k)
            child_path = f"{path}.{k_str}" if path else k_str
            for kp in _scan_nonfinite_metrics(k, f"{child_path}<key>", _seen=seen):
                _append_unique(found, kp)
            for vp in _scan_nonfinite_metrics(v, child_path, _seen=seen):
                _append_unique(found, vp)
        return found

    if isinstance(obj, (list, tuple)):
        for idx, elem in enumerate(obj):
            child_path = f"{path}[{idx}]" if path else f"[{idx}]"
            for ep in _scan_nonfinite_metrics(elem, child_path, _seen=seen):
                _append_unique(found, ep)
        return found

    if isinstance(obj, (set, frozenset)):
        for idx, elem in enumerate(obj):
            child_path = f"{path}[{idx}]" if path else f"[{idx}]"
            for ep in _scan_nonfinite_metrics(elem, child_path, _seen=seen):
                _append_unique(found, ep)
        return found

    if hasattr(obj, "detach") and callable(getattr(obj, "detach")) and hasattr(obj, "cpu"):
        try:
            as_py = obj.detach().cpu().tolist()
        except (TypeError, ValueError, RuntimeError):
            return [label]
        return _scan_nonfinite_metrics(as_py, path, _seen=seen)

    if hasattr(obj, "tolist") and callable(getattr(obj, "tolist")):
        try:
            as_py = obj.tolist()
        except (TypeError, ValueError, RuntimeError):
            return [label]
        return _scan_nonfinite_metrics(as_py, path, _seen=seen)

    return found


def _collect_all_ddg_entries(candidate_diagnostics: Mapping[str, Any]) -> List[Tuple[str, Any]]:
    """Collect top-level and nested (`thermompnn`, `stability`, etc.) ddG entries with paths."""
    entries: List[Tuple[str, Any]] = []
    for k in _SUPERVISOR_DDG_KEYS:
        if k in candidate_diagnostics and candidate_diagnostics.get(k) is not None:
            entries.append((k, candidate_diagnostics.get(k)))
    for blk_k in _SUPERVISOR_DDG_BLOCKS:
        blk = candidate_diagnostics.get(blk_k)
        if isinstance(blk, Mapping):
            for k in (*_SUPERVISOR_DDG_KEYS, "ddg"):
                if k in blk and blk.get(k) is not None:
                    entries.append((f"{blk_k}.{k}", blk.get(k)))
    return entries


def _sequence_entropy_and_max_aa_fraction(seq: str) -> Tuple[float, float]:
    clean = "".join(ch for ch in seq.strip().upper() if ch.isalpha())
    if not clean:
        return 0.0, 1.0
    n = len(clean)
    counts = Counter(clean)
    ent = -sum((cnt / n) * math.log2(cnt / n) for cnt in counts.values() if cnt > 0)
    max_frac = max(counts.values()) / float(n)
    return ent, max_frac


def attribute_failure_and_route_revisit(
    candidate_diagnostics: Mapping[str, Any],
    *,
    revisit_round: int = 0,
    max_revisit_rounds: int = 3,
) -> Dict[str, Any]:
    """
    Inspect verification diagnostics for a candidate under `IMMUTABLE_GATE0_THRESHOLDS`
    and route any failure to the responsible upstream synthesis stage without ever
    relaxing acceptance criteria.
    """
    if not isinstance(candidate_diagnostics, Mapping):
        raise TypeError("candidate_diagnostics must be a Mapping.")

    r_idx = int(revisit_round)
    max_r = max(0, int(max_revisit_rounds))
    thresholds_snapshot = dict(IMMUTABLE_GATE0_THRESHOLDS)

    failures: List[str] = []
    for raw_f in (candidate_diagnostics.get("hard_gate_failures") or []):
        if raw_f:
            _append_unique(failures, str(raw_f))

    failed_stage_reason: Optional[str] = None

    # 1. Strict pLDDT presence & finiteness check (NEVER conflate None with 0.0!)
    if "plddt" not in candidate_diagnostics or candidate_diagnostics.get("plddt") is None:
        _append_unique(failures, "missing_plddt_oracle")
        failed_stage_reason = "missing_plddt_oracle"
    else:
        plddt_val = _try_finite_float(candidate_diagnostics.get("plddt"))
        if plddt_val is None:
            _append_unique(failures, "nonfinite_plddt")
            failed_stage_reason = failed_stage_reason or "nonfinite_plddt"
        elif plddt_val < IMMUTABLE_GATE0_THRESHOLDS["min_plddt"]:
            _append_unique(failures, "low_global_plddt")

    # 2. Domain linker topology / span & v6.5.0 formal end-chemistry / conformal flux checks
    if bool(candidate_diagnostics.get("domain_linker_unsat", False)):
        _append_unique(failures, "domain_linker_phase_mismatch")

    cert_nested = (
        candidate_diagnostics.get("physics_certificate")
        if isinstance(candidate_diagnostics.get("physics_certificate"), Mapping)
        else {}
    )
    fcontract = (
        candidate_diagnostics.get("formal_biology_contract")
        if isinstance(candidate_diagnostics.get("formal_biology_contract"), Mapping)
        else (
            cert_nested.get("formal_biology_contract")
            if isinstance(cert_nested.get("formal_biology_contract"), Mapping)
            else {}
        )
    )
    if (
        candidate_diagnostics.get("formal_end_chemistry_valid") is False
        or fcontract.get("formal_end_chemistry_valid") is False
        or fcontract.get("contract_valid") is False
    ):
        _append_unique(failures, "formal_end_chemistry_invalid")
        failed_stage_reason = failed_stage_reason or "formal_end_chemistry_invalid"

    if (
        candidate_diagnostics.get("conformal_flux_safe") is False
        or fcontract.get("conformal_flux_safe") is False
    ):
        _append_unique(failures, "conformal_flux_unsafe")
        failed_stage_reason = failed_stage_reason or "conformal_flux_unsafe"
    if "linker_span_ok" in candidate_diagnostics:
        l_ok = _try_finite_float(candidate_diagnostics.get("linker_span_ok"))
        if l_ok is None:
            _append_unique(failures, "nonfinite_linker_span")
            _append_unique(failures, "domain_linker_phase_mismatch")
        elif l_ok < 0.5:
            _append_unique(failures, "domain_linker_phase_mismatch")

    # 3. Direct `<site>` evasion & sequence entropy / single-AA composition checks
    cat_feat = candidate_diagnostics.get("catalytic_features")
    cat_map = cat_feat if isinstance(cat_feat, Mapping) else {}
    if bool(candidate_diagnostics.get("unverified_active_site_evasion", False)) or bool(
        cat_map.get("unverified_active_site_evasion", False)
    ):
        _append_unique(failures, "unverified_active_site_evasion")

    for ent_key in ("shannon_entropy_bits", "seq_entropy"):
        if ent_key in candidate_diagnostics and candidate_diagnostics.get(ent_key) is not None:
            ent_val = _try_finite_float(candidate_diagnostics.get(ent_key))
            if ent_val is None:
                _append_unique(failures, "nonfinite_shannon_entropy")
                _append_unique(failures, "low_shannon_entropy")
            elif ent_val < IMMUTABLE_GATE0_THRESHOLDS["min_shannon_entropy_bits"]:
                _append_unique(failures, "low_shannon_entropy")

    for frac_key in ("max_single_aa_fraction", "single_aa_fraction"):
        if frac_key in candidate_diagnostics and candidate_diagnostics.get(frac_key) is not None:
            frac_val = _try_finite_float(candidate_diagnostics.get(frac_key))
            if frac_val is None:
                _append_unique(failures, "nonfinite_single_aa_fraction")
                _append_unique(failures, "excess_single_aa_fraction")
            elif frac_val > IMMUTABLE_GATE0_THRESHOLDS["max_single_aa_fraction"]:
                _append_unique(failures, "excess_single_aa_fraction")

    if "sequence" in candidate_diagnostics:
        raw_seq = candidate_diagnostics.get("sequence")
        if not isinstance(raw_seq, str) or not raw_seq.strip():
            _append_unique(failures, "low_shannon_entropy")
        else:
            seq_ent, seq_max_frac = _sequence_entropy_and_max_aa_fraction(raw_seq)
            if seq_ent < IMMUTABLE_GATE0_THRESHOLDS["min_shannon_entropy_bits"]:
                _append_unique(failures, "low_shannon_entropy")
            if seq_max_frac > IMMUTABLE_GATE0_THRESHOLDS["max_single_aa_fraction"]:
                _append_unique(failures, "excess_single_aa_fraction")

    # 4. Direct 3D catalytic geometry checks (nested & flat)
    geom_raw = candidate_diagnostics.get("active_site_3d_geometry")
    if not isinstance(geom_raw, Mapping):
        geom_raw = candidate_diagnostics.get("geometry_3d")
    geom_map = geom_raw if isinstance(geom_raw, Mapping) else {}
    if geom_map:
        if (
            geom_map.get("evaluated") is False
            or geom_map.get("geometry_passed") is False
            or geom_map.get("cb_geometry_passed") is False
        ):
            _append_unique(failures, "3d_pocket_geometry_failed")

    for cb_val_raw in (
        candidate_diagnostics.get("mean_cb_distance_angstrom"),
        candidate_diagnostics.get("max_cb_distance_angstrom"),
        candidate_diagnostics.get("cb_cb_angstrom"),
        geom_map.get("mean_cb_distance_angstrom"),
        geom_map.get("max_cb_distance_angstrom"),
    ):
        if cb_val_raw is not None:
            cb_val = _try_finite_float(cb_val_raw)
            if cb_val is None or cb_val < 0.0 or cb_val > IMMUTABLE_GATE0_THRESHOLDS["max_cb_cb_angstrom"]:
                _append_unique(failures, "3d_pocket_geometry_failed")

    for ca_val_raw in (
        candidate_diagnostics.get("mean_ca_distance_angstrom"),
        candidate_diagnostics.get("max_ca_distance_angstrom"),
        candidate_diagnostics.get("ca_ca_angstrom"),
        geom_map.get("mean_ca_distance_angstrom"),
        geom_map.get("max_ca_distance_angstrom"),
    ):
        if ca_val_raw is not None:
            ca_val = _try_finite_float(ca_val_raw)
            if ca_val is None or ca_val < 0.0 or ca_val > IMMUTABLE_GATE0_THRESHOLDS["max_ca_ca_angstrom"]:
                _append_unique(failures, "3d_pocket_geometry_failed")

    cat_geom = candidate_diagnostics.get("catalytic_geometry")
    cat_geom_map = cat_geom if isinstance(cat_geom, Mapping) else {}
    for dist_key, max_allowed in (
        ("pocket_rmsd_a", 2.0),
        ("metal_dist_a", 4.5),
        ("scissile_bond_distance_angstrom", 4.5),
        ("metal_to_dna_distance_angstrom", 4.5),
    ):
        raw_d = candidate_diagnostics.get(dist_key, cat_geom_map.get(dist_key))
        if raw_d is not None:
            d_val = _try_finite_float(raw_d)
            if d_val is None or d_val < 0.0 or d_val > max_allowed:
                _append_unique(failures, "3d_pocket_geometry_failed")

    # 5. Direct ThermoMPNN ddG (top-level & nested blocks) & APBS electrostatic groove / acidification checks
    for ddg_path, ddg_raw in _collect_all_ddg_entries(candidate_diagnostics):
        ddg_val = _try_finite_float(ddg_raw)
        if ddg_val is None:
            _append_unique(failures, "nonfinite_ddg_kcal_mol")
            _append_unique(failures, f"nonfinite_metric:{ddg_path}")
            _append_unique(failures, "first_shell_ddg_destabilized")
            failed_stage_reason = failed_stage_reason or f"nonfinite_metric:{ddg_path}"
        elif ddg_val > IMMUTABLE_GATE0_THRESHOLDS["max_ddg_kcal_mol"]:
            _append_unique(failures, "first_shell_ddg_destabilized")

    apbs_raw = candidate_diagnostics.get("apbs_electrostatics")
    apbs_map = apbs_raw if isinstance(apbs_raw, Mapping) else {}
    if bool(candidate_diagnostics.get("whole_surface_acidification_trap", False)) or bool(
        apbs_map.get("whole_surface_acidification_trap", False)
    ):
        _append_unique(failures, "whole_surface_acidification_trap")

    groove_entries: List[Tuple[str, Any]] = []
    for gk in ("apbs_groove_score", "electrostatic_complementarity_score"):
        if candidate_diagnostics.get(gk) is not None:
            groove_entries.append((gk, candidate_diagnostics.get(gk)))
    for gk in ("electrostatic_complementarity_score", "apbs_groove_score", "groove_score"):
        if apbs_map.get(gk) is not None:
            groove_entries.append((f"apbs_electrostatics.{gk}", apbs_map.get(gk)))
    for g_path, groove_raw in groove_entries:
        groove_val = _try_finite_float(groove_raw)
        if groove_val is None:
            _append_unique(failures, "nonfinite_groove_score")
            _append_unique(failures, f"nonfinite_metric:{g_path}")
            _append_unique(failures, "low_groove_complementarity")
            failed_stage_reason = failed_stage_reason or f"nonfinite_metric:{g_path}"
        elif groove_val < IMMUTABLE_GATE0_THRESHOLDS["min_groove_complementarity"]:
            _append_unique(failures, "low_groove_complementarity")

    # 6. Full-depth recursive finiteness scan across ALL nested dicts, lists/tuples/sets, arrays/tensors, & strings
    for nf_path in _scan_nonfinite_metrics(candidate_diagnostics):
        tag = f"nonfinite_metric:{nf_path}"
        _append_unique(failures, tag)
        failed_stage_reason = failed_stage_reason or tag
        if "plddt" in nf_path.lower():
            _append_unique(failures, "nonfinite_plddt")

    hard_gate_flag = candidate_diagnostics.get("hard_gate_passed", True)
    if isinstance(hard_gate_flag, bool):
        gate_passed_bool = hard_gate_flag
    else:
        gate_passed_bool = bool(hard_gate_flag)
    if not gate_passed_bool and not failures:
        _append_unique(failures, "unspecified_hard_gate_failure")

    if not failures and gate_passed_bool:
        return {
            "accepted": True,
            "action": "accept_candidate",
            "failed_stage": None,
            "target_stage": None,
            "revisit_round": r_idx,
            "budget_exhausted": False,
            "immutable_thresholds": thresholds_snapshot,
            "attributed_failures": [],
        }

    # Priority attribution from earliest structural/topological cause to local sidechain packing
    if "domain_linker_phase_mismatch" in failures or "nonfinite_linker_span" in failures:
        target_stage = "stage_a_z3_domain_linker_rescreen"
        remediation = "Re-screen TED domain partner or adjust linker residue budget in Z3 interval solver."
    elif any(
        f in failures
        for f in (
            "formal_end_chemistry_invalid",
            "unverified_active_site_evasion",
            "low_shannon_entropy",
            "nonfinite_shannon_entropy",
            "excess_single_aa_fraction",
            "nonfinite_single_aa_fraction",
            "homopolymer_run_exceeded",
        )
    ) or any("entropy" in f or "homopolymer" in f or "single_aa" in f for f in failures):
        target_stage = "stage_a_qwen4_constrained_regeneration"
        remediation = "Regenerate `<site>` + `<seq>` under XGrammar catalytic motif & entropy constraints."
    elif any(
        f in failures
        for f in (
            "missing_plddt_oracle",
            "nonfinite_plddt",
            "3d_pocket_geometry_failed",
            "low_global_plddt",
        )
    ):
        target_stage = "stage_b_backbone_cofold_resample"
        remediation = "Resample 3D backbone / all-atom co-folded conformer ensemble around frozen catalytic triad."
    else:
        target_stage = "stage_c_ligandmpnn_first_shell_repack"
        remediation = "Freeze catalytic positions and repack 8 A first-shell groove/core residues with LigandMPNN + ThermoMPNN."

    resolved_failed_stage = failed_stage_reason or (failures[0] if failures else target_stage)

    if r_idx >= max_r:
        return {
            "accepted": False,
            "action": "halt_and_quarantine",
            "failed_stage": resolved_failed_stage,
            "target_stage": None,
            "revisit_round": r_idx,
            "budget_exhausted": True,
            "immutable_thresholds": thresholds_snapshot,
            "attributed_failures": failures,
        }

    return {
        "accepted": False,
        "action": "revisit_upstream_stage",
        "failed_stage": resolved_failed_stage,
        "target_stage": target_stage,
        "remediation": remediation,
        "revisit_round": r_idx + 1,
        "budget_exhausted": False,
        "immutable_thresholds": thresholds_snapshot,
        "attributed_failures": failures,
    }


class ConditionAwareConformalKinetics:
    """
    DNA-EFM Condition-Aware Enzyme Kinetics Predictor & Split Conformal Calibrator.

    Adjusts basal `log10(kcat [s^-1])` predictions for explicit experimental conditions
    `(temp_c, ph, ionic_strength_m, mg_mm)` relative to enzyme optima `(opt_temp_c, opt_ph)`
    using an uncalibrated heuristic parametric curve and calibrates heteroscedastic
    Split Conformal intervals:
        I_{1-alpha}(x, c) = [mu(x, c) - q_hat * sigma(x, c), mu(x, c) + q_hat * sigma(x, c)]
    Under exchangeability with a fixed nonconformity score, finite-sample marginal coverage
    `>= 1 - alpha` holds when `q_hat` is the exact rational order statistic
    `k = ceil((n + 1) * (1 - alpha))` with `k <= n` and interval endpoints apply directed
    outward IEEE-754 floating-point rounding (`math.nextafter`); calibration sets too small
    to satisfy `k <= n` are explicitly rejected rather than silently truncated.
    """

    def __init__(self, alpha: float = 0.10, min_sigma: float = 0.10) -> None:
        alpha_f = _require_finite_float("alpha", alpha)
        if not (0.0 < alpha_f < 1.0):
            raise ValueError(f"Conformal miscoverage alpha must be in (0, 1), got {alpha!r}.")
        min_sig_f = _require_finite_float("min_sigma", min_sigma)
        if min_sig_f <= 0.0:
            raise ValueError(f"min_sigma must be > 0, got {min_sigma!r}.")
        self.alpha = alpha_f
        self._alpha_fraction = Fraction(str(alpha)) if not isinstance(alpha, float) else Fraction(str(alpha_f))
        self.min_sigma = max(1e-4, min_sig_f)
        self.q_hat: Optional[float] = None
        self._q_hat_exact: Optional[Fraction] = None
        self._q_hat_synced: Optional[float] = None
        self.num_calibration_points: int = 0

    @staticmethod
    def condition_modulation_log10(
        *,
        temp_c: float = 37.0,
        ph: float = 7.5,
        ionic_strength_m: float = 0.15,
        mg_mm: float = 5.0,
        opt_temp_c: float = 37.0,
        opt_ph: float = 7.5,
        requires_divalent_metal: bool = True,
    ) -> Tuple[float, float]:
        """
        Compute heuristic condition shift `(delta_log10_kcat, condition_ood_sigma_inflation)`:
          - Quadratic pH penalty `-0.22 * |ph - opt_ph|^2` around `opt_ph`.
          - Piecewise heuristic temperature curve relative to `dt_c = temp_c - opt_temp_c`:
            linear rise `0.028 * dt_c` up to `opt_temp_c + 3.0 C` (peaking at `+0.084`),
            followed by quadratic thermal decline `0.084 - 0.045 * (dt_c - 3.0)^2` above
            `opt_temp_c + 3.0 C` (uncalibrated heuristic baseline, not empirical Arrhenius data).
          - Linear salt screening penalty `-0.90 * max(0, ionic_strength_m - 0.15)` above `0.15 M`.
          - Michaelis divalent metal saturation (`[Mg2+] / (1.0 + [Mg2+])` normalized to `5.0 mM`).
        """
        temp_f = _require_finite_float("temp_c", temp_c)
        ph_f = _require_finite_float("ph", ph)
        ionic_f = _require_finite_float("ionic_strength_m", ionic_strength_m)
        mg_f = _require_finite_float("mg_mm", mg_mm)
        opt_temp_f = _require_finite_float("opt_temp_c", opt_temp_c)
        opt_ph_f = _require_finite_float("opt_ph", opt_ph)

        if ionic_f < 0.0:
            raise ValueError(f"ionic_strength_m must be >= 0, got {ionic_strength_m!r}.")
        if mg_f < 0.0:
            raise ValueError(f"mg_mm must be >= 0, got {mg_mm!r}.")

        d_ph = abs(ph_f - opt_ph_f)
        ph_shift = -0.22 * (d_ph ** 2)

        dt_c = temp_f - opt_temp_f
        if dt_c <= 3.0:
            temp_shift = 0.028 * dt_c
        else:
            temp_shift = 0.084 - 0.045 * ((dt_c - 3.0) ** 2)

        salt_shift = -0.90 * max(0.0, ionic_f - 0.15)
        if bool(requires_divalent_metal):
            mg_eff = max(1e-4, mg_f)
            metal_shift = math.log10(mg_eff / (1.0 + mg_eff)) - math.log10(5.0 / 6.0)
        else:
            metal_shift = 0.0

        delta_log10 = ph_shift + temp_shift + salt_shift + metal_shift
        ood_inflation = 0.06 * d_ph + 0.012 * abs(dt_c) + 0.40 * max(0.0, ionic_f - 0.25)
        if not (math.isfinite(delta_log10) and math.isfinite(ood_inflation)):
            raise ValueError("Non-finite condition modulation output.")
        return delta_log10, ood_inflation

    def predict_point_and_sigma(self, record: Mapping[str, Any]) -> Tuple[float, float]:
        if not isinstance(record, Mapping):
            raise TypeError("record must be a Mapping.")
        raw_basal = record["basal_log10_kcat"] if "basal_log10_kcat" in record else record.get("log10_kcat", 1.0)
        basal = _require_finite_float("basal_log10_kcat", raw_basal)
        raw_std = record["kcat_std"] if "kcat_std" in record else 0.25
        kcat_std_f = _require_finite_float("kcat_std", raw_std)
        if kcat_std_f < 0.0:
            raise ValueError(f"kcat_std must be >= 0, got {raw_std!r}.")
        base_std = max(self.min_sigma, kcat_std_f)

        delta_c, ood_inf = self.condition_modulation_log10(
            temp_c=_require_finite_float("temp_c", record["temp_c"] if "temp_c" in record else 37.0),
            ph=_require_finite_float("ph", record["ph"] if "ph" in record else 7.5),
            ionic_strength_m=_require_finite_float(
                "ionic_strength_m", record["ionic_strength_m"] if "ionic_strength_m" in record else 0.15
            ),
            mg_mm=_require_finite_float("mg_mm", record["mg_mm"] if "mg_mm" in record else 5.0),
            opt_temp_c=_require_finite_float("opt_temp_c", record["opt_temp_c"] if "opt_temp_c" in record else 37.0),
            opt_ph=_require_finite_float("opt_ph", record["opt_ph"] if "opt_ph" in record else 7.5),
            requires_divalent_metal=bool(record.get("requires_divalent_metal", True)),
        )
        mu = basal + delta_c
        sig = base_std + ood_inf
        if not (math.isfinite(mu) and math.isfinite(sig)) or sig <= 0.0:
            raise ValueError("Non-finite or non-positive kinetic prediction scale.")
        return mu, sig

    def fit_calibration(self, calibration_assays: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
        """Fit finite-sample Split Conformal quantile `q_hat` on calibration records with `measured_log10_kcat`."""
        self.q_hat = None
        self._q_hat_exact = None
        self._q_hat_synced = None
        self.num_calibration_points = 0
        n = len(calibration_assays)
        if n < 2:
            raise ValueError("Split Conformal calibration requires at least 2 held-out assay measurements.")
        rank = math.ceil((n + 1) * (Fraction(1, 1) - self._alpha_fraction))
        if rank > n:
            raise ValueError(
                f"Insufficient calibration data for finite Split Conformal interval at alpha={self.alpha}: "
                f"required order-statistic rank={rank} > n={n}."
            )

        scores_exact: List[Fraction] = []
        for rec in calibration_assays:
            if not isinstance(rec, Mapping):
                raise TypeError("Each calibration assay record must be a Mapping.")
            y_true = _require_finite_float("measured_log10_kcat", rec["measured_log10_kcat"])
            mu, sig = self.predict_point_and_sigma(rec)
            score_f = abs(y_true - mu) / sig
            if not math.isfinite(score_f):
                raise ValueError("Non-finite conformal calibration score.")
            scores_exact.append(abs(Fraction(y_true) - Fraction(mu)) / Fraction(sig))

        scores_exact.sort()
        q_exact = scores_exact[rank - 1]
        q_f = float(q_exact)
        if not math.isfinite(q_f):
            raise ValueError("Non-finite conformal calibration quantile.")
        if Fraction(q_f) < q_exact:
            q_f = math.nextafter(q_f, math.inf)
        self.q_hat = q_f
        self._q_hat_exact = q_exact
        self._q_hat_synced = q_f
        self.num_calibration_points = n
        return {
            "alpha": self.alpha,
            "nominal_coverage": float(Fraction(1, 1) - self._alpha_fraction),
            "num_calibration_points": n,
            "order_statistic_rank": rank,
            "q_hat": self.q_hat,
        }

    def predict_interval(self, record: Mapping[str, Any]) -> Dict[str, Any]:
        if self.q_hat is None:
            raise RuntimeError("Call fit_calibration(...) before predict_interval(...).")
        if not math.isfinite(self.q_hat) or self.q_hat < 0.0:
            raise ValueError(f"Invalid calibrated quantile q_hat={self.q_hat!r}.")
        mu, sig = self.predict_point_and_sigma(record)

        use_exact = self._q_hat_exact is not None and self._q_hat_synced == self.q_hat
        q_exact = self._q_hat_exact if use_exact else Fraction(self.q_hat)
        assert q_exact is not None

        if q_exact == 0:
            half_w = 0.0
            lo = mu
            hi = mu
            width = 0.0
        else:
            mu_q = Fraction(mu)
            sig_q = Fraction(sig)
            half_q = q_exact * sig_q
            lo_q = mu_q - half_q
            hi_q = mu_q + half_q

            lo_exact_f = float(lo_q)
            if math.isfinite(lo_exact_f) and Fraction(lo_exact_f) > lo_q:
                lo_exact_f = math.nextafter(lo_exact_f, -math.inf)
            hi_exact_f = float(hi_q)
            if math.isfinite(hi_exact_f) and Fraction(hi_exact_f) < hi_q:
                hi_exact_f = math.nextafter(hi_exact_f, math.inf)

            # Conservative 1-ULP outward protection against IEEE-754 float64 inward rounding
            half_w = math.nextafter(self.q_hat * sig, math.inf)
            lo = min(lo_exact_f, math.nextafter(mu - half_w, -math.inf))
            hi = max(hi_exact_f, math.nextafter(mu + half_w, math.inf))
            width = hi - lo

        if not all(math.isfinite(v) for v in (mu, sig, half_w, lo, hi, width)) or sig <= 0.0:
            raise ValueError("Non-finite prediction interval bounds.")
        return {
            "predicted_log10_kcat": mu,
            "effective_sigma": sig,
            "lower_log10_kcat": lo,
            "upper_log10_kcat": hi,
            "interval_width_log10": width,
            "nominal_coverage": float(Fraction(1, 1) - self._alpha_fraction),
        }

    def evaluate_coverage(self, test_assays: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
        """Evaluate empirical interval coverage, MAE, RMSE, and calibration gap on held-out test assays."""
        if not test_assays:
            raise ValueError("test_assays must be non-empty.")
        covered = 0
        abs_errs: List[float] = []
        sq_errs: List[float] = []
        widths: List[float] = []
        for rec in test_assays:
            if not isinstance(rec, Mapping):
                raise TypeError("Each test assay record must be a Mapping.")
            y_true = _require_finite_float("measured_log10_kcat", rec["measured_log10_kcat"])
            pred = self.predict_interval(rec)
            mu = float(pred["predicted_log10_kcat"])
            lo = float(pred["lower_log10_kcat"])
            hi = float(pred["upper_log10_kcat"])
            if lo <= y_true <= hi:
                covered += 1
            err = abs(y_true - mu)
            abs_errs.append(err)
            sq_errs.append(err * err)
            widths.append(float(pred["interval_width_log10"]))

        n = len(test_assays)
        emp_cov = float(covered) / float(n)
        nom_cov = float(Fraction(1, 1) - self._alpha_fraction)
        return {
            "num_test_assays": n,
            "nominal_coverage": nom_cov,
            "empirical_coverage": emp_cov,
            "coverage_calibration_error": abs(emp_cov - nom_cov),
            "mae_log10_kcat": sum(abs_errs) / float(n),
            "rmse_log10_kcat": math.sqrt(sum(sq_errs) / float(n)),
            "mean_interval_width_log10": sum(widths) / float(n),
        }
