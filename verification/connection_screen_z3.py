#!/usr/bin/env python3
"""
connection_screen_z3.py - Z3 & Exact-Rational Linearized 1D Interval Multi-Domain Enzyme
Compatibility Screener, SE(3) B-DNA Helical Pullback, Marko-Siggia WLC & Categorical Operators (FormalZym v1.0.0).

Evaluates coordinated 1D outer-envelope & 3D SE(3)+WLC domain-fusion constraints:
  1. Canonical Fail-Closed Assay Window Normalization (`normalize_assay_window`):
     Supports standard keys (`ph_range`, `temp_c_range`, `ionic_strength_m_range`) and short keys
     (`ph`, `temp_c`, `ionic_strength_m`), rejecting unknown keys, dual-key conflicts, non-finite
     values, or inverted bounds (`lo > hi`) identically across 1D and 3D screeners.
  2. Unified B-DNA Helical Groove Phase & Local/Global Coordinate-Frame SE(3) Screw Geometry:
     Distinguishes co-docked global complex coordinates (`"global_complex"`) from per-domain local
     cylindrical B-DNA motif coordinates (`"local_bdna_motif"`, auto-detected via `coordinate_frame="auto"`
     when any terminal port carries a non-zero helical-axis `z` component). Under `"local_bdna_motif"`,
     downstream `dom_b.n_term_xyz` is transformed into `dom_a`'s laboratory B-DNA frame by the rigid-body
     helical screw operator `T_screw(Delta_s) = (R_z(Delta_theta(Delta_s)), (0, 0, 3.4 * Delta_s)^T)`,
     enforcing both endpoint Euclidean steric clearance (`min_clearance_a`) and transverse B-DNA
     double-helix central-axis (`z`-axis) radial chord exclusion (`min_helix_axis_clearance_a`), while
     1D Z3/Fraction screening uses exact rational triangle-inequality lower bounds with aligned
     defaults (`linker_residues_range=(4, 28)`, `phase_tolerance_deg=28.0`, no artificial `+42 A` loop cap)
     so that `3D compatible => 1D compatible` holds strictly as a mathematical outer-envelope relaxation.
"""

from __future__ import annotations

import dataclasses
from fractions import Fraction
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


BDNA_BP_PER_TURN = Fraction(21, 2)  # 10.5 bp / turn
BDNA_DEG_PER_BP = Fraction(360, 1) / BDNA_BP_PER_TURN  # 720/21 = 240/7 ~= 34.2857 deg/bp
THERMAL_DRIFT_PER_DEGC = Fraction(1, 50)  # 0.02 A / degC around 25 C reference
REF_TEMP_C = Fraction(25, 1)
LINEARIZED_1D_CLAIM_SCOPE = "linearized_1d_interval_model_not_3d_all_atom_universal_fiber"
SE3_WLC_CLAIM_SCOPE = "se3_cylindrical_helical_screw_and_wlc_model_not_all_atom_md"
GAS_CONSTANT_KCAL_MOL_K: float = 1.98720425864083e-3
BDNA_AXIAL_RISE_PER_BP_A: float = 3.4
BDNA_DEFAULT_DOCKING_RADIUS_A: float = 11.0
BDNA_DEFAULT_MIN_HELIX_AXIS_CLEARANCE_A: float = 8.5
WLC_PERSISTENCE_LENGTH_A: float = 3.8
WLC_CONTOUR_PER_AA_A: float = 3.6
WLC_MAX_EXTENSION_RATIO: float = 0.92

_VALID_COORDINATE_FRAMES = frozenset({"auto", "global_complex", "local_bdna_motif"})

_ASSAY_KEY_PAIRS: Tuple[Tuple[str, str], ...] = (
    ("ph_range", "ph"),
    ("temp_c_range", "temp_c"),
    ("ionic_strength_m_range", "ionic_strength_m"),
)
_ALLOWED_ASSAY_KEYS = frozenset(k for pair in _ASSAY_KEY_PAIRS for k in pair)

INHIBITORY_METAL_PAIRS = frozenset(
    {
        frozenset({"MG", "CA"}),
        frozenset({"MN", "CA"}),
        frozenset({"ZN", "CU"}),
    }
)


@dataclasses.dataclass(frozen=True)
class DomainPortSpec:
    domain_id: str
    family_id: str
    ec_number: str
    role: str = "catalytic"  # "catalytic" | "dna_binding" | "processivity_clamp" | "helicase_motor"
    sequence: str = ""
    n_term_xyz: Tuple[float, float, float] = (11.0, 0.0, 0.0)
    c_term_xyz: Tuple[float, float, float] = (18.0, 0.0, 0.0)
    dna_footprint_bp: int = 8
    dna_helical_phase_deg: float = 0.0
    substrate_strandness: str = "dsDNA"
    required_metals: Tuple[str, ...] = ("MG",)
    ph_range: Tuple[float, float] = (6.8, 8.2)
    temp_c_range: Tuple[float, float] = (25.0, 45.0)
    ionic_strength_m_range: Tuple[float, float] = (0.05, 0.25)
    coordinate_frame: str = "auto"  # "auto" | "global_complex" | "local_bdna_motif"

    def __post_init__(self) -> None:
        if not isinstance(self.coordinate_frame, str) or self.coordinate_frame not in _VALID_COORDINATE_FRAMES:
            raise ValueError(
                f"Invalid coordinate_frame={self.coordinate_frame!r}; expected one of "
                f"{sorted(_VALID_COORDINATE_FRAMES)}."
            )


def _as_finite_float(val: Any) -> Optional[float]:
    """Convert `val` to finite `float`, rejecting `bool`, `None`, `NaN`, and `±Inf`."""
    if isinstance(val, bool) or val is None:
        return None
    try:
        fv = float(val)
    except (TypeError, ValueError):
        return None
    return fv if math.isfinite(fv) else None


def _as_finite_int(val: Any) -> Optional[int]:
    """Convert `val` to exact integer, rejecting `bool`, `None`, non-integer floats, `NaN`, and `±Inf`."""
    if isinstance(val, bool) or val is None:
        return None
    if isinstance(val, int):
        return val
    try:
        fv = float(val)
    except (TypeError, ValueError):
        return None
    if not math.isfinite(fv) or not fv.is_integer():
        return None
    return int(fv)


def _validate_finite_pair(raw: Any) -> Optional[Tuple[float, float]]:
    if not isinstance(raw, (tuple, list)) or len(raw) != 2:
        return None
    lo = _as_finite_float(raw[0])
    hi = _as_finite_float(raw[1])
    if lo is None or hi is None:
        return None
    return (lo, hi)


def normalize_assay_window(
    assay_window: Optional[Mapping[str, Any]],
) -> Dict[str, Tuple[float, float]]:
    """
    Authoritative fail-closed parser for `assay_window` shared by 1D and 3D B-DNA screeners.
    Accepts canonical keys `{"ph_range", "temp_c_range", "ionic_strength_m_range"}` and short
    aliases `{"ph", "temp_c", "ionic_strength_m"}`. Raises `ValueError("invalid_assay_window_schema:...")`
    immediately on non-Mapping inputs, unknown keys, non-finite/malformed pairs, `lo > hi`,
    or conflicting dual long/short values for the same physical quantity.
    """
    if assay_window is None:
        return {}
    if not isinstance(assay_window, Mapping):
        raise ValueError("invalid_assay_window_schema:not_a_mapping")

    unknown_keys = [
        repr(k) for k in assay_window.keys() if not isinstance(k, str) or k not in _ALLOWED_ASSAY_KEYS
    ]
    if unknown_keys:
        raise ValueError(f"invalid_assay_window_schema:unknown_keys:{','.join(unknown_keys)}")

    parsed_raw: Dict[str, Tuple[float, float]] = {}
    for k, raw_val in assay_window.items():
        pair = _validate_finite_pair(raw_val)
        if pair is None:
            raise ValueError(f"invalid_assay_window_schema:non_finite_or_malformed_pair:{k}")
        if pair[0] > pair[1]:
            raise ValueError(
                f"invalid_assay_window_schema:inverted_interval_bounds:{k}=[{pair[0]:.4f},{pair[1]:.4f}]"
            )
        parsed_raw[k] = pair

    normalized: Dict[str, Tuple[float, float]] = {}
    for long_k, short_k in _ASSAY_KEY_PAIRS:
        has_long = long_k in parsed_raw
        has_short = short_k in parsed_raw
        if has_long and has_short:
            if parsed_raw[long_k] != parsed_raw[short_k]:
                raise ValueError(
                    f"invalid_assay_window_schema:conflicting_dual_keys:{long_k}={parsed_raw[long_k]}!={short_k}={parsed_raw[short_k]}"
                )
            normalized[long_k] = parsed_raw[long_k]
        elif has_long:
            normalized[long_k] = parsed_raw[long_k]
        elif has_short:
            normalized[long_k] = parsed_raw[short_k]

    return normalized


def _validate_finite_xyz(raw: Any) -> Optional[Tuple[float, float, float]]:
    if not isinstance(raw, (tuple, list)) or len(raw) != 3:
        return None
    x = _as_finite_float(raw[0])
    y = _as_finite_float(raw[1])
    z = _as_finite_float(raw[2])
    if x is None or y is None or z is None:
        return None
    return (x, y, z)


def _validate_domain_port_finiteness(dom: DomainPortSpec, label: str) -> Optional[str]:
    for attr in ("ph_range", "temp_c_range", "ionic_strength_m_range"):
        if _validate_finite_pair(getattr(dom, attr, None)) is None:
            return f"{label}.{attr}"
    for xyz_attr in ("n_term_xyz", "c_term_xyz"):
        if _validate_finite_xyz(getattr(dom, xyz_attr, None)) is None:
            return f"{label}.{xyz_attr}"
    fp = _as_finite_int(getattr(dom, "dna_footprint_bp", None))
    if fp is None or fp < 0:
        return f"{label}.dna_footprint_bp"
    if _as_finite_float(getattr(dom, "dna_helical_phase_deg", None)) is None:
        return f"{label}.dna_helical_phase_deg"
    return None


def _resolve_pair_coordinate_frame(dom_a: DomainPortSpec, dom_b: DomainPortSpec) -> str:
    """
    Resolve effective coordinate frame (`"global_complex"` vs `"local_bdna_motif"`) for `(dom_a, dom_b)`.
    Fails closed with `ValueError` on invalid `coordinate_frame` values or conflicting explicit frames.
    Under `"auto"`, selects `"local_bdna_motif"` iff any terminal port carries a non-zero helical-axis
    `z` component (`abs(z) > 1e-12`).
    """
    fa = getattr(dom_a, "coordinate_frame", "auto")
    fb = getattr(dom_b, "coordinate_frame", "auto")
    if not isinstance(fa, str) or fa not in _VALID_COORDINATE_FRAMES:
        raise ValueError(
            f"Invalid dom_a.coordinate_frame={fa!r}; expected one of {sorted(_VALID_COORDINATE_FRAMES)}."
        )
    if not isinstance(fb, str) or fb not in _VALID_COORDINATE_FRAMES:
        raise ValueError(
            f"Invalid dom_b.coordinate_frame={fb!r}; expected one of {sorted(_VALID_COORDINATE_FRAMES)}."
        )
    if {fa, fb} == {"global_complex", "local_bdna_motif"}:
        raise ValueError(
            f"Conflicting explicit coordinate_frame between dom_a ({fa!r}) and dom_b ({fb!r})."
        )
    if "local_bdna_motif" in (fa, fb):
        return "local_bdna_motif"
    if "global_complex" in (fa, fb):
        return "global_complex"
    has_nonzero_z = any(
        abs(float(z)) > 1e-12
        for z in (
            dom_a.n_term_xyz[2],
            dom_a.c_term_xyz[2],
            dom_b.n_term_xyz[2],
            dom_b.c_term_xyz[2],
        )
    )
    return "local_bdna_motif" if has_nonzero_z else "global_complex"


def _euclidean_distance(a: Sequence[float], b: Sequence[float]) -> float:
    if len(a) != len(b) or not a:
        return math.nan
    coords_a = [_as_finite_float(x) for x in a]
    coords_b = [_as_finite_float(y) for y in b]
    if any(v is None for v in coords_a) or any(v is None for v in coords_b):
        return math.nan
    return math.sqrt(sum((float(x) - float(y)) ** 2 for x, y in zip(coords_a, coords_b)))


def _min_chord_transverse_axis_distance(
    a_xyz: Sequence[float],
    b_xyz: Sequence[float],
) -> float:
    """
    Compute exact minimum transverse radial distance from the 3D linker chord `[a_xyz, b_xyz]`
    projected onto the `xy`-plane (`a_perp = (x_A, y_A)`, `b_perp = (x_B, y_B)`) to the B-DNA
    central helical axis `(0, 0, z)`:
      - If `||v||_2^2 <= 1e-30` (`v = b_perp - a_perp`), returns `sqrt(x_A^2 + y_A^2)`,
      - Otherwise `u* = clip(-(a_perp . v) / ||v||_2^2, 0.0, 1.0)`, returns `||a_perp + u* v||_2`.
    """
    xa, ya = float(a_xyz[0]), float(a_xyz[1])
    xb, yb = float(b_xyz[0]), float(b_xyz[1])
    vx = xb - xa
    vy = yb - ya
    v_norm_sq = vx * vx + vy * vy
    if v_norm_sq <= 1e-30:
        return math.hypot(xa, ya)
    u_star = min(1.0, max(0.0, -(xa * vx + ya * vy) / v_norm_sq))
    return math.hypot(xa + u_star * vx, ya + u_star * vy)


def _strandness_compatible(s_a: str, s_b: str) -> bool:
    sa, sb = s_a.strip().lower(), s_b.strip().lower()
    if sa == sb or sa == "any" or sb == "any":
        return True
    compatible_pairs = {
        frozenset({"dsdna", "nicked_dsdna"}),
        frozenset({"ssdna", "replication_fork"}),
        frozenset({"dsdna", "replication_fork"}),
    }
    return frozenset({sa, sb}) in compatible_pairs


def _metals_compatible(m_a: Sequence[str], m_b: Sequence[str]) -> Tuple[bool, Optional[str]]:
    set_a = {m.strip().upper() for m in m_a if m.strip() and m.strip().upper() != "NONE"}
    set_b = {m.strip().upper() for m in m_b if m.strip() and m.strip().upper() != "NONE"}
    for ma in set_a:
        for mb in set_b:
            if frozenset({ma, mb}) in INHIBITORY_METAL_PAIRS:
                return False, f"inhibitory_metal_conflict:{ma}_vs_{mb}"
    return True, None


def _signed_helical_phase_error_q(delta_s: int, phi_a_q: Fraction, phi_b_q: Fraction) -> Fraction:
    """
    Compute exact rational signed helical groove phase error in `[-180, 180)`:
        `((240 / 7) * delta_s - (phi_B - phi_A)) mod 360` folded symmetrically to `[-180, 180)`.
    Note `abs()` at `-180` equals `180`, matching `+180` symmetrically.
    """
    raw_q = BDNA_DEG_PER_BP * Fraction(int(delta_s), 1) - (phi_b_q - phi_a_q)
    return ((raw_q + Fraction(180, 1)) % Fraction(360, 1)) - Fraction(180, 1)


def _se3_transform_local_bdna_port(
    n_term_b_xyz: Tuple[float, float, float],
    delta_s: int,
    rotation_deg: float,
) -> Tuple[float, float, float]:
    """
    Apply rigid-body B-DNA cylindrical screw operator `T_screw(Delta_s) in SE(3)` to `dom_b.n_term_xyz`:
        `r_{N,B}^{lab}(Delta_s) = R_z(rotation_deg) * r_{N,B} + (0, 0, 3.4 * Delta_s)^T`.
    """
    xb, yb, zb = float(n_term_b_xyz[0]), float(n_term_b_xyz[1]), float(n_term_b_xyz[2])
    rad = math.radians(float(rotation_deg))
    cos_t = math.cos(rad)
    sin_t = math.sin(rad)
    x_lab = xb * cos_t - yb * sin_t
    y_lab = xb * sin_t + yb * cos_t
    z_lab = zb + BDNA_AXIAL_RISE_PER_BP_A * float(delta_s)
    return (x_lab, y_lab, z_lab)


def _solve_fiber_with_z3_or_fraction(
    *,
    terminal_dist_angstrom: float,
    temp_hi_c: float,
    temp_lo_c: Optional[float] = None,
    min_clearance_a: float = 4.5,
    thermal_expansion_coeff: float = 0.02,
    footprint_a_bp: int,
    phase_a_deg: float,
    phase_b_deg: float,
    linker_residues_range: Tuple[int, int],
    bp_gap_range: Tuple[int, int],
    phase_tolerance_deg: Optional[float],
    coordinate_frame: str = "global_complex",
    c_term_a_xyz: Tuple[float, float, float] = (11.0, 0.0, 0.0),
    n_term_b_xyz: Tuple[float, float, float] = (11.0, 0.0, 0.0),
    max_loop_slack_a: Optional[float] = None,
) -> Dict[str, Any]:
    """
    Solve linearized 1D interval & B-DNA helical-phase outer-envelope constraints for integer
    `(linker_len, B)` where `B = Delta_s = f_A + Delta_b` (`Delta_b in bp_gap_range`) over
    `T in [temp_lo_c, temp_hi_c]` via Z3 SMT (when installed) or exact `fractions.Fraction`:
      - Under `"global_complex"`:
          * Clash-free clearance: `d_0 - alpha * max_T |T - 25| >= min_clearance_a`
          * Reach envelope:       `max(d_0 + Delta_th, 3.4 * B) <= 3.6 * L`
      - Under `"local_bdna_motif"`:
          * Exact rational Cauchy-Schwarz supporting hyperplanes to the triangle-inequality lower bound
            `d_{1D,lo}(B) = sqrt((|r_{perp,A} - r_{perp,B}|)^2 + (3.4 * B + z_{N,B} - z_{C,A})^2) <= d_{3D}(B)`:
            `3.6 * L >= d_{1D,lo}(B) + Delta_th`
          * Phase-consistent transverse envelope `d_{perp,max}` + Pythagorean axial clearance lower bound
            `|3.4 * B + z_{N,B} - z_{C,A}| >= sqrt(max(0, (min_clearance_a + Delta_th)^2 - d_{perp,max}^2))`
      - Optional upper loop-slack bound (disabled by default: `max_loop_slack_a=None` so `3D => 1D` holds strictly)
      - B-DNA helical groove phase alignment (when `phase_tolerance_deg is not None`):
        `|(240/7) * B - 360 * K - ((phi_B - phi_A) mod 360)| <= tol`.
    """
    t_hi_f = _as_finite_float(temp_hi_c)
    t_lo_f = _as_finite_float(temp_hi_c if temp_lo_c is None else temp_lo_c)
    d0_f = _as_finite_float(terminal_dist_angstrom)
    clr_f = _as_finite_float(min_clearance_a)
    alpha_f = _as_finite_float(thermal_expansion_coeff)
    tol_f = 0.0 if phase_tolerance_deg is None else _as_finite_float(phase_tolerance_deg)
    slack_f = 0.0 if max_loop_slack_a is None else _as_finite_float(max_loop_slack_a)
    pa_f = _as_finite_float(phase_a_deg)
    pb_f = _as_finite_float(phase_b_deg)
    fp_i = _as_finite_int(footprint_a_bp)
    ca_xyz = _validate_finite_xyz(c_term_a_xyz)
    nb_xyz = _validate_finite_xyz(n_term_b_xyz)

    if (
        any(v is None for v in (t_hi_f, t_lo_f, d0_f, clr_f, alpha_f, tol_f, slack_f, pa_f, pb_f, ca_xyz, nb_xyz))
        or fp_i is None
        or fp_i < 0
        or coordinate_frame not in ("global_complex", "local_bdna_motif")
        or not isinstance(linker_residues_range, (tuple, list))
        or len(linker_residues_range) != 2
        or not isinstance(bp_gap_range, (tuple, list))
        or len(bp_gap_range) != 2
    ):
        return {
            "satisfiable": False,
            "solver_backend": "invalid_parameter_guard",
            "reason": "nonfinite_or_invalid_screening_inputs",
        }

    l_min_i = _as_finite_int(linker_residues_range[0])
    l_max_i = _as_finite_int(linker_residues_range[1])
    bp_lo_i = _as_finite_int(bp_gap_range[0])
    bp_hi_i = _as_finite_int(bp_gap_range[1])
    if any(v is None for v in (l_min_i, l_max_i, bp_lo_i, bp_hi_i)):
        return {
            "satisfiable": False,
            "solver_backend": "invalid_parameter_guard",
            "reason": "nonfinite_linker_or_bp_bounds",
        }

    assert t_lo_f is not None and t_hi_f is not None and d0_f is not None and clr_f is not None
    assert alpha_f is not None and tol_f is not None and slack_f is not None
    assert pa_f is not None and pb_f is not None and ca_xyz is not None and nb_xyz is not None
    assert l_min_i is not None and l_max_i is not None and bp_lo_i is not None and bp_hi_i is not None

    if t_lo_f > t_hi_f or tol_f < 0.0 or slack_f < 0.0 or alpha_f < 0.0 or clr_f < 0.0 or bp_lo_i < 0:
        return {
            "satisfiable": False,
            "solver_backend": "invalid_parameter_guard",
            "reason": "inverted_or_negative_screening_inputs",
        }

    l_min, l_max = int(l_min_i), int(l_max_i)
    if l_min <= 0 or l_min > l_max or int(bp_lo_i) > int(bp_hi_i):
        return {
            "satisfiable": False,
            "solver_backend": "invalid_parameter_guard",
            "reason": "empty_linker_or_bp_integer_bounds",
        }

    # Unified step interval with 3D SE(3) pullback: B = Delta_s = f_A + Delta_b for Delta_b in bp_gap_range
    bp_min = int(fp_i) + int(bp_lo_i)
    bp_max = int(fp_i) + int(bp_hi_i)

    d0_q = Fraction(d0_f)
    t_lo_q = Fraction(t_lo_f)
    t_hi_q = Fraction(t_hi_f)
    drift_coeff_q = THERMAL_DRIFT_PER_DEGC if abs(alpha_f - 0.02) <= 1e-15 else Fraction(alpha_f)
    max_abs_dt_q = max(abs(t_lo_q - REF_TEMP_C), abs(t_hi_q - REF_TEMP_C))
    thermal_shift_q = drift_coeff_q * max_abs_dt_q

    min_clearance_dist_q = d0_q - thermal_shift_q
    req_dist_q = d0_q + thermal_shift_q
    clearance_thresh_q = Fraction(clr_f)
    max_linker_contour_q = Fraction(18, 5) * l_max
    slack_q: Optional[Fraction] = None if max_loop_slack_a is None else Fraction(slack_f)

    pa_q = Fraction(pa_f)
    pb_q = Fraction(pb_f)
    target_q = (pb_q - pa_q) % Fraction(360, 1)
    tol_q: Optional[Fraction] = None if phase_tolerance_deg is None else Fraction(tol_f)

    eff_tol_for_k = Fraction(180, 1) if tol_q is None else tol_q
    k_lo = min(-8, int(math.floor(float(BDNA_DEG_PER_BP * bp_min - target_q - eff_tol_for_k) / 360.0)) - 1)
    k_hi = max(16, int(math.ceil(float(BDNA_DEG_PER_BP * bp_max - target_q + eff_tol_for_k) / 360.0)) + 1)

    is_local_motif = coordinate_frame == "local_bdna_motif"
    x_ca, y_ca, z_ca = ca_xyz
    x_nb, y_nb, z_nb = nb_xyz
    r_perp_a = math.hypot(x_ca, y_ca)
    r_perp_b = math.hypot(x_nb, y_nb)
    d_rad_lo = abs(r_perp_a - r_perp_b)
    dz0_q = Fraction(z_nb) - Fraction(z_ca)
    c_ax_q = Fraction(0, 1)
    d_perp_max = r_perp_a + r_perp_b
    reach_planes: List[Tuple[Fraction, Fraction]] = []
    phase_ok_steps: List[int] = []

    if is_local_motif:
        if tol_q is None:
            phase_ok_steps = list(range(bp_min, bp_max + 1))
            eff_err_max_deg = 180.0
        else:
            phase_ok_steps = [
                s_bp
                for s_bp in range(bp_min, bp_max + 1)
                if abs(_signed_helical_phase_error_q(s_bp, pa_q, pb_q)) <= tol_q
            ]
            eff_err_max_deg = max(
                (float(abs(_signed_helical_phase_error_q(s_bp, pa_q, pb_q))) for s_bp in phase_ok_steps),
                default=float(tol_q),
            )

        if r_perp_a <= 1e-15 or r_perp_b <= 1e-15:
            d_perp_max = r_perp_a + r_perp_b
        else:
            theta_a_deg = math.degrees(math.atan2(y_ca, x_ca))
            theta_b_deg = math.degrees(math.atan2(y_nb, x_nb))
            dtheta0_deg = ((theta_b_deg - theta_a_deg + 180.0) % 360.0) - 180.0
            gamma_max_deg = 180.0 if tol_q is None else min(180.0, abs(dtheta0_deg) + eff_err_max_deg)
            d_perp_max = math.sqrt(
                max(
                    0.0,
                    r_perp_a * r_perp_a
                    + r_perp_b * r_perp_b
                    - 2.0 * r_perp_a * r_perp_b * math.cos(math.radians(gamma_max_deg)),
                )
            )

        req_clr_3d = float(clearance_thresh_q + thermal_shift_q)
        if req_clr_3d > d_perp_max:
            c_axial_pyth = math.sqrt(max(0.0, req_clr_3d * req_clr_3d - d_perp_max * d_perp_max))
            c_ax_q = max(Fraction(0, 1), Fraction(c_axial_pyth) - Fraction(1, 10**9))

        # Exact rational Cauchy-Schwarz supporting hyperplanes (alpha^2 + beta^2 <= 1) for d_{1D,lo}(B)
        reach_planes.append((Fraction(17, 5), dz0_q + thermal_shift_q))
        reach_planes.append((-Fraction(17, 5), -dz0_q + thermal_shift_q))
        if d_rad_lo > 0.0:
            drad_lo_q = max(Fraction(0, 1), Fraction(d_rad_lo) - Fraction(1, 10**9))
            reach_planes.append((Fraction(0, 1), drad_lo_q + thermal_shift_q))
            scale_n = 10**9
            for b0 in range(bp_min, bp_max + 1):
                u0_f = float(Fraction(17, 5) * b0 + dz0_q)
                r0_f = math.hypot(float(drad_lo_q), u0_f)
                if r0_f <= 0.0:
                    continue
                a_int = int(math.floor(float(drad_lo_q) / r0_f * scale_n))
                b_abs = int(math.floor(abs(u0_f) / r0_f * scale_n))
                while a_int * a_int + b_abs * b_abs > scale_n * scale_n:
                    if a_int >= b_abs and a_int > 0:
                        a_int -= 1
                    elif b_abs > 0:
                        b_abs -= 1
                b_int = b_abs if u0_f >= 0.0 else -b_abs
                alpha_cs_q = Fraction(a_int, scale_n)
                beta_cs_q = Fraction(b_int, scale_n)
                reach_planes.append(
                    (
                        beta_cs_q * Fraction(17, 5),
                        alpha_cs_q * drad_lo_q + beta_cs_q * dz0_q + thermal_shift_q,
                    )
                )

    def _local_motif_witness_metrics(sol_s_val: int) -> Tuple[float, float, float]:
        d1d_val = math.hypot(d_rad_lo, BDNA_AXIAL_RISE_PER_BP_A * float(sol_s_val) + (z_nb - z_ca))
        t_shift_f = float(thermal_shift_q)
        return (
            round(d1d_val, 3),
            round(d1d_val - t_shift_f, 3),
            round(d1d_val + t_shift_f, 3),
        )

    def _local_motif_unsat_reason() -> Tuple[str, float]:
        if phase_ok_steps and c_ax_q > 0 and all(
            abs(Fraction(17, 5) * s_bp + dz0_q) < c_ax_q for s_bp in phase_ok_steps
        ):
            max_clr = max(
                math.hypot(d_perp_max, float(Fraction(17, 5) * s_bp + dz0_q)) - float(thermal_shift_q)
                for s_bp in phase_ok_steps
            )
            min_d1d = min(
                math.hypot(d_rad_lo, BDNA_AXIAL_RISE_PER_BP_A * float(s_bp) + (z_nb - z_ca))
                for s_bp in phase_ok_steps
            )
            return f"steric_terminal_clash:{max_clr:.2f}A<{clr_f:.2f}A", round(min_d1d, 3)
        cand_steps = phase_ok_steps if phase_ok_steps else list(range(bp_min, bp_max + 1))
        ref_d1d = min(
            math.hypot(d_rad_lo, BDNA_AXIAL_RISE_PER_BP_A * float(s_bp) + (z_nb - z_ca))
            for s_bp in cand_steps
        )
        return "unsat_linker_reach_or_bdna_helical_phase", round(ref_d1d, 3)

    try:
        import z3  # type: ignore

        s = z3.Solver()
        L = z3.Int("linker_len")
        B = z3.Int("delta_bp")
        K = z3.Int("helical_turn_k")

        s.add(L >= l_min, L <= l_max)
        s.add(B >= bp_min, B <= bp_max)
        s.add(K >= k_lo, K <= k_hi)

        if not is_local_motif:
            # Global co-docked complex coordinates: static port clearance & span
            s.add(z3.RealVal(min_clearance_dist_q) >= z3.RealVal(clearance_thresh_q))
            s.add(z3.RealVal(req_dist_q) <= z3.RealVal(max_linker_contour_q))
            s.add(z3.RealVal(Fraction(18, 5)) * z3.ToReal(L) >= z3.RealVal(req_dist_q))
            s.add(z3.RealVal(Fraction(18, 5)) * z3.ToReal(L) >= z3.RealVal(Fraction(17, 5)) * z3.ToReal(B))
            if slack_q is not None:
                s.add(
                    z3.RealVal(Fraction(18, 5)) * z3.ToReal(L)
                    <= z3.RealVal(req_dist_q + slack_q) + z3.RealVal(Fraction(17, 5)) * z3.ToReal(B)
                )
        else:
            # Local B-DNA motif coordinates: SE(3) triangle-inequality axial/radial relaxation
            if c_ax_q > 0:
                dz_expr = z3.RealVal(Fraction(17, 5)) * z3.ToReal(B) + z3.RealVal(dz0_q)
                dz_min_q = Fraction(17, 5) * bp_min + dz0_q
                dz_max_q = Fraction(17, 5) * bp_max + dz0_q
                if dz_min_q > -c_ax_q:
                    s.add(dz_expr >= z3.RealVal(c_ax_q))
                elif dz_max_q < c_ax_q:
                    s.add(dz_expr <= z3.RealVal(-c_ax_q))
                elif hasattr(z3, "Or"):
                    s.add(z3.Or(dz_expr >= z3.RealVal(c_ax_q), dz_expr <= z3.RealVal(-c_ax_q)))
            for slope_q, const_q in reach_planes:
                s.add(
                    z3.RealVal(Fraction(18, 5)) * z3.ToReal(L)
                    >= z3.RealVal(slope_q) * z3.ToReal(B) + z3.RealVal(const_q)
                )
            if slack_q is not None:
                d_rad_hi_q = Fraction(r_perp_a + r_perp_b) + Fraction(1, 10**9)
                dz_abs_min_q = Fraction(17, 5) * bp_min + dz0_q
                if dz_abs_min_q >= 0:
                    s.add(
                        z3.RealVal(Fraction(18, 5)) * z3.ToReal(L)
                        <= z3.RealVal(d_rad_hi_q + dz0_q + thermal_shift_q + slack_q)
                        + z3.RealVal(Fraction(17, 5)) * z3.ToReal(B)
                    )
                elif (Fraction(17, 5) * bp_max + dz0_q) <= 0:
                    s.add(
                        z3.RealVal(Fraction(18, 5)) * z3.ToReal(L)
                        <= z3.RealVal(d_rad_hi_q - dz0_q + thermal_shift_q + slack_q)
                        - z3.RealVal(Fraction(17, 5)) * z3.ToReal(B)
                    )
                elif hasattr(z3, "Or"):
                    ub_pos = (
                        z3.RealVal(d_rad_hi_q + dz0_q + thermal_shift_q + slack_q)
                        + z3.RealVal(Fraction(17, 5)) * z3.ToReal(B)
                    )
                    ub_neg = (
                        z3.RealVal(d_rad_hi_q - dz0_q + thermal_shift_q + slack_q)
                        - z3.RealVal(Fraction(17, 5)) * z3.ToReal(B)
                    )
                    s.add(
                        z3.Or(
                            z3.RealVal(Fraction(18, 5)) * z3.ToReal(L) <= ub_pos,
                            z3.RealVal(Fraction(18, 5)) * z3.ToReal(L) <= ub_neg,
                        )
                    )

        if tol_q is not None:
            phase_err = (
                z3.RealVal(BDNA_DEG_PER_BP) * z3.ToReal(B)
                - z3.RealVal(360) * z3.ToReal(K)
                - z3.RealVal(target_q)
            )
            s.add(phase_err <= z3.RealVal(tol_q))
            s.add(phase_err >= -z3.RealVal(tol_q))

        chk = s.check()
        if chk == z3.sat:
            m = s.model()
            sol_l = int(m[L].as_long())
            sol_s = int(m[B].as_long())
            sol_gap = sol_s - int(fp_i)
            actual_phase = float((BDNA_DEG_PER_BP * sol_s) % 360)
            signed_err_q = _signed_helical_phase_error_q(sol_s, pa_q, pb_q)
            if is_local_motif:
                wit_d, wit_clr, wit_req = _local_motif_witness_metrics(sol_s)
            else:
                wit_d = round(float(d0_q), 3)
                wit_clr = round(float(min_clearance_dist_q), 3)
                wit_req = round(float(req_dist_q), 3)
            return {
                "satisfiable": True,
                "solver_backend": "z3_universal_fiber",
                "witness_linker_len_aa": sol_l,
                "witness_delta_bp": sol_gap,
                "witness_effective_step_bp": sol_s,
                "helical_phase_at_b_deg": round(actual_phase, 3),
                "signed_phase_error_deg": round(float(signed_err_q), 4),
                "phase_error_deg": round(float(abs(signed_err_q)), 4),
                "witness_terminal_distance_angstrom": wit_d,
                "min_thermal_clearance_angstrom": wit_clr,
                "required_reach_angstrom": wit_req,
            }
        if is_local_motif:
            fail_reason, fail_d = _local_motif_unsat_reason()
        else:
            fail_reason = (
                f"steric_terminal_clash:{float(min_clearance_dist_q):.2f}A<{clr_f:.2f}A"
                if min_clearance_dist_q < clearance_thresh_q
                else "unsat_linker_reach_or_bdna_helical_phase"
            )
            fail_d = round(float(d0_q), 3)
        return {
            "satisfiable": False,
            "solver_backend": "z3_universal_fiber",
            "reason": fail_reason,
            "witness_terminal_distance_angstrom": fail_d,
        }
    except ImportError:
        pass

    # Exact Fraction deterministic solver path when z3-solver is unavailable
    if not is_local_motif:
        if min_clearance_dist_q < clearance_thresh_q:
            return {
                "satisfiable": False,
                "solver_backend": "fraction_universal_fiber",
                "reason": f"steric_terminal_clash:{float(min_clearance_dist_q):.2f}A<{clr_f:.2f}A",
                "witness_terminal_distance_angstrom": round(float(d0_q), 3),
            }
        if req_dist_q > max_linker_contour_q:
            return {
                "satisfiable": False,
                "solver_backend": "fraction_universal_fiber",
                "reason": "unsat_linker_reach_or_bdna_helical_phase",
                "witness_terminal_distance_angstrom": round(float(d0_q), 3),
            }

    d_rad_hi_frac = Fraction(r_perp_a + r_perp_b) + Fraction(1, 10**9)
    for sol_s in range(bp_min, bp_max + 1):
        raw_phase = BDNA_DEG_PER_BP * sol_s
        if tol_q is not None:
            phase_ok = False
            for k_turn in range(k_lo, k_hi + 1):
                if abs(raw_phase - Fraction(360 * k_turn, 1) - target_q) <= tol_q:
                    phase_ok = True
                    break
            if not phase_ok:
                continue

        if is_local_motif:
            dz_s_q = Fraction(17, 5) * sol_s + dz0_q
            if c_ax_q > 0 and abs(dz_s_q) < c_ax_q:
                continue
            for sol_l in range(l_min, l_max + 1):
                reach_q = Fraction(18, 5) * sol_l
                if not all(reach_q >= slope_q * sol_s + const_q for slope_q, const_q in reach_planes):
                    continue
                if slack_q is not None and reach_q > d_rad_hi_frac + abs(dz_s_q) + thermal_shift_q + slack_q:
                    continue
                signed_err_q = _signed_helical_phase_error_q(sol_s, pa_q, pb_q)
                wit_d, wit_clr, wit_req = _local_motif_witness_metrics(sol_s)
                return {
                    "satisfiable": True,
                    "solver_backend": "fraction_universal_fiber",
                    "witness_linker_len_aa": sol_l,
                    "witness_delta_bp": sol_s - int(fp_i),
                    "witness_effective_step_bp": sol_s,
                    "helical_phase_at_b_deg": round(float(raw_phase % 360), 3),
                    "signed_phase_error_deg": round(float(signed_err_q), 4),
                    "phase_error_deg": round(float(abs(signed_err_q)), 4),
                    "witness_terminal_distance_angstrom": wit_d,
                    "min_thermal_clearance_angstrom": wit_clr,
                    "required_reach_angstrom": wit_req,
                }
        else:
            axial_q = Fraction(17, 5) * sol_s
            for sol_l in range(l_min, l_max + 1):
                reach_q = Fraction(18, 5) * sol_l
                if (
                    reach_q >= req_dist_q
                    and reach_q >= axial_q
                    and (slack_q is None or reach_q <= req_dist_q + axial_q + slack_q)
                ):
                    signed_err_q = _signed_helical_phase_error_q(sol_s, pa_q, pb_q)
                    return {
                        "satisfiable": True,
                        "solver_backend": "fraction_universal_fiber",
                        "witness_linker_len_aa": sol_l,
                        "witness_delta_bp": sol_s - int(fp_i),
                        "witness_effective_step_bp": sol_s,
                        "helical_phase_at_b_deg": round(float(raw_phase % 360), 3),
                        "signed_phase_error_deg": round(float(signed_err_q), 4),
                        "phase_error_deg": round(float(abs(signed_err_q)), 4),
                        "witness_terminal_distance_angstrom": round(float(d0_q), 3),
                        "min_thermal_clearance_angstrom": round(float(min_clearance_dist_q), 3),
                        "required_reach_angstrom": round(float(req_dist_q), 3),
                    }

    if is_local_motif:
        fail_reason, fail_d = _local_motif_unsat_reason()
    else:
        fail_reason = "unsat_linker_reach_or_bdna_helical_phase"
        fail_d = round(float(d0_q), 3)
    return {
        "satisfiable": False,
        "solver_backend": "fraction_universal_fiber",
        "reason": fail_reason,
        "witness_terminal_distance_angstrom": fail_d,
    }


def _intersect_domain_and_assay_intervals(
    dom_a: DomainPortSpec,
    dom_b: DomainPortSpec,
    norm_window: Mapping[str, Tuple[float, float]],
) -> Tuple[bool, Optional[str], Tuple[float, float], Tuple[float, float], Tuple[float, float]]:
    """
    Check domain interval ordering (`lo <= hi`) and compute `(pH, temp_c, ionic_strength_m)`
    intersection across `dom_a`, `dom_b`, and `norm_window`.
    """
    for rng in (
        dom_a.ph_range,
        dom_b.ph_range,
        dom_a.temp_c_range,
        dom_b.temp_c_range,
        dom_a.ionic_strength_m_range,
        dom_b.ionic_strength_m_range,
    ):
        if float(rng[0]) > float(rng[1]):
            return (
                False,
                f"inverted_interval_bounds:[{float(rng[0]):.3f},{float(rng[1]):.3f}]",
                (0.0, -1.0),
                (0.0, -1.0),
                (0.0, -1.0),
            )

    ph_lo = max(
        float(dom_a.ph_range[0]),
        float(dom_b.ph_range[0]),
        *([float(norm_window["ph_range"][0])] if "ph_range" in norm_window else []),
    )
    ph_hi = min(
        float(dom_a.ph_range[1]),
        float(dom_b.ph_range[1]),
        *([float(norm_window["ph_range"][1])] if "ph_range" in norm_window else []),
    )
    t_lo = max(
        float(dom_a.temp_c_range[0]),
        float(dom_b.temp_c_range[0]),
        *([float(norm_window["temp_c_range"][0])] if "temp_c_range" in norm_window else []),
    )
    t_hi = min(
        float(dom_a.temp_c_range[1]),
        float(dom_b.temp_c_range[1]),
        *([float(norm_window["temp_c_range"][1])] if "temp_c_range" in norm_window else []),
    )
    i_lo = max(
        float(dom_a.ionic_strength_m_range[0]),
        float(dom_b.ionic_strength_m_range[0]),
        *([float(norm_window["ionic_strength_m_range"][0])] if "ionic_strength_m_range" in norm_window else []),
    )
    i_hi = min(
        float(dom_a.ionic_strength_m_range[1]),
        float(dom_b.ionic_strength_m_range[1]),
        *([float(norm_window["ionic_strength_m_range"][1])] if "ionic_strength_m_range" in norm_window else []),
    )

    if ph_lo > ph_hi or t_lo > t_hi or i_lo > i_hi or i_hi < 0.0 or (t_hi + 273.15) <= 0.0:
        return (
            False,
            f"disjoint_assay_ranges:pH=[{ph_lo:.2f},{ph_hi:.2f}],T=[{t_lo:.1f},{t_hi:.1f}],I=[{i_lo:.3f},{i_hi:.3f}]",
            (ph_lo, ph_hi),
            (t_lo, t_hi),
            (i_lo, i_hi),
        )
    return True, None, (ph_lo, ph_hi), (t_lo, t_hi), (i_lo, i_hi)


def screen_domain_pair_universal_fiber(
    dom_a: DomainPortSpec,
    dom_b: DomainPortSpec,
    *,
    assay_window: Optional[Mapping[str, Tuple[float, float]]] = None,
    linker_residues_range: Tuple[int, int] = (4, 28),
    bp_gap_range: Tuple[int, int] = (4, 24),
    phase_tolerance_deg: Optional[float] = 28.0,
    min_clearance_a: float = 4.5,
    thermal_expansion_coeff: float = 0.02,
    max_loop_slack_a: Optional[float] = None,
) -> Dict[str, Any]:
    """
    Screen ordered domain fusion `dom_a (N-term) --[linker]--> dom_b (C-term)` under the
    linearized 1D interval & B-DNA helical-phase outer-envelope compatibility model.
    """
    bad_field = _validate_domain_port_finiteness(dom_a, "dom_a") or _validate_domain_port_finiteness(dom_b, "dom_b")
    if bad_field is not None:
        return {
            "compatible": False,
            "interval_feasible": False,
            "endpoint_feasible": False,
            "nonempty_parameters": False,
            "universal_fiber_nonempty": None,
            "checked_temperature_c": None,
            "solver_backend": "parameter_finiteness_precheck",
            "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
            "failure_stage": "non_finite_domain_parameter",
            "reason": f"non_finite_domain_parameter:{bad_field}",
        }

    resolved_frame = _resolve_pair_coordinate_frame(dom_a, dom_b)

    try:
        norm_window = normalize_assay_window(assay_window)
    except ValueError as exc:
        return {
            "compatible": False,
            "interval_feasible": False,
            "endpoint_feasible": False,
            "nonempty_parameters": False,
            "universal_fiber_nonempty": None,
            "checked_temperature_c": None,
            "solver_backend": "assay_window_schema_precheck",
            "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "failure_stage": "invalid_assay_window_schema",
            "reason": str(exc),
        }

    if (
        not isinstance(linker_residues_range, (tuple, list))
        or len(linker_residues_range) != 2
        or _as_finite_int(linker_residues_range[0]) is None
        or _as_finite_int(linker_residues_range[1]) is None
    ):
        bad_knob: Optional[str] = "linker_residues_range"
    elif (
        not isinstance(bp_gap_range, (tuple, list))
        or len(bp_gap_range) != 2
        or _as_finite_int(bp_gap_range[0]) is None
        or _as_finite_int(bp_gap_range[1]) is None
    ):
        bad_knob = "bp_gap_range"
    elif phase_tolerance_deg is not None and _as_finite_float(phase_tolerance_deg) is None:
        bad_knob = "phase_tolerance_deg"
    elif max_loop_slack_a is not None and _as_finite_float(max_loop_slack_a) is None:
        bad_knob = "max_loop_slack_a"
    elif _as_finite_float(min_clearance_a) is None:
        bad_knob = "min_clearance_a"
    elif _as_finite_float(thermal_expansion_coeff) is None:
        bad_knob = "thermal_expansion_coeff"
    else:
        bad_knob = None

    if bad_knob is not None:
        return {
            "compatible": False,
            "interval_feasible": False,
            "endpoint_feasible": False,
            "nonempty_parameters": False,
            "universal_fiber_nonempty": None,
            "checked_temperature_c": None,
            "solver_backend": "parameter_finiteness_precheck",
            "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "failure_stage": "non_finite_domain_parameter",
            "reason": f"non_finite_domain_parameter:{bad_knob}",
        }

    assay_ok, assay_err, (ph_lo, ph_hi), (t_lo, t_hi), (i_lo, i_hi) = _intersect_domain_and_assay_intervals(
        dom_a, dom_b, norm_window
    )
    checked_temp = [float(t_lo), float(t_hi)]
    if not assay_ok:
        return {
            "compatible": False,
            "interval_feasible": False,
            "endpoint_feasible": False,
            "nonempty_parameters": False,
            "universal_fiber_nonempty": None,
            "checked_temperature_c": checked_temp,
            "solver_backend": "assay_interval_precheck",
            "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "failure_stage": "assay_parameter_domain_empty",
            "reason": assay_err,
        }

    if not _strandness_compatible(dom_a.substrate_strandness, dom_b.substrate_strandness):
        return {
            "compatible": False,
            "interval_feasible": False,
            "endpoint_feasible": False,
            "nonempty_parameters": True,
            "universal_fiber_nonempty": None,
            "checked_temperature_c": checked_temp,
            "solver_backend": "port_topology_precheck",
            "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "failure_stage": "substrate_strandness_mismatch",
            "reason": f"{dom_a.substrate_strandness}_vs_{dom_b.substrate_strandness}",
        }

    metal_ok, metal_reason = _metals_compatible(dom_a.required_metals, dom_b.required_metals)
    if not metal_ok:
        return {
            "compatible": False,
            "interval_feasible": False,
            "endpoint_feasible": False,
            "nonempty_parameters": True,
            "universal_fiber_nonempty": None,
            "checked_temperature_c": checked_temp,
            "solver_backend": "cofactor_compatibility_precheck",
            "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "failure_stage": "cofactor_metal_conflict",
            "reason": metal_reason,
        }

    term_dist = _euclidean_distance(dom_a.c_term_xyz, dom_b.n_term_xyz)
    if not math.isfinite(term_dist):
        return {
            "compatible": False,
            "interval_feasible": False,
            "endpoint_feasible": False,
            "nonempty_parameters": False,
            "universal_fiber_nonempty": None,
            "checked_temperature_c": checked_temp,
            "solver_backend": "parameter_finiteness_precheck",
            "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "failure_stage": "non_finite_domain_parameter",
            "reason": "non_finite_domain_parameter:terminal_distance_angstrom",
        }

    fiber_res = _solve_fiber_with_z3_or_fraction(
        terminal_dist_angstrom=term_dist,
        temp_lo_c=t_lo,
        temp_hi_c=t_hi,
        min_clearance_a=min_clearance_a,
        thermal_expansion_coeff=thermal_expansion_coeff,
        footprint_a_bp=dom_a.dna_footprint_bp,
        phase_a_deg=dom_a.dna_helical_phase_deg,
        phase_b_deg=dom_b.dna_helical_phase_deg,
        linker_residues_range=linker_residues_range,
        bp_gap_range=bp_gap_range,
        phase_tolerance_deg=phase_tolerance_deg,
        coordinate_frame=resolved_frame,
        c_term_a_xyz=dom_a.c_term_xyz,
        n_term_b_xyz=dom_b.n_term_xyz,
        max_loop_slack_a=max_loop_slack_a,
    )
    reported_term_dist = float(fiber_res.get("witness_terminal_distance_angstrom", round(term_dist, 3)))
    if not fiber_res["satisfiable"]:
        return {
            "compatible": False,
            "interval_feasible": False,
            "endpoint_feasible": False,
            "nonempty_parameters": True,
            "universal_fiber_nonempty": None,
            "checked_temperature_c": checked_temp,
            "solver_backend": fiber_res["solver_backend"],
            "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "failure_stage": "universal_fiber_unsat",
            "reason": fiber_res["reason"],
            "terminal_distance_angstrom": round(reported_term_dist, 3),
        }

    return {
        "compatible": True,
        "interval_feasible": True,
        "endpoint_feasible": True,
        "nonempty_parameters": True,
        "universal_fiber_nonempty": None,
        "checked_temperature_c": checked_temp,
        "solver_backend": fiber_res["solver_backend"],
        "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
        "coordinate_frame": resolved_frame,
        "assay_overlap": {
            "ph_range": (round(ph_lo, 2), round(ph_hi, 2)),
            "temp_c_range": (round(t_lo, 1), round(t_hi, 1)),
            "ionic_strength_m_range": (round(i_lo, 3), round(i_hi, 3)),
        },
        "terminal_distance_angstrom": round(reported_term_dist, 3),
        "min_thermal_clearance_angstrom": fiber_res["min_thermal_clearance_angstrom"],
        "required_reach_angstrom": fiber_res["required_reach_angstrom"],
        "witness_linker_len_aa": fiber_res["witness_linker_len_aa"],
        "witness_delta_bp": fiber_res["witness_delta_bp"],
        "witness_effective_step_bp": fiber_res["witness_effective_step_bp"],
        "helical_phase_at_b_deg": fiber_res["helical_phase_at_b_deg"],
        "signed_phase_error_deg": fiber_res["signed_phase_error_deg"],
        "phase_error_deg": fiber_res["phase_error_deg"],
    }


def screen_domain_bank(
    domains: Sequence[DomainPortSpec],
    *,
    assay_window: Optional[Mapping[str, Tuple[float, float]]] = None,
    linker_residues_range: Tuple[int, int] = (4, 28),
    phase_tolerance_deg: Optional[float] = 28.0,
) -> Dict[str, Any]:
    """Screen all ordered `(dom_a, dom_b)` (`a != b`) pairs in `domains` and report pruning stats."""
    total_pairs = 0
    compatible_pairs: List[Dict[str, Any]] = []
    rejected_by_stage: Dict[str, int] = {}

    for i, da in enumerate(domains):
        for j, db in enumerate(domains):
            if i == j:
                continue
            total_pairs += 1
            res = screen_domain_pair_universal_fiber(
                da,
                db,
                assay_window=assay_window,
                linker_residues_range=linker_residues_range,
                phase_tolerance_deg=phase_tolerance_deg,
            )
            if bool(res["interval_feasible"]):
                compatible_pairs.append(
                    {
                        "n_domain_id": da.domain_id,
                        "c_domain_id": db.domain_id,
                        **res,
                    }
                )
            else:
                st = str(res.get("failure_stage") or "unknown")
                rejected_by_stage[st] = rejected_by_stage.get(st, 0) + 1

    pruned = total_pairs - len(compatible_pairs)
    pruning_ratio = (float(pruned) / float(total_pairs)) if total_pairs > 0 else 0.0
    return {
        "total_ordered_pairs": total_pairs,
        "compatible_count": len(compatible_pairs),
        "pruned_count": pruned,
        "pruning_ratio": round(pruning_ratio, 4),
        "rejected_by_stage": rejected_by_stage,
        "compatible_pairs": compatible_pairs,
        "claim_scope": LINEARIZED_1D_CLAIM_SCOPE,
    }


def _synthesize_flexible_linker(length_aa: int) -> str:
    motif = "GGSGS"
    reps = (max(1, int(length_aa)) + len(motif) - 1) // len(motif)
    return (motif * reps)[: max(1, int(length_aa))]


def apply_categorical_domain_operator(
    operator: str,
    primary_domain: DomainPortSpec,
    partner_domain: DomainPortSpec,
    *,
    replaced_domain: Optional[DomainPortSpec] = None,
    assay_window: Optional[Mapping[str, Tuple[float, float]]] = None,
) -> Dict[str, Any]:
    """
    FormalGen-style categorical domain composition operators for multi-domain DNA enzymes:
      - `"addition"`: Append an accessory DNA-binding / processivity clamp domain (`partner_domain`)
        to `primary_domain` via an interval-screened flexible Gly/Ser linker.
      - `"substitution"`: Replace `replaced_domain` with an interface-compatible homologous
        `partner_domain` attached to `primary_domain`, verifying port preservation.
      - `"crossover"`: Recombine N-terminal `primary_domain` and C-terminal `partner_domain`
        across distinct wild-type architectures when 1D interval screening succeeds.
    """
    op = operator.strip().lower()
    if op not in ("addition", "substitution", "crossover"):
        raise ValueError(
            f"Unsupported categorical operator {operator!r}; expected 'addition', 'substitution', or 'crossover'."
        )

    if op == "substitution" and replaced_domain is not None:
        if replaced_domain.role != partner_domain.role and partner_domain.role != "any":
            return {
                "ok": False,
                "operator": op,
                "reason": f"substitution_role_mismatch:{replaced_domain.role}!={partner_domain.role}",
            }

    screen = screen_domain_pair_universal_fiber(
        primary_domain,
        partner_domain,
        assay_window=assay_window,
    )
    if not bool(screen["interval_feasible"]):
        return {
            "ok": False,
            "operator": op,
            "screen": screen,
            "interval_feasible": False,
            "endpoint_feasible": bool(screen["endpoint_feasible"]),
            "universal_fiber_nonempty": None,
            "checked_temperature_c": screen["checked_temperature_c"],
            "solver_backend": screen["solver_backend"],
            "claim_scope": screen["claim_scope"],
            "reason": screen.get("reason", "incompatible_domain_ports"),
        }

    linker_seq = _synthesize_flexible_linker(int(screen["witness_linker_len_aa"]))
    chimera_seq = f"{primary_domain.sequence}{linker_seq}{partner_domain.sequence}"
    return {
        "ok": True,
        "operator": op,
        "chimera_id": f"{primary_domain.domain_id}__{op}__{partner_domain.domain_id}",
        "n_domain_id": primary_domain.domain_id,
        "c_domain_id": partner_domain.domain_id,
        "linker_sequence": linker_seq,
        "linker_length_aa": len(linker_seq),
        "witness_delta_bp": screen["witness_delta_bp"],
        "witness_effective_step_bp": screen["witness_effective_step_bp"],
        "chimera_sequence": chimera_seq,
        "assay_overlap": screen["assay_overlap"],
        "screen": screen,
        "interval_feasible": bool(screen["interval_feasible"]),
        "endpoint_feasible": bool(screen["endpoint_feasible"]),
        "universal_fiber_nonempty": None,
        "checked_temperature_c": screen["checked_temperature_c"],
        "solver_backend": screen["solver_backend"],
        "claim_scope": screen["claim_scope"],
    }


# Backward-compatible alias
screen_domain_pair = screen_domain_pair_universal_fiber


def marko_siggia_wlc_force_kcal_mol_per_a(
    d_eff_a: float,
    contour_length_a: float,
    *,
    temp_k: float,
    persistence_length_a: float = WLC_PERSISTENCE_LENGTH_A,
) -> float:
    """
    Exact Marko-Siggia worm-like chain (WLC) entropic restoring force (in `kcal * mol^-1 * A^-1`):
        F_WLC(x) = (R * T / l_p) * [1 / (4 * (1 - x)^2) - 1 / 4 + x],   x = d_eff / L_c in [0, 1).
    """
    d_f = _as_finite_float(d_eff_a)
    lc_f = _as_finite_float(contour_length_a)
    tk_f = _as_finite_float(temp_k)
    lp_f = _as_finite_float(persistence_length_a)
    if any(v is None for v in (d_f, lc_f, tk_f, lp_f)):
        raise ValueError("Marko-Siggia WLC parameters must be finite non-boolean numbers.")
    assert d_f is not None and lc_f is not None and tk_f is not None and lp_f is not None
    if d_f < 0.0 or lc_f <= 0.0 or tk_f <= 0.0 or lp_f <= 0.0 or d_f >= lc_f:
        raise ValueError(
            f"Invalid WLC physical regime: d_eff={d_f}, L_c={lc_f}, T_K={tk_f}, l_p={lp_f} (requires 0 <= d_eff < L_c)."
        )
    x = d_f / lc_f
    one_minus_x = 1.0 - x
    return (GAS_CONSTANT_KCAL_MOL_K * tk_f / lp_f) * (
        0.25 / (one_minus_x * one_minus_x) - 0.25 + x
    )


def marko_siggia_wlc_free_energy_kcal_mol(
    d_eff_a: float,
    contour_length_a: float,
    *,
    temp_k: float,
    persistence_length_a: float = WLC_PERSISTENCE_LENGTH_A,
) -> float:
    """
    Exact analytical integral of the Marko-Siggia WLC force from `0` to `d_eff` (`x = d_eff / L_c`):
        DeltaG_WLC(d_eff, L_c) = int_0^x F_WLC(u) * L_c du
                               = R * T * (L_c / l_p) * [ x^2 / (4 * (1 - x)) + x^2 / 2 ]
    Guarantees exact thermodynamic consistency `d(DeltaG_WLC)/d(d_eff) == F_WLC(d_eff / L_c)` in `kcal/mol`.
    """
    d_f = _as_finite_float(d_eff_a)
    lc_f = _as_finite_float(contour_length_a)
    tk_f = _as_finite_float(temp_k)
    lp_f = _as_finite_float(persistence_length_a)
    if any(v is None for v in (d_f, lc_f, tk_f, lp_f)):
        raise ValueError("Marko-Siggia WLC parameters must be finite non-boolean numbers.")
    assert d_f is not None and lc_f is not None and tk_f is not None and lp_f is not None
    if d_f < 0.0 or lc_f <= 0.0 or tk_f <= 0.0 or lp_f <= 0.0 or d_f >= lc_f:
        raise ValueError(
            f"Invalid WLC physical regime: d_eff={d_f}, L_c={lc_f}, T_K={tk_f}, l_p={lp_f} (requires 0 <= d_eff < L_c)."
        )
    x = d_f / lc_f
    return GAS_CONSTANT_KCAL_MOL_K * tk_f * (lc_f / lp_f) * (
        (x * x) / (4.0 * (1.0 - x)) + 0.5 * (x * x)
    )


def evaluate_se3_bdna_helical_pullback(
    dom_a: DomainPortSpec,
    dom_b: DomainPortSpec,
    *,
    assay_window: Optional[Mapping[str, Tuple[float, float]]] = None,
    linker_residues_range: Tuple[int, int] = (4, 28),
    bp_gap_range: Tuple[int, int] = (4, 24),
    docking_radius_a: float = BDNA_DEFAULT_DOCKING_RADIUS_A,
    persistence_length_a: float = WLC_PERSISTENCE_LENGTH_A,
    contour_per_aa_a: float = WLC_CONTOUR_PER_AA_A,
    max_extension_ratio: float = WLC_MAX_EXTENSION_RATIO,
    max_wlc_dg_kcal_mol: float = 6.0,
    min_clearance_a: float = 4.5,
    min_helix_axis_clearance_a: float = BDNA_DEFAULT_MIN_HELIX_AXIS_CLEARANCE_A,
    phase_tolerance_deg: Optional[float] = 28.0,
    thermal_expansion_coeff: float = 0.02,
    verify_with_lean: bool = False,
    verify_lean: Optional[bool] = None,
) -> Dict[str, Any]:
    """
    Evaluate 3D B-DNA cylindrical helical screw `SE(3)` 1-parameter subgroup pullback and
    Marko-Siggia worm-like chain (WLC) entropic free-energy screening for ordered fusion
    `dom_a (N-term) --[linker]--> dom_b (C-term)`:
      - Under `"local_bdna_motif"` (per-domain local cylindrical B-DNA motif coordinates):
        Applies the rigid-body screw operator `T_screw(Delta_s) = (R_z(Delta_theta_err), (0, 0, 3.4 * Delta_s)^T)`
        to `dom_b.n_term_xyz`, setting `d_term_3d(Delta_s) = ||r_{N,B}^{lab}(Delta_s) - r_{C,A}||_2`,
        `d_min = d_term_3d - Delta_th`, `d_eff = d_term_3d + Delta_th`, and rejecting any 3D chord
        that penetrates the B-DNA central helical axis (`z`-axis) steric exclusion cylinder
        (`_min_chord_transverse_axis_distance(dom_a.c_term_xyz, r_nb_lab) - Delta_th < min_helix_axis_clearance_a`).
      - Under `"global_complex"` (co-docked global complex Cartesian coordinates):
        Envelopes cylindrical screw chord `d_{SE(3)}(Delta_b)` with static global port distance
        `||r_{C,A} - r_{N,B}||_2`, transverse helix-axis radial clearance
        `min(_min_chord_transverse_axis_distance(dom_a.c_term_xyz, dom_b.n_term_xyz), r_dock * cos(0.5 * |Delta_theta|)) - Delta_th`,
        and worst-case thermal drift `+- 0.02 * max_{T in [t_lo, t_hi]} |T - 25|`.
      - Enforces WLC finite-extensibility `x = d_eff / L_c <= max_extension_ratio <= 0.92 < 1`
        and entropic free-energy budget `DeltaG_WLC(d_eff, L_c) <= max_wlc_dg_kcal_mol` at `T_hi (K)`,
        verified via Z3 5.5.0 + exact `Fraction` + optional Lean 4.12.0 kernel proof.
    """
    eff_verify_lean = verify_with_lean if verify_lean is None else bool(verify_lean)
    axis_clr_f = _as_finite_float(min_helix_axis_clearance_a)

    bad_field = _validate_domain_port_finiteness(dom_a, "dom_a") or _validate_domain_port_finiteness(dom_b, "dom_b")
    if bad_field is not None:
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": False,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "min_helix_axis_clearance_a": axis_clr_f,
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": "non_finite_domain_parameter",
            "reason": f"non_finite_or_invalid_parameter:{bad_field}",
        }

    resolved_frame = _resolve_pair_coordinate_frame(dom_a, dom_b)
    is_local_motif = resolved_frame == "local_bdna_motif"

    try:
        norm_window = normalize_assay_window(assay_window)
    except ValueError as exc:
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": False,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "min_helix_axis_clearance_a": axis_clr_f,
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": "invalid_assay_window_schema",
            "reason": str(exc),
        }

    r_dock_f = _as_finite_float(docking_radius_a)
    lp_f = _as_finite_float(persistence_length_a)
    caa_f = _as_finite_float(contour_per_aa_a)
    xmax_f = _as_finite_float(max_extension_ratio)
    dg_cap_f = _as_finite_float(max_wlc_dg_kcal_mol)
    clr_f = _as_finite_float(min_clearance_a)
    alpha_f = _as_finite_float(thermal_expansion_coeff)
    ptol_f = 0.0 if phase_tolerance_deg is None else _as_finite_float(phase_tolerance_deg)

    if (
        not isinstance(linker_residues_range, (tuple, list))
        or len(linker_residues_range) != 2
        or _as_finite_int(linker_residues_range[0]) is None
        or _as_finite_int(linker_residues_range[1]) is None
    ):
        bad_knob: Optional[str] = "linker_residues_range"
    elif (
        not isinstance(bp_gap_range, (tuple, list))
        or len(bp_gap_range) != 2
        or _as_finite_int(bp_gap_range[0]) is None
        or _as_finite_int(bp_gap_range[1]) is None
    ):
        bad_knob = "bp_gap_range"
    elif axis_clr_f is None:
        bad_knob = "min_helix_axis_clearance_a"
    elif any(v is None for v in (r_dock_f, lp_f, caa_f, xmax_f, dg_cap_f, clr_f, alpha_f, ptol_f)):
        bad_knob = "se3_wlc_scalar_knobs"
    else:
        bad_knob = None

    if bad_knob is not None:
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": False,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "min_helix_axis_clearance_a": axis_clr_f,
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": "non_finite_domain_parameter",
            "reason": f"non_finite_or_invalid_parameter:{bad_knob}",
        }

    assert r_dock_f is not None and lp_f is not None and caa_f is not None and xmax_f is not None
    assert dg_cap_f is not None and clr_f is not None and axis_clr_f is not None
    assert alpha_f is not None and ptol_f is not None

    if (
        r_dock_f <= 0.0
        or lp_f <= 0.0
        or caa_f <= 0.0
        or xmax_f <= 0.0
        or xmax_f > WLC_MAX_EXTENSION_RATIO
        or xmax_f >= 1.0
        or dg_cap_f < 0.0
        or clr_f < 0.0
        or axis_clr_f < 0.0
        or alpha_f < 0.0
        or ptol_f < 0.0
    ):
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": False,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "min_helix_axis_clearance_a": float(axis_clr_f),
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": "invalid_physical_parameter_bounds",
            "reason": "SE(3)/WLC physical constants out of admissible bounds (requires 0 < max_extension_ratio <= 0.92 < 1 and non-negative clearances).",
        }

    l_min = int(_as_finite_int(linker_residues_range[0]))  # type: ignore[arg-type]
    l_max = int(_as_finite_int(linker_residues_range[1]))  # type: ignore[arg-type]
    b_min = int(_as_finite_int(bp_gap_range[0]))  # type: ignore[arg-type]
    b_max = int(_as_finite_int(bp_gap_range[1]))  # type: ignore[arg-type]
    if l_min <= 0 or l_min > l_max or b_min < 0 or b_min > b_max:
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": False,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "min_helix_axis_clearance_a": float(axis_clr_f),
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": "empty_linker_or_bp_bounds",
            "reason": "Invalid or inverted linker_residues_range / bp_gap_range.",
        }

    assay_ok, assay_err, (ph_lo, ph_hi), (t_lo, t_hi), (i_lo, i_hi) = _intersect_domain_and_assay_intervals(
        dom_a, dom_b, norm_window
    )
    if not assay_ok:
        stage = (
            "inverted_domain_parameter_interval"
            if assay_err and assay_err.startswith("inverted_")
            else "empty_assay_parameter_intersection"
        )
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": False,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "min_helix_axis_clearance_a": float(axis_clr_f),
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": stage,
            "reason": assay_err,
        }

    temp_hi_k = float(t_hi) + 273.15

    if not _strandness_compatible(dom_a.substrate_strandness, dom_b.substrate_strandness):
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": True,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "min_helix_axis_clearance_a": float(axis_clr_f),
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": "substrate_strandness_mismatch",
            "reason": f"{dom_a.substrate_strandness}_incompatible_with_{dom_b.substrate_strandness}",
        }

    metals_ok, metal_err = _metals_compatible(dom_a.required_metals, dom_b.required_metals)
    if not metals_ok:
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": True,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "min_helix_axis_clearance_a": float(axis_clr_f),
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": "metal_cofactor_conflict",
            "reason": metal_err,
        }

    static_port_dist = _euclidean_distance(dom_a.c_term_xyz, dom_b.n_term_xyz)
    max_abs_dt = max(abs(float(t_lo) - 25.0), abs(float(t_hi) - 25.0))
    thermal_shift = float(alpha_f) * max_abs_dt
    f_a = int(dom_a.dna_footprint_bp)
    pa_q = Fraction(float(dom_a.dna_helical_phase_deg))
    pb_q = Fraction(float(dom_b.dna_helical_phase_deg))
    ptol_q = Fraction(ptol_f)

    clr_q = Fraction(clr_f)
    axis_thresh_q = Fraction(axis_clr_f)
    caa_q = Fraction(18, 5) if abs(caa_f - 3.6) <= 1e-15 else Fraction(caa_f)
    xmax_q = Fraction(23, 25) if abs(xmax_f - 0.92) <= 1e-15 else Fraction(xmax_f)
    dg_cap_q = Fraction(dg_cap_f)

    candidates_feasible: List[Dict[str, Any]] = []
    saw_steric_clash = False
    saw_terminal_clash = False
    saw_axis_clash = False
    saw_clash_free = False
    observed_se3_dists: List[float] = []

    for delta_b in range(b_min, b_max + 1):
        delta_s = f_a + delta_b
        delta_z = BDNA_AXIAL_RISE_PER_BP_A * float(delta_s)
        signed_err_q = _signed_helical_phase_error_q(delta_s, pa_q, pb_q)
        abs_err_q = abs(signed_err_q)
        if phase_tolerance_deg is not None and abs_err_q > ptol_q:
            continue

        delta_theta_deg = float(signed_err_q)
        if is_local_motif:
            r_nb_lab = _se3_transform_local_bdna_port(dom_b.n_term_xyz, delta_s, delta_theta_deg)
            d_se3 = _euclidean_distance(dom_a.c_term_xyz, r_nb_lab)
            d_min = d_se3 - thermal_shift
            d_eff = d_se3 + thermal_shift
            chord_axis_clr = _min_chord_transverse_axis_distance(dom_a.c_term_xyz, r_nb_lab) - thermal_shift
            axis_clr_q = Fraction(chord_axis_clr)
        else:
            delta_theta_rad = math.radians(delta_theta_deg)
            chord_xy = 2.0 * r_dock_f * math.sin(0.5 * delta_theta_rad)
            d_se3 = math.sqrt(chord_xy * chord_xy + delta_z * delta_z)
            d_min = min(static_port_dist, d_se3) - thermal_shift
            d_eff = max(static_port_dist, d_se3) + thermal_shift
            static_axis_clr = _min_chord_transverse_axis_distance(dom_a.c_term_xyz, dom_b.n_term_xyz)
            screw_axis_clr = r_dock_f * math.cos(0.5 * abs(delta_theta_rad))
            chord_axis_clr = min(static_axis_clr, screw_axis_clr) - thermal_shift
            axis_clr_q = Fraction(chord_axis_clr)

        observed_se3_dists.append(d_se3)
        d_min_q = Fraction(d_min)
        d_eff_q = Fraction(d_eff)
        if d_min_q < clr_q:
            saw_steric_clash = True
            saw_terminal_clash = True
            continue
        if axis_clr_f > 0.0 and axis_clr_q < axis_thresh_q:
            saw_steric_clash = True
            saw_axis_clash = True
            continue
        saw_clash_free = True

        raw_helical_twist_deg = float((BDNA_DEG_PER_BP * delta_s) % 360)
        for l_aa in range(l_min, l_max + 1):
            lc_q = caa_q * Fraction(l_aa, 1)
            if d_eff_q > xmax_q * lc_q:
                continue
            lc_f = float(lc_q)
            ext_ratio = d_eff / lc_f
            if ext_ratio > xmax_f or ext_ratio >= 1.0:
                continue
            dg_wlc = marko_siggia_wlc_free_energy_kcal_mol(
                d_eff,
                lc_f,
                temp_k=temp_hi_k,
                persistence_length_a=lp_f,
            )
            f_wlc = marko_siggia_wlc_force_kcal_mol_per_a(
                d_eff,
                lc_f,
                temp_k=temp_hi_k,
                persistence_length_a=lp_f,
            )
            dg_wlc_q = Fraction(dg_wlc)
            if dg_wlc_q > dg_cap_q:
                continue

            candidates_feasible.append(
                {
                    "delta_bp": delta_b,
                    "delta_s_bp": delta_s,
                    "linker_len_aa": l_aa,
                    "axial_translation_a": delta_z,
                    "helical_twist_deg": raw_helical_twist_deg,
                    "signed_phase_error_deg": float(signed_err_q),
                    "phase_error_deg": float(abs_err_q),
                    "d_se3_chord_a": d_se3,
                    "d_min_clearance_a": d_min,
                    "d_eff_envelope_a": d_eff,
                    "helix_axis_radial_clearance_a": chord_axis_clr,
                    "contour_length_a": lc_f,
                    "extension_ratio": ext_ratio,
                    "wlc_dg_kcal_mol": dg_wlc,
                    "wlc_force_kcal_mol_per_a": f_wlc,
                    "_d_min_q": d_min_q,
                    "_d_eff_q": d_eff_q,
                    "_dg_wlc_q": dg_wlc_q,
                    "_axis_clr_q": axis_clr_q,
                }
            )

    if not candidates_feasible:
        if saw_steric_clash and not saw_clash_free:
            if saw_axis_clash and not saw_terminal_clash:
                reason = f"steric_terminal_or_se3_clash:helix_axis<{axis_clr_f:.2f}A"
            elif saw_axis_clash:
                reason = f"steric_terminal_or_se3_clash:terminal<{clr_f:.2f}A_or_helix_axis<{axis_clr_f:.2f}A"
            else:
                reason = f"steric_terminal_or_se3_clash:<{clr_f:.2f}A"
        else:
            reason = "unsat_se3_helical_reach_or_wlc_entropic_budget"
        rep_static_dist = (
            min(observed_se3_dists) if (is_local_motif and observed_se3_dists) else static_port_dist
        )
        return {
            "verified": False,
            "compatible": False,
            "feasible": False,
            "se3_feasible": False,
            "interval_feasible": False,
            "nonempty_parameters": True,
            "execution_status": "execution_failed",
            "z3_verified": False,
            "lean_kernel_verified": False,
            "claim_scope": SE3_WLC_CLAIM_SCOPE,
            "coordinate_frame": resolved_frame,
            "min_helix_axis_clearance_a": float(axis_clr_f),
            "witness_helix_axis_radial_clearance_a": None,
            "failure_stage": "se3_wlc_fiber_unsat",
            "reason": reason,
            "static_terminal_distance_angstrom": round(rep_static_dist, 4),
            "untranslated_local_port_distance_angstrom": round(static_port_dist, 4),
            "checked_temperature_hi_k": round(temp_hi_k, 2),
        }

    # Pick minimum-free-energy feasible witness (tie-breaking on shortest linker, smallest delta_bp)
    candidates_feasible.sort(key=lambda c: (c["wlc_dg_kcal_mol"], c["linker_len_aa"], c["delta_bp"]))
    best = candidates_feasible[0]

    # Verify best witness via real Z3 5.5.0 over exact rational inequalities
    z3_verified = False
    solver_backend = "fraction_se3_wlc_fiber"
    try:
        import z3  # type: ignore

        s = z3.Solver()
        L_var = z3.Int("linker_len_aa")
        s.add(L_var == int(best["linker_len_aa"]))
        s.add(L_var >= l_min, L_var <= l_max)
        s.add(z3.RealVal(best["_d_min_q"]) >= z3.RealVal(clr_q))
        if axis_clr_f > 0.0:
            s.add(z3.RealVal(best["_axis_clr_q"]) >= z3.RealVal(axis_thresh_q))
        s.add(z3.RealVal(best["_d_eff_q"]) <= z3.RealVal(xmax_q * caa_q) * z3.ToReal(L_var))
        s.add(z3.RealVal(best["_dg_wlc_q"]) <= z3.RealVal(dg_cap_q))
        if s.check() == z3.sat:
            z3_verified = True
            solver_backend = "z3_se3_wlc_fiber"
    except ImportError:
        z3_verified = False

    lean_verified = False
    lean_digest: Optional[str] = None
    if eff_verify_lean:
        from FormalZym.verification.lean_bio_kernel import prove_se3_linker_inequalities_in_lean

        lean_rep = prove_se3_linker_inequalities_in_lean(
            d_min_a=best["_d_min_q"],
            d_eff_a=best["_d_eff_q"],
            min_clearance_a=clr_q,
            linker_len_aa=int(best["linker_len_aa"]),
            contour_per_aa_a=caa_q,
            max_extension_ratio=xmax_q,
            wlc_dg_kcal_mol=best["_dg_wlc_q"],
            max_wlc_dg_kcal_mol=dg_cap_q,
            axis_radial_clearance_a=best["_axis_clr_q"] if axis_clr_f > 0.0 else None,
            min_helix_axis_clearance_a=axis_thresh_q if axis_clr_f > 0.0 else None,
        )
        lean_verified = bool(lean_rep.get("lean_kernel_verified", False))
        lean_digest = lean_rep.get("lean_proof_digest")
        if not lean_verified:
            lean_exec = str(lean_rep.get("execution_status") or "execution_failed")
            eff_exec = "not_executed" if lean_exec == "not_executed" else "execution_failed"
            return {
                "verified": False,
                "compatible": False,
                "feasible": False,
                "se3_feasible": False,
                "interval_feasible": False,
                "nonempty_parameters": True,
                "execution_status": eff_exec,
                "z3_verified": z3_verified,
                "lean_kernel_verified": False,
                "lean_proof_digest": lean_digest,
                "claim_scope": SE3_WLC_CLAIM_SCOPE,
                "coordinate_frame": resolved_frame,
                "min_helix_axis_clearance_a": float(axis_clr_f),
                "witness_helix_axis_radial_clearance_a": None,
                "failure_stage": "lean4_not_executed" if eff_exec == "not_executed" else "lean4_kernel_rejected",
                "reason": str(lean_rep.get("status_reason") or "lean_verification_failed"),
            }

    rep_witness_static = float(best["d_se3_chord_a"]) if is_local_motif else static_port_dist
    out: Dict[str, Any] = {
        "verified": True,
        "compatible": True,
        "feasible": True,
        "se3_feasible": True,
        "interval_feasible": True,
        "nonempty_parameters": True,
        "execution_status": "software_integrity_passed" if (eff_verify_lean and lean_verified) else "computation_completed",
        "solver_backend": solver_backend,
        "z3_verified": z3_verified,
        "lean_kernel_verified": lean_verified,
        "claim_scope": SE3_WLC_CLAIM_SCOPE,
        "coordinate_frame": resolved_frame,
        "min_helix_axis_clearance_a": float(axis_clr_f),
        "witness_helix_axis_radial_clearance_a": round(float(best["helix_axis_radial_clearance_a"]), 4),
        "assay_overlap": {
            "ph_range": (round(ph_lo, 2), round(ph_hi, 2)),
            "temp_c_range": (round(t_lo, 1), round(t_hi, 1)),
            "ionic_strength_m_range": (round(i_lo, 3), round(i_hi, 3)),
        },
        "checked_temperature_hi_c": round(float(t_hi), 2),
        "checked_temperature_hi_k": round(temp_hi_k, 2),
        "docking_radius_angstrom": round(r_dock_f, 3),
        "static_terminal_distance_angstrom": round(rep_witness_static, 4),
        "untranslated_local_port_distance_angstrom": round(static_port_dist, 4),
        "witness_delta_bp": int(best["delta_bp"]),
        "witness_effective_step_bp": int(best["delta_s_bp"]),
        "witness_linker_len_aa": int(best["linker_len_aa"]),
        "axial_translation_angstrom": round(float(best["axial_translation_a"]), 4),
        "helical_twist_deg": round(float(best["helical_twist_deg"]), 4),
        "signed_phase_error_deg": round(float(best["signed_phase_error_deg"]), 4),
        "phase_error_deg": round(float(best["phase_error_deg"]), 4),
        "se3_chord_distance_angstrom": round(float(best["d_se3_chord_a"]), 4),
        "min_thermal_clearance_angstrom": round(float(best["d_min_clearance_a"]), 4),
        "effective_reach_distance_angstrom": round(float(best["d_eff_envelope_a"]), 4),
        "contour_length_angstrom": round(float(best["contour_length_a"]), 4),
        "wlc_extension_ratio": round(float(best["extension_ratio"]), 6),
        "wlc_entropic_dg_kcal_mol": round(float(best["wlc_dg_kcal_mol"]), 6),
        "wlc_restoring_force_kcal_mol_per_a": round(float(best["wlc_force_kcal_mol_per_a"]), 6),
        "num_feasible_se3_wlc_states": len(candidates_feasible),
    }
    if lean_digest is not None:
        out["lean_proof_digest"] = lean_digest
    return out
