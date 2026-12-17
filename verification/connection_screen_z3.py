"""Numerical evaluation of two scalar analytic expressions."""
from __future__ import annotations

from fractions import Fraction

from FormalZym.core.enzymology import _finite_float_from_fraction, _finite_scalar_fraction


GAS_CONSTANT_KCAL_MOL_K: float = 1.98720425864083e-3
WLC_PERSISTENCE_LENGTH_A: float = 3.8


def _analytic_parameters(
    distance: float, length: float, temperature: float, persistence: float
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    d = _finite_scalar_fraction(distance)
    lc = _finite_scalar_fraction(length)
    tk = _finite_scalar_fraction(temperature)
    lp = _finite_scalar_fraction(persistence)
    if d is None or lc is None or tk is None or lp is None:
        raise ValueError("Marko-Siggia WLC parameters must be finite non-boolean real numbers.")
    if d < 0 or lc <= 0 or tk <= 0 or lp <= 0 or d >= lc:
        raise ValueError("Invalid WLC regime: requires 0 <= d_eff < L_c and positive T_K and l_p.")
    return d, lc, tk, lp


def _report_finite_result(name: str, result: Fraction) -> float:
    rounded = _finite_float_from_fraction(result)
    if rounded is None:
        raise ValueError(f"{name} is outside the finite float range or would underflow to zero.")
    return rounded


def marko_siggia_wlc_force_kcal_mol_per_a(
    d_eff_a: float,
    contour_length_a: float,
    *,
    temp_k: float,
    persistence_length_a: float = WLC_PERSISTENCE_LENGTH_A,
) -> float:
    """
    Marko-Siggia WLC restoring force in kcal mol^-1 angstrom^-1:
    (R T / l_p) * [x + x(2 - x) / (4(1 - x)^2)], where x = d_eff / L_c.

    The rational expression is exact for the represented inputs and constant.
    Only the final result is rounded to nearest binary64.
    """
    d, lc, tk, lp = _analytic_parameters(d_eff_a, contour_length_a, temp_k, persistence_length_a)
    x = d / lc
    gap = 1 - x
    scale = Fraction(GAS_CONSTANT_KCAL_MOL_K) * tk / lp
    exact = scale * (x + x * (2 - x) / (4 * gap**2))
    return _report_finite_result("WLC force", exact)


def marko_siggia_wlc_free_energy_kcal_mol(
    d_eff_a: float,
    contour_length_a: float,
    *,
    temp_k: float,
    persistence_length_a: float = WLC_PERSISTENCE_LENGTH_A,
) -> float:
    """
    Analytical integral from zero to d_eff, in kcal mol^-1:
    (R T L_c / l_p) * [x^2 / (4(1 - x)) + x^2 / 2], x = d_eff / L_c.

    Its real derivative with respect to d_eff has units kcal mol^-1 angstrom^-1
    and equals the analytic force. The binary64 return is rounded once and does
    not assert equality of a finite-difference derivative and the force.
    """
    d, lc, tk, lp = _analytic_parameters(d_eff_a, contour_length_a, temp_k, persistence_length_a)
    x = d / lc
    scale = Fraction(GAS_CONSTANT_KCAL_MOL_K) * tk * lc / lp
    exact = scale * x**2 * (1 / (4 * (1 - x)) + Fraction(1, 2))
    return _report_finite_result("WLC free energy", exact)
