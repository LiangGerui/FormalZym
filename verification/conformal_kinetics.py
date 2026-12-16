#!/usr/bin/env python3
"""
conformal_kinetics.py - Finite-Sample Split-Conformal Order-Statistic Quantile Calibrator
with Exact Rational Rank Arithmetic and Directed Outward IEEE-754 Rounding (FormalZym).

Calibrates finite-sample Split Conformal Prediction intervals `[lower, upper]` via exact
rational order-statistic rank `ceil((n + 1) * (1 - alpha))` (`fractions.Fraction`) and
directed outward IEEE-754 floating-point endpoint rounding (`math.nextafter`), strictly
rejecting sample sizes where `rank > n` (`n < ceil((1 - alpha) / alpha)`) rather than
silently truncating nominal marginal coverage `1 - alpha`.
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple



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


__all__ = ["ConditionAwareConformalKinetics"]
