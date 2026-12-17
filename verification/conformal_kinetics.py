"""Finite-sample split-conformal scalar calibration with exact rank arithmetic."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
import struct
from sys import float_info
from types import MethodType
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple

from FormalZym.core.enzymology import _finite_scalar_fraction, parse_finite_float


_MAX_FLOAT_EXACT = Fraction(float_info.max)
_MAX_FLOAT_BITS = struct.unpack(">Q", struct.pack(">d", float_info.max))[0]


def _require_finite_float(name: str, value: Any) -> float:
    result = parse_finite_float(value)
    if result is None:
        raise ValueError(f"{name} must be finite and may not underflow to zero.")
    return result


def _explicit_record_keys(record: Mapping[str, Any]) -> Tuple[str, ...]:
    if not isinstance(record, Mapping):
        raise TypeError("record must be a Mapping.")
    keys = tuple(key for key in record)
    if any(type(key) is not str for key in keys) or len(keys) != len(set(keys)):
        raise ValueError("record keys must be unique native strings.")
    return keys


def _record_value(record: Mapping[str, Any], key: str) -> Any:
    try:
        return record[key]
    except KeyError as exc:
        raise ValueError(f"Cannot read explicitly listed record field {key!r}.") from exc


def _snapshot_record(record: Mapping[str, Any]) -> Dict[str, Any]:
    return {key: _record_value(record, key) for key in _explicit_record_keys(record)}


def _observed_record(record: Mapping[str, Any]) -> Tuple[Dict[str, Any], float]:
    keys = _explicit_record_keys(record)
    if "measured" not in keys:
        raise KeyError("measured")
    raw = _record_value(record, "measured")
    measured = _require_finite_float("measured", raw)
    # Keep the original scalar in the scorer's dictionary. Its parsed value
    # is held separately and the input mapping is not queried for it again.
    snapshot = {key: raw if key == "measured" else _record_value(record, key) for key in keys}
    return snapshot, measured


def _observe_batch(
    records: Sequence[Mapping[str, Any]], count: int, size_error: str,
) -> List[Tuple[Dict[str, Any], float]]:
    observed = []
    for record in records:
        if len(observed) == count:
            raise ValueError(size_error)
        observed.append(_observed_record(record))
    if len(observed) != count or len(records) != count:
        raise ValueError(size_error)
    return observed


@dataclass(frozen=True)
class _AlphaSetting:
    display: float
    exact: Fraction


def _parse_alpha(value: Any) -> _AlphaSetting:
    represented = _finite_scalar_fraction(value)
    if represented is None:
        raise ValueError("alpha must be finite and may not underflow to zero.")
    shown = float(represented)
    exact = Fraction(str(shown)) if isinstance(value, float) else represented
    if not (0 < exact < 1 and 0.0 < shown < 1.0):
        raise ValueError("Conformal miscoverage alpha must be in (0, 1).")
    return _AlphaSetting(shown, exact)


@dataclass(frozen=True)
class _MinSigmaSetting:
    value: float


def _parse_min_sigma(value: Any) -> _MinSigmaSetting:
    normalized = _require_finite_float("min_sigma", value)
    if normalized <= 0.0:
        raise ValueError("min_sigma must be > 0.")
    return _MinSigmaSetting(normalized)


def _fraction_text(name: str, value: Fraction) -> str:
    try:
        return str(value)
    except ValueError as exc:
        raise ValueError(f"{name} cannot be rendered as an exact fraction.") from exc


def _finite_metric(name: str, value: Fraction) -> float:
    if abs(value) > _MAX_FLOAT_EXACT:
        raise ValueError(f"{name} exceeds the finite float range.")
    result = float(value)
    if value and result == 0.0:
        raise ValueError(f"{name} underflowed to zero.")
    return result


def _outward_float(name: str, value: Fraction, *, upward: bool) -> float:
    if abs(value) > _MAX_FLOAT_EXACT:
        raise ValueError(f"{name} exceeds the finite float range.")
    result = float(value)
    exact_result = Fraction(result)
    if upward and exact_result < value:
        return math.nextafter(result, math.inf)
    if not upward and exact_result > value:
        return math.nextafter(result, -math.inf)
    return result


def _float_at_bits(bits: int) -> float:
    return struct.unpack(">d", struct.pack(">Q", bits))[0]


def _sqrt_metric(name: str, squared: Fraction) -> float:
    """Round a nonnegative rational's square root without rounding the radicand."""
    if squared == 0:
        return 0.0
    if squared > _MAX_FLOAT_EXACT**2:
        raise ValueError(f"{name} exceeds the finite float range.")
    # Nonnegative binary64 values sort in the same order as their bit patterns.
    # Find the largest representable value whose exact square is not too large.
    lo, hi = 0, _MAX_FLOAT_BITS
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if Fraction(_float_at_bits(mid))**2 <= squared:
            lo = mid
        else:
            hi = mid - 1
    lower = _float_at_bits(lo)
    lower_q = Fraction(lower)
    if lower_q**2 == squared:
        return lower
    upper = _float_at_bits(lo + 1)
    midpoint_sq = ((lower_q + Fraction(upper)) / 2)**2
    result = lower if squared < midpoint_sq or (squared == midpoint_sq and lo % 2 == 0) else upper
    if result == 0.0:
        raise ValueError(f"{name} underflowed to zero.")
    return result


@dataclass(frozen=True)
class _FittedCalibration:
    alpha: float
    alpha_fraction: Fraction
    nominal_text: Optional[str]
    min_sigma_setting: _MinSigmaSetting
    quantile: float
    exact_quantile: Fraction
    count: int
    scorer: Callable[[Mapping[str, Any]], Tuple[float, float]]
    builtin: bool

    @property
    def min_sigma(self) -> float:
        return self.min_sigma_setting.value

    def nominal_fraction(self) -> Optional[Fraction]:
        return 1 - self.alpha_fraction if self.builtin else None

    def report_fields(self) -> Dict[str, Any]:
        nominal = self.nominal_fraction()
        return {
            "execution_status": "computation_completed",
            "lean_kernel_verified": False,
            "independently_scientifically_validated": False,
            "nominal_coverage": float(nominal) if nominal is not None else None,
            "nominal_coverage_fraction": self.nominal_text,
            "nominal_coverage_scope": (
                "marginal_under_exchangeability_and_fixed_score" if self.builtin else None
            ),
            "score_rule_scope": "builtin" if self.builtin else "custom_callable_identity_only",
        }


class Conformal:
    """
    Exact rank k = ceil((n + 1) * (1 - alpha)), rejecting n < 2 or k > n.

    For Python float alpha the shortest round-tripping decimal spelling defines
    the rank parameter; exact rational, decimal and textual inputs retain
    their exact values. The alpha getter displays a float; setting alpha
    interprets the new input at its original precision. A change in the exact
    parameter invalidates an old fit until calibration succeeds again.
    Measurements, centers, and scales use binary64 values. Calibration and
    evaluation require an explicit finite measured value on every row before
    scoring any row. Each row supplies unique native string keys and indexed
    values; scorers receive a shallow plain-dict snapshot retaining the raw
    fields, not the original mapping. Prediction needs no measured value.
    Construction and assignment normalize min_sigma to positive finite binary64,
    without an implicit floor. Only a change to the effective value invalidates
    an existing fit. A failed assignment does not affect the current setting.

    Under exchangeability and a fixed scoring rule, the outward-rounded
    intervals have nominal marginal coverage >= 1 - alpha. For custom scorers,
    only callable identity (or a genuine bound method's owner and function)
    and the values observed on each call are checked; callers must keep
    hidden state fixed.
    Custom numeric results do not carry a nominal coverage claim.
    Non-finite or unrepresentably small nonzero metrics raise, not report success.
    A failed fit leaves no published calibration; instances are not thread-safe.
    """

    def __init__(self, alpha: float = 0.10, min_sigma: float = 0.10) -> None:
        self._alpha_setting = _parse_alpha(alpha)
        self._min_sigma_setting = _parse_min_sigma(min_sigma)
        self.q_hat: Optional[float] = None
        self._fit: Optional[_FittedCalibration] = None
        self._fitting = False
        self._setting_requires_refit: Optional[str] = None
        self.num_calibration_points: int = 0

    @property
    def alpha(self) -> float:
        return self._alpha_setting.display

    @alpha.setter
    def alpha(self, value: float) -> None:
        new = _parse_alpha(value)
        if new.exact == self._alpha_setting.exact:
            return
        self._alpha_setting = new
        self._invalidate_for_setting_change("exact alpha")

    @property
    def min_sigma(self) -> float:
        return self._min_sigma_setting.value

    @min_sigma.setter
    def min_sigma(self, value: float) -> None:
        new = _parse_min_sigma(value)
        if new.value == self._min_sigma_setting.value:
            return
        self._min_sigma_setting = new
        self._invalidate_for_setting_change("effective min_sigma")

    def _invalidate_for_setting_change(self, setting: str) -> None:
        if self._fit is not None:
            self._setting_requires_refit = setting
            self._clear_fit()

    def _clear_fit(self) -> None:
        self._fit = None
        self.q_hat = None
        self.num_calibration_points = 0

    def predict_point_and_sigma(self, record: Mapping[str, Any]) -> Tuple[float, float]:
        return Conformal._point_and_sigma_at(_snapshot_record(record), self.min_sigma)

    @staticmethod
    def _point_and_sigma_at(record: Dict[str, Any], min_sigma: float) -> Tuple[float, float]:
        raw_basal = record["basal"] if "basal" in record else record.get("log10", 1.0)
        basal = _require_finite_float("basal", raw_basal)
        raw_std = record["std"] if "std" in record else 0.25
        std = _require_finite_float("std", raw_std)
        if std < 0.0:
            raise ValueError("std must be >= 0.")
        scale = max(min_sigma, std)
        if not math.isfinite(scale) or scale <= 0.0:
            raise ValueError("Non-finite or non-positive prediction scale.")
        return basal, scale

    @staticmethod
    def _same_score_rule(left: Any, right: Any) -> bool:
        if left is right:
            return True
        # A callable can present a misleading __class__. Only an actual
        # method object may be identified by its bound owner and function.
        return (
            type(left) is MethodType
            and type(right) is MethodType
            and left.__self__ is right.__self__
            and left.__func__ is right.__func__
        )

    @staticmethod
    def _score_at(
        scorer: Callable[[Mapping[str, Any]], Tuple[float, float]],
        builtin: bool,
        record: Dict[str, Any],
        min_sigma: float,
    ) -> Tuple[float, float]:
        if builtin:
            return Conformal._point_and_sigma_at(record, min_sigma)
        center, scale = scorer(record)
        center_f = _require_finite_float("custom score center", center)
        scale_f = _require_finite_float("custom score scale", scale)
        if scale_f <= 0.0:
            raise ValueError("Custom scoring scale must be positive.")
        return center_f, scale_f

    @staticmethod
    def _same_float(value: Any, expected: float) -> bool:
        return _finite_scalar_fraction(value) == Fraction(expected)

    def _verify_fit(self, fit: _FittedCalibration) -> None:
        if (
            self._fit is not fit
            or self._alpha_setting.exact != fit.alpha_fraction
            or self._min_sigma_setting is not fit.min_sigma_setting
            or not self._same_float(self.q_hat, fit.quantile)
            or type(self.num_calibration_points) is not int
            or self.num_calibration_points != fit.count
            or not self._same_score_rule(self.predict_point_and_sigma, fit.scorer)
        ):
            raise ValueError("Calibration settings, scorer, or fitted quantile changed; refit before prediction.")

    def _current_fit(self) -> _FittedCalibration:
        fit = self._fit
        if fit is None:
            if self._setting_requires_refit is not None:
                raise ValueError(f"The {self._setting_requires_refit} changed; refit before prediction or evaluation.")
            raise RuntimeError("Call fit_calibration(...) before predict_interval(...) or evaluate_coverage(...).")
        self._verify_fit(fit)
        return fit

    def fit_calibration(self, calibration: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
        """Fit a finite-sample quantile for the current scorer and settings."""
        if self._fitting:
            raise RuntimeError("Reentrant calibration is not supported.")
        self._fitting = True
        try:
            self._setting_requires_refit = None
            self._clear_fit()
            return self._fit_calibration(calibration)
        except BaseException:
            # No partial state, including mutations by a failing custom scorer.
            self._clear_fit()
            raise
        finally:
            self._fitting = False

    def _fit_calibration(self, calibration: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
        alpha_setting = self._alpha_setting
        alpha, alpha_fraction = alpha_setting.display, alpha_setting.exact
        min_sigma_setting = self._min_sigma_setting
        min_sigma = min_sigma_setting.value
        n = len(calibration)
        if n < 2:
            raise ValueError("Split Conformal calibration requires at least 2 held-out observations.")
        rank = math.ceil((n + 1) * (1 - alpha_fraction))
        if rank > n:
            raise ValueError(
                f"Insufficient calibration data for finite Split Conformal interval at alpha={alpha}: "
                f"required order-statistic rank={rank} > n={n}."
            )

        size_error = "Calibration sample size changed while fitting."
        observed = _observe_batch(calibration, n, size_error)
        if self._alpha_setting is not alpha_setting or self._min_sigma_setting is not min_sigma_setting:
            raise ValueError("Calibration settings changed while fitting.")
        scorer = self.predict_point_and_sigma
        builtin = (
            type(scorer) is MethodType
            and scorer.__self__ is self
            and scorer.__func__ is _BUILTIN_SCORE_RULE
        )
        scores: List[Fraction] = []
        for snapshot, measured in observed:
            mu, sigma = self._score_at(scorer, builtin, snapshot, min_sigma)
            scores.append(abs(Fraction(measured) - Fraction(mu)) / Fraction(sigma))
        if len(calibration) != n:
            raise ValueError(size_error)
        scores.sort()
        q_exact = scores[rank - 1]
        q = _outward_float("calibration quantile", q_exact, upward=True)
        alpha_text = _fraction_text("alpha", alpha_fraction)
        nominal_text = _fraction_text("nominal coverage", 1 - alpha_fraction) if builtin else None
        fit = _FittedCalibration(
            alpha, alpha_fraction, nominal_text, min_sigma_setting, q, q_exact, n, scorer, builtin,
        )
        report = {
            **fit.report_fields(),
            "alpha": alpha,
            "alpha_fraction": alpha_text,
            "min_sigma": min_sigma,
            "num_calibration_points": n,
            "order_statistic_rank": rank,
            "q_hat": q,  # Upward display quantile; interval construction uses exact_quantile.
        }
        if (
            self._alpha_setting is not alpha_setting
            or self._min_sigma_setting is not min_sigma_setting
            or self._fit is not None
            or self.q_hat is not None
            or type(self.num_calibration_points) is not int
            or self.num_calibration_points != 0
            or not self._same_score_rule(self.predict_point_and_sigma, scorer)
        ):
            raise ValueError("Calibration settings or scoring rule changed while fitting.")
        self.q_hat = q
        self.num_calibration_points = n
        self._fit = fit  # Publish the usable calibration after report construction.
        return report

    def _interval_bounds(
        self, fit: _FittedCalibration, record: Dict[str, Any],
    ) -> Tuple[float, float, float, float]:
        """Compute finite outward endpoints without rendering per-row metrics."""
        mu, sigma = self._score_at(fit.scorer, fit.builtin, record, fit.min_sigma)
        self._verify_fit(fit)
        if fit.exact_quantile == 0:
            lo, hi = mu, mu
        else:
            half_width = fit.exact_quantile * Fraction(sigma)
            mu_q = Fraction(mu)
            lo = _outward_float("lower interval endpoint", mu_q - half_width, upward=False)
            hi = _outward_float("upper interval endpoint", mu_q + half_width, upward=True)
        return mu, sigma, lo, hi

    def _interval_at(self, fit: _FittedCalibration, record: Dict[str, Any]) -> Dict[str, Any]:
        mu, sigma, lo, hi = self._interval_bounds(fit, record)
        width = _finite_metric("interval width", Fraction(hi) - Fraction(lo))
        return {
            **fit.report_fields(),
            "predicted": mu,
            "effective_sigma": sigma,
            "lower": lo,
            "upper": hi,
            "interval_width": width,
        }

    def predict_interval(self, record: Mapping[str, Any]) -> Dict[str, Any]:
        return self._interval_at(self._current_fit(), _snapshot_record(record))

    def evaluate_coverage(self, test: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
        """Return finite empirical metrics or raise if a result is not representable."""
        expected_n = len(test)
        if not expected_n:
            raise ValueError("test must be non-empty.")
        starting_fit = self._fit
        size_error = "Test sample size changed while evaluating."
        observed = _observe_batch(test, expected_n, size_error)
        if self._fit is not starting_fit:
            raise ValueError("Calibration changed while reading test records; refit before evaluation.")
        fit = self._current_fit()
        covered = 0
        abs_errs: List[Fraction] = []
        widths: List[Fraction] = []
        for snapshot, measured in observed:
            center, _, lo, hi = self._interval_bounds(fit, snapshot)
            if lo <= measured <= hi:
                covered += 1
            abs_errs.append(abs(Fraction(measured) - Fraction(center)))
            widths.append(Fraction(hi) - Fraction(lo))

        n = len(abs_errs)
        if len(test) != expected_n:
            raise ValueError(size_error)
        self._verify_fit(fit)
        empirical = Fraction(covered, n)
        nominal = fit.nominal_fraction()
        mae = _finite_metric("MAE", sum(abs_errs) / n)
        width = _finite_metric("mean interval width", sum(widths) / n)
        rmse = _sqrt_metric("RMSE", sum(err**2 for err in abs_errs) / n)
        return {
            **fit.report_fields(),
            "num_test": n,
            "empirical_coverage": float(empirical),
            "coverage_calibration_error": (
                _finite_metric("coverage calibration error", abs(empirical - nominal))
                if nominal is not None
                else None
            ),
            "mae": mae,
            "rmse": rmse,
            "mean_interval_width": width,
        }


_BUILTIN_SCORE_RULE = Conformal.predict_point_and_sigma


__all__ = ["Conformal"]
