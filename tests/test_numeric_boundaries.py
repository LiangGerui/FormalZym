"""Regressions for abstract scalar values and evidence reporting."""
from decimal import Decimal
from fractions import Fraction
import math
import sys
from sys import float_info
from unittest.mock import patch

import pytest

from FormalZym.core.enzymology import parse_finite_float, pick_first_present_field, strict_json_loads
from FormalZym.verification.conformal_kinetics import Conformal, _sqrt_metric
from FormalZym.verification.connection_screen_z3 import (
    GAS_CONSTANT_KCAL_MOL_K,
    marko_siggia_wlc_force_kcal_mol_per_a,
    marko_siggia_wlc_free_energy_kcal_mol,
)


def _assert_numeric_only(report):
    assert report["execution_status"] == "computation_completed"
    assert report["lean_kernel_verified"] is False
    assert report["independently_scientifically_validated"] is False


def _analytic_reference(d, length, temperature, persistence):
    x = Fraction(d) / Fraction(length)
    scale = Fraction(GAS_CONSTANT_KCAL_MOL_K) * Fraction(temperature) / Fraction(persistence)
    force = scale * (1 / (4 * (1 - x)**2) - Fraction(1, 4) + x)
    # This algebraically equivalent antiderivative uses an independent representation.
    energy = scale * Fraction(length) * (1 / (4 * (1 - x)) - Fraction(1, 4) - x / 4 + x**2 / 2)
    return float(force), float(energy)


@pytest.mark.parametrize(
    "d,length,temperature,persistence",
    [
        (math.ldexp(1.0, -60), 1.0, 1.0, 1.0),
        (math.ldexp(1.0, 1020), math.ldexp(1.0, 1023), 1.0, math.ldexp(1.0, -10)),
        (0.0, float_info.max, float_info.max, math.ulp(0.0)),
        (math.nextafter(1.0, 0.0), 1.0, 1.0, 1.0),
        (Decimal("0.99999999999999999"), 1.0, 1.0, 1.0),
    ],
)
def test_analytic_scalars_agree_with_exact_reference(d, length, temperature, persistence):
    args = {"temp_k": temperature, "persistence_length_a": persistence}
    force, energy = _analytic_reference(d, length, temperature, persistence)
    assert marko_siggia_wlc_force_kcal_mol_per_a(d, length, **args) == force
    assert marko_siggia_wlc_free_energy_kcal_mol(d, length, **args) == energy


@pytest.mark.parametrize("evaluate", [marko_siggia_wlc_force_kcal_mol_per_a, marko_siggia_wlc_free_energy_kcal_mol])
def test_analytic_output_fails_closed_when_nonzero_is_not_representable(evaluate):
    with pytest.raises(ValueError, match="underflow"):
        evaluate(math.ulp(0.0), 1.0, temp_k=1.0, persistence_length_a=1.0)
    with pytest.raises(ValueError, match="finite float range"):
        evaluate(0.5, 1.0, temp_k=float_info.max, persistence_length_a=math.ulp(0.0))
    for invalid in (True, float("inf"), float("nan"), 10**400):
        with pytest.raises(ValueError, match="finite non-boolean"):
            evaluate(invalid, 1.0, temp_k=1.0)
    with pytest.raises(ValueError, match="Invalid WLC regime"):
        evaluate(1.0, 1.0, temp_k=1.0)


def test_conformal_minimum_scale_is_not_silently_replaced():
    min_sigma = math.ldexp(1.0, -20)
    cal = Conformal(alpha=0.5, min_sigma=min_sigma)
    fit = cal.fit_calibration([{"basal": 0, "std": 0, "measured": 1}] * 2)
    interval = cal.predict_interval({"basal": 0, "std": 1})
    assert cal.min_sigma == fit["min_sigma"] == min_sigma
    assert fit["q_hat"] == 2**20
    assert (interval["lower"], interval["upper"]) == (-(2**20), 2**20)
    assert cal.predict_interval({"basal": 0, "std": 0})["effective_sigma"] == min_sigma
    for invalid in (0, -1, True, Decimal("1e-5000")):
        with pytest.raises(ValueError, match="min_sigma"):
            Conformal(alpha=0.5, min_sigma=invalid)


def test_conformal_alpha_has_explicit_decimal_and_exact_semantics():
    rows = [{"basal": 0, "std": 1, "measured": k} for k in range(1, 10)]
    for alpha in (0.3, Decimal("0.3"), "0.30", Fraction(3, 10)):
        fit = Conformal(alpha=alpha).fit_calibration(rows)
        assert fit["alpha_fraction"] == "3/10"
        assert (fit["order_statistic_rank"], fit["q_hat"]) == (7, 7.0)
    binary = Fraction(0.3)
    fit = Conformal(alpha=binary).fit_calibration(rows)
    assert fit["alpha_fraction"] == str(binary)
    assert (fit["order_statistic_rank"], fit["q_hat"]) == (8, 8.0)


@pytest.mark.parametrize(
    "original,replacement,old_rank,new_rank",
    [(0.3, Fraction(0.3), 7, 8), (Fraction(0.3), 0.3, 8, 7)],
)
def test_conformal_alpha_assignment_detects_new_exact_value_with_equal_float(
    original, replacement, old_rank, new_rank
):
    rows = [{"basal": 0, "std": 1, "measured": k} for k in range(1, 10)]
    before_fit = Conformal(alpha=original)
    assert before_fit.alpha == float(replacement) == 0.3
    before_fit.alpha = replacement
    assert before_fit.fit_calibration(rows)["order_statistic_rank"] == new_rank

    after_fit = Conformal(alpha=original)
    assert after_fit.fit_calibration(rows)["order_statistic_rank"] == old_rank
    after_fit.alpha = replacement
    assert after_fit.alpha == 0.3
    assert after_fit.q_hat is None and after_fit.num_calibration_points == 0
    with pytest.raises(ValueError, match="refit"):
        after_fit.predict_interval(rows[0])
    with pytest.raises(ValueError, match="refit"):
        after_fit.evaluate_coverage(rows)
    new_fit = after_fit.fit_calibration(rows)
    assert (new_fit["order_statistic_rank"], new_fit["q_hat"]) == (new_rank, float(new_rank))
    expected_alpha = Fraction(str(replacement)) if isinstance(replacement, float) else replacement
    assert Fraction(new_fit["alpha_fraction"]) == expected_alpha


@pytest.mark.parametrize(
    "original,equivalent,expected_exact,rank",
    [
        (0.3, Fraction(3, 10), Fraction(3, 10), 7),
        (0.3, Decimal("0.30"), Fraction(3, 10), 7),
        (0.3, "0.30", Fraction(3, 10), 7),
        (Fraction(0.3), Decimal.from_float(0.3), Fraction(0.3), 8),
    ],
)
def test_equivalent_alpha_assignment_preserves_the_exact_parameter_and_existing_fit(
    original, equivalent, expected_exact, rank
):
    rows = [{"basal": 0, "std": 1, "measured": k} for k in range(1, 10)]
    cal = Conformal(alpha=original)
    cal.alpha = equivalent
    fit = cal.fit_calibration(rows)
    assert (Fraction(fit["alpha_fraction"]), fit["order_statistic_rank"]) == (expected_exact, rank)
    interval = cal.predict_interval(rows[0])
    cal.alpha = equivalent
    assert cal.predict_interval(rows[0]) == interval
    with pytest.raises(ValueError, match="alpha"):
        cal.alpha = True
    assert cal.predict_interval(rows[0]) == interval


def test_transient_alpha_change_during_fit_cannot_publish_a_fit():
    cal = Conformal(alpha=0.3)
    rows = [{"measured": k} for k in range(1, 10)]

    def scorer(_):
        cal.alpha = Fraction(0.3)
        cal.alpha = 0.3
        return 0.0, 1.0

    cal.predict_point_and_sigma = scorer
    with pytest.raises(ValueError, match="changed while fitting"):
        cal.fit_calibration(rows)
    assert cal.q_hat is None and cal.num_calibration_points == 0
    with pytest.raises(RuntimeError, match="Call fit_calibration"):
        cal.predict_interval({})


@pytest.mark.parametrize("alpha, expected", [(0.09999999999999999, 1e-17), (Fraction(1, 10), 0.0)])
def test_conformal_coverage_difference_is_computed_before_rounding(alpha, expected):
    cal = Conformal(alpha=alpha)
    at_center = {"basal": 0, "measured": 0}
    fit = cal.fit_calibration([at_center] * 10)
    interval = cal.predict_interval(at_center)
    coverage = cal.evaluate_coverage([at_center] * 9 + [{"basal": 0, "measured": 1}])
    assert coverage["nominal_coverage"] == coverage["empirical_coverage"] == 0.9
    assert coverage["coverage_calibration_error"] == expected
    for report in (fit, interval, coverage):
        _assert_numeric_only(report)
        assert report["nominal_coverage_fraction"] == str(1 - Fraction(fit["alpha_fraction"]))


def test_conformal_endpoints_are_rounded_outwards_only_as_needed():
    cal = Conformal(alpha=0.5)
    cal.fit_calibration([{"basal": 0, "std": 3, "measured": 1}] * 2)
    interval = cal.predict_interval({"basal": 1, "std": 1})
    lower, upper = interval["lower"], interval["upper"]
    assert Fraction(lower) <= Fraction(2, 3) < Fraction(math.nextafter(lower, math.inf))
    assert Fraction(math.nextafter(upper, -math.inf)) < Fraction(4, 3) <= Fraction(upper)
    assert interval["interval_width"] == float(Fraction(upper) - Fraction(lower))

    maximum = float_info.max
    center = math.nextafter(maximum, 0.0)
    radius = maximum - center
    cal.fit_calibration([{"basal": 0, "std": 1, "measured": radius}] * 2)
    interval = cal.predict_interval({"basal": center, "std": 1})
    assert interval["upper"] == maximum
    assert interval["lower"] == center - radius
    cal.fit_calibration([{"basal": 0, "std": 1, "measured": maximum}] * 2)
    with pytest.raises(ValueError, match="interval width"):
        cal.predict_interval({"basal": 0, "std": 1})


def test_conformal_subnormal_positive_quantile_and_interval_remain_outward():
    tiny = math.ulp(0.0)
    cal = Conformal(alpha=0.5)
    fit = cal.fit_calibration([{"basal": 0, "std": 2, "measured": tiny}] * 2)
    assert fit["q_hat"] == tiny
    interval = cal.predict_interval({"basal": 0, "std": 1})
    assert (interval["lower"], interval["upper"]) == (-tiny, tiny)


def test_exact_square_root_rounds_ties_even_and_rejects_nonzero_to_zero():
    lower = 1.0
    middle = math.nextafter(lower, math.inf)
    upper = math.nextafter(middle, math.inf)
    for left, right, even in [(lower, middle, lower), (middle, upper, upper)]:
        half = (Fraction(left) + Fraction(right)) / 2
        assert _sqrt_metric("RMSE", half**2) == even
        eps = (Fraction(right) - Fraction(left)) / 8
        assert _sqrt_metric("RMSE", (half - eps)**2) == left
        assert _sqrt_metric("RMSE", (half + eps)**2) == right

    tiny = Fraction(math.ulp(0.0))
    assert _sqrt_metric("RMSE", (tiny * Fraction(3, 4))**2) == float(tiny)
    with pytest.raises(ValueError, match="underflow"):
        _sqrt_metric("RMSE", (tiny / 2)**2)
    assert _sqrt_metric("RMSE", Fraction(float_info.max)**2) == float_info.max
    with pytest.raises(ValueError, match="exceeds"):
        _sqrt_metric("RMSE", (Fraction(float_info.max) + 1)**2)


def test_conformal_empirical_distinct_width_fractions_can_round_to_same_boundary():
    cal = Conformal(alpha=0.5)
    cal.fit_calibration([{"basal": 0, "std": 3, "measured": 1}] * 2)
    rows = [
        {"basal": 0, "std": 0.125, "measured": 0},
        {"basal": 0.125, "std": 0.25, "measured": 0.125},
    ]
    intervals = [cal.predict_interval(row) for row in rows]
    exact = sum(Fraction(iv["upper"]) - Fraction(iv["lower"]) for iv in intervals) / 2
    rounded_early = sum(Fraction(iv["interval_width"]) for iv in intervals) / 2
    assert exact == Fraction(36028797018963971, 2**58)
    assert rounded_early == Fraction(9007199254740993, 2**56)
    assert exact != rounded_early
    assert float(exact) == float(rounded_early) == 0.125
    assert cal.evaluate_coverage(rows)["mean_interval_width"] == 0.125


def test_conformal_empirical_width_uses_endpoints_without_intermediate_rounding():
    cal = Conformal(alpha=0.5)
    cal.fit_calibration([{"basal": 0, "std": 3, "measured": 1}] * 2)
    rows = [
        {"basal": 0, "std": 0.125, "measured": 0},
        {"basal": 0.0625, "std": 0.5, "measured": 0.0625},
    ]
    intervals = [cal.predict_interval(row) for row in rows]
    exact = sum(Fraction(iv["upper"]) - Fraction(iv["lower"]) for iv in intervals) / 2
    rounded_early = sum(Fraction(iv["interval_width"]) for iv in intervals) / 2
    assert exact == Fraction(30023997515803309, 2**57)
    assert rounded_early == Fraction(15011998757901655, 2**56)
    # In this binade a float step is 4/2**57. Exact is 1/4 step above the
    # lower neighbor; rounded-early is at the midpoint and selects the upper (even) one.
    assert float(exact).hex() == "0x1.aaaaaaaaaaaabp-3"
    assert float(rounded_early).hex() == "0x1.aaaaaaaaaaaacp-3"
    assert float(exact) != float(rounded_early)
    assert cal.evaluate_coverage(rows)["mean_interval_width"].hex() == "0x1.aaaaaaaaaaaabp-3"


def test_conformal_rmse_rounds_the_exact_square_root_in_public_metrics():
    cal = Conformal(alpha=0.5)
    cal.fit_calibration([{"basal": 0, "measured": 0}] * 2)
    errors = [1e-300, 1e-100]
    result = cal.evaluate_coverage([{"basal": 0, "measured": error} for error in errors])
    observed = result["rmse"]
    assert observed.hex() == "0x1.3cbf6bd3ca8b4p-333"
    expected_squared = sum(Fraction(error)**2 for error in errors) / 2
    lower_midpoint = (Fraction(observed) + Fraction(math.nextafter(observed, -math.inf))) / 2
    upper_midpoint = (Fraction(observed) + Fraction(math.nextafter(observed, math.inf))) / 2
    assert lower_midpoint**2 < expected_squared < upper_midpoint**2


def test_custom_scoring_cannot_return_a_success_after_it_changes_fitted_state():
    cal = Conformal(alpha=0.5)

    def scorer(record):
        if record.get("mutate"):
            cal.q_hat = False  # Numerically equal to the fitted q=0 but not a valid scalar.
        return 0.0, 1.0

    cal.predict_point_and_sigma = scorer
    row = {"measured": 0}
    fit = cal.fit_calibration([row, row])
    outcome = cal.evaluate_coverage([row])
    _assert_numeric_only(fit)
    _assert_numeric_only(outcome)
    assert outcome["nominal_coverage_fraction"] is None
    assert outcome["coverage_calibration_error"] is None
    with pytest.raises(ValueError, match="refit"):
        cal.predict_interval({"mutate": True})
    with pytest.raises(ValueError, match="refit"):
        cal.evaluate_coverage([row])


def test_custom_scorer_scope_does_not_claim_hidden_state_is_fixed():
    cal = Conformal(alpha=0.5)
    state = {"center": 0.0}

    def scorer(_):
        return state["center"], 1.0

    cal.predict_point_and_sigma = scorer
    rows = [{"measured": 0}] * 2
    fit = cal.fit_calibration(rows)
    state["center"] = 1.0
    interval = cal.predict_interval(rows[0])
    empirical = cal.evaluate_coverage(rows)
    assert interval["predicted"] == 1.0
    assert empirical["empirical_coverage"] == 0.0
    for report in (fit, interval, empirical):
        _assert_numeric_only(report)
        assert report["score_rule_scope"] == "custom_callable_identity_only"
        assert report["nominal_coverage"] is None and report["nominal_coverage_scope"] is None


def test_custom_callable_attributes_cannot_promote_it_to_the_builtin_coverage_scope():
    cal = Conformal(alpha=0.5)

    class Scorer:
        def __call__(self, _):
            return 4.0, 1.0

    custom = Scorer()
    custom.__self__ = cal
    custom.__func__ = Conformal.predict_point_and_sigma
    cal.predict_point_and_sigma = custom
    rows = [{"measured": 4}] * 2
    fit = cal.fit_calibration(rows)
    interval = cal.predict_interval({})
    assert fit["q_hat"] == 0.0 and interval["predicted"] == 4.0
    assert interval["score_rule_scope"] == "custom_callable_identity_only"
    assert interval["nominal_coverage"] is None and interval["nominal_coverage_scope"] is None


def _assert_no_published_calibration(cal, rows):
    assert cal.q_hat is None and cal.num_calibration_points == 0
    with pytest.raises(RuntimeError, match="Call fit_calibration"):
        cal.predict_interval({})
    with pytest.raises(RuntimeError, match="Call fit_calibration"):
        cal.evaluate_coverage(rows)


@pytest.mark.parametrize("custom", [False, True])
def test_calibration_render_failure_keeps_all_fitted_state_unpublished(custom):
    cal = Conformal(alpha=0.5)
    rows = [{"basal": 0, "measured": 0}] * 2
    if custom:
        cal.predict_point_and_sigma = lambda _: (0.0, 1.0)
    assert cal.fit_calibration(rows)["q_hat"] == 0.0

    def reject_display(name, value):
        if name == ("alpha" if custom else "nominal coverage"):
            _assert_no_published_calibration(cal, rows)
            raise ValueError("controlled render failure")
        return str(value)

    with patch("FormalZym.verification.conformal_kinetics._fraction_text", side_effect=reject_display):
        with pytest.raises(ValueError, match="controlled render failure"):
            cal.fit_calibration(rows)
    _assert_no_published_calibration(cal, rows)

    # Exercise the native digit limit too, when this Python uses a practical
    # nonzero limit, without changing or relying on process-global settings.
    digit_limit = getattr(sys, "get_int_max_str_digits", lambda: 0)()
    if 0 < digit_limit <= 10_000:
        cal.alpha = Fraction(1, 2) + Fraction(1, 10**(digit_limit + 1))
        with pytest.raises(ValueError, match="cannot be rendered"):
            cal.fit_calibration(rows)
        _assert_no_published_calibration(cal, rows)
    valid_high_precision = Fraction(1, 2) + Fraction(1, 10**100)
    cal.alpha = valid_high_precision
    fit = cal.fit_calibration(rows)
    assert Fraction(fit["alpha_fraction"]) == valid_high_precision
    assert cal.predict_interval(rows[0])["lower"] == 0.0


def test_failed_custom_scoring_clears_even_uncommitted_public_fields():
    cal = Conformal(alpha=0.5)
    rows = [{"measured": 0}] * 2

    def scorer(_):
        cal.q_hat = 1.0
        cal.num_calibration_points = 2
        raise ValueError("stopped scoring")

    cal.predict_point_and_sigma = scorer
    with pytest.raises(ValueError, match="stopped scoring"):
        cal.fit_calibration(rows)
    _assert_no_published_calibration(cal, rows)


def test_reentrant_fit_does_not_publish_an_incomplete_calibration():
    cal = Conformal(alpha=0.5)
    rows = [{"measured": 0}] * 2

    def scorer(_):
        cal.fit_calibration(rows)
        return 0.0, 1.0

    cal.predict_point_and_sigma = scorer
    with pytest.raises(RuntimeError, match="Reentrant"):
        cal.fit_calibration(rows)
    assert cal.q_hat is None
    assert cal.num_calibration_points == 0
    with pytest.raises(RuntimeError, match="Call fit_calibration"):
        cal.predict_interval({})


@pytest.mark.parametrize("bad", ["1e999", "-1e999", "1e-999", "-1e-999", "NaN", "Infinity", "-Infinity"])
def test_json_floating_tokens_cannot_silently_become_inf_or_zero(bad):
    with pytest.raises(ValueError):
        strict_json_loads(f'{{"data": [{{"v": {bad}}}]}}')


def test_json_preserves_valid_zero_and_exact_integers_and_keeps_strict_key_checks():
    valid = strict_json_loads(b'{"v": [-0e999, 5e-324, 9007199254740993, 1.25]}')
    assert valid["v"] == [0.0, math.ulp(0.0), 9007199254740993, 1.25]
    assert math.copysign(1.0, valid["v"][0]) == -1.0
    assert strict_json_loads("-0.0e+999999999999999999999999") == 0.0
    with pytest.raises(ValueError, match="Duplicate JSON key"):
        strict_json_loads(b'{"v": {"a": 1, "a": 2}}')
    with pytest.raises(UnicodeDecodeError):
        strict_json_loads(b'"\xff"')
    assert pick_first_present_field({"x": False, "y": 1}, ["x", "y"]) == (True, False)


def _json_buffer(text, buffer_type):
    return text if buffer_type is str else buffer_type(text.encode("utf-8"))


@pytest.mark.parametrize("buffer_type", [str, bytes, bytearray, memoryview])
def test_json_accepts_unicode_literals_and_paired_escapes_in_text_and_keys(buffer_type):
    literal = (
        '{"😀":["é","e\\u0301","\\uD800\\uDC00","\\uDBFF\\uDFFF","\\\\ud800","\\u0000"],'
        '"é":1,"e\\u0301":2}'
    )
    escaped = (
        r'{"\uD83D\uDE00":["\u00E9","e\u0301","\ud800\udc00","\udbff\udfff","\\ud800","\u0000"],'
        r'"\u00e9":1,"e\u0301":2}'
    )
    expected = {
        "\U0001F600": ["\u00e9", "e\u0301", "\U00010000", "\U0010ffff", r"\ud800", "\x00"],
        "\u00e9": 1,
        "e\u0301": 2,
    }
    assert strict_json_loads(_json_buffer(literal, buffer_type)) == expected
    assert strict_json_loads(_json_buffer(escaped, buffer_type)) == expected
    assert strict_json_loads(_json_buffer(r'"\uD83D\uDE00"', buffer_type)) == "\U0001F600"


@pytest.mark.parametrize(
    "raw_tail",
    ["\ud800", "\udfff", "\ud83d\ude00", "\ud83d" + r"\ude00"],
    ids=["high", "low", "literal-pair", "partly-escaped-pair"],
)
def test_json_rejects_literal_surrogate_code_points_in_native_text(raw_tail):
    for raw in (f'"{raw_tail}"', f'{{"items": [{{"{raw_tail}": 1}}]}}'):
        with pytest.raises(ValueError, match="literal Unicode surrogate"):
            strict_json_loads(raw)


@pytest.mark.parametrize("buffer_type", [bytes, bytearray, memoryview])
@pytest.mark.parametrize("raw", [b'"\xed\xa0\x80"', b'"\xed\xb0\x80"', b'"\xed\xa0\xbd\xed\xb8\x80"'])
def test_json_rejects_utf8_bytes_for_surrogate_code_points_even_in_pairs(buffer_type, raw):
    with pytest.raises(UnicodeDecodeError):
        strict_json_loads(buffer_type(raw))


@pytest.mark.parametrize(
    "raw",
    [
        r'"\ud800"',
        r'"\udfff"',
        r'"\udc00\ud800"',
        r'"\ud800\ud801"',
        r'"\ud800A\udc00"',
        r'"\ud800\\udc00"',
        r'{"nested":[{"\ud800": 1}]}',
        r'{"nested":[{"value":"\udfff"}]}',
    ],
)
def test_json_rejects_unpaired_escapes_wherever_text_occurs(raw):
    for buffer_type in (str, bytes):
        with pytest.raises(ValueError, match="unpaired Unicode surrogate"):
            strict_json_loads(_json_buffer(raw, buffer_type))


@pytest.mark.parametrize("buffer_type", [str, bytes, bytearray, memoryview])
def test_json_rejects_duplicate_decoded_keys_across_literal_and_surrogate_pair(buffer_type):
    raw = '{"nested":[{"😀": 1, "\\uD83D\\uDE00": 2}]}'
    with pytest.raises(ValueError, match="Duplicate JSON key"):
        strict_json_loads(_json_buffer(raw, buffer_type))


@pytest.mark.parametrize(
    "text, expected",
    [
        ("< 1,234.5 mV", 1234.5),
        ("-1,234,567e-3 mV", -1234.567),
        ("1.2e-3mV", 0.0012),
        ("3eV", 3.0),
        ("37.0 °C", 37.0),
        ("1 / s", 1.0),
        ("0 kg", 0.0),
        ("1e1", 10.0),
    ],
)
def test_numeric_parser_preserves_valid_tokens_without_unit_conversion(text, expected):
    assert parse_finite_float(text, allow_unit_suffix=True) == expected


@pytest.mark.parametrize(
    "bad",
    [
        "1,2 u", "1,2345 u", "1,234,56 u", "1,234.5,6 u", "1.2.3 u", "1e- u", "1e+",
        "1e 3 V", "1 e-2 V", "1.2e3e4 V", "1__2 u", "1 / 2", ">< 1 V", "1e999 u",
        "1e-999 u", True, Decimal("1e999"), Fraction(1, 10**999),
    ],
)
def test_numeric_parser_rejects_malformed_or_unrepresentable_prefixes(bad):
    assert parse_finite_float(bad, allow_unit_suffix=True) is None
