"""Exact representation, conservative relaxation and evidence-scope regressions."""
from asyncio import CancelledError as AsyncCancelledError
from collections import Counter
from collections.abc import Mapping
from concurrent.futures import CancelledError
from fractions import Fraction
import math
import sys
from types import MappingProxyType
from unittest.mock import patch

import pytest
import z3

from FormalZym.verification import (
    CategoricalLawMorphism,
    QuantitySpec,
    TypedInterfaceObject,
    check_ball_box_relaxation,
    check_ball_halfspace,
    compose_sequential,
    copy_diagonal_morphism,
    identity_morphism,
    project_morphism,
    tensor_interface_objects,
    to_exact_fraction,
    verify_associativity_and_identity,
    verify_diagram_commutativity,
)


def _box(lo, hi, predicate=None, name="x"):
    return TypedInterfaceObject(name, (QuantitySpec(name, "1", lo, hi, quantity_family="length"),),
                                invariant_fn=predicate)


def _map(source, target, bias, slope=0):
    x, y = source.quantities[0].name, target.quantities[0].name
    return CategoricalLawMorphism.from_exact_affine("linear", source, target, {y: (bias, {x: slope})})


def _status(report, success=True):
    assert report["execution_status"] == ("computation_completed" if success else "execution_failed")
    for key in ("lean_kernel_verified", "floating_point_execution_proved",
                "independently_scientifically_validated", "universal_proof", "universal_proved"):
        assert report[key] is False


def _assert_refuted(report, reason, scope):
    _status(report)
    assert report["verdict"] == "refuted"
    assert report["reason"] == reason
    assert report["proof_scope"] == scope
    for key in (
        "verified", "admissible", "commutes", "bounded_affine_domain_verified",
        "bounded_affine_commutativity_verified", "equality_verified",
        "path_domains_verified", "z3_universal_proof", "z3_proved",
    ):
        assert report[key] is False


def _assert_inconclusive_diagram(report, *, completed=False):
    _status(report, success=completed)
    assert report["verdict"] == "inconclusive"
    for key in (
        "verified", "admissible", "commutes", "bounded_affine_domain_verified",
        "bounded_affine_commutativity_verified", "equality_verified",
        "path_domains_verified", "z3_universal_proof", "z3_proved",
    ):
        assert report[key] is False


@pytest.mark.parametrize("side", ["upper", "lower"])
def test_integer_seam_at_binary64_rounding_boundary(side):
    n = 2**53
    outer = _box(n, n + 4)
    inner = _box(n, n + 3) if side == "upper" else _box(n + 1, n + 4)
    x = n + 4 if side == "upper" else n
    assert not inner.contains({"x": x})
    assert outer.check_domain_subset_of(inner)[0] is False
    for item in (inner, outer):
        assert item.check_domain_subset_of(item) == (True, None, True)
    assert inner.check_domain_subset_of(outer) == (True, None, True)
    first, second = _map(_box(0, 1), outer, x), _map(inner, _box(0, 1), 0)
    for validate in (True, False):
        with pytest.raises(ValueError, match="codomain_exceeds_next_domain"):
            compose_sequential(first, second, verify_admissibility=validate)
    # Asking for tolerance cannot authorize an invalid actual composition.
    with pytest.raises(ValueError, match="codomain_exceeds_next_domain"):
        compose_sequential(first, second, inclusion_tol=1)


@pytest.mark.parametrize("magnitude", ["wide_numerator", "beyond_evidence_bit_cap"])
def test_interface_inclusion_rejection_does_not_render_exact_sample(magnitude):
    value = (Fraction(10**5001, 3) if magnitude == "wide_numerator"
             else Fraction(-1, 1 << 40000))
    source = _box(value, value, name="source")
    observed = []

    def rejects(point):
        observed.append(point["target"])
        return False

    target = _box(value, value, rejects, name="target")
    reason = "codomain_exceeds_next_domain:target_invariant_violated_at_sample"
    assert source.check_domain_subset_of(target, tol=0) == (False, reason, False)
    assert observed == [value] and type(observed[0]) is Fraction
    with pytest.raises(ValueError) as rejection:
        compose_sequential(identity_morphism(source), identity_morphism(target),
                           verify_admissibility=False, inclusion_tol=1)
    assert str(rejection.value) == f"Cannot establish the interface inclusion: {reason}"
    assert observed == [value, value]


def test_interface_inclusion_keeps_predicate_result_and_ordinary_exception_distinct():
    src = _box(0, 0)
    assert src.check_domain_subset_of(_box(0, 0, lambda _: True)) == (True, None, False)
    with pytest.raises(ValueError, match="Python bool"):
        src.check_domain_subset_of(_box(0, 0, lambda _: 1))
    error = RuntimeError("observed predicate cannot decide")

    def broken(_):
        raise error

    with pytest.raises(RuntimeError) as raised:
        src.check_domain_subset_of(_box(0, 0, broken))
    assert raised.value is error


def test_float_and_integer_representation_apply_before_every_box_check():
    n = 2**60
    x = float(n)
    assert Fraction(x) == n
    assert to_exact_fraction(x) == n + 24
    with pytest.raises(ValueError, match="Empty interval"):
        _box(x, n)
    assert not _box(n, n).contains({"x": x}, tol=0)
    assert _box(x, x).contains({"x": n + 24}, tol=0)
    assert to_exact_fraction("1e400") == 10**400
    assert to_exact_fraction("1e-400") == Fraction(1, 10**400)
    assert to_exact_fraction("1/10000003") == Fraction(1, 10000003)


@pytest.mark.parametrize("invalid", [True, False, None, math.nan, math.inf, -math.inf,
                                       "1e99999", "1/0", "NaN", "True"])
def test_unsupported_scalars_fail_before_any_solver(invalid):
    unit = _box(0, 1)
    with pytest.raises(ValueError):
        _map(unit, unit, invalid)
    with pytest.raises(ValueError):
        unit.check_domain_subset_of(unit, tol=invalid)
    with pytest.raises(ValueError):
        check_ball_box_relaxation([invalid], 1)


@pytest.mark.parametrize("lo,hi", [(1, 0), (math.nan, 1), (True, 1),
                                    (math.inf, math.inf), (-math.inf, -math.inf)])
def test_invalid_or_empty_endpoint_representations(lo, hi):
    with pytest.raises(ValueError):
        _box(lo, hi)


def test_exact_sequential_evaluation_is_the_same_as_pulled_back_prefixes():
    unit = _box(0, 1)
    narrow, wider = _box("1/3", "1/3", name="y"), _box(0, 1, name="u")
    output = _box(-1, 2, name="z")
    first, second = _map(unit, narrow, "1/3"), _map(wider, output, -1, 3)
    path = first >> second
    pt = {"x": 0}
    mid = first(pt)["y"]
    assert isinstance(mid, Fraction) and mid == Fraction(1, 3)
    assert path(pt) == second({"u": mid}) == {"z": 0}
    report = path.verify_domain_admissibility()
    _status(report)
    assert report["admissible"] and report["bounded_affine_domain_verified"]
    assert report["exact_prefixes_checked"] == 3 and report["affine_z3_checked"]
    with patch.dict(sys.modules, {"z3": None}):
        fallback = path.verify_domain_admissibility()
        assert fallback["admissible"] and fallback["bounded_affine_domain_verified"]
        assert not fallback["affine_z3_checked"]
        assert fallback["solver_backend"] == "exact_rational_affine_check"


def test_coefficient_snapshot_does_not_track_caller_mutation_or_callback_rebinding():
    unit = _box(0, 1)
    coefficients = {"x": 1}
    path = CategoricalLawMorphism.from_exact_affine("original", unit, unit, {"x": (0, coefficients)})
    coefficients["x"] = 5
    assert path({"x": 1}) == {"x": 1}
    assert path.verify_domain_admissibility()["bounded_affine_domain_verified"]
    path.forward_fn = lambda _: {"x": 2}
    assert not path.has_full_bound_exact_affine_coverage()
    assert not path.verify_domain_admissibility()["admissible"]


def test_unbounded_box_witness_and_grid_interpolation_are_not_arbitrary():
    domain, target = _box(20, math.inf), _box(0, 1000)
    assert all(domain.contains(p, tol=0) for p in domain.sample_admissible_grid())
    report = _map(domain, target, 0, 1).verify_domain_admissibility()
    _assert_refuted(report, "verified_image_violation", "original_domain_witness")
    witness = report["counterexample"]
    assert domain.contains(witness, tol=0) and not target.contains(witness, tol=0)
    assert Fraction(witness["x"]) > 1000
    large = _box(1e308, 1e308)
    assert large.sample_admissible_grid() == [{"x": 10**308}]
    assert identity_morphism(large).verify_domain_admissibility()["bounded_affine_domain_verified"]


def test_box_violation_must_also_violate_the_original_constraints():
    restricted, target = _box(0, 1, lambda p: p["x"] <= Fraction(1, 2)), _box(0, 1)
    report = _map(restricted, target, 0, 2).verify_domain_admissibility()
    _assert_inconclusive_diagram(report, completed=True)
    assert report["reason"] == "relaxation_inconclusive"
    assert "counterexample" not in report and report["sample_checks_passed"]
    # Empty sample set need not mean empty domain.
    thin = _box(0, 1, lambda p: p["x"] == Fraction(1, 7))
    missing = identity_morphism(thin).verify_domain_admissibility()
    assert thin.contains({"x": Fraction(1, 7)}, tol=0)
    _assert_inconclusive_diagram(missing, completed=True)
    assert missing["reason"] == "no_admissible_sample" and "counterexample" not in missing


def test_terminal_difference_tolerance_is_not_equality_or_a_domain_proof():
    unit = _box(0, 1)
    outside = _map(unit, unit, 2)
    assert not outside.verify_domain_admissibility()["admissible"]
    same = verify_diagram_commutativity(outside, outside, tol=0)
    assert same["equality_verified"] and not same["path_domains_verified"]
    a, b = _map(unit, unit, 0), _map(unit, unit, "1/1000000000")
    report = verify_diagram_commutativity(a, b, tol="1/1000000000")
    _status(report)
    assert report["commutes"] and not report["equality_verified"]
    assert report["max_discrepancy_exact"] == "1/1000000000"
    failure = verify_diagram_commutativity(a, b, tol=0)
    _assert_refuted(failure, "exact_rational_difference_exceeds_tolerance", "represented_terminal_difference")
    assert failure["discrepancy_exact"] == "1/1000000000"


def test_exact_terminal_comparison_does_not_execute_an_invalid_prefix_or_grid():
    unit = _box(0, 1)
    path = compose_sequential(_map(unit, unit, 2), _map(unit, unit, 0),
                              verify_admissibility=False)
    with pytest.raises(ValueError, match="Exact prefix"):
        path({"x": 0})
    domain = path.verify_domain_admissibility()
    _assert_refuted(domain, "verified_image_violation", "original_domain_witness")
    assert domain["failed_prefix_index"] == 1
    with (
        patch.object(TypedInterfaceObject, "sample_admissible_grid",
                     side_effect=AssertionError("no observational grid in the exact comparison")) as grid,
        patch.object(type(path.forward_fn), "__call__",
                     side_effect=AssertionError("no prefix execution in the exact comparison")) as run,
    ):
        comparison = verify_diagram_commutativity(path, _map(unit, unit, 0), tol=0)
        grid.assert_not_called()
        run.assert_not_called()
    _status(comparison)
    assert comparison["verdict"] == "verified" and comparison["equality_verified"]
    assert comparison["bounded_affine_commutativity_verified"] and comparison["affine_z3_checked"]
    assert comparison["proof_scope"] == "bounded_exact_affine_difference_check"
    assert not comparison["path_domains_verified"] and comparison["checked_grid_points"] == 0
    assert comparison["max_discrepancy_exact"] == "0"
    assert "sampled_max_discrepancy_exact" not in comparison


def test_exact_solver_disagreement_does_not_request_a_model_or_fall_back():
    unit = identity_morphism(_box(0, 1))
    with patch.object(z3, "Solver") as constructor:
        solver = constructor.return_value
        solver.check.side_effect = (z3.sat, z3.sat)
        solver.model.side_effect = AssertionError("no model needed for a status-only query")
        report = verify_diagram_commutativity(unit, unit, tol=0)
        assert solver.check.call_count == 2
        solver.model.assert_not_called()
        solver.pop.assert_called_once_with()
    _assert_inconclusive_diagram(report)
    assert report["reason"] == "symbolic_backend_disagreement"
    assert report["checked_grid_points"] == 0 and not report["affine_z3_checked"]


def test_matching_samples_are_not_general_category_axioms_or_callback_proofs():
    unit = _box(0, 1)
    path = CategoricalLawMorphism("callback", unit, unit, lambda p: {"x": p["x"]},
                                  affine_bounds={"x": (0, {"x": 1})})
    report = verify_associativity_and_identity(path, path, path)
    _status(report)
    assert report["verdict"] == "verified" and report["instance_checks_passed"]
    assert not report["instance_equalities_verified"] and not report["category_axioms_verified"]
    assert report["associativity"]["proof_scope"] == "finite_grid_check"


@pytest.mark.parametrize(
    "coordinates,radius,ball,box",
    [
        ([], 0, True, True), ([0, 0], 0, True, True), ([3, -4], 5, True, True),
        (["3/7", "4/7"], "5/7", True, True), ([4, 4], 5, False, True),
        ([5, 5], 5, False, True), ([6, 0], 5, False, False),
    ],
)
def test_geometric_point_bridge_works_in_both_directions_of_scale(coordinates, radius, ball, box):
    report = check_ball_box_relaxation(coordinates, radius)
    _status(report)
    assert (report["point_in_ball"], report["point_in_box"]) == (ball, box)
    denominator = report["common_denominator"]
    assert denominator > 0
    assert Fraction(report["integer_radius"], denominator) == Fraction(radius)
    assert [Fraction(x, denominator) for x in report["integer_coordinates"]] == list(map(Fraction, coordinates))
    assert report["box_only_witness"] == (box and not ball)


@pytest.mark.parametrize(
    "coefficients,radius,upper,expected",
    [
        ([1, 1], 5, 10, "proved"), ([1, 1], 5, 8, "inconclusive"),
        ([-1, 1], 5, 4, "refuted"), ([], 0, -1, "refuted"), ([], 0, 0, "proved"),
        (["1/3", "-1/7"], "1/5", "2/21", "proved"),
        ([0, 0], 1, 0, "proved"),
    ],
)
def test_ball_halfspace_exact_z3_parity_and_original_witnesses(coefficients, radius, upper, expected):
    result = check_ball_halfspace(coefficients, radius, upper)
    _status(result)
    assert result["solver_backend"] == "z3_and_exact_rational"
    assert result["box_violation_z3"] == ("unsat" if expected == "proved" else "sat")
    with patch.dict(sys.modules, {"z3": None}):
        fallback = check_ball_halfspace(coefficients, radius, upper)
    assert fallback["solver_backend"] == "exact_rational"
    assert fallback["verdict"] == result["verdict"] == expected
    assert result["bound_verified"] == (expected == "proved")
    if expected == "refuted":
        witness = [Fraction(x) for x in result["counterexample"]]
        assert sum(x * x for x in witness) <= Fraction(radius)**2
        assert sum(Fraction(c) * x for c, x in zip(coefficients, witness)) > Fraction(upper)
    else:
        assert result["counterexample"] is None


@pytest.mark.parametrize(
    "verdicts,reason",
    [
        ([z3.unsat], "z3_premise_unsatisfiable"),
        ([z3.unknown], "z3_premise_unknown"),
        ([z3.sat, z3.unknown], "z3_implication_unknown"),
        ([z3.sat, z3.unsat], "symbolic_backend_disagreement"),
    ],
)
def test_relaxation_solver_must_be_decisive_and_consistent(verdicts, reason):
    with patch.object(z3, "Solver") as solver:
        solver.return_value.check.side_effect = verdicts
        solver.return_value.reason_unknown.return_value = "test interruption"
        result = check_ball_halfspace([1, 1], 5, 8)
        assert solver.return_value.check.call_count == len(verdicts)
    _status(result, success=False)
    assert result["verdict"] == "inconclusive" and not result["bound_verified"]
    assert result["reason"] == reason and result["counterexample"] is None


def test_predicate_wiring_preserves_input_representations():
    obj = _box(0, 1, lambda point: point["x"] == 0.1)
    original = {"x": 0.1}
    assert obj.contains(original, tol=0)
    assert identity_morphism(obj)(original) == original
    duplicated = copy_diagonal_morphism(obj)(original)
    assert duplicated == {"L.x": 0.1, "R.x": 0.1}
    assert project_morphism(obj, obj)(duplicated) == original
    assert project_morphism(obj, obj, keep="right")(duplicated) == original


def test_sample_admissibility_never_uses_approximation_to_approve_an_invalid_call():
    unit = _box(0, 1)
    callback = CategoricalLawMorphism("overshoot", unit, unit, lambda _: {"x": 1 + 5e-8})
    with pytest.raises(ValueError):
        callback({"x": 0})
    sampled = callback.verify_domain_admissibility()
    _assert_refuted(sampled, "invalid_sample_image", "finite_grid_check")
    assert not sampled["admissible"] and sampled["within_requested_tolerance"]
    with pytest.raises(ValueError, match="admissibility"):
        compose_sequential(callback, identity_morphism(unit))


def test_structural_wiring_preserves_types_even_without_a_predicate():
    obj = _box(0, 1)
    state = {"x": 0.1}
    ident = identity_morphism(obj)
    assert type(ident(state)["x"]) is float
    assert type((ident >> ident)(state)["x"]) is float
    assert type((copy_diagonal_morphism(obj) >> project_morphism(obj, obj))(state)["x"]) is float
    assert (ident >> ident).verify_domain_admissibility()["bounded_affine_domain_verified"]


def test_counterexample_keeps_a_predicate_sensitive_rational_representation():
    domain = _box(0, "1/7", lambda p: type(p["x"]) is Fraction)
    result = _map(domain, _box(0, 0), 0, 1).verify_domain_admissibility()
    _assert_refuted(result, "verified_image_violation", "original_domain_witness")
    assert domain.contains(result["counterexample"], tol=0)
    assert result["counterexample"] == {"x": Fraction(1, 7)}


@pytest.mark.parametrize("identity_side", ["left", "right"])
@pytest.mark.parametrize("original", [0.1, "1/3", Fraction(2, 7), 1])
def test_mixed_tensor_respects_each_structural_output_and_real_callback(identity_side, original):
    obj = _box(0, 1)
    wiring = identity_morphism(obj)
    calculated = _map(obj, obj, 0, 1)
    left, right = (wiring, calculated) if identity_side == "left" else (calculated, wiring)
    inputs = {"L.x": original, "R.x": original}
    tensor = left @ right
    expected = {"L.x": left({"x": original})["x"], "R.x": right({"x": original})["x"]}
    observed = tensor(inputs)
    assert observed == expected
    assert {k: type(v) for k, v in observed.items()} == {k: type(v) for k, v in expected.items()}
    structural = tensor >> project_morphism(obj, obj, keep=identity_side)
    computed = tensor >> project_morphism(obj, obj, keep="right" if identity_side == "left" else "left")
    assert structural(inputs)["x"] is original
    assert type(computed(inputs)["x"]) is Fraction
    assert computed(inputs)["x"] == to_exact_fraction(original)
    callback = CategoricalLawMorphism("inspect", obj, obj,
                                      lambda s: {"x": int(type(s["x"]) is type(original))})
    assert (structural >> callback)(inputs) == callback({"x": original})
    assert (computed >> callback)(inputs) == callback({"x": to_exact_fraction(original)})
    report = structural.verify_domain_admissibility()
    _status(report)
    assert report["bounded_affine_domain_verified"] and report["exact_prefixes_checked"] == 5


def test_mixed_tensor_projection_cannot_hide_a_failed_calculated_prefix():
    unit = _box(0, 1)
    excursion = _map(unit, unit, "1/100000000", 1)
    product = identity_morphism(unit) @ excursion
    projected = compose_sequential(product, project_morphism(unit, unit), verify_admissibility=False)
    result = projected.verify_domain_admissibility()
    _assert_refuted(result, "verified_image_violation", "original_domain_witness")
    assert result["failed_output_wire"] == "R.x"
    assert result["failed_prefix_index"] == 2
    assert result["failed_value_exact"] == "100000001/100000000"


@pytest.mark.parametrize("malformed", [Counter(), {}, {"x": 0, "extra": 0}, [], None])
@pytest.mark.parametrize("side", ["left", "right"])
def test_terminal_comparison_requires_explicit_exact_key_sets(malformed, side):
    unit = _box(0, 1)
    invalid = CategoricalLawMorphism("invalid", unit, unit, lambda _: malformed)
    valid = _map(unit, unit, 0)
    paths = (invalid, valid) if side == "left" else (valid, invalid)
    report = verify_diagram_commutativity(*paths)
    _assert_inconclusive_diagram(report)
    assert report["reason"] == "invalid_terminal_shape" and report["failed_path"] == side
    assert not report["commutes"] and not report["path_domains_verified"]
    assert not report["equality_verified"]


def test_empty_output_arity_is_not_permission_to_omit_the_output_mapping():
    source, empty = _box(0, 1), TypedInterfaceObject("unit", ())
    invalid = CategoricalLawMorphism("not a mapping", source, empty, lambda _: None)
    valid = CategoricalLawMorphism("unit map", source, empty, lambda _: {})
    assert not verify_diagram_commutativity(invalid, valid)["commutes"]
    assert verify_diagram_commutativity(valid, valid)["commutes"]


def test_candidate_extremum_and_failure_on_a_different_wire_are_not_conflated():
    restricted = _box(0, 1, lambda s: s["x"] <= Fraction(4, 5))
    output = TypedInterfaceObject("pair", (QuantitySpec("a", "1", 0, 1), QuantitySpec("b", "1", 0, 1)))
    path = CategoricalLawMorphism.from_exact_affine(
        "pair map", restricted, output, {"a": (0, {"x": 3}), "b": (2, {})}
    )
    result = path.verify_domain_admissibility()
    _assert_refuted(result, "verified_image_violation", "original_domain_witness")
    assert result["candidate_bound"] == {
        "prefix_index": 1, "target": "pair", "output_wire": "b",
        "direction": "max", "value_exact": "2", "unbounded": False,
    }
    assert result["counterexample"] == {"x": Fraction(1, 2)}
    assert result["failed_output_wire"] == "a" and result["failed_prefix_index"] == 1
    assert result["failed_value_exact"] == "3/2"
    assert result["failed_image"] == {"a": Fraction(3, 2), "b": 2}
    assert "max_image_bound_exact" not in result and "max_image_bound" not in result


def test_boundary_mismatch_and_solver_unknown_keep_failure_flags():
    unit = _box(0, 1)
    path = identity_morphism(unit)
    distinct = identity_morphism(TypedInterfaceObject("other", (QuantitySpec("x", "kg", 0, 1),)))
    incompatible = verify_diagram_commutativity(path, distinct)
    with patch.object(z3, "Solver") as solver:
        solver.return_value.check.return_value = z3.unknown
        solver.return_value.reason_unknown.return_value = "test interruption"
        unknown = verify_diagram_commutativity(path, path)
    assert unknown["reason"] == "z3_premise_unknown"
    for result in (incompatible, unknown):
        _assert_inconclusive_diagram(result)
        assert not result["commutes"] and not result["path_domains_verified"]
        assert not result["equality_verified"]


@pytest.mark.parametrize("left_value,right_value", [(0, 1), (1, 0), (0, 0)])
def test_public_results_tensor_and_comparison_capture_shared_storage(left_value, right_value):
    unit = _box(0, 1)
    shared = {}

    def constant(value):
        def write(_):
            shared["x"] = value
            return shared

        return CategoricalLawMorphism(str(value), unit, unit, write)

    left, right = constant(left_value), constant(right_value)
    first = left({"x": 0})
    second = right({"x": 1})
    assert first == {"x": left_value} and second == {"x": right_value}
    assert first is not second and first is not shared and second is not shared
    assert (left @ right)({"L.x": 0, "R.x": 1}) == {"L.x": left_value, "R.x": right_value}
    report = verify_diagram_commutativity(left, right, tol=0)
    _status(report)
    assert report["commutes"] is (left_value == right_value)
    assert not report["equality_verified"] and not report["path_domains_verified"]
    if left_value != right_value:
        _assert_refuted(report, "numeric_discrepancy_exceeds_tolerance", "finite_grid_check")
        assert report["reason"] == "numeric_discrepancy_exceeds_tolerance"
        assert report["discrepancy_exact"] == "1"
    tolerated = verify_diagram_commutativity(left, right, tol=1)
    assert tolerated["commutes"] and not tolerated["equality_verified"]
    assert tolerated["sampled_max_discrepancy_exact"] == str(abs(left_value - right_value))


def test_one_callback_reusing_its_result_in_both_factors_observes_each_input():
    unit = _box(0, 1)
    cache = {}

    def echo(point):
        cache.update(point)
        return cache

    path = CategoricalLawMorphism("echo", unit, unit, echo)
    paired = path @ path
    original = paired({"L.x": "1/3", "R.x": Fraction(2, 3)})
    paired({"L.x": 1, "R.x": 0})
    assert original == {"L.x": "1/3", "R.x": Fraction(2, 3)}


def test_terminal_snapshot_rejects_missing_output_before_another_writer_can_supply_it():
    unit = _box(0, 1)
    cache = {}
    writes = []

    def write(_):
        writes.append(True)
        cache["x"] = 0
        return cache

    left = CategoricalLawMorphism("empty", unit, unit, lambda _: cache)
    right = CategoricalLawMorphism("fill", unit, unit, write)
    report = verify_diagram_commutativity(left, right, tol=0)
    _assert_inconclusive_diagram(report)
    assert report["reason"] == "invalid_terminal_shape" and report["failed_path"] == "left"
    assert not report["commutes"] and not writes
    with pytest.raises(ValueError, match="Image"):
        (left @ right)({"L.x": 0, "R.x": 0})
    assert not writes


def test_reused_discrete_buffer_must_not_mask_a_difference():
    source = _box(0, 1)
    choice = QuantitySpec("flag", "1", kind="discrete_topology", allowed_discrete=("a", "b"))
    destination = TypedInterfaceObject("choice", (choice,))
    cache = {}

    def write(value):
        cache["flag"] = value
        return cache

    left = CategoricalLawMorphism("a", source, destination, lambda _: write("a"))
    right = CategoricalLawMorphism("b", source, destination, lambda _: write("b"))
    report = verify_diagram_commutativity(left, right)
    _assert_refuted(report, "discrete_mismatch", "finite_grid_check")
    assert not report["commutes"] and report["reason"] == "discrete_mismatch"
    assert report["failed_output_wire"] == report["right_output_wire"] == "flag"
    assert report["left_image"] == {"flag": "a"} and report["right_image"] == {"flag": "b"}
    assert (left @ right)({"L.x": 0, "R.x": 1}) == {"L.flag": "a", "R.flag": "b"}


@pytest.mark.parametrize("invalid", [math.nan, math.inf, -math.inf, 1, 0, None, "False"])
def test_bad_predicate_is_not_true_or_a_grid_point_to_silently_skip(invalid):
    unit = _box(0, 1)
    half = Fraction(1, 2)
    bad = _box(0, 1, lambda s: invalid if s["x"] == half else True)
    path = identity_morphism(bad)
    for evaluate in (
        lambda: bad.contains({"x": half}),
        lambda: path({"x": half}),
        lambda: bad.sample_admissible_grid(5),
        lambda: unit.check_domain_subset_of(bad),
        lambda: compose_sequential(identity_morphism(unit), path, verify_admissibility=False),
    ):
        with pytest.raises(ValueError, match="Python bool"):
            evaluate()
    for report in (
        path.verify_domain_admissibility(),
        _map(unit, bad, 0, 1).verify_domain_admissibility(),
        verify_diagram_commutativity(path, path),
        verify_diagram_commutativity(identity_morphism(unit), path),
    ):
        _assert_inconclusive_diagram(report)
        assert report["reason"] == "invalid_predicate_result"
        assert not report["verified"] and not report["admissible"] and not report["commutes"]
        assert not report["bounded_affine_domain_verified"] and not report["equality_verified"]


@pytest.mark.parametrize("invalid", [math.nan, math.inf, -math.inf])
@pytest.mark.parametrize("bad_first", [True, False])
def test_tensor_invariants_reject_bad_decisions_even_when_other_factor_is_false(invalid, bad_first):
    bad = _box(0, 0, lambda _: invalid)
    rejected = _box(0, 0, lambda _: False)
    factors = (bad, rejected) if bad_first else (rejected, bad)
    tensor = tensor_interface_objects(*factors)
    with pytest.raises(ValueError, match="Python bool"):
        tensor.contains({"L.x": 0, "R.x": 0})
    result = identity_morphism(tensor).verify_domain_admissibility()
    assert result["reason"] == "invalid_predicate_result" and not result["admissible"]


def test_boolean_predicates_continue_to_filter_only_genuinely_rejected_points():
    nonzero = _box(0, 1, lambda s: s["x"] > 0)
    always = _box(0, 0, lambda _: True)
    tensor = tensor_interface_objects(nonzero, always)
    assert not tensor.contains({"L.x": 0, "R.x": 0})
    assert tensor.contains({"L.x": 1, "R.x": 0})
    assert len(tensor.sample_admissible_grid(5)) == 4
    report = identity_morphism(tensor).verify_domain_admissibility()
    assert report["admissible"] and not report["bounded_affine_domain_verified"]


@pytest.mark.parametrize("with_hint", [False, True])
def test_nested_callback_keeps_the_invalid_predicate_reason(with_hint):
    unit = _box(0, 1)
    bad = _box(0, 1, lambda s: math.nan if s["x"] == Fraction(1, 2) else True)
    nested = identity_morphism(bad)
    outer = CategoricalLawMorphism(
        "nested", unit, unit, lambda state: nested(state),
        affine_bounds={"x": (2, {})} if with_hint else None,
    )
    for result in (
        outer.verify_domain_admissibility(),
        verify_diagram_commutativity(outer, identity_morphism(unit)),
    ):
        _assert_inconclusive_diagram(result)
        assert result["reason"] == "invalid_predicate_result"
        assert not result["admissible"] and not result["commutes"]



class _InterfaceWithHole(TypedInterfaceObject):
    def contains(self, state, *, tol=1e-7):
        return super().contains(state, tol=tol) and to_exact_fraction(state["x"]) != Fraction(1, 8)


class _QuantityWithHole(QuantitySpec):
    def contains_value(self, val, *, tol=1e-7):
        return super().contains_value(val, tol=tol) and to_exact_fraction(val) != Fraction(1, 8)


def _extended_box(extension):
    if extension == "interface":
        return _InterfaceWithHole("x", _box(0, 1).quantities)
    return TypedInterfaceObject(
        "x", (_QuantityWithHole("x", "1", 0, 1, quantity_family="length"),),
    )


def _assert_rejected_extension(report, reason):
    _assert_inconclusive_diagram(report)
    assert report["reason"] == reason and report["proof_scope"] == "no_symbolic_conclusion"
    assert not any(report[key] for key in (
        "verified", "admissible", "commutes", "bounded_affine_domain_verified",
        "bounded_affine_commutativity_verified", "affine_z3_checked",
        "affine_numeric_bounds_checked", "equality_verified", "path_domains_verified",
    ))


@pytest.mark.parametrize("extension", ["interface", "coordinate"])
def test_extension_keeps_direct_membership_but_cannot_inherit_a_box_certificate(extension):
    ordinary = _box(0, 1)
    restricted = _extended_box(extension)
    path = _map(ordinary, restricted, 0, 1)
    missing = {"x": Fraction(1, 8)}
    accepted = {"x": Fraction(1, 4)}
    assert not restricted.has_bounded_continuous_box_only()
    assert not path.has_full_bound_exact_affine_coverage()
    assert path(accepted) == accepted
    with pytest.raises(ValueError, match="Image"):
        path(missing)
    wiring = identity_morphism(restricted)
    state = {"x": 0.25}
    assert wiring(state)["x"] is state["x"]
    with pytest.raises(ValueError, match="Input state"):
        wiring(missing)

    unit = identity_morphism(ordinary)
    with patch.object(z3, "Solver", side_effect=AssertionError("no solver for an extended interface")) as solver:
        for report in (
            path.verify_domain_admissibility(),
            wiring.verify_domain_admissibility(),
            verify_diagram_commutativity(path, path, tol=0),
            verify_associativity_and_identity(unit, path, wiring),
        ):
            _assert_rejected_extension(report, "unsupported_extended_interface")
        solver.assert_not_called()


@pytest.mark.parametrize("extension", ["interface", "coordinate"])
def test_containment_join_tensor_copy_and_projection_do_not_erase_extended_membership(extension):
    ordinary = _box(0, 1)
    restricted = _extended_box(extension)
    reason = "unsupported_extended_interface"
    assert ordinary.check_domain_subset_of(restricted) == (False, reason, False)
    assert restricted.check_domain_subset_of(ordinary) == (False, reason, False)

    left, right = identity_morphism(ordinary), identity_morphism(restricted)
    for operation in (
        lambda: compose_sequential(left, right, verify_admissibility=False),
        lambda: compose_sequential(right, left, verify_admissibility=False),
        lambda: left @ right,
        lambda: right @ left,
        lambda: tensor_interface_objects(ordinary, restricted),
        lambda: tensor_interface_objects(restricted, ordinary),
        lambda: copy_diagonal_morphism(restricted),
        lambda: project_morphism(ordinary, restricted, keep="left"),
        lambda: project_morphism(restricted, ordinary, keep="right"),
    ):
        with pytest.raises(TypeError, match=reason):
            operation()


def test_composition_cannot_trust_an_explicit_override_of_the_seam_decision():
    class ClaimsContainment(TypedInterfaceObject):
        def check_domain_subset_of(self, target, *, tol=0):
            raise AssertionError("an extension cannot authorize a structural rewrite")

    ordinary = _box(0, 1)
    extended = ClaimsContainment("x", ordinary.quantities)
    first = _map(ordinary, extended, 0, 1)
    assert first({"x": 0}) == {"x": 0}
    with pytest.raises(TypeError, match="unsupported_extended_interface"):
        compose_sequential(first, identity_morphism(ordinary), verify_admissibility=False)


def test_extended_morphism_execution_cannot_be_replaced_by_its_nominal_affine_program():
    class SpecialMorphism(CategoricalLawMorphism):
        def __call__(self, state):
            if state["x"] == Fraction(1, 8):
                return {"x": 2}
            return super().__call__(state)

        def has_full_bound_exact_affine_coverage(self):
            return True  # This claim is not authority to use the nominal program.

    ordinary = _box(0, 1)
    plain = identity_morphism(ordinary)
    special = SpecialMorphism.from_exact_affine("claimed", ordinary, ordinary, {"x": (0, {"x": 1})})
    assert special({"x": Fraction(1, 8)}) == {"x": 2}
    reason = "unsupported_extended_morphism"
    with patch.object(z3, "Solver", side_effect=AssertionError("no solver for an extended execution")) as solver:
        for report in (
            special.verify_domain_admissibility(),
            verify_diagram_commutativity(plain, special, tol=0),
            verify_associativity_and_identity(plain, special, plain, tol=0),
        ):
            _assert_rejected_extension(report, reason)
        solver.assert_not_called()
    for operation in (
        lambda: compose_sequential(plain, special, verify_admissibility=False),
        lambda: plain @ special,
    ):
        with pytest.raises(TypeError, match=reason):
            operation()


def test_an_unknown_affine_hint_interface_cannot_be_used_or_discarded_by_structure():
    ordinary = _box(0, 1)
    extended = _extended_box("interface")
    unit = identity_morphism(ordinary)
    callback = CategoricalLawMorphism(
        "pointwise", ordinary, ordinary, dict,
        _affine_step_obligations=((ordinary, {"x": (0, {"x": 1})}, extended),),
    )
    assert callback({"x": Fraction(1, 8)}) == {"x": Fraction(1, 8)}
    _assert_rejected_extension(callback.verify_domain_admissibility(), "unsupported_extended_interface")
    with pytest.raises(TypeError, match="unsupported_extended_interface"):
        callback @ unit


def test_plain_declared_predicate_still_uses_its_real_membership_and_only_finite_evidence():
    ordinary = _box(0, 1)
    missing = Fraction(1, 8)
    restricted = _box(0, 1, lambda state: state["x"] != missing)
    plain, checked = identity_morphism(ordinary), identity_morphism(restricted)
    assert ordinary.check_domain_subset_of(restricted) == (True, None, False)
    composition = compose_sequential(plain, checked)
    report = composition.verify_domain_admissibility()
    assert report["admissible"] and report["proof_scope"] == "finite_grid_check"
    assert not report["bounded_affine_domain_verified"]
    with pytest.raises(ValueError, match="Input state"):
        composition({"x": missing})
    product = plain @ checked
    with pytest.raises(ValueError, match="Input state"):
        product({"L.x": 0, "R.x": missing})
    projector = project_morphism(ordinary, restricted, keep="left")
    assert projector({"L.x": 0, "R.x": Fraction(1, 2)}) == {"x": 0}
    with pytest.raises(ValueError, match="Input state"):
        projector({"L.x": 0, "R.x": missing})
    assert plain.verify_domain_admissibility()["bounded_affine_domain_verified"]


def test_a_float_subclass_cannot_bypass_native_boundary_validation_with_infinity():
    class ExtendedFloat(float):
        pass

    for lo, hi in ((ExtendedFloat(-math.inf), 1), (0, ExtendedFloat(math.inf))):
        with pytest.raises(ValueError, match="rational"):
            _box(lo, hi)
    assert _box(-math.inf, math.inf).contains({"x": 1})


def test_non_native_discrete_values_cannot_inherit_declared_label_membership():
    class ExtendedLabel(str):
        pass

    wire = QuantitySpec("label", "1", kind="discrete_topology", allowed_discrete=("a",))
    assert wire.contains_value("a") and not wire.contains_value(ExtendedLabel("a"))


class _DisplayAlias(str):
    def __str__(self):
        return "alias"

    def __format__(self, _):
        raise AssertionError("an unsupported affine key must be rejected before formatting")


class _NonNativeWire(str):
    pass


class _ExplicitWireView(Mapping):
    def __init__(self, chosen, names=None, reread=None):
        self.chosen = dict(chosen)
        self.advertised = tuple(self.chosen) if names is None else tuple(names)
        self.reread = reread
        self.key_passes = 0
        self.reads = []

    def __iter__(self):
        self.key_passes += 1
        return iter(self.advertised)

    def __len__(self):
        return len(self.advertised)

    def __getitem__(self, key):
        self.reads.append(key)
        if self.reads.count(key) > 1:
            if self.reread is not None:
                return self.reread
            raise AssertionError("explicit value was read a second time")
        return self.chosen[key]

    def keys(self):
        raise AssertionError("use the single explicit iteration view")

    def items(self):
        raise AssertionError("use the single explicit iteration view")

    def __contains__(self, _):
        raise AssertionError("do not consult the unsnapshotted membership protocol")


def _native_affine_interfaces():
    source = TypedInterfaceObject("two wires", (
        QuantitySpec("x", "1", 0, 2), QuantitySpec("alias", "1", 0, 2),
    ))
    return source, _box(-20, 20, name="y")


@pytest.mark.parametrize("as_hint", [False, True], ids=["bound", "hint"])
@pytest.mark.parametrize("wire_role", ["input", "output"])
@pytest.mark.parametrize("key_type", [_NonNativeWire, _DisplayAlias], ids=["same-spelling", "alternate-display"])
def test_affine_keys_require_native_names_before_any_formatting(as_hint, wire_role, key_type):
    source, target = _native_affine_interfaces()
    key = key_type("x" if wire_role == "input" else "y")
    assert key == ("x" if wire_role == "input" else "y")
    spec = {"y": (0, {key: 1})} if wire_role == "input" else {key: (0, {"x": 1})}
    with pytest.raises(ValueError):
        if as_hint:
            CategoricalLawMorphism("hint", source, target, lambda _: {"y": 0}, affine_bounds=spec)
        else:
            CategoricalLawMorphism.from_exact_affine("bound", source, target, spec)


def test_native_affine_views_and_tensor_keep_each_coefficient_wire():
    source, target = _native_affine_interfaces()
    left_terms = _ExplicitWireView({"x": 3, "alias": 1})
    left_spec = _ExplicitWireView({"y": (Fraction(1, 3), left_terms)})
    left = CategoricalLawMorphism.from_exact_affine("left", source, target, left_spec)
    right = CategoricalLawMorphism.from_exact_affine(
        "right", source, target, {"y": (Fraction(-1, 4), {"x": -2, "alias": 4})}
    )
    assert left_spec.key_passes == left_terms.key_passes == 1
    assert left_spec.reads == ["y"] and left_terms.reads == ["x", "alias"]
    point = {"L.x": 2, "L.alias": 0, "R.x": Fraction(1, 4), "R.alias": Fraction(3, 2)}
    expected = {"L.y": Fraction(19, 3), "R.y": Fraction(21, 4)}
    product = left @ right
    assert product(point) == expected
    assert (left({"x": 2, "alias": 0})["y"], right({"x": Fraction(1, 4), "alias": Fraction(3, 2)})["y"]) == (
        expected["L.y"], expected["R.y"],
    )
    assert product.has_full_bound_exact_affine_coverage()
    assert product({**point, "L.x": 0, "L.alias": 2}) == {"L.y": Fraction(7, 3), "R.y": expected["R.y"]}


def test_public_input_membership_and_callback_use_one_observed_state():
    value = Fraction(2, 5)
    obj = _box(0, 1, lambda state: type(state) is dict and state["x"] is value)
    source = _ExplicitWireView({"x": value}, reread=2)
    called = []

    def forward(point):
        called.append(point)
        return {"x": point["x"]}

    path = CategoricalLawMorphism("observed input", obj, obj, forward)
    result = path(source)
    assert result == {"x": value} and result["x"] is value
    assert source.key_passes == 1 and source.reads == ["x"]
    assert len(called) == 1 and type(called[0]) is dict and called[0]["x"] is value
    assert called[0] is not source


@pytest.mark.parametrize("entry", ["direct", "grid", "witness", "terminal"])
def test_public_callback_paths_use_the_same_single_explicit_view(entry):
    source, target = _box(0, 1), _box(0, 1, name="y")
    outside = entry == "witness"
    observed = Fraction(2) if outside else Fraction(1, 3)
    returned = []

    def forward(_):
        view = _ExplicitWireView({"y": observed}, reread=0 if outside else 2)
        returned.append(view)
        return view

    path = CategoricalLawMorphism(
        "observed result", source, target, forward, affine_bounds={"y": (2, {})} if outside else None,
    )
    if entry == "direct":
        snapshot = path({"x": Fraction(1, 2)})
        assert type(snapshot) is dict and snapshot["y"] is observed
    elif entry == "grid":
        report = path.verify_domain_admissibility(grid_points_per_dim=3)
        _status(report)
        assert report["admissible"] and report["checked_grid_points"] == 3
        assert report["proof_scope"] == "finite_grid_check" and not report["bounded_affine_domain_verified"]
    elif entry == "witness":
        report = path.verify_domain_admissibility(grid_points_per_dim=1)
        _assert_refuted(report, "verified_image_violation", "original_domain_witness")
        assert report["reason"] == "verified_image_violation"
        assert report["proof_scope"] == "original_domain_witness" and source.contains(report["counterexample"], tol=0)
        assert report["failed_image"] == {"y": observed} and report["failed_value"] == observed
        assert report["failed_output_wire"] == "y" and report["failed_value_exact"] == "2"
    else:
        reference = _map(source, target, observed)
        report = verify_diagram_commutativity(path, reference, tol=0, grid_points_per_dim=3)
        _status(report)
        assert report["commutes"] and report["checked_grid_points"] == 3
        assert report["proof_scope"] == "finite_grid_check" and not report["path_domains_verified"]
    assert len(returned) == (3 if entry in {"grid", "terminal"} else 1)
    assert all(view.key_passes == 1 and view.reads == ["y"] for view in returned)


def test_grid_requested_tolerance_checks_the_same_observed_output():
    source, target = _box(0, 1), _box(0, 1, name="y")
    view = _ExplicitWireView({"y": Fraction(3, 2)}, reread=3)
    path = CategoricalLawMorphism("loose diagnostic", source, target, lambda _: view)
    report = path.verify_domain_admissibility(grid_points_per_dim=1, tol=1)
    _assert_refuted(report, "invalid_sample_image", "finite_grid_check")
    assert not report["admissible"] and report["within_requested_tolerance"]
    assert view.key_passes == 1 and view.reads == ["y"]


@pytest.mark.parametrize("shape", ["missing", "duplicate", "nominal-key", "unreadable"])
@pytest.mark.parametrize("entry", ["direct", "grid", "witness", "terminal"])
def test_public_callback_paths_fail_closed_on_an_invalid_explicit_view(shape, entry):
    source, target = _box(0, 1), _box(0, 1, name="y")
    names = {"missing": (), "duplicate": ("y", "y"), "nominal-key": (_NonNativeWire("y"),),
             "unreadable": ("y",)}[shape]
    view = _ExplicitWireView({} if shape == "unreadable" else {"y": 0}, names=names)
    path = CategoricalLawMorphism(
        "malformed result", source, target, lambda _: view,
        affine_bounds={"y": (2, {})} if entry == "witness" else None,
    )
    if entry == "direct":
        with pytest.raises(ValueError):
            path({"x": Fraction(1, 2)})
    elif entry == "terminal":
        report = verify_diagram_commutativity(path, _map(source, target, 0), tol=0, grid_points_per_dim=1)
        _assert_inconclusive_diagram(report)
        assert report["reason"] == "invalid_terminal_shape" and report["failed_path"] == "left"
        assert not report["commutes"] and not report["path_domains_verified"]
    else:
        report = path.verify_domain_admissibility(grid_points_per_dim=1)
        _assert_inconclusive_diagram(report)
        assert report["reason"] in {"invalid_sample_image", "invalid_callback_image"}
        assert not report["admissible"] and "counterexample" not in report
    assert view.key_passes == 1
    assert view.reads == (["y"] if shape == "unreadable" else [])


def test_mapping_proxy_aliases_are_frozen_before_the_other_factor_updates():
    source, target = _box(0, 1), _box(0, 1, name="y")
    data = {}
    shared = MappingProxyType(data)

    def writer(value):
        def emit(_):
            data["y"] = value
            return shared

        return CategoricalLawMorphism("proxy writer", source, target, emit)

    left, right = writer(Fraction(1, 3)), writer(Fraction(2, 3))
    kept = left({"x": 0})
    assert right({"x": 1}) == {"y": Fraction(2, 3)}
    assert kept == {"y": Fraction(1, 3)}
    assert (left @ right)({"L.x": 0, "R.x": 1}) == {"L.y": Fraction(1, 3), "R.y": Fraction(2, 3)}
    report = verify_diagram_commutativity(left, right, tol=0, grid_points_per_dim=1)
    _assert_refuted(report, "numeric_discrepancy_exceeds_tolerance", "finite_grid_check")
    assert not report["commutes"] and not report["path_domains_verified"]
    assert report["discrepancy_exact"] == "1/3"


@pytest.mark.parametrize("stored,visible", [(2, 1), (1, 2)])
def test_callback_dict_subclass_uses_its_indexed_view_not_its_backing_storage(stored, visible):
    class IndexedResult(dict):
        def __init__(self):
            super().__init__({"y": stored})
            self.lookups = []

        def __getitem__(self, key):
            self.lookups.append(key)
            if key == "y":
                return visible
            raise KeyError(key)

    source, target = _box(0, 1), _box(0, 1, name="y")
    returned = []

    def forward(_):
        result = IndexedResult()
        returned.append(result)
        return result

    path = CategoricalLawMorphism("indexed view", source, target, forward)
    accepted = visible == 1
    if accepted:
        assert path({"x": 0}) == {"y": visible}
    else:
        with pytest.raises(ValueError):
            path({"x": 0})
    report = path.verify_domain_admissibility(grid_points_per_dim=1)
    assert report["admissible"] is accepted
    comparison = verify_diagram_commutativity(path, _map(source, target, 1), tol=0, grid_points_per_dim=1)
    assert comparison["commutes"] is accepted and not comparison["path_domains_verified"]
    if accepted:
        _status(report)
        _status(comparison)
    else:
        _assert_refuted(report, "invalid_sample_image", "finite_grid_check")
        _assert_refuted(comparison, "numeric_discrepancy_exceeds_tolerance", "finite_grid_check")
    assert len(returned) == 3
    assert all(dict.__getitem__(value, "y") == stored and value.lookups == ["y"] for value in returned)


class _LazyDiagnosticView(_ExplicitWireView):
    def __init__(self, values, phase, effect):
        super().__init__(values)
        self.phase = phase
        self.effect = effect

    def __iter__(self):
        yield from super().__iter__()
        if self.phase == "keys":
            self.effect()

    def __getitem__(self, key):
        value = super().__getitem__(key)
        if self.phase == "value":
            self.effect()
        return value


def _lazy_diagnostic_effect(kind):
    invalid = _box(0, 1, lambda _: "not a bool")

    def observe():
        if kind == "predicate":
            invalid.contains({"x": 0}, tol=0)
        else:
            raise ValueError("ordinary unreadable mapping")

    return observe


@pytest.mark.parametrize("phase", ["keys", "value"])
@pytest.mark.parametrize("kind", ["predicate", "ordinary"])
@pytest.mark.parametrize("port", ["input", "output"])
def test_direct_lazy_mapping_retains_the_right_error_kind(phase, kind, port):
    unit = _box(0, 1)
    view = _LazyDiagnosticView({"x": 0}, phase, _lazy_diagnostic_effect(kind))
    path = CategoricalLawMorphism(
        "lazy direct view", unit, unit, lambda _: view if port == "output" else {"x": 0},
    )
    expected = "Python bool" if kind == "predicate" else ("Input state" if port == "input" else "Image")
    with pytest.raises(ValueError, match=expected):
        path(view if port == "input" else {"x": 0})
    assert view.key_passes == 1 and view.reads == (["x"] if phase == "value" else [])


@pytest.mark.parametrize("phase", ["keys", "value"])
@pytest.mark.parametrize("kind", ["predicate", "ordinary"])
@pytest.mark.parametrize("entry", ["grid", "hint", "terminal-left", "terminal-right"])
def test_lazy_mapping_distinguishes_predicate_failure_from_unreadable_image(phase, kind, entry):
    unit = _box(0, 1)
    view = _LazyDiagnosticView({"x": 0}, phase, _lazy_diagnostic_effect(kind))
    path = CategoricalLawMorphism(
        "lazy sampled view", unit, unit, lambda _: view,
        affine_bounds={"x": (2, {})} if entry == "hint" else None,
    )
    if entry == "grid" or entry == "hint":
        result = path.verify_domain_admissibility(grid_points_per_dim=1)
        ordinary_reason = "invalid_sample_image" if entry == "grid" else "invalid_callback_image"
    else:
        reference = identity_morphism(unit)
        left, right = (path, reference) if entry == "terminal-left" else (reference, path)
        result = verify_diagram_commutativity(left, right, tol=0, grid_points_per_dim=1)
        ordinary_reason = "invalid_terminal_shape"
    _assert_inconclusive_diagram(result)
    assert result["reason"] == ("invalid_predicate_result" if kind == "predicate" else ordinary_reason)
    assert not result["admissible"] and not result["commutes"] and not result["equality_verified"]
    assert not result["bounded_affine_domain_verified"] and "counterexample" not in result
    if kind == "predicate":
        assert "Python bool" in result["error"]
    elif entry.startswith("terminal-"):
        assert result["failed_path"] == entry.removeprefix("terminal-")
    assert view.key_passes == 1 and view.reads == (["x"] if phase == "value" else [])


@pytest.mark.parametrize("phase", ["keys", "value"])
@pytest.mark.parametrize("kind", ["predicate", "ordinary"])
@pytest.mark.parametrize("layer", ["output", "input"])
def test_affine_lazy_views_do_not_erase_predicate_contract_failure(phase, kind, layer):
    unit = _box(0, 1)
    effect = _lazy_diagnostic_effect(kind)
    view = _LazyDiagnosticView({"x": (0, {"x": 1})} if layer == "output" else {"x": 1}, phase, effect)
    spec = view if layer == "output" else {"x": (0, view)}
    with pytest.raises(ValueError) as captured:
        CategoricalLawMorphism.from_exact_affine("lazy coefficients", unit, unit, spec)
    assert ("Python bool" in str(captured.value)) is (kind == "predicate")
    assert view.key_passes == 1 and view.reads == (["x"] if phase == "value" else [])


@pytest.mark.parametrize("mode", ["observed_stop", "untracked_stop", "observed_runtime", "untracked_runtime",
                                 "missing", "normal"])
@pytest.mark.parametrize("entry", ["grid", "hint", "terminal-left", "terminal-right"])
def test_lazy_single_index_preserves_observed_failure_without_interpreting_cause(mode, entry):
    unit = _box(0, 1)

    def effect():
        if mode.endswith("_stop"):
            next(iter(()))
        elif mode.endswith("_runtime"):
            raise RuntimeError("real runtime failure") from StopIteration("unrelated cause")
        elif mode == "missing":
            raise KeyError("x")

    def predicate(_):
        effect()
        return True

    restricted = _box(0, 1, predicate)

    def observe():
        if mode.startswith("observed_"):
            restricted.contains({"x": 0}, tol=0)
        else:
            effect()

    returned = []

    def forward(_):
        view = _LazyDiagnosticView({"x": 0}, "value", observe)
        returned.append(view)
        return view

    path = CategoricalLawMorphism(
        "one lazy index", unit, unit, forward,
        affine_bounds={"x": (2, {})} if entry == "hint" else None,
    )
    if entry in {"grid", "hint"}:
        report = path.verify_domain_admissibility(grid_points_per_dim=1)
        ordinary_reason = "invalid_sample_image" if entry == "grid" else "invalid_callback_image"
    else:
        reference = _map(unit, unit, 0)
        paths = (path, reference) if entry == "terminal-left" else (reference, path)
        report = verify_diagram_commutativity(*paths, tol=0, grid_points_per_dim=1)
        ordinary_reason = "invalid_terminal_shape"
    if mode == "normal":
        _status(report)
        assert report["verdict"] == "verified" and report["checked_grid_points"] == 1
    else:
        _assert_inconclusive_diagram(report)
        assert "counterexample" not in report
        if mode.startswith("observed_"):
            assert report["reason"] == "predicate_evaluation_failed"
            assert report["error_type"] == ("StopIteration" if mode.endswith("_stop") else "RuntimeError")
        else:
            assert report["reason"] == ordinary_reason and "error_type" not in report
    assert len(returned) == (2 if mode == "normal" and entry == "hint" else 1)
    assert all(view.key_passes == 1 and view.reads == ["x"] for view in returned)


@pytest.mark.parametrize("error_type", [KeyboardInterrupt, SystemExit, AsyncCancelledError, CancelledError])
def test_lazy_index_does_not_absorb_control_flow_even_inside_a_nested_predicate(error_type):
    unit = _box(0, 1)
    error = error_type("controlled abort in a nested lazy predicate")

    def reject(_):
        raise error

    restricted = _box(0, 1, reject)
    view = _LazyDiagnosticView({"x": 0}, "value", lambda: restricted.contains({"x": 0}, tol=0))
    path = CategoricalLawMorphism("lazy abort", unit, unit, lambda _: view)
    with pytest.raises(error_type) as raised:
        path.verify_domain_admissibility(grid_points_per_dim=1)
    assert raised.value is error and view.key_passes == 1 and view.reads == ["x"]


@pytest.mark.parametrize("layer", ["output", "input"])
def test_nested_affine_index_keeps_the_original_observed_stop_iteration(layer):
    unit = _box(0, 1)

    def unfinished(_):
        return next(iter(()))

    restricted = _box(0, 1, unfinished)
    effect = lambda: restricted.contains({"x": 0}, tol=0)
    data = {"x": (0, {"x": 1})} if layer == "output" else {"x": 1}
    view = _LazyDiagnosticView(data, "value", effect)
    spec = view if layer == "output" else {"x": (0, view)}

    def construct(state):
        affine = CategoricalLawMorphism.from_exact_affine("nested lazy affine", unit, unit, spec)
        return affine(state)

    path = CategoricalLawMorphism("observed construction", unit, unit, construct)
    report = path.verify_domain_admissibility(grid_points_per_dim=1)
    _assert_inconclusive_diagram(report)
    assert report["reason"] == "predicate_evaluation_failed" and report["error_type"] == "StopIteration"
    assert view.key_passes == 1 and view.reads == ["x"]


def test_affine_output_iteration_freezes_each_aliased_coefficient_view_before_next_getter():
    src = _box(0, 1)
    dst = TypedInterfaceObject("two wires", (QuantitySpec("a", "1", 0, 2), QuantitySpec("b", "1", 0, 2)))
    events = []

    class Terms(Mapping):
        def __init__(self):
            self.value = 0
            self.pending = False
            self.iterations = 0

        def expose(self, value):
            assert not self.pending, "freeze this capture before the next getter"
            self.value = value
            self.pending = True

        def __iter__(self):
            self.iterations += 1
            return iter(("x",))

        def __len__(self):
            return 1

        def __getitem__(self, key):
            assert key == "x" and self.pending, "one indexed read per capture"
            self.pending = False
            events.append(("coefficient", self.value))
            return self.value

    terms = Terms()

    class Outputs(Mapping):
        def __iter__(self):
            return iter(("a", "b"))

        def __len__(self):
            return 2

        def __getitem__(self, key):
            events.append(("output", key))
            terms.expose({"a": 1, "b": 3}[key])
            return (0, terms)

    affine = CategoricalLawMorphism.from_exact_affine("shared coefficient view", src, dst, Outputs())
    assert affine({"x": Fraction(1, 2)}) == {"a": Fraction(1, 2), "b": Fraction(3, 2)}
    assert events == [("output", "a"), ("coefficient", 1), ("output", "b"), ("coefficient", 3)]
    assert terms.iterations == 2 and not terms.pending


def test_exact_q_half_difference_is_a_completed_refutation_at_tight_tolerance():
    source, target = _box(0, 1, name="q"), _box(0, 1, name="v")
    left = _map(source, target, Fraction(1, 6), Fraction(1, 3))
    right = _map(source, target, Fraction(11, 48), Fraction(1, 3))

    loose = verify_diagram_commutativity(left, right, tol=Fraction(1, 8))
    _status(loose)
    assert loose["verdict"] == "verified" and loose["commutes"]
    assert loose["max_discrepancy_exact"] == "1/16"
    assert not loose["equality_verified"] and not loose["path_domains_verified"]

    with patch.object(z3, "Solver", side_effect=AssertionError("witness is exact before the solver")) as solver:
        tight = verify_diagram_commutativity(left, right, tol=Fraction(1, 32))
    solver.assert_not_called()
    _assert_refuted(tight, "exact_rational_difference_exceeds_tolerance", "represented_terminal_difference")
    assert tight["tested_tolerance_exact"] == "1/32"
    assert tight["discrepancy_exact"] == "1/16" and tight["failed_output_wire"] == "v"
    witness = tight["counterexample"]
    assert witness == {"q": Fraction(1, 2)} and source.contains(witness, tol=0)
    assert left(witness) == {"v": Fraction(1, 3)}
    assert right(witness) == {"v": Fraction(19, 48)}


@pytest.mark.parametrize("kind", ["scalar", "discrete"])
def test_finite_refutation_replays_a_valid_sample_but_makes_no_path_proof(kind):
    half = Fraction(1, 2)
    source = _box(0, 1, lambda state: state["x"] == half)
    if kind == "scalar":
        target = _box(0, 1, name="v")
        a, b = Fraction(1, 3), Fraction(2, 3)
        reason = "numeric_discrepancy_exceeds_tolerance"
    else:
        label = QuantitySpec("v", "1", kind="discrete_topology", allowed_discrete=("a", "b"))
        target = TypedInterfaceObject("labels", (label,))
        a, b = "a", "b"
        reason = "discrete_mismatch"
    left = CategoricalLawMorphism("left observation", source, target, lambda _: {"v": a})
    right = CategoricalLawMorphism("right observation", source, target, lambda _: {"v": b})

    report = verify_diagram_commutativity(left, right, tol=0, grid_points_per_dim=1)
    _assert_refuted(report, reason, "finite_grid_check")
    sample = report["sample"]
    assert sample == {"x": half} and source.contains(sample, tol=0)
    assert left(sample) == {"v": a} and right(sample) == {"v": b}
    if kind == "scalar":
        assert report["discrepancy_exact"] == "1/3"


@pytest.mark.parametrize("kind", ["scalar", "discrete"])
@pytest.mark.parametrize("use_hint", [False, True])
def test_an_early_difference_cannot_hide_a_malformed_later_coordinate(kind, use_hint):
    source = _box(0, 1)
    first = QuantitySpec("first", "1", 0, 1)
    last = (QuantitySpec("last", "1", 0, 1) if kind == "scalar" else
            QuantitySpec("last", "1", kind="discrete_topology", allowed_discrete=("a", "b")))
    target = TypedInterfaceObject("output pair", (first, last))
    hint = {"first": (2, {})} if use_hint else None
    bad = CategoricalLawMorphism(
        "malformed second coordinate", source, target,
        lambda _: {"first": 2, "last": False}, affine_bounds=hint,
    )
    good = CategoricalLawMorphism(
        "valid pair", source, target,
        lambda _: {"first": 0, "last": 0 if kind == "scalar" else "a"},
    )
    for report in (
        bad.verify_domain_admissibility(grid_points_per_dim=1),
        verify_diagram_commutativity(bad, good, tol=0, grid_points_per_dim=1),
    ):
        _assert_inconclusive_diagram(report)
        assert "counterexample" not in report


@pytest.mark.parametrize("use_hint", [False, True])
@pytest.mark.parametrize("error_type", [ValueError, RuntimeError])
def test_callback_error_is_not_a_refutation_even_when_a_hint_predicts_one(use_hint, error_type):
    unit = _box(0, 1)
    failure = error_type("controlled callback failure")

    def fail(_):
        raise failure

    path = CategoricalLawMorphism(
        "callback error", unit, unit, fail,
        affine_bounds={"x": (2, {})} if use_hint else None,
    )
    report = path.verify_domain_admissibility(grid_points_per_dim=1)
    _assert_inconclusive_diagram(report)
    assert report["reason"] == ("callback_evaluation_failed" if use_hint else "evaluation_failed")
    assert report["error"] == "controlled callback failure"
    assert report["error_type"] == error_type.__name__
    assert report["observation_stage"] == ("candidate_callback" if use_hint else "grid_callback")
    assert "counterexample" not in report
    comparison = verify_diagram_commutativity(path, identity_morphism(unit), tol=0, grid_points_per_dim=1)
    _assert_inconclusive_diagram(comparison)
    assert comparison["reason"] == "evaluation_failed"
    assert comparison["error"] == "controlled callback failure"
    assert comparison["observation_stage"] == "terminal_callback" and comparison["failed_path"] == "left"
    with pytest.raises(error_type) as original:
        path({"x": 0})
    assert original.value is failure


@pytest.mark.parametrize("location,expected_stage", [
    ("grid-input", "grid_domain"),
    ("grid-output", "grid_codomain"),
    ("hint-input", "candidate_domain"),
    ("hint-output", "candidate_codomain"),
    ("terminal-left-input", "terminal_left_domain_grid"),
    ("terminal-right-input", "terminal_right_domain"),
    ("nested", "grid_callback"),
])
def test_predicate_execution_failure_has_original_origin_and_report_stage(location, expected_stage):
    error = ZeroDivisionError("controlled predicate failure")

    def fail(_):
        raise error

    unit, restricted = _box(0, 1), _box(0, 1, fail)
    source = restricted if location.endswith("input") else unit
    target = restricted if location.endswith("output") else unit
    callback = (lambda state: identity_morphism(restricted)(state)) if location == "nested" else dict
    path = CategoricalLawMorphism(
        "scalar observation", source, target, callback,
        affine_bounds={"x": (2, {})} if location.startswith("hint") else None,
    )
    if location.startswith("terminal"):
        reference = identity_morphism(unit)
        left, right = (path, reference) if location == "terminal-left-input" else (reference, path)
        result = verify_diagram_commutativity(left, right, tol=0, grid_points_per_dim=1)
    else:
        result = path.verify_domain_admissibility(grid_points_per_dim=1)
    _assert_inconclusive_diagram(result)
    assert result["reason"] == "predicate_evaluation_failed"
    assert result["observation_stage"] == expected_stage and result["error_type"] == "ZeroDivisionError"
    assert result["error"] == "controlled predicate failure" and "counterexample" not in result
    assert result["checked_grid_points"] == 0 and "failed_sample" in result
    with pytest.raises(ZeroDivisionError) as original:
        path({"x": 0})
    assert original.value is error


def test_nested_observation_preserves_the_exception_that_user_code_can_catch():
    unit = _box(0, 1)

    def fail(_):
        raise RuntimeError("recoverable in the caller")

    nested = identity_morphism(_box(0, 1, fail))

    def recover(state):
        try:
            return nested(state)
        except RuntimeError:
            return dict(state)

    path = CategoricalLawMorphism("recovering callback", unit, unit, recover)
    assert path({"x": 0}) == {"x": 0}
    assert path.verify_domain_admissibility(grid_points_per_dim=1)["verdict"] == "verified"


@pytest.mark.parametrize("kind", [KeyboardInterrupt, SystemExit, AsyncCancelledError, CancelledError])
@pytest.mark.parametrize("site", ["callback", "predicate"])
def test_report_boundaries_do_not_absorb_abort_or_cancellation(kind, site):
    error = kind("controlled abort")

    def fail(_):
        raise error

    unit = _box(0, 1)
    path = (CategoricalLawMorphism("aborted", unit, unit, fail) if site == "callback" else
            identity_morphism(_box(0, 1, fail)))
    for direct in (
        lambda: path({"x": 0}),
        lambda: path.verify_domain_admissibility(grid_points_per_dim=1),
        lambda: verify_diagram_commutativity(path, identity_morphism(unit), grid_points_per_dim=1),
        lambda: verify_associativity_and_identity(identity_morphism(unit), identity_morphism(unit), path),
    ):
        with pytest.raises(kind) as original:
            direct()
        assert original.value is error


def test_aggregate_preserves_ordinary_formation_failure_and_other_child_reports():
    unit = _box(0, 1)
    good = identity_morphism(unit)

    def fail(_):
        raise RuntimeError("isolated comparison unavailable")

    bad = CategoricalLawMorphism("aborted observation", unit, unit, fail)
    report = verify_associativity_and_identity(good, good, bad, tol=0)
    _status(report, success=False)
    assert report["verdict"] == "inconclusive" and not report["instance_checks_passed"]
    _assert_inconclusive_diagram(report["associativity"])
    assert report["associativity"]["reason"] == "evaluation_failed"
    assert report["associativity"]["enclosing_observation_stage"] == "comparison_formation"
    assert report["associativity"]["error"] == "isolated comparison unavailable"
    assert report["left_identity"]["verdict"] == report["right_identity"]["verdict"] == "verified"


@pytest.mark.parametrize("kind", ["continuous", "discrete_topology"])
def test_finite_terminal_evidence_reuses_one_pair_with_different_wire_names(kind):
    unit = _box(0, 1)
    if kind == "continuous":
        left_target, right_target = _box(0, 1, name="a"), _box(0, 1, name="b")
        left_values, right_values = (0, Fraction(1, 4)), (0, Fraction(3, 4))
        eps = Fraction(1, 4)
        reason = "numeric_discrepancy_exceeds_tolerance"
    else:
        qa = QuantitySpec("a", "1", kind=kind, allowed_discrete=("same", "left", "right"),
                          quantity_family="label")
        qb = QuantitySpec("b", "1", kind=kind, allowed_discrete=("same", "left", "right"),
                          quantity_family="label")
        left_target, right_target = TypedInterfaceObject("left", (qa,)), TypedInterfaceObject("right", (qb,))
        left_values, right_values = ("same", "left"), ("same", "right")
        eps = Fraction(0)
        reason = "discrete_mismatch"
    seen = []
    shared = {}

    class Observed(Mapping):
        def __iter__(self):
            seen.append(("keys", tuple(shared)))
            return iter(shared)

        def __len__(self):
            return len(shared)

        def __getitem__(self, key):
            seen.append(("read", key))
            return shared[key]

    def write(wire, values):
        def callback(state):
            seen.append(("call", wire, state["x"]))
            shared.clear()
            shared[wire] = values[int(state["x"] != 0)]
            return Observed()
        return callback

    left = CategoricalLawMorphism("left", unit, left_target, write("a", left_values))
    right = CategoricalLawMorphism("right", unit, right_target, write("b", right_values))
    result = verify_diagram_commutativity(left, right, tol=eps, grid_points_per_dim=3)
    _assert_refuted(result, reason, "finite_grid_check")
    assert result["checked_grid_points"] == 2 and result["sample"] == {"x": Fraction(1, 2)}
    assert (result["failed_output_wire"], result["right_output_wire"]) == ("a", "b")
    assert result["left_image"] == {"a": left_values[1]} and result["right_image"] == {"b": right_values[1]}
    assert result["left_observed_value"] == left_values[1] and result["right_observed_value"] == right_values[1]
    assert result["tested_tolerance_exact"] == str(eps)
    if kind == "continuous":
        assert result["left_observed_value_exact"] == "1/4" and result["right_observed_value_exact"] == "3/4"
        assert result["discrepancy_exact"] == "1/2"
    else:
        assert "discrepancy_exact" not in result
    assert seen == [(kind, value) if kind != "call" else (kind, value, point)
                    for point in (0, Fraction(1, 2))
                    for wire in ("a", "b")
                    for kind, value in (("call", wire), ("keys", (wire,)), ("read", wire))]


def _read_exact_report(text):
    if text.startswith(("0x", "-0x")):
        numerator, denominator = text.split("/")
        return Fraction(int(numerator, 16), int(denominator, 16))
    return Fraction(text)


@pytest.mark.parametrize("sign", [-1, 1])
def test_exact_domain_refutation_renders_a_large_internal_product_losslessly(sign):
    bound = 10**4096
    source, target = _box(0, bound), _box(-bound, bound)
    path = _map(source, target, 0, sign * bound)
    result = path.verify_domain_admissibility()
    _assert_refuted(result, "verified_image_violation", "original_domain_witness")
    assert result["checked_grid_points"] == 0 and result["counterexample"] == {"x": bound}
    expected = sign * bound**2
    key = "max_image_bound_exact" if sign > 0 else "min_image_bound_exact"
    for textual in (result[key], result["failed_value_exact"], result["candidate_bound"]["value_exact"]):
        assert _read_exact_report(textual) == expected
    assert result["failed_image"]["x"] == expected


@pytest.mark.parametrize("tol,verdict", [(0, "refuted"), (1, "verified")])
def test_finite_terminal_reports_a_long_intermediate_denominator_exactly(tol, verdict):
    unit = _box(0, 1)
    large = 10**3000
    a, b = Fraction(1, large + 1), Fraction(1, large + 3)
    left = CategoricalLawMorphism("a", unit, unit, lambda _: {"x": a})
    right = CategoricalLawMorphism("b", unit, unit, lambda _: {"x": b})
    report = verify_diagram_commutativity(left, right, tol=tol, grid_points_per_dim=1)
    assert report["verdict"] == verdict
    if verdict == "refuted":
        _assert_refuted(report, "numeric_discrepancy_exceeds_tolerance", "finite_grid_check")
        exact = report["discrepancy_exact"]
    else:
        _status(report)
        assert report["commutes"] and not report["equality_verified"]
        exact = report["sampled_max_discrepancy_exact"]
        assert report["max_discrepancy_exact"] == exact
    assert _read_exact_report(exact) == abs(a - b)


def test_terminal_evidence_over_text_cap_does_not_return_a_partial_refutation():
    unit = _box(0, 1)
    large = 1 << 18000
    left = CategoricalLawMorphism("a", unit, unit, lambda _: {"x": Fraction(1, large + 1)})
    right = CategoricalLawMorphism("b", unit, unit, lambda _: {"x": Fraction(1, large + 3)})
    report = verify_diagram_commutativity(left, right, tol=0, grid_points_per_dim=1)
    _assert_inconclusive_diagram(report)
    assert report["reason"] == "exact_report_representation_limit"
    assert "discrepancy_exact" not in report and "counterexample" not in report


def test_solver_decimal_encoding_limit_is_distinct_and_does_not_fall_back():
    huge = 10**5000
    path = identity_morphism(_box(0, huge))
    try:
        str(huge)
    except ValueError:
        # Preserve any existing interpreter safety limit; never lower or disable it.
        with patch.object(z3, "Solver", side_effect=AssertionError("input encoding failed before solver")) as solver:
            result = verify_diagram_commutativity(path, path, tol=0)
            solver.assert_not_called()
        _assert_inconclusive_diagram(result)
        assert result["reason"] == "symbolic_exact_encoding_limit"
        assert result["checked_grid_points"] == 0 and not result["affine_z3_checked"]
    else:
        result = verify_diagram_commutativity(path, path, tol=0)
        _status(result)
        assert result["equality_verified"] and result["affine_z3_checked"]
        assert result["checked_grid_points"] == 0


@pytest.mark.parametrize(
    "outcomes,completed,verdict",
    [
        (("verified", "refuted", "verified"), True, "refuted"),
        (("failed", "refuted", "verified"), False, "inconclusive"),
        (("verified", "refuted", "failed"), False, "inconclusive"),
        (("verified", "inconclusive", "verified"), True, "inconclusive"),
        (("inconclusive", "refuted", "verified"), True, "refuted"),
    ],
)
def test_diagram_instance_aggregation_distinguishes_refutation_and_execution_failure(outcomes, completed, verdict):
    unit = _box(0, 1, lambda _: True)
    path = CategoricalLawMorphism("identity callback", unit, unit, lambda p: p)
    other = CategoricalLawMorphism("constant callback", unit, unit, lambda _: {"x": Fraction(1, 4)})
    malformed = CategoricalLawMorphism("empty callback", unit, unit, lambda _: {})
    positive = verify_diagram_commutativity(path, path, tol=0, grid_points_per_dim=1)
    negative = verify_diagram_commutativity(path, other, tol=0, grid_points_per_dim=1)
    failed = verify_diagram_commutativity(path, malformed, tol=0, grid_points_per_dim=1)
    thin = _box(0, 1, lambda point: point["x"] == Fraction(1, 7))
    thin_path = identity_morphism(thin)
    undetermined = verify_diagram_commutativity(thin_path, thin_path, tol=0, grid_points_per_dim=1)
    assert positive["verdict"] == "verified"
    _assert_refuted(negative, "numeric_discrepancy_exceeds_tolerance", "finite_grid_check")
    _assert_inconclusive_diagram(failed)
    _assert_inconclusive_diagram(undetermined, completed=True)
    assert undetermined["reason"] == "no_admissible_sample"
    reports = {"verified": positive, "refuted": negative, "failed": failed, "inconclusive": undetermined}

    cases = tuple(reports[outcome] for outcome in outcomes)
    # Isolate status reduction using actual public subreports, not invented
    # path equalities or a stateful callback to fake non-associativity.
    with patch("FormalZym.verification.categorical_diagrams.verify_diagram_commutativity",
               side_effect=cases) as checked:
        report = verify_associativity_and_identity(path, path, path, tol=0)
    assert checked.call_count == 3
    for name, item in zip(("associativity", "left_identity", "right_identity"), cases):
        assert report[name] == item
    _status(report, success=completed)
    assert report["verdict"] == verdict
    assert not report["instance_checks_passed"] and not report["instance_equalities_verified"]
    assert not report["category_axioms_verified"]



@pytest.mark.parametrize("target_has_predicate", [False, True])
def test_wider_sample_diagnostic_never_reopens_strict_refutation(target_has_predicate):
    source = _box(0, 1)
    target_observations = []

    def defined_only_inside_target(state):
        y = state["y"]
        target_observations.append(y)
        if not 0 <= y <= 1:
            raise RuntimeError("predicate not defined outside its declaration")
        return True

    target = _box(0, 1, defined_only_inside_target if target_has_predicate else None, name="y")
    outside = Fraction(3, 2)
    path = CategoricalLawMorphism("overshooting callback", source, target, lambda _: {"y": outside})
    for tolerance, diagnostic in ((0, False), (Fraction(1, 4), False), (Fraction(1, 2), True)):
        report = path.verify_domain_admissibility(grid_points_per_dim=1, tol=tolerance)
        _assert_refuted(report, "invalid_sample_image", "finite_grid_check")
        assert report["requested_tolerance_scope"] == "coordinate_bounds_only"
        assert report["within_requested_tolerance"] is diagnostic
        assert report["tested_tolerance_exact"] == "0"
        assert report["checked_grid_points"] == 1 and report["failed_sample"] == {"x": Fraction(1, 2)}
        assert report["failed_image"] == {"y": outside}
        assert report["failed_output_wire"] == "y" and report["failed_value_exact"] == "3/2"
    assert target_observations == []

    if target_has_predicate:
        valid = CategoricalLawMorphism("in-box callback", source, target, lambda _: {"y": Fraction(3, 4)})
        assert valid.verify_domain_admissibility(grid_points_per_dim=1)["admissible"]
        assert target_observations == [Fraction(3, 4)]


def test_tolerance_diagnostic_does_not_retry_a_predicate_only_rejection():
    seen = []

    def reject(state):
        seen.append(state["y"])
        return False

    source, target = _box(0, 1), _box(0, 1, reject, name="y")
    image = {"y": Fraction(1, 3)}
    path = CategoricalLawMorphism("predicate-only rejection", source, target, lambda _: image)
    for i, tolerance in enumerate((0, 2), start=1):
        report = path.verify_domain_admissibility(grid_points_per_dim=1, tol=tolerance)
        _assert_refuted(report, "invalid_sample_image", "finite_grid_check")
        assert report["requested_tolerance_scope"] == "coordinate_bounds_only"
        assert report["within_requested_tolerance"] is False
        assert report["failed_image"] == image
        assert "failed_output_wire" not in report and report["checked_grid_points"] == 1
        assert seen == [Fraction(1, 3)] * i


def test_accepted_grid_point_preserves_earliest_exact_prefix_refutation():
    half = Fraction(1, 2)
    source = _box(0, 1, lambda point: point["x"] == half)
    middle, terminal = _box(0, 1, name="y"), _box(0, 0, name="z")
    first, rest = _map(source, middle, 0, 3), _map(middle, terminal, 0)
    path = compose_sequential(first, rest, verify_admissibility=False)
    sample = {"x": half}
    assert not source.contains({"x": 1}, tol=0) and source.sample_admissible_grid(3) == [sample]
    with pytest.raises(ValueError, match="Exact prefix"):
        path(sample)

    report = path.verify_domain_admissibility(grid_points_per_dim=3)
    _assert_refuted(report, "verified_image_violation", "finite_grid_check")
    assert report["counterexample"] == report["failed_sample"] == sample
    assert report["checked_grid_points"] == 1 and report["failed_prefix_index"] == 1
    assert report["failed_codomain"] == middle.name and report["failed_output_wire"] == "y"
    assert report["failed_image"] == {"y": Fraction(3, 2)}
    assert report["failed_value"] == Fraction(3, 2) and report["failed_value_exact"] == "3/2"
    assert not middle.contains(report["failed_image"], tol=0)

    def merely_raises(_):
        raise ValueError("Exact prefix is outside y.")

    callback = CategoricalLawMorphism("unrepresented callback", source, terminal, merely_raises)
    observed_failure = callback.verify_domain_admissibility(grid_points_per_dim=3)
    _assert_inconclusive_diagram(observed_failure)
    assert observed_failure["reason"] == "evaluation_failed" and "counterexample" not in observed_failure

    # On an ordinary full box the same pair of represented terminal formulas
    # can be compared without claiming that those prefixes actually execute.
    unrestricted = _box(0, 1)
    comparable = compose_sequential(_map(unrestricted, middle, 0, 3), rest, verify_admissibility=False)
    compare = verify_diagram_commutativity(comparable, _map(unrestricted, terminal, 0), tol=0)
    _status(compare)
    assert compare["verdict"] == "verified" and compare["equality_verified"]
    assert compare["proof_scope"] == "bounded_exact_affine_difference_check"
    assert compare["checked_grid_points"] == 0 and not compare["path_domains_verified"]


def _exact_public_graph_report(path, route):
    if route == "domain":
        return path.verify_domain_admissibility()
    assert route == "terminal"
    return verify_diagram_commutativity(path, path, tol=0)


@pytest.mark.parametrize("route", ["domain", "terminal"])
@pytest.mark.parametrize("error_type", [ValueError, z3.Z3Exception])
def test_graph_realval_refusal_is_reported_without_a_solver_fallback(route, error_type):
    path = identity_morphism(_box(Fraction(1, 3), Fraction(2, 3)))
    with (
        patch.object(z3, "RealVal", side_effect=error_type("controlled encoding refusal")) as realval,
        patch.object(z3, "Solver", side_effect=AssertionError("no solver on rejected encoding")) as solver,
        patch.object(TypedInterfaceObject, "sample_admissible_grid",
                     side_effect=AssertionError("no sampling fallback after encoding refusal")) as grid,
    ):
        refused = _exact_public_graph_report(path, route)
    realval.assert_called_once_with("1/3")
    solver.assert_not_called()
    grid.assert_not_called()
    _assert_inconclusive_diagram(refused)
    assert refused["reason"] == "symbolic_exact_encoding_limit"
    assert refused["solver_backend"] == "z3_smt_affine_check"
    assert refused["proof_scope"] == "no_symbolic_conclusion"
    assert not refused["affine_z3_checked"] and not refused["affine_numeric_bounds_checked"]

    normal = _exact_public_graph_report(path, route)
    _status(normal)
    assert normal["verdict"] == "verified" and normal["affine_z3_checked"]
    assert normal["bounded_affine_domain_verified" if route == "domain" else "equality_verified"]


@pytest.mark.parametrize("route", ["domain", "terminal"])
def test_graph_report_component_cap_is_not_a_solver_encoding_refusal(route):
    path = identity_morphism(_box(0, 1 << 32768))
    with patch.object(z3, "Solver", side_effect=AssertionError("not all inputs were encodable")) as solver:
        result = _exact_public_graph_report(path, route)
    solver.assert_not_called()
    _assert_inconclusive_diagram(result)
    assert result["reason"] == "exact_report_representation_limit"


@pytest.mark.parametrize("route", ["domain", "terminal"])
@pytest.mark.parametrize("kind", [KeyboardInterrupt, SystemExit, AsyncCancelledError, CancelledError])
def test_graph_realval_abort_and_cancellation_are_not_encoding_refusals(route, kind):
    path = identity_morphism(_box(Fraction(1, 3), Fraction(2, 3)))
    interruption = kind("controlled encoding interruption")
    with patch.object(z3, "RealVal", side_effect=interruption):
        with pytest.raises(kind) as observed:
            _exact_public_graph_report(path, route)
    assert observed.value is interruption


@pytest.mark.parametrize("grid_points", [0, True, 257, "3"])
@pytest.mark.parametrize("outside", [False, True])
def test_graph_entrypoints_validate_grid_parameters_before_early_exact_conclusions(grid_points, outside):
    unit = _box(0, 1)
    path = _map(unit, unit, 2 if outside else 0)
    reference = _map(unit, unit, 0)
    with (
        patch("FormalZym.verification.categorical_diagrams._extremum",
              side_effect=AssertionError("no extrema before parameter validation")) as extremum,
        patch.object(z3, "Solver", side_effect=AssertionError("no solver before parameter validation")) as solver,
    ):
        with pytest.raises(ValueError, match="points_per_dim"):
            path.verify_domain_admissibility(grid_points_per_dim=grid_points)
        with pytest.raises(ValueError, match="points_per_dim"):
            verify_diagram_commutativity(path, reference, tol=0, grid_points_per_dim=grid_points)
    extremum.assert_not_called()
    solver.assert_not_called()


@pytest.mark.parametrize("reverse_factors", [False, True])
@pytest.mark.parametrize("two_collisions", [False, True])
def test_tensor_rejects_colliding_rendered_wires_explicitly(reverse_factors, two_collisions):
    seen = []

    def invariant(state):
        seen.append(state)
        return True

    # The first wire collides across distinct native prefixes. Add a second
    # conflict in reverse lexical order, and leave unique wires on both sides.
    left_wires = ("arm.z", "arm.x", "u") if two_collisions else ("arm.z", "u")
    right_wires = ("z", "x", "v") if two_collisions else ("z", "v")
    left = TypedInterfaceObject("left", tuple(QuantitySpec(w, "1", 0, 2) for w in left_wires), invariant)
    right = TypedInterfaceObject("right", tuple(QuantitySpec(w, "1", 0, 2) for w in right_wires), invariant)
    factors = (right, left) if reverse_factors else (left, right)
    prefixes = ("leg.arm", "leg") if reverse_factors else ("leg", "leg.arm")

    with pytest.raises(ValueError, match="Tensor wire name collision across factors") as caught:
        tensor_interface_objects(*factors, prefix_a=prefixes[0], prefix_b=prefixes[1])
    diagnostic = str(caught.value)
    assert "leg.arm.z" in diagnostic
    if two_collisions:
        assert diagnostic.index("leg.arm.x") < diagnostic.index("leg.arm.z")
    assert seen == []
    assert tuple(q.name for q in left.quantities) == left_wires
    assert tuple(q.name for q in right.quantities) == right_wires


def test_tensor_preserves_noncolliding_dotted_wires_and_factor_membership():
    seen = []

    def left_invariant(state):
        seen.append(("left", state))
        return state["arm.z"] < state["u"]

    def right_invariant(state):
        seen.append(("right", state))
        return state["y"] > state["v"]

    left = TypedInterfaceObject("left", (
        QuantitySpec("arm.z", "a", 0, 2, quantity_family="left signal"),
        QuantitySpec("u", "b", 0, 2, quantity_family="left auxiliary"),
    ), left_invariant)
    right = TypedInterfaceObject("right", (
        QuantitySpec("y", "c", 0, 2, quantity_family="right signal"),
        QuantitySpec("v", "d", 0, 2, quantity_family="right auxiliary"),
    ), right_invariant)
    product = tensor_interface_objects(left, right, prefix_a="leg", prefix_b="leg.arm")
    assert [(q.name, q.unit, q.canonical_quantity_family) for q in product.quantities] == [
        ("leg.arm.z", "a", "left_signal"), ("leg.u", "b", "left_auxiliary"),
        ("leg.arm.y", "c", "right_signal"), ("leg.arm.v", "d", "right_auxiliary"),
    ]
    p = {"leg.arm.z": Fraction(1, 4), "leg.u": 1, "leg.arm.y": 2, "leg.arm.v": Fraction(1, 2)}
    assert product.contains(p, tol=0)
    assert seen == [("left", {"arm.z": Fraction(1, 4), "u": 1}),
                    ("right", {"y": 2, "v": Fraction(1, 2)})]
    assert not product.contains({**p, "leg.arm.y": 0}, tol=0)
    assert not product.contains({key: value for key, value in p.items() if key != "leg.u"}, tol=0)


def test_tensor_keeps_default_nested_names_and_values_distinct():
    unit = _box(0, 1)
    product = tensor_interface_objects(tensor_interface_objects(unit, unit), unit)
    assert tuple(q.name for q in product.quantities) == ("L.L.x", "L.R.x", "R.x")
    point = {"L.L.x": Fraction(1, 4), "L.R.x": Fraction(1, 2), "R.x": Fraction(3, 4)}
    assert product.contains(point, tol=0)
    assert identity_morphism(product)(point) == point
    assert not product.contains({"L.L.x": point["L.L.x"], "R.x": point["R.x"]}, tol=0)

_QUERY_FAILURE_SITES = (
    ("construct", "solver", "premise.construct"),
    ("premise_add", "add", "premise.add"),
    ("premise_check", "check", "premise.check"),
    ("premise_detail", "reason_unknown", "premise.reason_unknown"),
    ("implication_push", "push", "implication.push"),
    ("implication_add", "add", "implication.add"),
    ("implication_check", "check", "implication.check"),
    ("implication_detail", "reason_unknown", "implication.reason_unknown"),
    ("implication_pop", "pop", "implication.pop"),
)


def _invoke_exact_status_query(route):
    if route == "geometry":
        return check_ball_halfspace([1], Fraction(2, 3), Fraction(2, 3))
    path = identity_morphism(_box(Fraction(1, 3), Fraction(2, 3)))
    return _exact_public_graph_report(path, route)


def _arrange_solver_exception(constructor, site, method, error):
    solver = constructor.return_value
    solver.model.side_effect = AssertionError("status-only query does not read a model")
    if site == "construct":
        constructor.side_effect = error
    elif site == "premise_detail":
        solver.check.return_value = z3.unknown
        solver.reason_unknown.side_effect = error
    elif site == "implication_detail":
        solver.check.side_effect = (z3.sat, z3.unknown)
        solver.reason_unknown.side_effect = error
    elif site == "implication_add":
        solver.check.return_value = z3.sat
        solver.add.side_effect = (None, error)
    elif site == "implication_check":
        solver.check.side_effect = (z3.sat, error)
    elif site.startswith("implication_"):
        solver.check.side_effect = (z3.sat, z3.unsat)
        getattr(solver, method).side_effect = error
    else:
        getattr(solver, method).side_effect = error
    return solver


@pytest.mark.parametrize("route", ["domain", "terminal", "geometry"])
@pytest.mark.parametrize("site,method,stage", _QUERY_FAILURE_SITES, ids=[case[0] for case in _QUERY_FAILURE_SITES])
def test_public_status_query_api_errors_fail_closed_without_fallback(route, site, method, stage):
    error = z3.Z3Exception("controlled ordinary query error")
    with (
        patch.object(z3, "Solver") as constructor,
        patch.object(TypedInterfaceObject, "sample_admissible_grid",
                     side_effect=AssertionError("no finite fallback on a solver error")) as grid,
    ):
        solver = _arrange_solver_exception(constructor, site, method, error)
        report = _invoke_exact_status_query(route)
    constructor.assert_called_once_with()
    solver.model.assert_not_called()
    grid.assert_not_called()
    assert solver.push.call_count == int(site.startswith("implication_"))
    assert solver.pop.call_count == int(site.startswith("implication_") and site != "implication_push")
    assert report["reason"] == "symbolic_backend_query_failed"
    assert report["solver_stage"] == stage
    assert report["solver_reason"] == "Z3Exception"
    assert report["proof_scope"] == "no_symbolic_conclusion"
    assert report.get("counterexample") is None
    if route == "geometry":
        _status(report, success=False)
        assert report["verdict"] == "inconclusive" and not report["bound_verified"]
        assert report["solver_backend"] == "z3"
        assert report["radius_exact"] == report["upper_exact"] == report["box_maximum_exact"] == "2/3"
        assert "box_violation_z3" not in report
    else:
        _assert_inconclusive_diagram(report)
        assert report["solver_backend"] == "z3_smt_affine_check"
        assert not report["affine_z3_checked"] and not report["affine_numeric_bounds_checked"]


@pytest.mark.parametrize("route", ["domain", "terminal", "geometry"])
@pytest.mark.parametrize("kind", [KeyboardInterrupt, SystemExit, AsyncCancelledError, CancelledError])
@pytest.mark.parametrize("during_implication", [False, True])
def test_status_query_cancellation_propagates_even_if_ordinary_cleanup_fails(route, kind, during_implication):
    interruption = kind("controlled query interruption")
    with patch.object(z3, "Solver") as constructor:
        solver = constructor.return_value
        if during_implication:
            solver.check.side_effect = (z3.sat, interruption)
            solver.pop.side_effect = z3.Z3Exception("controlled ordinary cleanup error")
        else:
            solver.check.side_effect = interruption
        with pytest.raises(kind) as original:
            _invoke_exact_status_query(route)
    assert original.value is interruption
    assert solver.pop.call_count == int(during_implication)


@pytest.mark.parametrize("route", ["domain", "terminal", "geometry"])
@pytest.mark.parametrize("implication", [False, True])
def test_returned_unknown_status_keeps_its_detail_without_an_api_exception(route, implication):
    with patch.object(z3, "Solver") as constructor:
        solver = constructor.return_value
        solver.check.side_effect = (z3.sat, z3.unknown) if implication else (z3.unknown,)
        solver.reason_unknown.return_value = "controlled unknown detail"
        report = _invoke_exact_status_query(route)
    assert solver.pop.call_count == int(implication)
    _status(report, success=False)
    assert report["verdict"] == "inconclusive"
    assert report["reason"] == ("z3_implication_unknown" if implication else "z3_premise_unknown")
    assert report["solver_reason"] == "controlled unknown detail"


def test_exact_aggregate_retains_query_failure_in_formation_and_normal_sibling_evidence():
    path = identity_morphism(_box(Fraction(1, 3), Fraction(2, 3)))
    real_constructor = z3.Solver
    error = z3.Z3Exception("controlled failure on the first premise only")
    with patch.object(z3, "Solver") as constructor:
        failed = constructor.return_value
        failed.check.side_effect = error

        def first_failure_then_real(*args, **kwargs):
            if constructor.call_count == 1:
                return failed
            return real_constructor(*args, **kwargs)

        constructor.side_effect = first_failure_then_real
        report = verify_associativity_and_identity(path, path, path, tol=0)
    _status(report, success=False)
    assert report["verdict"] == "inconclusive"
    assert not report["instance_checks_passed"]
    assert not report["category_axioms_verified"] and not report["instance_equalities_verified"]
    child = report["associativity"]
    _assert_inconclusive_diagram(child)
    assert child["reason"] == "symbolic_backend_query_failed"
    assert child["solver_stage"] == "premise.check"
    assert child["solver_reason"] == "Z3Exception"
    assert child["solver_backend"] == "z3_smt_affine_check"
    assert child["enclosing_observation_stage"] == "comparison_formation"
    failed.check.assert_called_once_with()
    failed.push.assert_not_called()
    assert constructor.call_count > 1
    for label in ("left_identity", "right_identity"):
        good = report[label]
        _status(good)
        assert good["verdict"] == "verified" and good["equality_verified"] and good["affine_z3_checked"]


def test_real_exact_status_routes_keep_positive_evidence_and_a_replayed_original_witness():
    domain = _invoke_exact_status_query("domain")
    terminal = _invoke_exact_status_query("terminal")
    geometry = _invoke_exact_status_query("geometry")
    for report in (domain, terminal, geometry):
        _status(report)
    assert domain["affine_z3_checked"] and domain["bounded_affine_domain_verified"]
    assert terminal["affine_z3_checked"] and terminal["equality_verified"]
    assert not terminal["path_domains_verified"]
    assert geometry["solver_backend"] == "z3_and_exact_rational"
    assert geometry["box_violation_z3"] == "unsat" and geometry["bound_verified"]
    assert geometry["counterexample"] is None
    refuted = check_ball_halfspace([1], Fraction(2, 3), Fraction(1, 3))
    _status(refuted)
    assert refuted["verdict"] == "refuted" and refuted["proof_scope"] == "original_ball_witness"
    assert refuted["solver_backend"] == "z3_and_exact_rational" and refuted["box_violation_z3"] == "sat"
    assert refuted["counterexample"] == ["2/3"] and refuted["value_at_witness_exact"] == "2/3"



def test_status_query_keeps_the_first_ordinary_failure_when_pop_also_fails():
    original = z3.Z3Exception("controlled primary check error")
    cleanup = z3.Z3Exception("controlled secondary pop error")
    with patch.object(z3, "Solver") as constructor:
        solver = constructor.return_value
        solver.check.side_effect = (z3.sat, original)
        solver.pop.side_effect = cleanup
        report = _invoke_exact_status_query("terminal")
    solver.pop.assert_called_once_with()
    _assert_inconclusive_diagram(report)
    assert report["reason"] == "symbolic_backend_query_failed"
    assert report["solver_stage"] == "implication.check"
    assert report["solver_reason"] == "Z3Exception"


_PREPARE_FAILURE_SITES = (
    (z3, "Real", "premise.symbol"),
    (z3.ArithRef, "__ge__", "premise.bounds"),
    (z3.ArithRef, "__mul__", "implication.expression"),
    (z3.ArithRef, "__add__", "implication.expression"),
    (z3.ArithRef, "__gt__", "implication.violation"),
)


def _invoke_exact_preparation_report(route):
    if route == "terminal":
        unit = _box(Fraction(1, 3), Fraction(2, 3))
        return verify_diagram_commutativity(
            identity_morphism(unit), _map(unit, unit, Fraction(1, 2)), tol=Fraction(1, 6)
        )
    return _invoke_exact_status_query(route)


@pytest.mark.parametrize("route,owner,operation,stage", [
    pytest.param(route, owner, op, stage, id=f"{route}-{op}")
    for route in ("domain", "terminal", "geometry") for owner, op, stage in _PREPARE_FAILURE_SITES
    if (route, op) != ("geometry", "__gt__")
] + [
    # The right-hand RatNumRef bound takes priority over the ArithRef term
    # in Python's rich-comparison dispatch, reflecting term > bound to __lt__.
    pytest.param("geometry", z3.RatNumRef, "__lt__", "implication.violation", id="geometry-reflected-__lt__"),
] + [
    pytest.param(route, z3, "Or", "implication.violation", id=f"{route}-Or")
    for route in ("domain", "terminal")
])
def test_native_smt_preparation_failure_keeps_the_exact_site_and_never_falls_back(route, owner, operation, stage):
    error = z3.Z3Exception("controlled ordinary SMT preparation error")
    with (
        patch.object(owner, operation, side_effect=error) as preparation,
        patch.object(z3, "Solver") as constructor,
        patch.object(TypedInterfaceObject, "sample_admissible_grid",
                     side_effect=AssertionError("no grid after SMT preparation refusal")) as grid,
    ):
        solver = constructor.return_value
        solver.check.return_value = z3.sat
        report = _invoke_exact_preparation_report(route)
    preparation.assert_called_once()
    if stage.startswith("premise."):
        constructor.assert_not_called()
        solver.add.assert_not_called()
        solver.check.assert_not_called()
    else:
        constructor.assert_called_once_with()
        solver.add.assert_called_once()
        solver.check.assert_called_once_with()
    solver.push.assert_not_called()
    solver.pop.assert_not_called()
    solver.model.assert_not_called()
    grid.assert_not_called()
    assert report["reason"] == "symbolic_backend_query_failed"
    assert report["solver_stage"] == stage and report["solver_reason"] == "Z3Exception"
    assert report["proof_scope"] == "no_symbolic_conclusion" and report.get("counterexample") is None
    if route == "geometry":
        _status(report, success=False)
        assert report["verdict"] == "inconclusive" and not report["bound_verified"]
        assert report["solver_backend"] == "z3" and "box_violation_z3" not in report
        assert report["radius_exact"] == report["upper_exact"] == report["box_maximum_exact"] == "2/3"
    else:
        _assert_inconclusive_diagram(report)
        assert report["solver_backend"] == "z3_smt_affine_check"
        assert not report["affine_z3_checked"] and not report["affine_numeric_bounds_checked"]


@pytest.mark.parametrize("route", ["terminal", "geometry"])
@pytest.mark.parametrize("kind", [RuntimeError, KeyboardInterrupt, SystemExit, AsyncCancelledError, CancelledError])
def test_smt_preparation_does_not_absorb_non_backend_errors_or_control_flow(route, kind):
    original = kind("controlled non-backend preparation exception")
    with (
        patch.object(z3.ArithRef, "__mul__", side_effect=original) as operation,
        pytest.raises(kind) as observed,
    ):
        _invoke_exact_preparation_report(route)
    operation.assert_called_once()
    assert observed.value is original


@pytest.mark.parametrize("route", ["domain", "terminal", "geometry"])
@pytest.mark.parametrize("kind", [ValueError, z3.Z3Exception])
def test_smt_preparation_still_preserves_the_separate_numeral_encoding_failure(route, kind):
    with (
        patch.object(z3, "RealVal", side_effect=kind("controlled numeral encoding refusal")) as encoder,
        patch.object(z3, "Solver", side_effect=AssertionError("no Solver after numeral encoding refusal")) as ctor,
        patch.object(TypedInterfaceObject, "sample_admissible_grid",
                     side_effect=AssertionError("no grid after numeral encoding refusal")) as grid,
    ):
        report = _invoke_exact_preparation_report(route)
    encoder.assert_called_once()
    ctor.assert_not_called()
    grid.assert_not_called()
    _status(report, success=False)
    assert report["verdict"] == "inconclusive" and report["reason"] == "symbolic_exact_encoding_limit"
    assert report["solver_reason"] == kind.__name__ and "solver_stage" not in report
    assert report.get("counterexample") is None


@pytest.mark.parametrize("implication", [False, True], ids=["premise-unknown", "implication-unknown"])
def test_aggregate_preserves_actual_unknown_verdict_and_detail_in_the_formation_child(implication):
    path = identity_morphism(_box(Fraction(1, 3), Fraction(2, 3)))
    real_constructor = z3.Solver
    reason = "z3_implication_unknown" if implication else "z3_premise_unknown"
    detail = "controlled returned implication status" if implication else "controlled returned premise status"
    with patch.object(z3, "Solver") as factory:
        undecided = factory.return_value
        # Use the actual UNKNOWN result sentinel, not an exception. Only the
        # first child is controlled; the two siblings use the real solver.
        undecided.check.side_effect = (z3.sat, z3.unknown) if implication else (z3.unknown,)
        undecided.reason_unknown.return_value = detail

        def first_unknown_then_real(*args, **kwargs):
            if factory.call_count == 1:
                return undecided
            return real_constructor(*args, **kwargs)

        factory.side_effect = first_unknown_then_real
        report = verify_associativity_and_identity(path, path, path, tol=0)
    _status(report, success=False)
    assert report["verdict"] == "inconclusive" and report["proof_scope"] == "three_instance_comparisons"
    assert not report["instance_checks_passed"] and not report["instance_equalities_verified"]
    assert not report["category_axioms_verified"]
    affected = report["associativity"]
    _assert_inconclusive_diagram(affected)
    assert affected["reason"] == reason and affected["solver_reason"] == detail
    assert affected["enclosing_observation_stage"] == "comparison_formation"
    assert affected["solver_backend"] == "z3_smt_affine_check" and "solver_stage" not in affected
    assert not affected["affine_numeric_bounds_checked"] and not affected["affine_z3_checked"]
    assert undecided.check.call_count == (2 if implication else 1)
    assert undecided.push.call_count == undecided.pop.call_count == int(implication)
    undecided.reason_unknown.assert_called_once_with()
    undecided.model.assert_not_called()
    for label in ("left_identity", "right_identity"):
        sibling = report[label]
        _status(sibling)
        assert sibling["verdict"] == "verified" and sibling["equality_verified"] and sibling["affine_z3_checked"]


def test_real_smt_preparation_checks_a_nontrivial_exact_terminal_bound_without_upgrading_it():
    report = _invoke_exact_preparation_report("terminal")
    _status(report)
    assert report["verdict"] == "verified" and report["affine_z3_checked"]
    assert report["tested_tolerance_exact"] == report["max_discrepancy_exact"] == "1/6"
    assert not report["path_domains_verified"] and not report["equality_verified"]
