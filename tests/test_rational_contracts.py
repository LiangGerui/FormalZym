"""Exact representation, conservative relaxation and evidence-scope regressions."""
from collections import Counter
from fractions import Fraction
import math
import sys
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
    _status(report, success=False)
    witness = report["counterexample"]
    assert domain.contains(witness, tol=0) and not target.contains(witness, tol=0)
    assert Fraction(witness["x"]) > 1000
    large = _box(1e308, 1e308)
    assert large.sample_admissible_grid() == [{"x": 10**308}]
    assert identity_morphism(large).verify_domain_admissibility()["bounded_affine_domain_verified"]


def test_box_violation_must_also_violate_the_original_constraints():
    restricted, target = _box(0, 1, lambda p: p["x"] <= Fraction(1, 2)), _box(0, 1)
    report = _map(restricted, target, 0, 2).verify_domain_admissibility()
    _status(report, success=False)
    assert report["reason"] == "relaxation_inconclusive"
    assert "counterexample" not in report and report["sample_checks_passed"]
    # Empty sample set need not mean empty domain.
    thin = _box(0, 1, lambda p: p["x"] == Fraction(1, 7))
    missing = identity_morphism(thin).verify_domain_admissibility()
    assert thin.contains({"x": Fraction(1, 7)}, tol=0)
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
    _status(failure, success=False)
    assert failure["discrepancy_exact"] == "1/1000000000"


def test_matching_samples_are_not_general_category_axioms_or_callback_proofs():
    unit = _box(0, 1)
    path = CategoricalLawMorphism("callback", unit, unit, lambda p: {"x": p["x"]},
                                  affine_bounds={"x": (0, {"x": 1})})
    report = verify_associativity_and_identity(path, path, path)
    _status(report)
    assert report["instance_checks_passed"]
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
    _status(sampled, success=False)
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
    _status(result, success=False)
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
    _status(result, success=False)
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
    _status(report, success=False)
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
    _status(result, success=False)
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
    for result in (incompatible, unknown):
        _status(result, success=False)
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
    _status(report, success=left_value == right_value)
    assert report["commutes"] is (left_value == right_value)
    assert not report["equality_verified"] and not report["path_domains_verified"]
    if left_value != right_value:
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
    assert not report["commutes"] and report["reason"] == "discrete_mismatch"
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
        _status(report, success=False)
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
        _status(result, success=False)
        assert result["reason"] == "invalid_predicate_result"
        assert not result["admissible"] and not result["commutes"]
