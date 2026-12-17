"""Conservative linear relaxation of a Euclidean ball, in rational coordinates.

The inclusion is one-way. We may establish the bound on the larger box.
A violation in the box proves nothing about the ball until a point is
independently checked in the original set. No solver invocation is made on
import, and no Python result is identified with a Lean kernel certificate.
"""
from __future__ import annotations

from fractions import Fraction
import math
from operator import add, ge, gt, le, mul
from typing import Any, Dict, Sequence, Tuple

from FormalZym.core.enzymology import _ExactReportLimit, _fraction_report_text
from FormalZym.verification.categorical_diagrams import (
    ExactScalar,
    _AffineSolverInconclusive,
    _nonempty_z3_premise,
    _q,
    _status,
    _z3_affine_value,
    _z3_query_call,
    _z3_has_counterexample,
)


def _radius(value: ExactScalar) -> Fraction:
    radius = _q(value, "radius")
    if radius < 0:
        raise ValueError("The radius must be nonnegative.")
    return radius


def _vector(values: Sequence[ExactScalar]) -> Tuple[Fraction, ...]:
    if isinstance(values, (str, bytes)) or not isinstance(values, Sequence):
        raise ValueError("An ordered finite sequence of rational scalars is required.")
    return tuple(_q(v, "coordinate or coefficient") for v in values)


def check_ball_box_relaxation(
    coordinates: Sequence[ExactScalar], radius: ExactScalar,
) -> Dict[str, Any]:
    """Evaluate both exact predicates at one point, clearing denominators.

    With D the common positive denominator, multiply squared inequalities by
    D² and linear inequalities by D. All resulting operations are on integers.
    This matches the predicates of GeometricRelaxation.lean without asserting
    a formally verified extraction of that file.
    """
    xs = _vector(coordinates)
    r = _radius(radius)
    denominator = math.lcm(r.denominator, *(x.denominator for x in xs))
    point = tuple(x.numerator * (denominator // x.denominator) for x in xs)
    limit = r.numerator * (denominator // r.denominator)
    squared = sum(x * x for x in point)
    in_ball = squared <= limit * limit
    in_box = all(-limit <= x <= limit for x in point)
    if in_ball and not in_box:
        raise ArithmeticError("Contradiction in exact coordinate relaxation.")
    return _status(
        True, proof_scope="one_rational_point", common_denominator=denominator,
        integer_coordinates=list(point), integer_radius=limit,
        integer_norm_squared=squared, point_in_ball=in_ball, point_in_box=in_box,
        box_only_witness=in_box and not in_ball,
    )


def _box_solver(coefficients: Tuple[Fraction, ...], r: Fraction, upper: Fraction) -> str:
    try:
        import z3
    except ModuleNotFoundError as exc:
        if exc.name != "z3":
            raise
        return "unavailable"
    variables = [_z3_query_call(z3, "premise.symbol", z3.Real, f"coordinate_{i}")
                 for i in range(len(coefficients))]
    constraints = []
    for variable in variables:
        low, high = _z3_affine_value(z3, -r), _z3_affine_value(z3, r)
        constraints.extend((_z3_query_call(z3, "premise.bounds", ge, variable, low),
                            _z3_query_call(z3, "premise.bounds", le, variable, high)))
    solver = _nonempty_z3_premise(z3, constraints)
    expression = _z3_affine_value(z3, Fraction(0))
    for c, variable in zip(coefficients, variables):
        coefficient = _z3_affine_value(z3, c)
        term = _z3_query_call(z3, "implication.expression", mul, coefficient, variable)
        expression = _z3_query_call(z3, "implication.expression", add, expression, term)
    bound = _z3_affine_value(z3, upper)
    violation = _z3_query_call(z3, "implication.violation", gt, expression, bound)
    violated = _z3_has_counterexample(z3, solver, violation)
    return "sat" if violated else "unsat"


def _report_limit(metadata: Dict[str, Any], error: _ExactReportLimit) -> Dict[str, Any]:
    return _status(False, reason="exact_report_representation_limit", error=str(error),
                   **{"solver_backend": "not_run", **metadata})


def check_ball_halfspace(
    coefficients: Sequence[ExactScalar], radius: ExactScalar, upper: ExactScalar,
) -> Dict[str, Any]:
    """Sufficient test for c·x ≤ upper on the ball of radius r about zero.

    Compare the largest value on [-r,r]^n with the threshold and, when
    available, independently query the negation on that SAME box over reals.
    A SAT relaxation is not an original counterexample. Only the origin or
    a checked coordinate-axis point can be returned as such here. This is
    intentionally incomplete. An undecided case is never a verified bound.
    Exact report strings keep fitting decimal spellings, or use a reversible
    signed hexadecimal numerator and positive hexadecimal denominator.
    An exceeded representation limit is reported without a proof or witness.
    """
    cs = _vector(coefficients)
    r, bound = _radius(radius), _q(upper, "upper")
    max_box = r * sum(map(abs, cs), Fraction(0))
    metadata = dict(
        dimension=len(cs), origin_in_original=True,
        constraint="sum(c_i*x_i) <= upper", relaxation="closed_coordinate_box",
        counterexample=None, proof_scope="no_symbolic_conclusion",
        bound_verified=False, verdict="inconclusive",
    )
    try:
        metadata.update(radius_exact=_fraction_report_text(r), upper_exact=_fraction_report_text(bound),
                        box_maximum_exact=_fraction_report_text(max_box))
    except _ExactReportLimit as exc:
        return _report_limit(metadata, exc)
    try:
        verdict = _box_solver(cs, r, bound)
    except _ExactReportLimit as exc:
        return _report_limit({**metadata, "solver_backend": "z3"}, exc)
    except _AffineSolverInconclusive as exc:
        return _status(False, solver_backend="z3", reason=exc.reason, solver_reason=exc.detail,
                       **exc.stage_fields(), **metadata)
    metadata.update(
        box_violation_z3=verdict,
        solver_backend="exact_rational" if verdict == "unavailable" else "z3_and_exact_rational",
    )
    if verdict != "unavailable" and (verdict == "sat") != (max_box > bound):
        return _status(False, reason="symbolic_backend_disagreement", **metadata)
    if max_box <= bound:
        metadata.update(verdict="proved", bound_verified=True,
                        proof_scope="halfspace_by_ball_to_box_inclusion")
        return _status(True, **metadata)

    # Zero witnesses every negative upper bound. Otherwise try one axis
    # with the largest absolute coefficient, and check the original predicate.
    point = [Fraction(0)] * len(cs)
    if bound >= 0 and cs:
        i = max(range(len(cs)), key=lambda j: abs(cs[j]))
        point[i] = r if cs[i] >= 0 else -r
    actual = sum((x * c for x, c in zip(point, cs)), Fraction(0))
    if actual > bound and check_ball_box_relaxation(point, r)["point_in_ball"]:
        try:
            rendered_point = [_fraction_report_text(x) for x in point]
            rendered_value = _fraction_report_text(actual)
        except _ExactReportLimit as exc:
            return _report_limit(metadata, exc)
        metadata.update(verdict="refuted", proof_scope="original_ball_witness",
                        counterexample=rendered_point, value_at_witness_exact=rendered_value)
        return _status(True, **metadata)
    return _status(True, reason="relaxation_inconclusive", **metadata)


__all__ = ["check_ball_box_relaxation", "check_ball_halfspace"]
