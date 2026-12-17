"""Conservative linear relaxation of a Euclidean ball, in rational coordinates.

The inclusion is one-way. We may establish the bound on the larger box.
A violation in the box proves nothing about the ball until a point is
independently checked in the original set. No solver invocation is made on
import, and no Python result is identified with a Lean kernel certificate.
"""
from __future__ import annotations

from fractions import Fraction
import math
from typing import Any, Dict, Sequence, Tuple

from FormalZym.verification.categorical_diagrams import (
    ExactScalar,
    _AffineSolverInconclusive,
    _nonempty_z3_premise,
    _q,
    _status,
    _z3_counterexample,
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
    variables = [z3.Real(f"coordinate_{i}") for i in range(len(coefficients))]
    constraints = [relation for x in variables
                   for relation in (x >= z3.RealVal(-r), x <= z3.RealVal(r))]
    solver = _nonempty_z3_premise(z3, constraints)
    expression = sum((z3.RealVal(c) * x for c, x in zip(coefficients, variables)),
                     z3.RealVal(0))
    violation = _z3_counterexample(z3, solver, expression > z3.RealVal(upper))
    return "unsat" if violation is None else "sat"


def check_ball_halfspace(
    coefficients: Sequence[ExactScalar], radius: ExactScalar, upper: ExactScalar,
) -> Dict[str, Any]:
    """Sufficient test for c·x ≤ upper on the ball of radius r about zero.

    Compare the largest value on [-r,r]^n with the threshold and, when
    available, independently query the negation on that SAME box over reals.
    A SAT relaxation is not an original counterexample. Only the origin or
    a checked coordinate-axis point can be returned as such here. This is
    intentionally incomplete. An undecided case is never a verified bound.
    """
    cs = _vector(coefficients)
    r, bound = _radius(radius), _q(upper, "upper")
    max_box = r * sum(map(abs, cs), Fraction(0))
    metadata = dict(
        dimension=len(cs), radius_exact=str(r), upper_exact=str(bound),
        box_maximum_exact=str(max_box), origin_in_original=True,
        constraint="sum(c_i*x_i) <= upper", relaxation="closed_coordinate_box",
        counterexample=None, proof_scope="no_symbolic_conclusion",
        bound_verified=False, verdict="inconclusive",
    )
    try:
        verdict = _box_solver(cs, r, bound)
    except _AffineSolverInconclusive as exc:
        return _status(False, solver_backend="z3", reason=exc.reason, solver_reason=exc.detail,
                       **metadata)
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
        metadata.update(verdict="refuted", proof_scope="original_ball_witness",
                        counterexample=[str(x) for x in point], value_at_witness_exact=str(actual))
        return _status(True, **metadata)
    return _status(True, reason="relaxation_inconclusive", **metadata)


__all__ = ["check_ball_box_relaxation", "check_ball_halfspace"]
