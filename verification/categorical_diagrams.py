"""Rational affine programs and explicitly scoped checks over typed boxes.

Finite floats are *defined* by their shortest round-trip decimal spelling.
Integers, Fractions and rational strings are preserved exactly. A bound program
evaluates in that one rational model, including every sequential join. An
arbitrary callback is never certified by a declared map or by grid samples.
Audit and structural composition support the declared runtime implementations;
extensions may define pointwise behavior, but not inherit their proof scope.
States and affine mappings use explicit native-string keys from iteration and
one indexed read per key, never a distinct mapping view or storage fast path.
Reports separate execution completion from a verified, refuted or inconclusive
outcome, always restricted to their stated proof scope.
"""
from __future__ import annotations

from concurrent.futures import CancelledError
from contextvars import ContextVar
import dataclasses
from fractions import Fraction
from functools import wraps
import math
import re
from types import MappingProxyType
from operator import add, ge, gt, le, lt, mul
from typing import Any, Callable, Dict, List, Mapping, Optional, Tuple, Union

from FormalZym.core.enzymology import _ExactReportLimit, _fraction_report_text
from FormalZym.verification.lean_bio_kernel import _to_exact_fraction


ExactScalar = Union[Fraction, int, float, str]
_Bound = Union[Fraction, float]  # a rational or one directional infinity
_Form = Tuple[Fraction, Mapping[str, Fraction]]
_Map = Mapping[str, _Form]


def _q(value: ExactScalar, field: str = "scalar") -> Fraction:
    return _to_exact_fraction(value, field_name=field)


def _endpoint(value: ExactScalar, *, lower: bool) -> _Bound:
    if type(value) is float and math.isinf(value):
        if value != (-math.inf if lower else math.inf):
            raise ValueError("Only a lower -inf or an upper +inf may be unbounded.")
        return value
    return _q(value, "box endpoint")


def _tolerance(value: ExactScalar) -> Fraction:
    result = _q(value, "tol")
    if result < 0:
        raise ValueError("tol must be non-negative.")
    return result


def _render(value: Fraction) -> Union[int, float, str]:
    """Preserve exact non-integers that lack a lossless numeric spelling."""
    exact = _fraction_report_text(value)
    if exact.startswith(("0x", "-0x")):
        return exact
    if value.denominator == 1:
        return value.numerator
    try:
        near = float(value)
    except OverflowError:
        return exact
    # Exact binary data are useful for existing numeric callers. Every
    # measured magnitude also has a separate exact rational companion.
    if Fraction(near) == value or _q(near) == value:
        return near
    return exact


def _explicit_mapping_keys(mapping: Any) -> Optional[Tuple[str, ...]]:
    """Only iteration declares the keys; observe it once and before lookup."""
    if not isinstance(mapping, Mapping):
        return None
    try:
        keys = tuple(key for key in mapping)
    except (_InvalidPredicateResult, _ExactReportLimit, CancelledError):
        raise
    except Exception as exc:
        if _tracked_exception(exc):
            raise
        return None
    if any(type(key) is not str for key in keys) or len(keys) != len(set(keys)):
        return None
    return keys


class _UnreadableMapping(ValueError):
    """An explicitly declared key cannot be observed."""


def _indexed_value(mapping: Mapping[str, Any], key: str) -> Any:
    """Read one value, preserving exceptions actually observed by the reporting boundary."""
    try:
        return mapping[key]
    except (_InvalidPredicateResult, _ExactReportLimit, CancelledError):
        raise
    except Exception as exc:
        if _tracked_exception(exc):
            # Re-raise the original outside a generator. Otherwise Python
            # replaces StopIteration and loses the recorded object identity.
            raise
        raise _UnreadableMapping from exc


def _read_mapping_once(mapping: Mapping[str, Any], keys: Tuple[str, ...]) -> Optional[Dict[str, Any]]:
    """Read the indexed values, not an alternate items/keys/storage view."""
    snapshot: Dict[str, Any] = {}
    try:
        for key in keys:
            snapshot[key] = _indexed_value(mapping, key)
    except _UnreadableMapping:
        return None
    return snapshot


def _point_record(point: Dict[str, Any]) -> Dict[str, Any]:
    # An arbitrary predicate may distinguish strings, floats and Fractions.
    # Keep the original witness replayable under that same predicate.
    return dict(point)


class _InvalidPredicateResult(ValueError):
    """A malformed predicate is not a negative membership decision."""


@dataclasses.dataclass
class _ObservationTrace:
    error: Optional[Exception] = None
    kind: Optional[str] = None
    point: Optional[Dict[str, Any]] = None
    report: Optional[Dict[str, Any]] = None


_observation: ContextVar[Optional[_ObservationTrace]] = ContextVar("diagram_observation", default=None)


def _tracked_exception(exc: Exception) -> bool:
    trace = _observation.get()
    return trace is not None and trace.error is exc


def _call_observed(function: Callable[..., Any], kind: str, state: Dict[str, Any]) -> Any:
    """Track where an error originates without changing the exception a caller can catch."""
    trace = _observation.get()
    if trace is None:
        return function(state)
    point = _point_record(state)
    try:
        return function(state)
    except (_InvalidPredicateResult, _ExactReportLimit, CancelledError):
        raise
    except Exception as exc:
        if trace.error is not exc:
            trace.error, trace.kind, trace.point = exc, kind, point
            trace.report = None
        raise


def _predicate_holds(
    predicate: Callable[[Mapping[str, Any]], bool], state: Dict[str, Any],
) -> bool:
    result = _call_observed(predicate, "predicate", state)
    if type(result) is not bool:
        raise _InvalidPredicateResult("An invariant must return a Python bool.")
    return result


def _status(completed: bool, **fields: Any) -> Dict[str, Any]:
    return {
        "execution_status": "computation_completed" if completed else "execution_failed",
        "independently_scientifically_validated": False,
        "lean_kernel_verified": False,
        "floating_point_execution_proved": False,
        "universal_proof": False,
        "universal_proved": False,
        "z3_universal_proof": False,
        "z3_proved": False,
        **fields,
    }


_CANONICAL_FAMILY_SYNONYMS: Mapping[str, str] = {
    "ph": "acidity_ph",
    "ph_val": "acidity_ph",
    "ph_value": "acidity_ph",
    "acidity_ph": "acidity_ph",
    "temp": "temperature",
    "temp_c": "temperature",
    "temp_k": "temperature",
    "temperature_c": "temperature",
    "temperature_k": "temperature",
    "temperature": "temperature",
}


def normalize_quantity_family_label(name: str, explicit_family: Optional[str] = None) -> str:
    """
    Derive a normalized semantic quantity label `N(l_x)` from `explicit_family`
    when provided, or canonically from wire `name` otherwise (collapsing whitespace/separators
    and directional port suffixes `_in`/`_out`/`_src`/`_dst`/`_port`/`_wire`).
    """
    raw = (explicit_family or "").strip()
    from_explicit = bool(raw)
    if not from_explicit:
        raw = re.sub(r"^(?:[LR]\.)+", "", (name or "").strip())
    norm = re.sub(r"[\s\-./]+", "_", raw.lower()).strip("_")
    norm = re.sub(r"_+", "_", norm)
    if not from_explicit and norm:
        stripped = re.sub(r"_(?:in|out|src|dst|input|output|port|wire)$", "", norm)
        if stripped:
            norm = stripped
    if not norm:
        return "unnamed_quantity"
    return _CANONICAL_FAMILY_SYNONYMS.get(norm, norm)


@dataclasses.dataclass(frozen=True)
class QuantitySpec:
    """One typed coordinate. Bounds are normalized once, before comparison."""

    name: str
    unit: str
    lower: ExactScalar = -math.inf
    upper: ExactScalar = math.inf
    kind: str = "scalar"
    allowed_discrete: Tuple[str, ...] = ()
    quantity_family: Optional[str] = None

    def __post_init__(self) -> None:
        if not isinstance(self.name, str) or not self.name.strip():
            raise ValueError("Interface wire names must be non-empty strings.")
        if not isinstance(self.unit, str) or self.kind not in ("scalar", "field", "discrete_topology"):
            raise ValueError("Wire signatures require a unit and a supported kind.")
        if self.quantity_family is not None and not isinstance(self.quantity_family, str):
            raise ValueError("quantity_family must be a string when present.")
        if isinstance(self.allowed_discrete, str):
            raise ValueError("Provide discrete choices as a tuple of labels.")
        choices = tuple(self.allowed_discrete)
        if any(not isinstance(label, str) for label in choices):
            raise ValueError("Discrete labels must be strings.")
        if choices and self.kind != "discrete_topology":
            raise ValueError("A continuous wire cannot have a discrete constraint.")
        lo, hi = _endpoint(self.lower, lower=True), _endpoint(self.upper, lower=False)
        if lo > hi:
            raise ValueError("Empty interval in the represented rational model.")
        object.__setattr__(self, "lower", lo)
        object.__setattr__(self, "upper", hi)
        object.__setattr__(self, "allowed_discrete", choices)

    @property
    def canonical_quantity_family(self) -> str:
        return normalize_quantity_family_label(self.name, self.quantity_family)

    def contains_value(self, val: Any, *, tol: ExactScalar = 1e-7) -> bool:
        eps = _tolerance(tol)
        if self.kind == "discrete_topology":
            return type(val) is str and (not self.allowed_discrete or val in self.allowed_discrete)
        try:
            x = _q(val)
        except (ValueError, OverflowError):
            return False
        return ((self.lower == -math.inf or self.lower - eps <= x)
                and (self.upper == math.inf or x <= self.upper + eps))

    def signatures_match(self, other: "QuantitySpec") -> bool:
        return (
            self.unit == other.unit
            and self.kind == other.kind
            and self.canonical_quantity_family == other.canonical_quantity_family
        )

    @property
    def bounded_continuous(self) -> bool:
        return (self.kind != "discrete_topology"
                and isinstance(self.lower, Fraction) and isinstance(self.upper, Fraction))

    def _axis(self, points: int) -> List[Any]:
        if self.kind == "discrete_topology":
            return list(self.allowed_discrete[:256]) or ["sample"]
        lo, hi = self.lower, self.upper
        if lo == -math.inf and hi == math.inf:
            lo, hi = Fraction(-1), Fraction(1)
        elif lo == -math.inf:
            lo = hi - 1
        elif hi == math.inf:
            hi = lo + 1
        if lo == hi or points == 1:
            return [(lo + hi) / 2]
        return [lo + (hi - lo) * Fraction(i, points - 1) for i in range(points)]


@dataclasses.dataclass(frozen=True)
class TypedInterfaceObject:
    """Product of coordinates, optionally restricted by a predicate."""

    name: str
    quantities: Tuple[QuantitySpec, ...]
    invariant_fn: Optional[Callable[[Mapping[str, Any]], bool]] = dataclasses.field(
        default=None, compare=False, hash=False
    )

    def __post_init__(self) -> None:
        quantities = tuple(self.quantities)
        names = [q.name for q in quantities]
        if len(set(names)) != len(names):
            raise ValueError("Interface wire names must be unique.")
        object.__setattr__(self, "quantities", quantities)

    def has_bounded_continuous_box_only(self) -> bool:
        return (
            _has_declared_interface(self)
            and bool(self.quantities)
            and self.invariant_fn is None
            and all(q.bounded_continuous for q in self.quantities)
        )

    def _state_keys(self, state: Any) -> Optional[Tuple[str, ...]]:
        keys = _explicit_mapping_keys(state)
        if keys is None or set(keys) != {q.name for q in self.quantities}:
            return None
        return keys

    def has_state_shape(self, state: Any) -> bool:
        """Validate only explicitly iterated keys, without looking up values."""
        return self._state_keys(state) is not None

    def _snapshot_state(self, state: Any) -> Optional[Dict[str, Any]]:
        """Own an observed state, retaining its order and raw scalar values."""
        if type(self).has_state_shape is TypedInterfaceObject.has_state_shape:
            keys = self._state_keys(state)
            return None if keys is None else _read_mapping_once(state, keys)
        # A direct extension can check its own shape, but cannot reinterpret
        # the original mapping through a second view.
        keys = _explicit_mapping_keys(state)
        snapshot = None if keys is None else _read_mapping_once(state, keys)
        return snapshot if snapshot is not None and self.has_state_shape(dict(snapshot)) else None

    def _contains_snapshot(self, state: Dict[str, Any], *, tol: Fraction) -> bool:
        if any(not q.contains_value(state[q.name], tol=tol) for q in self.quantities):
            return False
        # A predicate must not mutate the state used for subsequent execution,
        # diagnostics or purely numeric comparison.
        return self.invariant_fn is None or _predicate_holds(self.invariant_fn, dict(state))

    def contains(self, state: Mapping[str, Any], *, tol: ExactScalar = 1e-7) -> bool:
        eps = _tolerance(tol)
        snapshot = self._snapshot_state(state)
        return snapshot is not None and self._contains_snapshot(snapshot, tol=eps)

    def is_wire_compatible_with(self, target: "TypedInterfaceObject") -> Tuple[bool, Optional[str]]:
        if not _has_declared_interface(self) or not _has_declared_interface(target):
            return False, "unsupported_extended_interface"
        if len(self.quantities) != len(target.quantities):
            return False, f"arity_mismatch:{len(self.quantities)}!={len(target.quantities)}"
        for q_src, q_dst in zip(self.quantities, target.quantities):
            if not q_src.signatures_match(q_dst):
                if q_src.unit == q_dst.unit and q_src.kind == q_dst.kind:
                    return (
                        False,
                        f"quantity_family_mismatch:{q_src.name}({q_src.canonical_quantity_family})!={q_dst.name}({q_dst.canonical_quantity_family})",
                    )
                return (
                    False,
                    f"unit_or_kind_mismatch:{q_src.name}({q_src.unit},{q_src.kind})!={q_dst.name}({q_dst.unit},{q_dst.kind})",
                )
        return True, None

    def check_domain_subset_of(
        self, target: "TypedInterfaceObject", *, tol: ExactScalar = 0.0
    ) -> Tuple[bool, Optional[str], bool]:
        """Check declared interfaces; extensions cannot inherit a deduction."""
        if not _has_declared_interface(self) or not _has_declared_interface(target):
            return False, "unsupported_extended_interface", False
        wire_ok, wire_err = self.is_wire_compatible_with(target)
        if not wire_ok:
            return False, wire_err, False
        eps = _tolerance(tol)
        for source, dest in zip(self.quantities, target.quantities):
            if source.kind == "discrete_topology":
                included = not dest.allowed_discrete or (
                    bool(source.allowed_discrete)
                    and set(source.allowed_discrete).issubset(dest.allowed_discrete)
                )
            else:
                included = ((dest.lower == -math.inf or source.lower >= dest.lower - eps)
                            and (dest.upper == math.inf or source.upper <= dest.upper + eps))
            if not included:
                if self.invariant_fn is not None:
                    return False, "codomain_exceeds_next_domain:outer_box_inconclusive", False
                return False, f"codomain_exceeds_next_domain:{source.name}", False

        if target.invariant_fn is not None:
            probes = self.sample_admissible_grid(points_per_dim=5)
            if not probes:
                return False, "codomain_exceeds_next_domain:no_admissible_sample", False
            for pt in probes:
                aligned = _rename_state_by_position(pt, self, target)
                if not target.contains(aligned, tol=eps):
                    # This three-tuple reports the sampled rejection, not the
                    # point itself. Exact rationals need no text representation here.
                    return False, "codomain_exceeds_next_domain:target_invariant_violated_at_sample", False
            return True, None, False
        return True, None, self.invariant_fn is None and eps == 0

    def sample_admissible_grid(self, points_per_dim: int = 3) -> List[Dict[str, Any]]:
        """At most 256 admissible sample points. No points is not an emptiness proof."""
        _validate_grid_size(points_per_dim)
        grid: List[Dict[str, Any]] = [{}]
        for q in self.quantities:
            axis = q._axis(points_per_dim)
            size = len(grid) * len(axis)
            indices = range(size) if size <= 256 else [i * (size - 1) // 255 for i in range(256)]
            grid = [{**grid[i // len(axis)], q.name: axis[i % len(axis)]} for i in indices]
        return [pt for pt in grid if self.contains(pt, tol=0)]


def _validate_grid_size(points_per_dim: int) -> None:
    if isinstance(points_per_dim, bool) or not isinstance(points_per_dim, int) or not 1 <= points_per_dim <= 256:
        raise ValueError("points_per_dim must be an integer in [1, 256].")


def _contains_observed(
    interface: TypedInterfaceObject, state: Dict[str, Any], *, tol: ExactScalar = 0,
) -> bool:
    """Reuse the observation; honor a direct extension's membership override."""
    if type(interface) is TypedInterfaceObject:
        return interface._contains_snapshot(state, tol=_tolerance(tol))
    return interface.contains(dict(state), tol=tol)


def _observe_input(interface: TypedInterfaceObject, state: Any) -> Optional[Dict[str, Any]]:
    if type(interface) is TypedInterfaceObject:
        return interface._snapshot_state(state)
    # An extension's public contains method may implement a different domain.
    keys = _explicit_mapping_keys(state)
    return None if keys is None else _read_mapping_once(state, keys)


def _has_supported_image_values(target: TypedInterfaceObject, image: Dict[str, Any]) -> bool:
    """A nonmember is a witness only when each observed value has a valid representation."""
    for wire in target.quantities:
        value = image[wire.name]
        if wire.kind == "discrete_topology":
            if type(value) is not str:
                return False
        else:
            try:
                _q(value)
            except (ValueError, OverflowError):
                return False
    return True


def _rejected_image_details(
    target: TypedInterfaceObject, image: Dict[str, Any],
) -> Dict[str, Any]:
    details: Dict[str, Any] = {"failed_image": _point_record(image)}
    for wire in target.quantities:
        actual = image[wire.name]
        if not wire.contains_value(actual, tol=0):
            details.update(failed_output_wire=wire.name, failed_value=actual)
            if wire.kind != "discrete_topology":
                try:
                    exact_value = _q(actual)
                except (ValueError, OverflowError):
                    details["failed_value_exact"] = None
                else:
                    details["failed_value_exact"] = _fraction_report_text(exact_value)
            break
    return details


def _requested_tolerance_details(
    target: TypedInterfaceObject, image: Optional[Dict[str, Any]], eps: Fraction,
    details: Dict[str, Any], *, comparable: bool,
) -> Dict[str, Any]:
    """A display-only comparison of the same coordinates, never of a predicate."""
    return {
        "requested_tolerance_scope": "coordinate_bounds_only",
        "within_requested_tolerance": (
            comparable and image is not None and eps > 0 and "failed_output_wire" in details
            and all(wire.contains_value(image[wire.name], tol=eps) for wire in target.quantities)
        ),
    }


def _has_declared_quantity(coord: QuantitySpec) -> bool:
    """Recognize the native declaration whose membership rules are audited."""
    return (
        type(coord) is QuantitySpec
        and type(coord.name) is str
        and type(coord.unit) is str
        and type(coord.kind) is str
        and (coord.quantity_family is None or type(coord.quantity_family) is str)
        and type(coord.allowed_discrete) is tuple
        and all(type(label) is str for label in coord.allowed_discrete)
        and (type(coord.lower) is Fraction or (type(coord.lower) is float and coord.lower == -math.inf))
        and (type(coord.upper) is Fraction or (type(coord.upper) is float and coord.upper == math.inf))
    )


def _has_declared_interface(interface: TypedInterfaceObject) -> bool:
    """Do not use a polymorphic declaration to authorize a box proof."""
    return (
        type(interface) is TypedInterfaceObject
        and type(interface.name) is str
        and type(interface.quantities) is tuple
        and all(_has_declared_quantity(coord) for coord in interface.quantities)
    )


def _rename_state_by_position(
    state: Mapping[str, Any],
    src_obj: TypedInterfaceObject,
    dst_obj: TypedInterfaceObject,
) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for q_src, q_dst in zip(src_obj.quantities, dst_obj.quantities):
        out[q_dst.name] = state[q_src.name]
    return out


def _normal_map(
    dom: TypedInterfaceObject, cod: TypedInterfaceObject, spec: Mapping[str, Any],
    *, complete: bool
) -> _Map:
    """Validate and freeze the same explicit affine view used at runtime."""
    if any(type(q.name) is not str for obj in (dom, cod) for q in obj.quantities):
        raise ValueError("Affine wire names must be native strings.")
    inputs = {q.name for q in dom.quantities if q.kind != "discrete_topology"}
    outputs = {q.name for q in cod.quantities if q.kind != "discrete_topology"}
    if complete and (len(dom.quantities) != len(inputs) or len(cod.quantities) != len(outputs)):
        raise ValueError("Exact affine programs require continuous wires.")
    output_keys = _explicit_mapping_keys(spec)
    if output_keys is None or not set(output_keys).issubset(outputs) or (complete and set(output_keys) != outputs):
        raise ValueError("Affine output keys must be native strings and match the continuous codomain.")
    norm: Dict[str, _Form] = {}
    try:
        for key in output_keys:
            bias, coeffs = _indexed_value(spec, key)
            # Freeze each form before reading the next output. A mapping may
            # otherwise reuse and overwrite a returned coefficient buffer.
            input_keys = _explicit_mapping_keys(coeffs)
            if input_keys is None or not set(input_keys).issubset(inputs):
                raise ValueError("Affine input keys must be native strings on continuous domain wires.")
            coefficients = _read_mapping_once(coeffs, input_keys)
            if coefficients is None:
                raise ValueError("Cannot read the declared affine input keys.")
            norm[key] = (_q(bias, "bias"), MappingProxyType({
                wire: _q(value, "coefficient") for wire, value in coefficients.items()
            }))
    except _UnreadableMapping as exc:
        raise ValueError("Cannot read the declared affine output keys.") from exc
    return MappingProxyType(norm)


def _value(form: _Form, point: Mapping[str, Any]) -> Fraction:
    bias, coeffs = form
    return sum((c * _q(point[k], k) for k, c in coeffs.items()), bias)


def _evaluate(program: _Map, point: Mapping[str, Any]) -> Dict[str, Fraction]:
    return {k: _value(form, point) for k, form in program.items()}


@dataclasses.dataclass(frozen=True)
class _Step:
    target: TypedInterfaceObject
    mapping: _Map


@dataclasses.dataclass(frozen=True)
class _RationalProgram:
    """Every prefix is pulled back to the original input box."""

    dom: TypedInterfaceObject
    steps: Tuple[_Step, ...]
    # A *partial* routing: a tensor can have both directly wired and
    # computed outputs. Routing is not inferred from an accidental unit slope.
    routing: Mapping[str, str] = dataclasses.field(default_factory=dict)

    def __post_init__(self) -> None:
        if not self.steps:
            raise ValueError("A rational program requires a terminal map.")
        normalized: List[_Step] = []
        # Ordered lazy reads must not cross a generator boundary that can
        # replace an observed StopIteration before it reaches the reporter.
        for step in self.steps:
            normalized.append(_Step(
                step.target, _normal_map(self.dom, step.target, step.mapping, complete=True),
            ))
        object.__setattr__(self, "steps", tuple(normalized))
        routing_keys = _explicit_mapping_keys(self.routing)
        wiring = None if routing_keys is None else _read_mapping_once(self.routing, routing_keys)
        if wiring is None or any(type(src) is not str for src in wiring.values()):
            raise ValueError("Wiring identifiers must be native strings with an explicit readable mapping.")
        if any(self.terminal.get(dst) != (0, {src: 1}) for dst, src in wiring.items()):
            raise ValueError("Wiring and rational map disagree.")
        object.__setattr__(self, "routing", MappingProxyType(wiring))

    @property
    def terminal(self) -> _Map:
        return self.steps[-1].mapping

    def _step_image(self, index: int, point: Mapping[str, Any]) -> Dict[str, Any]:
        step = self.steps[index]
        if index != len(self.steps) - 1:
            return _evaluate(step.mapping, point)
        return {
            dst: point[self.routing[dst]] if dst in self.routing else _value(form, point)
            for dst, form in step.mapping.items()
        }

    def __call__(self, point: Mapping[str, Any]) -> Dict[str, Any]:
        for index, step in enumerate(self.steps[:-1]):
            if not step.target.contains(self._step_image(index, point), tol=0):
                raise ValueError(f"Exact prefix is outside {step.target.name}.")
        return self._step_image(len(self.steps) - 1, point)


def _extremum(dom: TypedInterfaceObject, form: _Form, *, maximize: bool,
              threshold: Fraction) -> Tuple[Optional[Fraction], Dict[str, Any]]:
    """Return a box extremum (None if unbounded), and an attaining or violating point.

    If a direction is unbounded, move one free coordinate far enough to
    *strictly* violate the specified threshold. The caller must still validate
    the original predicate and evaluate the represented map on this point.
    """
    _, coeffs = form
    point: Dict[str, Any] = {}
    free = None
    for wire in dom.quantities:
        coeff = coeffs.get(wire.name, Fraction(0))
        anchor = wire._axis(1)[0]
        point[wire.name] = anchor
        if not coeff:
            continue
        edge = wire.upper if (coeff > 0) == maximize else wire.lower
        if isinstance(edge, Fraction):
            point[wire.name] = edge
        else:
            free = (wire.name, coeff)
    value = _value(form, point)
    if free is None:
        return value, point
    if (maximize and value <= threshold) or (not maximize and value >= threshold):
        name, coeff = free
        target = threshold + (1 if maximize else -1)
        point[name] += (target - value) / coeff
    return None, point


class _AffineSolverInconclusive(RuntimeError):
    def __init__(self, reason: str, detail: Optional[str] = None, *,
                 stage: Optional[str] = None) -> None:
        super().__init__(reason)
        self.reason = reason
        self.detail = detail
        self.stage = stage

    def stage_fields(self) -> Dict[str, str]:
        return {"solver_stage": self.stage} if self.stage is not None else {}


def _z3_query_call(z3: Any, stage: str, call: Callable[..., Any], *args: Any) -> Any:
    try:
        return call(*args)
    except z3.Z3Exception as exc:
        raise _AffineSolverInconclusive(
            "symbolic_backend_query_failed", type(exc).__name__, stage=stage,
        ) from exc


def _nonempty_z3_premise(z3: Any, constraints: List[Any]) -> Any:
    solver = _z3_query_call(z3, "premise.construct", z3.Solver)
    _z3_query_call(z3, "premise.add", solver.add, *constraints)
    verdict = _z3_query_call(z3, "premise.check", solver.check)
    if verdict == z3.unsat:
        raise _AffineSolverInconclusive("z3_premise_unsatisfiable")
    if verdict != z3.sat:
        detail = _z3_query_call(z3, "premise.reason_unknown", solver.reason_unknown)
        raise _AffineSolverInconclusive("z3_premise_unknown", detail)
    return solver


def _z3_has_counterexample(z3: Any, solver: Any, violation: Any) -> bool:
    _z3_query_call(z3, "implication.push", solver.push)
    decisive = False
    try:
        _z3_query_call(z3, "implication.add", solver.add, violation)
        verdict = _z3_query_call(z3, "implication.check", solver.check)
        if verdict == z3.sat:
            decisive = True
            return True
        if verdict == z3.unsat:
            decisive = True
            return False
        detail = _z3_query_call(z3, "implication.reason_unknown", solver.reason_unknown)
        raise _AffineSolverInconclusive("z3_implication_unknown", detail)
    finally:
        try:
            _z3_query_call(z3, "implication.pop", solver.pop)
        except _AffineSolverInconclusive:
            # A failed cleanup invalidates a prospective decision, but an
            # ordinary cleanup error must not replace a pending exception.
            if decisive:
                raise


def _z3_affine_value(z3: Any, value: Union[Fraction, int]) -> Any:
    text = _fraction_report_text(value)
    if text.startswith(("0x", "-0x")):
        # This valid report encoding is not an SMT-LIB rational numeral.
        # Do not round it, bypass the interpreter limit, or fall back.
        raise _AffineSolverInconclusive("symbolic_exact_encoding_limit")
    try:
        return z3.RealVal(text)
    except _ExactReportLimit:
        raise
    except (ValueError, OverflowError, TypeError, z3.Z3Exception) as exc:
        # Only exact numeral conversion has this status. Do not classify
        # solver construction, query failures, or cancellation as encoding.
        raise _AffineSolverInconclusive("symbolic_exact_encoding_limit", type(exc).__name__) from exc


def _z3_box_check(dom: TypedInterfaceObject, steps: Tuple[_Step, ...]) -> bool:
    """Independent real-arithmetic check, never a substitute for input identity.

    Returns False solely for an absent optional module. A solver failure,
    contradictory premise, or solver/exact disagreement never falls back.
    """
    try:
        import z3
    except ModuleNotFoundError as exc:
        if exc.name != "z3":
            raise
        return False
    variables = {q.name: _z3_query_call(z3, "premise.symbol", z3.Real, f"x_{i}")
                 for i, q in enumerate(dom.quantities)}
    constraints = []
    for q in dom.quantities:
        var = variables[q.name]
        low, high = _z3_affine_value(z3, q.lower), _z3_affine_value(z3, q.upper)
        constraints.extend((_z3_query_call(z3, "premise.bounds", ge, var, low),
                            _z3_query_call(z3, "premise.bounds", le, var, high)))
    solver = _nonempty_z3_premise(z3, constraints)
    for step in steps:
        for q in step.target.quantities:
            bias, coeffs = step.mapping[q.name]
            expr = _z3_affine_value(z3, bias)
            for k, c in coeffs.items():
                coefficient, variable = _z3_affine_value(z3, c), variables[k]
                term = _z3_query_call(z3, "implication.expression", mul, coefficient, variable)
                expr = _z3_query_call(z3, "implication.expression", add, expr, term)
            low, high = _z3_affine_value(z3, q.lower), _z3_affine_value(z3, q.upper)
            below = _z3_query_call(z3, "implication.violation", lt, expr, low)
            above = _z3_query_call(z3, "implication.violation", gt, expr, high)
            violation = _z3_query_call(z3, "implication.violation", z3.Or, below, above)
            if _z3_has_counterexample(z3, solver, violation):
                raise _AffineSolverInconclusive("symbolic_backend_disagreement")
    return True


def _check_symbolic(dom: TypedInterfaceObject, steps: Tuple[_Step, ...]) -> Dict[str, Any]:
    try:
        checked = _z3_box_check(dom, steps)
    except _AffineSolverInconclusive as exc:
        return dict(reason=exc.reason, solver_reason=exc.detail,
                    proof_scope="no_symbolic_conclusion", solver_backend="z3_smt_affine_check",
                    **exc.stage_fields())
    return dict(affine_z3_checked=checked, affine_numeric_bounds_checked=True,
                solver_backend="z3_smt_affine_check" if checked else "exact_rational_affine_check")


def _nonaffirmative(
    reason: str, *, completed: bool, verdict: str, **detail: Any,
) -> Dict[str, Any]:
    return _status(completed, verdict=verdict, verified=False, admissible=False, commutes=False,
                   bounded_affine_domain_verified=False, bounded_affine_commutativity_verified=False,
                   reason=reason, **{"proof_scope": "no_symbolic_conclusion",
                                    "path_domains_verified": False,
                                    "equality_verified": False,
                                    "proof_target": "none",
                                    "omitted_nonlinear_constraints": True,
                                    "affine_z3_checked": False,
                                    "affine_numeric_bounds_checked": False,
                                    **detail})


def _failure(reason: str, **detail: Any) -> Dict[str, Any]:
    return _nonaffirmative(reason, completed=False, verdict="inconclusive", **detail)


def _inconclusive(reason: str, **detail: Any) -> Dict[str, Any]:
    return _nonaffirmative(reason, completed=True, verdict="inconclusive", **detail)


def _refutation(reason: str, **detail: Any) -> Dict[str, Any]:
    return _nonaffirmative(reason, completed=True, verdict="refuted", **detail)


class _ObservedEvaluationError(RuntimeError):
    def __init__(self, report: Dict[str, Any]) -> None:
        super().__init__(report["reason"])
        self.report = report


def _error_message(exc: Exception) -> str:
    try:
        return str(exc)[:2048]
    except CancelledError:
        raise
    except Exception:
        return "Exception text unavailable."


def _observe_report(
    observe: Callable[[], Any], stage: str, *,
    callback_reason: str = "evaluation_failed", **detail: Any,
) -> Any:
    """Report failures originating in an actual user observation, not arbitrary internals."""
    trace = _ObservationTrace()
    token = _observation.set(trace)
    try:
        return observe()
    except _InvalidPredicateResult as exc:
        raise _ObservedEvaluationError(_failure(
            "invalid_predicate_result", observation_stage=stage, error=_error_message(exc), **detail,
        )) from exc
    except (_ExactReportLimit, CancelledError):
        raise
    except Exception as exc:
        if trace.error is not exc:
            raise
        if trace.report is not None:
            raise _ObservedEvaluationError({
                **trace.report, "enclosing_observation_stage": stage,
            }) from exc
        reason = "predicate_evaluation_failed" if trace.kind == "predicate" else callback_reason
        fields = {"observation_stage": stage, "error": _error_message(exc),
                  "error_type": type(exc).__name__, **detail}
        if trace.point is not None:
            fields.setdefault("failed_sample", trace.point)
        raise _ObservedEvaluationError(_failure(reason, **fields)) from exc
    finally:
        _observation.reset(token)


def _report_observation_failure(
    check: Callable[..., Dict[str, Any]],
) -> Callable[..., Dict[str, Any]]:
    """Report observed failures without swallowing unrelated exceptions or control flow."""
    @wraps(check)
    def guarded(*args: Any, **kwargs: Any) -> Dict[str, Any]:
        try:
            return check(*args, **kwargs)
        except _ObservedEvaluationError as exc:
            return exc.report
        except _InvalidPredicateResult as exc:
            return _failure("invalid_predicate_result", error=_error_message(exc))
        except _ExactReportLimit as exc:
            return _failure("exact_report_representation_limit", error=_error_message(exc))

    return guarded


class CategoricalLawMorphism:
    """A callback or an immutable rational affine execution plan.

    A supplied affine_bounds is a sample-generation hint, never proof of a
    callback. The bound constructors generate their actual executable program
    from immutable exact coefficients, not from a separate claim of fidelity.
    """
    def __init__(
        self,
        name: str,
        dom: TypedInterfaceObject,
        cod: TypedInterfaceObject,
        forward_fn: Callable[[Mapping[str, Any]], Mapping[str, Any]],
        *,
        affine_bounds: Optional[Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]]] = None,
        output_bounds_override: Optional[Mapping[str, Tuple[float, float]]] = None,
        provenance: str = "derived",
        atomic_laws: Optional[Tuple[str, ...]] = None,
        _affine_step_obligations: Optional[Tuple[Tuple[TypedInterfaceObject, Mapping[str, Any], TypedInterfaceObject], ...]] = None,
    ) -> None:
        if output_bounds_override is not None:
            raise ValueError("Output bounds belong to the codomain; overrides are unsupported.")
        if not callable(forward_fn):
            raise TypeError("A morphism requires a callable.")
        self.name = str(name)
        self.dom = dom
        self.cod = cod
        self.forward_fn = forward_fn
        self.provenance = str(provenance)
        self.atomic_laws = tuple(atomic_laws) if atomic_laws is not None else (self.name,)
        self.affine_bounds = (_normal_map(dom, cod, affine_bounds, complete=False)
                              if affine_bounds is not None else None)
        hints = []
        for step_dom, step_map, step_cod in (_affine_step_obligations or ()):
            if step_dom is not dom:
                raise ValueError("A declared affine prefix must start in the original domain.")
            hints.append(_Step(step_cod, _normal_map(dom, step_cod, step_map, complete=False)))
        if self.affine_bounds:
            hints.append(_Step(cod, self.affine_bounds))
        self._hints = tuple(hints)

    @property
    def domain(self) -> TypedInterfaceObject:
        return self.dom

    @property
    def _program(self) -> Optional[_RationalProgram]:
        fn = self.forward_fn
        if type(fn) is _RationalProgram and fn.dom is self.dom and fn.steps[-1].target is self.cod:
            return fn
        return None

    @classmethod
    def from_exact_affine(
        cls, name: str, dom: TypedInterfaceObject, cod: TypedInterfaceObject,
        affine_spec: Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]],
        *, provenance: str = "bound_exact_rational_affine",
        atomic_laws: Optional[Tuple[str, ...]] = None,
    ) -> "CategoricalLawMorphism":
        program = _RationalProgram(dom, (_Step(cod, affine_spec),))
        return cls(name, dom, cod, program, affine_bounds=program.terminal,
                   provenance=provenance, atomic_laws=atomic_laws)

    def has_full_bound_exact_affine_coverage(self) -> bool:
        if _path_contract_issue(self) is not None:
            return False
        program = self._program
        return bool(program is not None and self.dom.has_bounded_continuous_box_only()
                    and all(step.target.has_bounded_continuous_box_only() for step in program.steps))

    def _observe_image(self, state: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        return self.cod._snapshot_state(_call_observed(self.forward_fn, "callback", state))

    def __call__(self, state: Mapping[str, Any]) -> Dict[str, Any]:
        point = _observe_input(self.dom, state)
        if point is None or not _contains_observed(self.dom, point):
            raise ValueError(f"Input state violates the domain of {self.dom.name}.")
        image = self._observe_image(point)
        if image is None or not _contains_observed(self.cod, image):
            raise ValueError(f"Image of {self.name} violates the domain of {self.cod.name}.")
        return image

    def __rshift__(self, other: "CategoricalLawMorphism") -> "CategoricalLawMorphism":
        return compose_sequential(self, other)

    def __matmul__(self, other: "CategoricalLawMorphism") -> "CategoricalLawMorphism":
        return compose_parallel_tensor(self, other)

    def _program_violation(
        self, program: _RationalProgram, point: Dict[str, Any], *,
        grid_points: Optional[int] = None, requested_tol: Fraction = Fraction(0),
    ) -> Optional[Dict[str, Any]]:
        """Check actual prefix images in order on an already admitted input."""
        sampled = grid_points is not None
        prior_points = grid_points - 1 if grid_points is not None else 0
        for index, step in enumerate(program.steps):
            # Each form is already pulled back to this same original point.
            # The terminal step preserves native scalars for structural wires.
            image = program._step_image(index, point)
            fields = {"failed_sample": _point_record(point), "checked_grid_points": prior_points,
                      "failed_prefix_index": index + 1, "failed_codomain": step.target.name}
            if _observe_report(lambda: _contains_observed(step.target, image),
                               "grid_codomain" if sampled else "candidate_codomain", **fields):
                continue
            comparable = _has_supported_image_values(step.target, image)
            details = _rejected_image_details(step.target, image)
            if not comparable:
                return _failure("invalid_sample_image" if sampled else "invalid_callback_image",
                                **fields, **details)
            if sampled:
                fields.update(checked_grid_points=grid_points, tested_tolerance_exact="0",
                              proof_scope="finite_grid_check", proof_target="finite_grid")
                details.update(_requested_tolerance_details(
                    step.target, image, requested_tol, details, comparable=True,
                ))
            else:
                fields.update(proof_scope="original_domain_witness")
            return _refutation("verified_image_violation", counterexample=_point_record(point),
                               **fields, **details)
        return None

    def _violation_at(self, point: Dict[str, Any]) -> Optional[Dict[str, Any]]:
        """Only report counterexamples checked in the original, unrelaxed model."""
        fields = {"failed_sample": _point_record(point), "checked_grid_points": 0}
        if not _observe_report(lambda: self.dom.contains(point, tol=0), "candidate_domain", **fields):
            return None
        program = self._program
        if program is not None:
            return self._program_violation(program, point)

        image = _observe_report(lambda: self._observe_image(dict(point)), "candidate_callback",
                                callback_reason="callback_evaluation_failed", **fields)
        if image is None:
            return _failure("invalid_callback_image", **fields)
        if _observe_report(lambda: _contains_observed(self.cod, image), "candidate_codomain", **fields):
            return None
        details = _rejected_image_details(self.cod, image)
        if not _has_supported_image_values(self.cod, image):
            return _failure("invalid_callback_image", **fields, **details)
        return _refutation("verified_image_violation", counterexample=_point_record(point),
                           proof_scope="original_domain_witness", failed_codomain=self.cod.name,
                           failed_prefix_index=1, checked_grid_points=0, **details)

    @_report_observation_failure
    def verify_domain_admissibility(
        self, *, grid_points_per_dim: int = 5, tol: ExactScalar = 1e-7,
    ) -> Dict[str, Any]:
        """Validate all represented prefix boxes, and sample original constraints.

        A failed relaxed inequality can reject a point only if the original
        preconditions and its actual violation were both demonstrated.
        """
        _validate_grid_size(grid_points_per_dim)
        issue = _path_contract_issue(self)
        if issue is not None:
            return _failure(issue)
        eps = _tolerance(tol)
        program = self._program
        exact = CategoricalLawMorphism.has_full_bound_exact_affine_coverage(self)
        relaxed_miss = False
        steps = program.steps if program is not None else self._hints
        for index, step in enumerate(steps, start=1):
            for wire in step.target.quantities:
                if wire.name not in step.mapping:
                    continue
                form = step.mapping[wire.name]
                for maximize, bound in ((False, wire.lower), (True, wire.upper)):
                    if not isinstance(bound, Fraction):
                        continue
                    extreme, point = _extremum(self.dom, form, maximize=maximize, threshold=bound)
                    if extreme is not None and (extreme <= bound if maximize else extreme >= bound):
                        continue
                    result = self._violation_at(point)
                    if result is not None:
                        result["bound_scope"] = ("represented_affine_box" if program is not None
                                                 else "declared_hint_only")
                        result["candidate_bound"] = {
                            "prefix_index": index, "target": step.target.name,
                            "output_wire": wire.name, "direction": "max" if maximize else "min",
                            "value_exact": _fraction_report_text(extreme) if extreme is not None else None,
                            "unbounded": extreme is None,
                        }
                        # Retain legacy magnitude fields only for the same
                        # output coordinate; an outer extremum may expose an
                        # earlier failure on a completely different wire.
                        same_output = (
                            result.get("failed_output_wire") == wire.name
                            and ((program is not None and result.get("failed_prefix_index") == index)
                                 or (program is None and step.target is self.cod))
                        )
                        if extreme is not None and same_output:
                            key = "max_image_bound" if maximize else "min_image_bound"
                            result[key] = _render(extreme)
                            result[key + "_exact"] = _fraction_report_text(extreme)
                        return result
                    if program is not None:
                        relaxed_miss = True

        audit: Dict[str, Any] = {
            "affine_z3_checked": False, "affine_numeric_bounds_checked": False,
            "solver_backend": "finite_grid_audit",
        }
        if exact and program is not None:
            if relaxed_miss:
                return _failure("unconfirmed_affine_witness")
            audit = _check_symbolic(self.dom, program.steps)
            if "reason" in audit:
                return _failure(**audit)

        samples = _observe_report(lambda: self.dom.sample_admissible_grid(grid_points_per_dim),
                                  "grid_domain", checked_grid_points=0)
        if not samples:
            return _inconclusive("no_admissible_sample", checked_grid_points=0)
        for visited, pt in enumerate(samples, start=1):
            if program is not None:
                result = self._program_violation(program, pt, grid_points=visited, requested_tol=eps)
                if result is not None:
                    return result
                continue

            fields = {"failed_sample": _point_record(pt), "checked_grid_points": visited - 1}
            image = _observe_report(lambda: self._observe_image(dict(pt)), "grid_callback", **fields)
            if image is None or not _observe_report(
                lambda: _contains_observed(self.cod, image), "grid_codomain", **fields,
            ):
                details = {} if image is None else _rejected_image_details(self.cod, image)
                comparable = image is not None and _has_supported_image_values(self.cod, image)
                details.update(_requested_tolerance_details(self.cod, image, eps, details, comparable=comparable))
                report = _refutation if comparable else _failure
                return report("invalid_sample_image", failed_sample=_point_record(pt),
                              proof_scope="finite_grid_check", tested_tolerance_exact="0",
                              checked_grid_points=visited if comparable else visited - 1, **details)
        if relaxed_miss:
            return _inconclusive("relaxation_inconclusive", checked_grid_points=len(samples),
                                 proof_scope="no_symbolic_conclusion", sample_checks_passed=True)
        return _status(
            True, verdict="verified", verified=True, admissible=True, morphism=self.name,
            bounded_affine_domain_verified=exact,
            proof_scope="bounded_exact_affine_domain_check" if exact else "finite_grid_check",
            proof_target="represented_rational_affine_model" if exact else "finite_grid",
            omitted_nonlinear_constraints=not exact, checked_grid_points=len(samples),
            exact_prefixes_checked=len(steps) if exact else 0,
            tested_tolerance=0, tested_tolerance_exact="0", requested_tolerance_exact=_fraction_report_text(eps),
            atomic_laws=list(self.atomic_laws), **audit,
        )


def _path_contract_issue(path: CategoricalLawMorphism) -> Optional[str]:
    """Recognize the declared executable and all its declared interface steps.

    Subclass methods, including claimed eligibility, do not establish their
    own authority for reasoning or for a structural rewrite.
    """
    if type(path) is not CategoricalLawMorphism:
        return "unsupported_extended_morphism"
    if not _has_declared_interface(path.dom) or not _has_declared_interface(path.cod):
        return "unsupported_extended_interface"
    program = path._program
    steps = program.steps if program is not None else path._hints
    if any(not _has_declared_interface(step.target) for step in steps):
        return "unsupported_extended_interface"
    return None


def _require_declared_paths(*paths: CategoricalLawMorphism) -> None:
    for path in paths:
        issue = _path_contract_issue(path)
        if issue is not None:
            raise TypeError(f"{issue}: structure requires the declared interface and execution semantics.")


def _rational_path(name: str, dom: TypedInterfaceObject, steps: Tuple[_Step, ...],
                   provenance: str, laws: Tuple[str, ...],
                   routing: Optional[Mapping[str, str]] = None) -> CategoricalLawMorphism:
    program = _RationalProgram(dom, steps, routing if routing is not None else {})
    return CategoricalLawMorphism(name, dom, steps[-1].target, program,
                                  affine_bounds=program.terminal, provenance=provenance, atomic_laws=laws)


def identity_morphism(obj: TypedInterfaceObject) -> CategoricalLawMorphism:
    return _wire_map(f"id[{obj.name}]", obj, obj, {q.name: q.name for q in obj.quantities})


def _substitute(first: _Map, following: _Map) -> Dict[str, _Form]:
    """Compose two normalized affine maps in the rational model."""
    result = {}
    for name, (bias, coeffs) in following.items():
        outer_bias = bias
        outer_coeffs: Dict[str, Fraction] = {}
        for wire, coeff in coeffs.items():
            first_bias, first_coeffs = first[wire]
            outer_bias += coeff * first_bias
            for key, factor in first_coeffs.items():
                outer_coeffs[key] = outer_coeffs.get(key, Fraction(0)) + coeff * factor
        result[name] = (outer_bias, outer_coeffs)
    return result


def compose_sequential(
    f: CategoricalLawMorphism, g: CategoricalLawMorphism, *,
    verify_admissibility: bool = True, inclusion_tol: ExactScalar = 0.0,
) -> CategoricalLawMorphism:
    """Compose by position, not name. Validate the join even with verification deferred."""
    _require_declared_paths(f, g)
    wire_ok, err = f.cod.is_wire_compatible_with(g.dom)
    if not wire_ok:
        raise TypeError(f"Cannot compose {g.name} o {f.name}: {err}")
    # A tolerant numerical comparison cannot relax the domain of g.
    _tolerance(inclusion_tol)
    ok, err, deductive = f.cod.check_domain_subset_of(g.dom, tol=0)
    if not ok:
        raise ValueError(f"Cannot establish the interface inclusion: {err}")
    if verify_admissibility:
        for path in (f, g):
            check = path.verify_domain_admissibility()
            if not check["admissible"]:
                reason = check.get("reason", "no_admissibility_conclusion")
                trace = _observation.get()
                try:
                    description = reason if trace is not None else str(check)
                except ValueError:
                    description = reason
                error = ValueError(f"Cannot establish admissibility of {path.name}: {description}")
                if (trace is not None and check["execution_status"] == "execution_failed"
                        and ("observation_stage" in check or reason in {
                            "exact_report_representation_limit", "symbolic_exact_encoding_limit",
                            "symbolic_backend_query_failed",
                            "z3_premise_unknown", "z3_implication_unknown",
                        })):
                    trace.error, trace.report = error, check
                raise error

    name = f"({g.name} o {f.name})"
    provenance = f"{f.provenance} -> {g.provenance}"
    laws = f.atomic_laws + g.atomic_laws
    left, right = f._program, g._program
    if left is not None and right is not None and deductive:
        junction = {dst.name: left.terminal[src.name]
                    for src, dst in zip(f.cod.quantities, g.dom.quantities)}
        steps = left.steps + (_Step(g.dom, junction),) + tuple(
            _Step(step.target, _substitute(junction, step.mapping)) for step in right.steps
        )
        sources = {dst.name: left.routing[src.name]
                   for src, dst in zip(f.cod.quantities, g.dom.quantities)
                   if src.name in left.routing}
        routing = {dst: sources[src] for dst, src in right.routing.items() if src in sources}
        return _rational_path(name, f.dom, steps, provenance, laws, routing)

    def forward(state: Mapping[str, Any]) -> Dict[str, Any]:
        image = f(state)
        return g(_rename_state_by_position(image, f.cod, g.dom))

    return CategoricalLawMorphism(name, f.dom, g.cod, forward, provenance=provenance, atomic_laws=laws)


def tensor_interface_objects(
    obj_a: TypedInterfaceObject,
    obj_b: TypedInterfaceObject,
    *,
    prefix_a: str = "L",
    prefix_b: str = "R",
) -> TypedInterfaceObject:
    """
    Monoidal product `(X_1 (x) X_2, D_{X_1} x D_{X_2})` with disjoint wire namespaces,
    preserving component canonical semantic families and conjointly verifying `invariant_fn`.
    Distinct custom prefixes may still flatten to a shared wire name; such
    a collision is rejected without constructing either renamed factor.
    """
    if not _has_declared_interface(obj_a) or not _has_declared_interface(obj_b):
        raise TypeError("unsupported_extended_interface: cannot omit component membership in a tensor.")
    if type(prefix_a) is not str or type(prefix_b) is not str:
        raise ValueError("Tensor prefixes must be native strings.")
    if prefix_a == prefix_b:
        raise ValueError(f"Tensor prefixes must be distinct, got {prefix_a!r} == {prefix_b!r}.")
    left_names = {f"{prefix_a}.{q.name}" for q in obj_a.quantities}
    right_names = {f"{prefix_b}.{q.name}" for q in obj_b.quantities}
    collisions = left_names & right_names
    if collisions:
        names = ", ".join(repr(name) for name in sorted(collisions))
        raise ValueError(f"Tensor wire name collision across factors: {names}.")
    qs: List[QuantitySpec] = []
    for q in obj_a.quantities:
        qs.append(
            dataclasses.replace(
                q,
                name=f"{prefix_a}.{q.name}",
                quantity_family=q.canonical_quantity_family,
            )
        )
    for q in obj_b.quantities:
        qs.append(
            dataclasses.replace(
                q,
                name=f"{prefix_b}.{q.name}",
                quantity_family=q.canonical_quantity_family,
            )
        )

    inv_prod: Optional[Callable[[Mapping[str, Any]], bool]] = None
    if obj_a.invariant_fn is not None or obj_b.invariant_fn is not None:
        inv_a = obj_a.invariant_fn
        inv_b = obj_b.invariant_fn
        qs_a = obj_a.quantities
        qs_b = obj_b.quantities

        def _combined_invariant(state: Mapping[str, Any]) -> bool:
            # Validate each component decision before conjunction. A False
            # from one factor must not hide an invalid result in the other.
            a_holds = b_holds = True
            if inv_a is not None:
                sub_a = {q.name: state[f"{prefix_a}.{q.name}"] for q in qs_a if f"{prefix_a}.{q.name}" in state}
                if len(sub_a) != len(qs_a):
                    return False
                a_holds = _predicate_holds(inv_a, sub_a)
            if inv_b is not None:
                sub_b = {q.name: state[f"{prefix_b}.{q.name}"] for q in qs_b if f"{prefix_b}.{q.name}" in state}
                if len(sub_b) != len(qs_b):
                    return False
                b_holds = _predicate_holds(inv_b, sub_b)
            return a_holds and b_holds

        inv_prod = _combined_invariant

    return TypedInterfaceObject(
        name=f"({obj_a.name} (x) {obj_b.name})",
        quantities=tuple(qs),
        invariant_fn=inv_prod,
    )


def _prefix_map(mapping: _Map, prefix: str) -> Dict[str, _Form]:
    # The affine normalizer admitted only native string identifiers.
    return {prefix + "." + key: (bias, {prefix + "." + wire: c for wire, c in coeffs.items()})
            for key, (bias, coeffs) in mapping.items()}


def compose_parallel_tensor(
    f: CategoricalLawMorphism, g: CategoricalLawMorphism,
) -> CategoricalLawMorphism:
    """Keep every factor prefix, even if multiple prefixes share their target."""
    _require_declared_paths(f, g)
    dom = tensor_interface_objects(f.dom, g.dom)
    cod = tensor_interface_objects(f.cod, g.cod)
    name = f"({f.name} (x) {g.name})"
    provenance = f"({f.provenance} || {g.provenance})"
    laws = f.atomic_laws + g.atomic_laws
    left, right = f._program, g._program
    if (left is not None and right is not None
            and all(step.target.invariant_fn is None for step in left.steps + right.steps)):
        steps = []
        for prefix, program in (("L", left), ("R", right)):
            for step in program.steps:
                target = TypedInterfaceObject(
                    f"{prefix}[{step.target.name}]",
                    tuple(dataclasses.replace(q, name=f"{prefix}.{q.name}",
                                              quantity_family=q.canonical_quantity_family)
                          for q in step.target.quantities),
                )
                steps.append(_Step(target, _prefix_map(step.mapping, prefix)))
        steps.append(_Step(cod, {**_prefix_map(left.terminal, "L"), **_prefix_map(right.terminal, "R")}))
        routing = {f"{prefix}.{dst}": f"{prefix}.{src}"
                   for prefix, wires in (("L", left.routing), ("R", right.routing))
                   for dst, src in wires.items()}
        return _rational_path(name, dom, tuple(steps), provenance, laws, routing)

    def forward(state: Mapping[str, Any]) -> Dict[str, Any]:
        # Each public call owns its result before the other factor runs.
        a = f({q.name: state[f"L.{q.name}"] for q in f.dom.quantities})
        b = g({q.name: state[f"R.{q.name}"] for q in g.dom.quantities})
        return {**{f"L.{k}": v for k, v in a.items()}, **{f"R.{k}": v for k, v in b.items()}}

    return CategoricalLawMorphism(name, dom, cod, forward, provenance=provenance, atomic_laws=laws)


def copy_diagonal_morphism(obj: TypedInterfaceObject) -> CategoricalLawMorphism:
    cod = tensor_interface_objects(obj, obj)
    wires = {f"{side}.{q.name}": q.name for side in ("L", "R") for q in obj.quantities}
    return _wire_map(f"Delta[{obj.name}]", obj, cod, wires)


def project_morphism(
    obj_left: TypedInterfaceObject, obj_right: TypedInterfaceObject, *, keep: str = "left",
) -> CategoricalLawMorphism:
    if keep not in ("left", "right"):
        raise ValueError("keep must be 'left' or 'right'.")
    dom = tensor_interface_objects(obj_left, obj_right)
    target, prefix = (obj_left, "L") if keep == "left" else (obj_right, "R")
    wires = {q.name: f"{prefix}.{q.name}" for q in target.quantities}
    return _wire_map(f"pi[{keep},{dom.name}]", dom, target, wires)


def _wire_map(name: str, dom: TypedInterfaceObject, cod: TypedInterfaceObject,
              wires: Mapping[str, str]) -> CategoricalLawMorphism:
    if (not _has_declared_interface(dom) or not _has_declared_interface(cod)
            or dom.invariant_fn is not None or cod.invariant_fn is not None
            or any(q.kind == "discrete_topology" for q in dom.quantities + cod.quantities)):
        return CategoricalLawMorphism(name, dom, cod,
                                      lambda s: {out: s[inp] for out, inp in wires.items()}, atomic_laws=())
    step = _Step(cod, {out: (0, {inp: 1}) for out, inp in wires.items()})
    return _rational_path(name, dom, (step,), "structural_wiring", (), wires)


def _difference_map(a: CategoricalLawMorphism, b: CategoricalLawMorphism) -> _Map:
    left, right = a._program, b._program
    if left is None or right is None:
        raise ValueError("An exact path difference requires two bound programs.")
    rename = {qb.name: qa.name for qa, qb in zip(a.dom.quantities, b.dom.quantities)}
    result = {}
    for qa, qb in zip(a.cod.quantities, b.cod.quantities):
        bias_a, ca = left.terminal[qa.name]
        bias_b, cb = right.terminal[qb.name]
        coeffs = dict(ca)
        for key, coefficient in cb.items():
            aligned = rename[key]
            coeffs[aligned] = coeffs.get(aligned, Fraction(0)) - coefficient
        result[qa.name] = bias_a - bias_b, coeffs
    return result


@_report_observation_failure
def verify_diagram_commutativity(
    path_a: CategoricalLawMorphism, path_b: CategoricalLawMorphism, *,
    tol: ExactScalar = 1e-5, grid_points_per_dim: int = 5,
) -> Dict[str, Any]:
    """Test terminal output discrepancy only, never path admissibility.

    The exact check requires a common, non-empty represented input box.
    At positive tolerance this is an error bound, not equality.
    """
    _validate_grid_size(grid_points_per_dim)
    for path in (path_a, path_b):
        issue = _path_contract_issue(path)
        if issue is not None:
            return _failure(issue)
    eps = _tolerance(tol)
    for a, b in ((path_a.dom, path_b.dom), (path_a.cod, path_b.cod)):
        compatible, reason = a.is_wire_compatible_with(b)
        if not compatible:
            return _failure(f"boundary_signature_mismatch:{reason}")
    exact = (CategoricalLawMorphism.has_full_bound_exact_affine_coverage(path_a)
             and CategoricalLawMorphism.has_full_bound_exact_affine_coverage(path_b)
             and all(q1.lower == q2.lower and q1.upper == q2.upper
                     for q1, q2 in zip(path_a.dom.quantities, path_b.dom.quantities)))
    if exact:
        worst = Fraction(0)
        delta = _difference_map(path_a, path_b)
        targets = TypedInterfaceObject("output differences", tuple(
            QuantitySpec(q.name, q.unit, -eps, eps) for q in path_a.cod.quantities
        ))
        for name, form in delta.items():
            for maximize, bound in ((False, -eps), (True, eps)):
                value, point = _extremum(path_a.dom, form, maximize=maximize, threshold=bound)
                if value is None:
                    return _failure("unexpected_unbounded_difference")
                worst = max(worst, abs(value))
                if abs(value) > eps:
                    aligned = _rename_state_by_position(point, path_a.dom, path_b.dom)
                    if not path_a.dom.contains(point, tol=0) or not path_b.dom.contains(aligned, tol=0):
                        return _failure("unconfirmed_difference_witness")
                    # Map-level witness only: no assertion about intermediate domains.
                    return _refutation("exact_rational_difference_exceeds_tolerance",
                                       counterexample=_point_record(point), failed_output_wire=name,
                                       discrepancy_exact=_fraction_report_text(abs(value)),
                                       tested_tolerance_exact=_fraction_report_text(eps),
                                       proof_scope="represented_terminal_difference",
                                       path_domains_verified=False, checked_grid_points=0)
        audit = _check_symbolic(path_a.dom, (_Step(targets, delta),))
        if "reason" in audit:
            return _failure(checked_grid_points=0, **audit)
        # This is a result about represented terminal forms, not execution
        # through their prefixes. A grid run would check a different claim.
        return _status(
            True, verdict="verified", commutes=True, path_domains_verified=False,
            bounded_affine_commutativity_verified=True,
            proof_scope="bounded_exact_affine_difference_check",
            proof_target="represented_rational_affine_model",
            equality_verified=worst == 0,
            tested_tolerance=_render(eps), tested_tolerance_exact=_fraction_report_text(eps),
            omitted_nonlinear_constraints=False,
            max_discrepancy=_render(worst), max_discrepancy_exact=_fraction_report_text(worst),
            checked_grid_points=0, **audit,
        )

    samples = _observe_report(lambda: path_a.dom.sample_admissible_grid(grid_points_per_dim),
                              "terminal_left_domain_grid", failed_path="left", checked_grid_points=0)
    if not samples:
        return _inconclusive("no_admissible_sample", checked_grid_points=0)
    sampled_max = Fraction(0)
    for visited, point in enumerate(samples, start=1):
        aligned = _rename_state_by_position(point, path_a.dom, path_b.dom)
        fields = {"failed_sample": _point_record(point), "checked_grid_points": visited - 1}
        if not _observe_report(lambda: path_b.dom.contains(aligned, tol=0),
                               "terminal_right_domain", failed_path="right", **fields):
            return _failure("domain_mismatch_on_sample", sample=_point_record(point),
                            checked_grid_points=visited - 1)
        out_a = _observe_report(lambda: path_a._observe_image(dict(point)),
                                "terminal_callback", failed_path="left", **fields)
        if out_a is None:
            return _failure("invalid_terminal_shape", failed_path="left", **fields)
        out_b = _observe_report(lambda: path_b._observe_image(dict(aligned)),
                                "terminal_callback", failed_path="right", **fields)
        if out_b is None:
            return _failure("invalid_terminal_shape", failed_path="right", **fields)
        # Validate the entire observed pair before reporting a discrepancy.
        # No terminal or intermediate membership claim follows from this.
        differences: List[Optional[Tuple[Fraction, Fraction, Fraction]]] = []
        wires = tuple(zip(path_a.cod.quantities, path_b.cod.quantities))
        for qa, qb in wires:
            x, y = out_a[qa.name], out_b[qb.name]
            if qa.kind == "discrete_topology":
                if type(x) is not str or type(y) is not str:
                    return _failure("discrete_mismatch", sample=_point_record(point),
                                    checked_grid_points=visited - 1)
                differences.append(None)
            else:
                try:
                    qx, qy = _q(x), _q(y)
                except (ValueError, ArithmeticError, TypeError, KeyError) as exc:
                    return _failure("evaluation_failed", error=_error_message(exc), **fields)
                differences.append((qx, qy, abs(qx - qy)))
        for (qa, qb), numeric in zip(wires, differences):
            x, y = out_a[qa.name], out_b[qb.name]
            if numeric is None and x == y:
                continue
            if numeric is not None and numeric[2] <= eps:
                sampled_max = max(sampled_max, numeric[2])
                continue
            evidence = {
                "sample": _point_record(point), "proof_scope": "finite_grid_check",
                "proof_target": "finite_grid",
                "failed_output_wire": qa.name, "right_output_wire": qb.name,
                "left_image": out_a, "right_image": out_b,
                "left_observed_value": x, "right_observed_value": y,
                "tested_tolerance_exact": _fraction_report_text(eps), "checked_grid_points": visited,
            }
            if numeric is None:
                return _refutation("discrete_mismatch", **evidence)
            qx, qy, difference = numeric
            return _refutation("numeric_discrepancy_exceeds_tolerance", **evidence,
                               left_observed_value_exact=_fraction_report_text(qx),
                               right_observed_value_exact=_fraction_report_text(qy),
                               discrepancy_exact=_fraction_report_text(difference))

    maximum_exact = _fraction_report_text(sampled_max)
    return _status(
        True, verdict="verified", commutes=True, path_domains_verified=False,
        bounded_affine_commutativity_verified=False, proof_scope="finite_grid_check",
        proof_target="finite_grid", equality_verified=False,
        tested_tolerance=_render(eps), tested_tolerance_exact=_fraction_report_text(eps),
        omitted_nonlinear_constraints=True,
        max_discrepancy=_render(sampled_max), max_discrepancy_exact=maximum_exact,
        sampled_max_discrepancy_exact=maximum_exact, checked_grid_points=len(samples),
        solver_backend="finite_grid_commutativity_audit",
        affine_numeric_bounds_checked=False, affine_z3_checked=False,
    )


def verify_associativity_and_identity(
    f: CategoricalLawMorphism, g: CategoricalLawMorphism, h: CategoricalLawMorphism, *,
    tol: ExactScalar = 1e-6,
) -> Dict[str, Any]:
    """Compare three concrete diagrams; not a proof over a category of all paths."""
    for path in (f, g, h):
        issue = _path_contract_issue(path)
        if issue is not None:
            return _failure(issue, category_axioms_verified=False,
                            instance_checks_passed=False, instance_equalities_verified=False)
    comparisons = (
        ("associativity", lambda: ((f >> g) >> h, f >> (g >> h))),
        ("left_identity", lambda: (identity_morphism(f.dom) >> f, f)),
        ("right_identity", lambda: (f >> identity_morphism(f.cod), f)),
    )
    cases: Dict[str, Any] = {}
    formation_error: Optional[str] = None
    for label, form in comparisons:
        try:
            left, right = _observe_report(form, "comparison_formation")
            _tolerance(tol)
        except _ObservedEvaluationError as exc:
            cases[label] = exc.report
        except _ExactReportLimit as exc:
            cases[label] = _failure("exact_report_representation_limit", error=_error_message(exc))
        except (ValueError, ArithmeticError, TypeError, KeyError) as exc:
            error = _error_message(exc)
            cases[label] = _failure("cannot_form_comparison", error=error)
            if formation_error is None:
                formation_error = error
        else:
            cases[label] = verify_diagram_commutativity(left, right, tol=tol)
    if formation_error is not None:
        return _failure("cannot_form_comparison", error=formation_error, category_axioms_verified=False,
                        instance_checks_passed=False, instance_equalities_verified=False, **cases)

    completed = all(item["execution_status"] == "computation_completed" for item in cases.values())
    passed = completed and all(item["verdict"] == "verified" and item["commutes"]
                               for item in cases.values())
    equality = passed and all(item.get("equality_verified", False) for item in cases.values())
    if completed and any(item["verdict"] == "refuted" for item in cases.values()):
        verdict = "refuted"
    else:
        verdict = "verified" if passed else "inconclusive"
    return _status(
        completed, verdict=verdict, category_axioms_verified=False, instance_checks_passed=passed,
        instance_equalities_verified=equality, proof_scope="three_instance_comparisons",
        **cases,
    )
