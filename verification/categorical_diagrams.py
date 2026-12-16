#!/usr/bin/env python3
"""
categorical_diagrams.py - Symmetric Monoidal Copy-Discard String-Diagram Category for
Compositional Enzymology, Bounded-Domain Interface & Lean 4 / Conformal Cascade Verification (FormalZym v1.0.0).

Aligned with MIT FormalGen (`Lee Marom & Markus J. Buehler, arXiv:2611.41809v1`, p. 3 Eq. (1)
domain preservation `f(D_X) <= D_Y`, extended here to transitive subdomain-widening composition
`f(D_X) <= D_Y <= D_{Y'}`):
  - Typed wire signatures `s(x) = (N(l_x), d_x, c_x)` (`QuantitySpec` comparing the full
    3-tuple `(unit, kind, canonical_quantity_family)` where `canonical_quantity_family` is
    derived from normalized `N(name)` when `quantity_family` is omitted, forming a true
    reflexive, symmetric, and transitive equivalence relation).
  - Sequential composition `g o f` (`compose_sequential` / `f >> g`) enforcing both interface
    wire compatibility `s(cod(f)) == s(dom(g))` AND strict domain subset inclusion
    `D_Y <= D_{Y'}` (including position-renamed `invariant_fn` checks even when source and
    target reuse the same Python callable!).
  - Tensor product `(X_1 (x) X_2, D_{X_1} x D_{X_2})` (`tensor_interface_objects`) preserving
    semantic wire families and conjointly verifying component `invariant_fn` predicates.
  - Strict separation between:
      (a) Bound exact-`Fraction` affine specifications over non-empty bounded continuous boxes
          (`CategoricalLawMorphism.from_exact_affine`, `identity_morphism`, `copy_diagonal_morphism`,
          `project_morphism`), checked with exact `fractions.Fraction` / Z3 without denominator
          truncation (`proof_scope="bounded_exact_affine_domain_check"`,
          `omitted_nonlinear_constraints=False`, `lean_kernel_verified=False`); and
      (b) Arbitrary Python `forward_fn` callbacks, `invariant_fn` predicates, discrete wires,
          or partial/empty `affine_bounds`, which NEVER receive `universal_proof=True` or
          `universal_proved=True` (`universal_proof=False`, `proof_scope="finite_grid_check"`,
          `omitted_nonlinear_constraints=True`, `lean_kernel_verified=False`).
  - Strict 7-state truth gating whenever `verify_with_lean=True` / `verify_lean=True`: if Lean 4
    is absent (`execution_status="not_executed"`) or rejects the obligation (`"execution_failed"`),
    top-level `verified`, `composable`, `conformal_flux_safe`, and `feasible` are unconditionally
    set to `False`.
"""

from __future__ import annotations

import argparse
import dataclasses
from fractions import Fraction
import json
import math
import re
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple, Union

from FormalZym.verification.lean_bio_kernel import _to_exact_fraction


ExactScalar = Union[Fraction, int, float, str]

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
    Derive FormalGen normalized semantic quantity label `N(l_x)` from `explicit_family`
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
    """
    Single typed wire inside a categorical interface object `(X, D_X)`,
    encoding FormalGen signature `s(x) = (N(l_x), d_x, c_x)`.
    """

    name: str
    unit: str
    lower: float = -math.inf
    upper: float = math.inf
    kind: str = "scalar"  # "scalar" | "field" | "discrete_topology"
    allowed_discrete: Tuple[str, ...] = ()
    quantity_family: Optional[str] = None

    @property
    def canonical_quantity_family(self) -> str:
        return normalize_quantity_family_label(self.name, self.quantity_family)

    def contains_value(self, val: Any, *, tol: float = 1e-7) -> bool:
        if self.kind == "discrete_topology":
            return (not self.allowed_discrete) or (str(val) in self.allowed_discrete)
        if isinstance(val, bool):
            return False
        try:
            fv = float(val)
        except (TypeError, ValueError):
            return False
        if not math.isfinite(fv) or math.isnan(self.lower) or math.isnan(self.upper):
            return False
        if self.lower > self.upper:
            return False
        return (self.lower - tol) <= fv <= (self.upper + tol)

    def signatures_match(self, other: "QuantitySpec") -> bool:
        """
        True equivalence relation (`s(x) == s(y)`): requires exact equality of the 3-tuple
        `(unit, kind, canonical_quantity_family)`, guaranteeing reflexivity, symmetry, and
        transitivity so untyped intermediate wires can never bridge distinct physical quantities.
        """
        return (
            self.unit == other.unit
            and self.kind == other.kind
            and self.canonical_quantity_family == other.canonical_quantity_family
        )


@dataclasses.dataclass(frozen=True)
class TypedInterfaceObject:
    """
    Categorical Object `(X, D_X)` representing a typed biochemical / biophysical interface.
    """

    name: str
    quantities: Tuple[QuantitySpec, ...]
    invariant_fn: Optional[Callable[[Mapping[str, Any]], bool]] = dataclasses.field(
        default=None, compare=False, hash=False
    )

    def has_bounded_continuous_box_only(self) -> bool:
        """True iff all wires are continuous with finite non-empty `[lower, upper]` and no `invariant_fn`."""
        if not self.quantities or self.invariant_fn is not None:
            return False
        for q in self.quantities:
            if q.kind == "discrete_topology":
                return False
            if not (math.isfinite(q.lower) and math.isfinite(q.upper) and q.lower <= q.upper):
                return False
        return True

    def contains(self, state: Mapping[str, Any], *, tol: float = 1e-7) -> bool:
        for q in self.quantities:
            if q.name not in state:
                return False
            if not q.contains_value(state[q.name], tol=tol):
                return False
        if self.invariant_fn is not None and not bool(self.invariant_fn(state)):
            return False
        return True

    def is_wire_compatible_with(self, target: "TypedInterfaceObject") -> Tuple[bool, Optional[str]]:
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
        self,
        target: "TypedInterfaceObject",
        *,
        tol: float = 0.0,
    ) -> Tuple[bool, Optional[str], bool]:
        """
        Verify intermediate domain inclusion `D_Y <= D_{Y'}` for this repository's
        subdomain-widening composition extension `f(D_X) <= D_Y <= D_{Y'}` (distinguished
        from MIT FormalGen, *arXiv:2611.41809v1*, p. 3 Eq. (1), which states per-morphism
        domain preservation `f(D_X) <= D_Y`).
        Returns `(included, error_reason, deductive_exact)`.
        Always evaluates position-renamed states whenever `target.invariant_fn is not None`
        (even if `self.invariant_fn is target.invariant_fn`, catching `ObjAB(a,b) >> ObjBA(b,a)`!).
        """
        wire_ok, wire_err = self.is_wire_compatible_with(target)
        if not wire_ok:
            return False, wire_err, False
        if not math.isfinite(tol) or tol < 0.0:
            raise ValueError("Domain inclusion tolerance `tol` must be finite and non-negative.")

        for q_src, q_dst in zip(self.quantities, target.quantities):
            if q_src.kind == "discrete_topology":
                if q_dst.allowed_discrete and (
                    not q_src.allowed_discrete
                    or not set(q_src.allowed_discrete).issubset(set(q_dst.allowed_discrete))
                ):
                    return (
                        False,
                        f"codomain_exceeds_next_domain:discrete:{q_src.allowed_discrete}_not_subset_of_{q_dst.allowed_discrete}",
                        False,
                    )
            else:
                if (
                    math.isnan(q_src.lower)
                    or math.isnan(q_src.upper)
                    or math.isnan(q_dst.lower)
                    or math.isnan(q_dst.upper)
                    or q_src.lower > q_src.upper
                    or q_dst.lower > q_dst.upper
                ):
                    return (
                        False,
                        f"codomain_exceeds_next_domain:invalid_bounds:{q_src.name}=[{q_src.lower},{q_src.upper}]",
                        False,
                    )
                if not (q_src.lower >= q_dst.lower - tol and q_src.upper <= q_dst.upper + tol):
                    return (
                        False,
                        f"codomain_exceeds_next_domain:{q_src.name}=[{q_src.lower}, {q_src.upper}] exceeds {q_dst.name}=[{q_dst.lower}, {q_dst.upper}]",
                        False,
                    )

        if target.invariant_fn is not None:
            probe_pts = self.sample_admissible_grid(points_per_dim=5)
            if not probe_pts:
                return False, "codomain_exceeds_next_domain:empty_source_domain", False
            for pt in probe_pts:
                aligned = _rename_state_by_position(pt, self, target)
                if not target.contains(aligned, tol=tol):
                    return (
                        False,
                        f"codomain_exceeds_next_domain:target_invariant_violated_at_{aligned}",
                        False,
                    )
            return True, None, False

        deductive_exact = (
            self.invariant_fn is None
            and target.invariant_fn is None
            and tol == 0.0
        )
        return True, None, deductive_exact

    def sample_admissible_grid(self, points_per_dim: int = 3) -> List[Dict[str, Any]]:
        """Generate deterministic boundary + interior test points inside `D_X`."""
        if not self.quantities:
            return [{}] if self.contains({}) else []
        axes: List[List[Any]] = []
        for q in self.quantities:
            if q.kind == "discrete_topology":
                axes.append(list(q.allowed_discrete) if q.allowed_discrete else ["dsDNA"])
            else:
                if math.isnan(q.lower) or math.isnan(q.upper) or q.lower > q.upper:
                    return []
                lo = -10.0 if not math.isfinite(q.lower) else float(q.lower)
                hi = 10.0 if not math.isfinite(q.upper) else float(q.upper)
                if lo > hi:
                    return []
                if abs(hi - lo) <= 1e-12 or points_per_dim <= 1:
                    axes.append([0.5 * (lo + hi)])
                else:
                    n_pts = max(2, int(points_per_dim))
                    axes.append([lo + (hi - lo) * (i / float(n_pts - 1)) for i in range(n_pts)])

        grid: List[Dict[str, Any]] = [{}]
        for q, vals in zip(self.quantities, axes):
            next_grid: List[Dict[str, Any]] = []
            for prefix in grid:
                for v in vals:
                    cand = dict(prefix)
                    cand[q.name] = v
                    next_grid.append(cand)
            grid = next_grid
            if len(grid) > 256:
                step = max(1, len(grid) // 256)
                sampled = grid[::step][:255]
                if grid[-1] not in sampled:
                    sampled.append(grid[-1])
                grid = sampled
        return [pt for pt in grid if self.contains(pt)]


def _rename_state_by_position(
    state: Mapping[str, Any],
    src_obj: TypedInterfaceObject,
    dst_obj: TypedInterfaceObject,
) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for q_src, q_dst in zip(src_obj.quantities, dst_obj.quantities):
        out[q_dst.name] = state[q_src.name]
    return out


def _normalize_exact_affine_spec(
    dom: TypedInterfaceObject,
    cod: TypedInterfaceObject,
    spec: Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]],
) -> Dict[str, Tuple[Fraction, Dict[str, Fraction]]]:
    dom_cont = {q.name for q in dom.quantities if q.kind != "discrete_topology"}
    cod_cont = {q.name for q in cod.quantities if q.kind != "discrete_topology"}
    norm: Dict[str, Tuple[Fraction, Dict[str, Fraction]]] = {}
    for out_k, (bias, coeffs) in spec.items():
        if out_k not in cod_cont:
            raise ValueError(f"Affine output wire {out_k!r} is not a continuous wire in codomain {cod.name}.")
        b_f = _to_exact_fraction(bias, field_name=f"bias_{out_k}")
        c_f: Dict[str, Fraction] = {}
        for in_k, c_val in coeffs.items():
            if in_k not in dom_cont:
                raise ValueError(f"Affine input wire {in_k!r} is not a continuous wire in domain {dom.name}.")
            c_f[str(in_k)] = _to_exact_fraction(c_val, field_name=f"coeff_{in_k}")
        norm[str(out_k)] = (b_f, c_f)
    return norm


class CategoricalLawMorphism:
    """
    Categorical Morphism `f : (X, D_X) -> (Y, D_Y)` representing an enzymatic reaction step,
    biophysical coupling law, or composed string diagram.

    Supports:
      - `f >> g`: sequential composition `g o f` (`compose_sequential(f, g)`)
      - `f @ g` : parallel monoidal tensor product `f (x) g` (`compose_parallel_tensor(f, g)`)
    """

    def __init__(
        self,
        name: str,
        dom: TypedInterfaceObject,
        cod: TypedInterfaceObject,
        forward_fn: Callable[[Mapping[str, Any]], Dict[str, Any]],
        *,
        affine_bounds: Optional[Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]]] = None,
        output_bounds_override: Optional[Mapping[str, Tuple[float, float]]] = None,
        provenance: str = "derived",
        atomic_laws: Optional[Tuple[str, ...]] = None,
        _bound_exact_affine: Optional[Mapping[str, Tuple[Fraction, Mapping[str, Fraction]]]] = None,
        _affine_step_obligations: Optional[
            Tuple[
                Tuple[
                    TypedInterfaceObject,
                    Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]],
                    TypedInterfaceObject,
                ],
                ...,
            ]
        ] = None,
        _all_step_obligations_exact_bound: Optional[bool] = None,
    ) -> None:
        self.name = str(name)
        self.dom = dom
        self.cod = cod
        self.forward_fn = forward_fn
        self.affine_bounds = dict(affine_bounds) if affine_bounds is not None else None
        self.output_bounds_override = dict(output_bounds_override) if output_bounds_override is not None else None
        self.provenance = str(provenance)
        self.atomic_laws = atomic_laws if atomic_laws is not None else (self.name,)
        self._bound_exact_affine: Optional[Dict[str, Tuple[Fraction, Dict[str, Fraction]]]] = (
            {k: (_to_exact_fraction(b), {ik: _to_exact_fraction(iv) for ik, iv in cs.items()}) for k, (b, cs) in _bound_exact_affine.items()}
            if _bound_exact_affine is not None
            else None
        )
        if _affine_step_obligations is not None:
            norm_obs: List[Tuple[TypedInterfaceObject, Dict[str, Tuple[Fraction, Dict[str, Fraction]]], TypedInterfaceObject]] = []
            for s_dom, s_map, s_cod in _affine_step_obligations:
                norm_map = {
                    str(ok): (_to_exact_fraction(ob), {str(ik): _to_exact_fraction(iv) for ik, iv in ocs.items()})
                    for ok, (ob, ocs) in s_map.items()
                }
                norm_obs.append((s_dom, norm_map, s_cod))
            self._affine_step_obligations: Tuple[
                Tuple[TypedInterfaceObject, Dict[str, Tuple[Fraction, Dict[str, Fraction]]], TypedInterfaceObject],
                ...,
            ] = tuple(norm_obs)
        elif self._bound_exact_affine is not None:
            self._affine_step_obligations = ((self.dom, self._bound_exact_affine, self.cod),)
        elif self.affine_bounds is not None and len(self.affine_bounds) > 0:
            norm_decl = {
                str(ok): (_to_exact_fraction(ob), {str(ik): _to_exact_fraction(iv) for ik, iv in ocs.items()})
                for ok, (ob, ocs) in self.affine_bounds.items()
            }
            self._affine_step_obligations = ((self.dom, norm_decl, self.cod),)
        else:
            self._affine_step_obligations = ()

        if _all_step_obligations_exact_bound is not None:
            self._all_step_obligations_exact_bound = bool(_all_step_obligations_exact_bound)
        else:
            self._all_step_obligations_exact_bound = self._bound_exact_affine is not None

    @property
    def domain(self) -> TypedInterfaceObject:
        return self.dom

    @classmethod
    def from_exact_affine(
        cls,
        name: str,
        dom: TypedInterfaceObject,
        cod: TypedInterfaceObject,
        affine_spec: Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]],
        *,
        provenance: str = "bound_exact_rational_affine",
        atomic_laws: Optional[Tuple[str, ...]] = None,
    ) -> "CategoricalLawMorphism":
        """
        Construct a morphism whose executable `forward_fn` is generated directly from and
        bound to an exact `Fraction` affine specification covering all codomain wires.
        """
        if any(q.kind == "discrete_topology" for q in dom.quantities) or any(
            q.kind == "discrete_topology" for q in cod.quantities
        ):
            raise ValueError("from_exact_affine requires purely continuous domain and codomain wires.")
        exact_map = _normalize_exact_affine_spec(dom, cod, affine_spec)
        missing = [q.name for q in cod.quantities if q.name not in exact_map]
        if missing:
            raise ValueError(f"Exact affine spec for {name!r} is missing codomain wires: {missing}")

        def _bound_fwd(state: Mapping[str, Any]) -> Dict[str, Any]:
            out: Dict[str, Any] = {}
            for q_out in cod.quantities:
                bias_q, coeffs_q = exact_map[q_out.name]
                acc = bias_q
                for in_k, c_q in coeffs_q.items():
                    acc += c_q * _to_exact_fraction(state[in_k], field_name=in_k)
                out[q_out.name] = float(acc)
            return out

        return cls(
            name=name,
            dom=dom,
            cod=cod,
            forward_fn=_bound_fwd,
            affine_bounds=exact_map,
            provenance=provenance,
            atomic_laws=atomic_laws,
            _bound_exact_affine=exact_map,
        )

    def has_full_bound_exact_affine_coverage(self) -> bool:
        """
        True ONLY when execution is directly bound to `_bound_exact_affine`, BOTH endpoints AND
        every intermediate codomain along `_affine_step_obligations` are non-empty bounded
        continuous boxes without `invariant_fn` or discrete wires, and every intermediate step
        has full exact affine wire coverage.
        """
        if not self._all_step_obligations_exact_bound:
            return False
        if self._bound_exact_affine is None or not self._bound_exact_affine:
            return False
        if not self._affine_step_obligations:
            return False
        if not self.dom.has_bounded_continuous_box_only() or not self.cod.has_bounded_continuous_box_only():
            return False
        if not all(q.name in self._bound_exact_affine for q in self.cod.quantities):
            return False
        for step_dom, step_map, step_cod in self._affine_step_obligations:
            if not step_dom.has_bounded_continuous_box_only() or not step_cod.has_bounded_continuous_box_only():
                return False
            if not all(q.name in step_map for q in step_cod.quantities):
                return False
        return True

    def __call__(self, state: Mapping[str, Any]) -> Dict[str, Any]:
        if not self.dom.contains(state):
            raise ValueError(f"Input state {dict(state)} violates admissible domain of {self.dom.name}.")
        out = self.forward_fn(state)
        if not self.cod.contains(out):
            raise ValueError(
                f"Morphism {self.name!r} image {out} violated codomain {self.cod.name} (f(D_X) not <= D_Y)."
            )
        return out

    def __rshift__(self, other: "CategoricalLawMorphism") -> "CategoricalLawMorphism":
        return compose_sequential(self, other)

    def __matmul__(self, other: "CategoricalLawMorphism") -> "CategoricalLawMorphism":
        return compose_parallel_tensor(self, other)

    @staticmethod
    def _build_extremum_witness_vertex(
        step_dom: TypedInterfaceObject,
        coeffs_raw: Mapping[str, ExactScalar],
        *,
        maximize: bool,
    ) -> Dict[str, float]:
        """Construct the exact domain-box vertex maximizing or minimizing an affine form."""
        vertex: Dict[str, float] = {}
        for q_in in step_dom.quantities:
            if q_in.kind == "discrete_topology":
                continue
            cf = _to_exact_fraction(coeffs_raw.get(q_in.name, 0))
            lo_fin = math.isfinite(q_in.lower)
            hi_fin = math.isfinite(q_in.upper)
            if (cf > 0 and maximize) or (cf < 0 and not maximize):
                vertex[q_in.name] = float(q_in.upper) if hi_fin else (float(q_in.lower) + 1.0 if lo_fin else 1.0)
            elif (cf < 0 and maximize) or (cf > 0 and not maximize):
                vertex[q_in.name] = float(q_in.lower) if lo_fin else (float(q_in.upper) - 1.0 if hi_fin else -1.0)
            else:
                if lo_fin and hi_fin:
                    vertex[q_in.name] = 0.5 * (float(q_in.lower) + float(q_in.upper))
                elif lo_fin:
                    vertex[q_in.name] = float(q_in.lower)
                elif hi_fin:
                    vertex[q_in.name] = float(q_in.upper)
                else:
                    vertex[q_in.name] = 0.0
        return vertex

    def verify_domain_admissibility(
        self,
        *,
        grid_points_per_dim: int = 5,
        tol: float = 1e-7,
        verify_with_lean: bool = False,
        verify_lean: Optional[bool] = None,
    ) -> Dict[str, Any]:
        """
        Check EVERY cumulative intermediate & terminal affine image obligation `(D_X, prefix_k, D_{Y_k})`
        via exact `Fraction` / Z3 (verifying per-morphism domain preservation `f(D_X) <= D_Y` per MIT
        FormalGen, *arXiv:2611.41809v1*, p. 3 Eq. (1), and transitive inclusion `f(D_X) <= D_Y <= D_{Y'}`
        under `compose_sequential`), evaluate `forward_fn` on a finite admissible grid, and optionally execute
        Lean 4.12.0 kernel proofs (`eff_verify_lean=True`, failing closed on `not_executed` or `execution_failed`).
        """
        eff_verify_lean = verify_with_lean if verify_lean is None else bool(verify_lean)
        if isinstance(tol, bool) or not math.isfinite(float(tol)) or float(tol) < 0.0:
            raise ValueError(f"Admissibility tolerance `tol` must be finite and non-negative, got {tol!r}.")
        is_bound_affine = self.has_full_bound_exact_affine_coverage()
        omitted_nonlinear = not is_bound_affine
        z3_checked = False
        declared_affine_checked = False
        solver_backend = "finite_grid_audit"

        for q_in in self.dom.quantities:
            if q_in.kind != "discrete_topology" and (
                math.isnan(q_in.lower) or math.isnan(q_in.upper) or q_in.lower > q_in.upper
            ):
                return {
                    "verified": False,
                    "admissible": False,
                    "execution_status": "execution_failed",
                    "universal_proof": False,
                    "z3_universal_proof": False,
                    "bounded_affine_domain_verified": False,
                    "proof_scope": "finite_grid_check",
                    "omitted_nonlinear_constraints": omitted_nonlinear,
                    "lean_kernel_verified": False,
                    "solver_backend": solver_backend,
                    "morphism": self.name,
                    "reason": "empty_input_domain_D_X",
                }

        active_affine = self._bound_exact_affine if self._bound_exact_affine is not None else self.affine_bounds
        obligations_to_check: List[
            Tuple[TypedInterfaceObject, Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]], TypedInterfaceObject]
        ] = list(self._affine_step_obligations)
        if active_affine is not None and len(active_affine) > 0:
            if not obligations_to_check or obligations_to_check[-1][2] is not self.cod:
                obligations_to_check.append((self.dom, active_affine, self.cod))

        if obligations_to_check:
            all_steps_numeric_covered = True
            for step_dom, step_affine, step_cod in obligations_to_check:
                step_non_disc = [q.name for q in step_cod.quantities if q.kind != "discrete_topology"]
                step_has_disc = any(q.kind == "discrete_topology" for q in step_cod.quantities)
                if not (
                    bool(step_non_disc)
                    and not step_has_disc
                    and step_dom.invariant_fn is None
                    and step_cod.invariant_fn is None
                    and all(w in step_affine for w in step_non_disc)
                ):
                    all_steps_numeric_covered = False

                q_in_map = {q.name: q for q in step_dom.quantities if q.kind != "discrete_topology"}
                for q_out in step_cod.quantities:
                    if q_out.name not in step_affine or q_out.kind == "discrete_topology":
                        continue
                    bias_raw, coeffs_raw = step_affine[q_out.name]
                    bias_q = _to_exact_fraction(bias_raw)
                    min_v = bias_q
                    max_v = bias_q
                    unbounded_lo = False
                    unbounded_hi = False
                    for k_in, c_val in coeffs_raw.items():
                        if k_in not in q_in_map:
                            return {
                                "verified": False,
                                "admissible": False,
                                "execution_status": "execution_failed",
                                "universal_proof": False,
                                "z3_universal_proof": False,
                                "bounded_affine_domain_verified": False,
                                "proof_scope": "finite_grid_check",
                                "omitted_nonlinear_constraints": omitted_nonlinear,
                                "lean_kernel_verified": False,
                                "solver_backend": "exact_rational_affine_image_check",
                                "morphism": self.name,
                                "failed_codomain": step_cod.name,
                                "failed_output_wire": q_out.name,
                                "reason": f"unknown_input_wire:{k_in}",
                            }
                        cf = _to_exact_fraction(c_val)
                        if cf == 0:
                            continue
                        qin = q_in_map[k_in]
                        if cf > 0:
                            if math.isfinite(qin.lower):
                                min_v += cf * _to_exact_fraction(qin.lower)
                            else:
                                unbounded_lo = True
                            if math.isfinite(qin.upper):
                                max_v += cf * _to_exact_fraction(qin.upper)
                            else:
                                unbounded_hi = True
                        else:
                            if math.isfinite(qin.upper):
                                min_v += cf * _to_exact_fraction(qin.upper)
                            else:
                                unbounded_lo = True
                            if math.isfinite(qin.lower):
                                max_v += cf * _to_exact_fraction(qin.lower)
                            else:
                                unbounded_hi = True

                    if math.isnan(q_out.lower) or math.isnan(q_out.upper) or q_out.lower > q_out.upper:
                        return {
                            "verified": False,
                            "admissible": False,
                            "execution_status": "execution_failed",
                            "universal_proof": False,
                            "z3_universal_proof": False,
                            "bounded_affine_domain_verified": False,
                            "proof_scope": "finite_grid_check",
                            "omitted_nonlinear_constraints": omitted_nonlinear,
                            "lean_kernel_verified": False,
                            "solver_backend": "exact_rational_affine_image_check",
                            "morphism": self.name,
                            "failed_codomain": step_cod.name,
                            "failed_output_wire": q_out.name,
                            "reason": "invalid_codomain_bounds",
                        }
                    if math.isfinite(q_out.lower) and (unbounded_lo or min_v < _to_exact_fraction(q_out.lower)):
                        witness_pt = self._build_extremum_witness_vertex(step_dom, coeffs_raw, maximize=False)
                        return {
                            "verified": False,
                            "admissible": False,
                            "execution_status": "execution_failed",
                            "universal_proof": False,
                            "z3_universal_proof": False,
                            "bounded_affine_domain_verified": False,
                            "proof_scope": "finite_grid_check",
                            "omitted_nonlinear_constraints": omitted_nonlinear,
                            "lean_kernel_verified": False,
                            "solver_backend": "exact_rational_affine_image_check",
                            "morphism": self.name,
                            "failed_codomain": step_cod.name,
                            "failed_output_wire": q_out.name,
                            "failed_sample": witness_pt,
                            "counterexample": witness_pt,
                            "min_image_bound": float(min_v) if not unbounded_lo else -math.inf,
                        }
                    if math.isfinite(q_out.upper) and (unbounded_hi or max_v > _to_exact_fraction(q_out.upper)):
                        witness_pt = self._build_extremum_witness_vertex(step_dom, coeffs_raw, maximize=True)
                        return {
                            "verified": False,
                            "admissible": False,
                            "execution_status": "execution_failed",
                            "universal_proof": False,
                            "z3_universal_proof": False,
                            "bounded_affine_domain_verified": False,
                            "proof_scope": "finite_grid_check",
                            "omitted_nonlinear_constraints": omitted_nonlinear,
                            "lean_kernel_verified": False,
                            "solver_backend": "exact_rational_affine_image_check",
                            "morphism": self.name,
                            "failed_codomain": step_cod.name,
                            "failed_output_wire": q_out.name,
                            "failed_sample": witness_pt,
                            "counterexample": witness_pt,
                            "max_image_bound": float(max_v) if not unbounded_hi else math.inf,
                        }

            try:
                import z3  # type: ignore

                all_z3_unsat = True
                for step_dom, step_affine, step_cod in obligations_to_check:
                    x_vars = {q.name: z3.Real(f"x_{q.name}") for q in step_dom.quantities if q.kind != "discrete_topology"}
                    domain_constraints = []
                    for q in step_dom.quantities:
                        if q.name in x_vars:
                            if math.isfinite(q.lower):
                                domain_constraints.append(x_vars[q.name] >= z3.RealVal(_to_exact_fraction(q.lower)))
                            if math.isfinite(q.upper):
                                domain_constraints.append(x_vars[q.name] <= z3.RealVal(_to_exact_fraction(q.upper)))

                    for q_out in step_cod.quantities:
                        if q_out.name not in step_affine or q_out.kind == "discrete_topology":
                            all_z3_unsat = False
                            continue
                        bias_raw, coeffs_raw = step_affine[q_out.name]
                        expr = z3.RealVal(_to_exact_fraction(bias_raw))
                        for k_in, c_val in coeffs_raw.items():
                            expr = expr + z3.RealVal(_to_exact_fraction(c_val)) * x_vars[k_in]
                        violations = []
                        if math.isfinite(q_out.lower):
                            violations.append(expr < z3.RealVal(_to_exact_fraction(q_out.lower)))
                        if math.isfinite(q_out.upper):
                            violations.append(expr > z3.RealVal(_to_exact_fraction(q_out.upper)))
                        if violations:
                            s = z3.Solver()
                            s.add(*domain_constraints)
                            s.add(z3.Or(*violations))
                            chk = s.check()
                            if chk == z3.sat:
                                return {
                                    "verified": False,
                                    "admissible": False,
                                    "execution_status": "execution_failed",
                                    "universal_proof": False,
                                    "z3_universal_proof": False,
                                    "bounded_affine_domain_verified": False,
                                    "proof_scope": "finite_grid_check",
                                    "omitted_nonlinear_constraints": omitted_nonlinear,
                                    "lean_kernel_verified": False,
                                    "solver_backend": "z3_smt_affine_image_check",
                                    "morphism": self.name,
                                    "failed_codomain": step_cod.name,
                                    "failed_output_wire": q_out.name,
                                    "counterexample": str(s.model()),
                                }
                            if chk != z3.unsat:
                                all_z3_unsat = False
                if all_steps_numeric_covered and all_z3_unsat:
                    z3_checked = True
                    declared_affine_checked = True
                    solver_backend = "z3_smt_affine_image_check"
                else:
                    solver_backend = "partial_affine_plus_grid_audit"
            except ImportError:
                if all_steps_numeric_covered:
                    declared_affine_checked = True
                    solver_backend = "exact_rational_affine_image_check"
                else:
                    solver_backend = "partial_rational_plus_grid_audit"

        samples = self.dom.sample_admissible_grid(points_per_dim=grid_points_per_dim)
        if not samples:
            return {
                "verified": False,
                "admissible": False,
                "execution_status": "execution_failed",
                "universal_proof": False,
                "z3_universal_proof": False,
                "bounded_affine_domain_verified": False,
                "proof_scope": "finite_grid_check",
                "omitted_nonlinear_constraints": omitted_nonlinear,
                "lean_kernel_verified": False,
                "solver_backend": solver_backend,
                "morphism": self.name,
                "reason": "empty_input_domain_D_X",
                "checked_grid_points": 0,
            }

        check_tol = 0.0 if is_bound_affine else float(tol)
        for pt in samples:
            try:
                raw_out = self.forward_fn(pt)
            except ValueError as exc:
                return {
                    "verified": False,
                    "admissible": False,
                    "execution_status": "execution_failed",
                    "universal_proof": False,
                    "z3_universal_proof": False,
                    "bounded_affine_domain_verified": False,
                    "proof_scope": "finite_grid_check",
                    "omitted_nonlinear_constraints": omitted_nonlinear,
                    "lean_kernel_verified": False,
                    "solver_backend": solver_backend,
                    "morphism": self.name,
                    "failed_sample": pt,
                    "counterexample": pt,
                    "intermediate_violation_error": str(exc),
                }
            if not self.cod.contains(raw_out, tol=check_tol):
                return {
                    "verified": False,
                    "admissible": False,
                    "execution_status": "execution_failed",
                    "universal_proof": False,
                    "z3_universal_proof": False,
                    "bounded_affine_domain_verified": False,
                    "proof_scope": "finite_grid_check",
                    "omitted_nonlinear_constraints": omitted_nonlinear,
                    "lean_kernel_verified": False,
                    "solver_backend": solver_backend,
                    "morphism": self.name,
                    "failed_sample": pt,
                    "invalid_image": raw_out,
                }

        restricted_affine_verified = bool(is_bound_affine and declared_affine_checked)
        lean_verified = False
        lean_proof_digest: Optional[str] = None
        lean_status_reason: Optional[str] = None
        if eff_verify_lean:
            if not restricted_affine_verified:
                return {
                    "verified": False,
                    "admissible": False,
                    "execution_status": "execution_failed",
                    "solver_backend": solver_backend,
                    "universal_proof": False,
                    "z3_universal_proof": False,
                    "bounded_affine_domain_verified": False,
                    "affine_numeric_bounds_checked": declared_affine_checked,
                    "affine_z3_checked": z3_checked,
                    "proof_scope": "finite_grid_check",
                    "omitted_nonlinear_constraints": omitted_nonlinear,
                    "lean_kernel_verified": False,
                    "lean_status_reason": "morphism_not_exact_bounded_affine_for_lean",
                    "morphism": self.name,
                }

            from FormalZym.verification.lean_bio_kernel import prove_affine_box_inclusion_in_lean

            lean_rep = prove_affine_box_inclusion_in_lean(
                self._affine_step_obligations,
                morphism_name=self.name,
            )
            lean_verified = bool(lean_rep.get("lean_kernel_verified", False))
            lean_proof_digest = lean_rep.get("lean_proof_digest")
            lean_status_reason = str(lean_rep.get("status_reason") or "")
            if not lean_verified:
                raw_exec = str(lean_rep.get("execution_status") or "execution_failed")
                eff_exec = "not_executed" if raw_exec == "not_executed" else "execution_failed"
                return {
                    "verified": False,
                    "admissible": False,
                    "execution_status": eff_exec,
                    "solver_backend": "lean4_kernel_affine_box_check",
                    "universal_proof": False,
                    "z3_universal_proof": False,
                    "bounded_affine_domain_verified": False,
                    "affine_numeric_bounds_checked": declared_affine_checked,
                    "affine_z3_checked": z3_checked,
                    "proof_scope": "finite_grid_check",
                    "omitted_nonlinear_constraints": omitted_nonlinear,
                    "lean_kernel_verified": False,
                    "lean_proof_digest": lean_proof_digest,
                    "lean_status_reason": lean_status_reason,
                    "morphism": self.name,
                }

        proof_scope = (
            "lean4_kernel_bounded_affine_proof"
            if (restricted_affine_verified and lean_verified)
            else (
                "bounded_exact_affine_domain_check"
                if restricted_affine_verified
                else "finite_grid_check"
            )
        )
        out_cert: Dict[str, Any] = {
            "verified": True,
            "admissible": True,
            "execution_status": "software_integrity_passed" if (eff_verify_lean and lean_verified) else "computation_completed",
            "solver_backend": "lean4_plus_" + solver_backend if lean_verified else solver_backend,
            "universal_proof": False,
            "z3_universal_proof": False,
            "bounded_affine_domain_verified": restricted_affine_verified,
            "affine_numeric_bounds_checked": declared_affine_checked,
            "affine_z3_checked": z3_checked,
            "proof_scope": proof_scope,
            "omitted_nonlinear_constraints": omitted_nonlinear,
            "lean_kernel_verified": lean_verified,
            "morphism": self.name,
            "checked_grid_points": len(samples),
            "atomic_laws": list(self.atomic_laws),
        }
        if lean_proof_digest is not None:
            out_cert["lean_proof_digest"] = lean_proof_digest
        if lean_status_reason is not None:
            out_cert["lean_status_reason"] = lean_status_reason
        return out_cert


def identity_morphism(obj: TypedInterfaceObject) -> CategoricalLawMorphism:
    """Identity morphism `id_A : (A, D_A) -> (A, D_A)`."""
    has_discrete = any(q.kind == "discrete_topology" for q in obj.quantities)
    exact_aff: Dict[str, Tuple[Fraction, Dict[str, Fraction]]] = {
        q.name: (Fraction(0, 1), {q.name: Fraction(1, 1)})
        for q in obj.quantities
        if q.kind != "discrete_topology"
    }
    return CategoricalLawMorphism(
        name=f"id[{obj.name}]",
        dom=obj,
        cod=obj,
        forward_fn=lambda s: {q.name: s[q.name] for q in obj.quantities},
        affine_bounds=exact_aff if exact_aff else None,
        provenance="category_identity_axiom",
        atomic_laws=(),
        _bound_exact_affine=exact_aff if (exact_aff and not has_discrete and obj.invariant_fn is None) else None,
    )


def compose_sequential(
    f: CategoricalLawMorphism,
    g: CategoricalLawMorphism,
    *,
    verify_admissibility: bool = True,
    inclusion_tol: float = 0.0,
) -> CategoricalLawMorphism:
    """
    Categorical sequential composition `g o f : (X, D_X) -> (Z, D_Z)` combining MIT FormalGen
    (*arXiv:2611.41809v1*, p. 3 Eq. (1)) per-morphism domain preservation `f(D_X) <= D_Y` with
    this repository's transitive subdomain-widening extension `f(D_X) <= D_Y <= D_{Y'}`.
    Enforces:
      1. Transitive wire signature matching `s(cod(f)) == s(dom(g))` (`(unit, kind, canonical_quantity_family)`).
      2. Intermediate domain subset inclusion `D_{cod(f)} <= D_{dom(g)}` (rejecting
         `codomain_exceeds_next_domain` violations including position-renamed `invariant_fn`).
      3. Component admissibility checks `f(D_X) <= D_Y` and `g(D_Y) <= D_Z`.
    """
    wire_ok, wire_err = f.cod.is_wire_compatible_with(g.dom)
    if not wire_ok:
        raise TypeError(f"Cannot compose {g.name} o {f.name}: {wire_err}")

    subset_ok, subset_err, deductive_inclusion = f.cod.check_domain_subset_of(g.dom, tol=inclusion_tol)
    if not subset_ok:
        raise ValueError(
            f"Codomain-domain admissibility violation in {g.name} o {f.name} ({subset_err})"
        )

    if verify_admissibility:
        adm_f = f.verify_domain_admissibility()
        if not adm_f["admissible"]:
            raise ValueError(f"First morphism {f.name} failed f(D_X) <= D_Y: {adm_f}")
        adm_g = g.verify_domain_admissibility()
        if not adm_g["admissible"]:
            raise ValueError(f"Second morphism {g.name} failed g(D_Y) <= D_Z: {adm_g}")

    rename_map = {q_g.name: q_f.name for q_f, q_g in zip(f.cod.quantities, g.dom.quantities)}

    def _compose_exact_maps(
        map_f: Optional[Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]]],
        map_g: Optional[Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]]],
    ) -> Optional[Dict[str, Tuple[Fraction, Dict[str, Fraction]]]]:
        if map_f is None or map_g is None or not map_f or not map_g:
            return None
        composed: Dict[str, Tuple[Fraction, Dict[str, Fraction]]] = {}
        for out_k, (g_bias, g_coeffs) in map_g.items():
            tot_bias = _to_exact_fraction(g_bias)
            tot_c: Dict[str, Fraction] = {}
            for mid_g_name, g_c in g_coeffs.items():
                mid_f_name = rename_map.get(mid_g_name, mid_g_name)
                if mid_f_name not in map_f:
                    return None
                f_bias, f_coeffs = map_f[mid_f_name]
                g_c_q = _to_exact_fraction(g_c)
                tot_bias += g_c_q * _to_exact_fraction(f_bias)
                for in_name, f_c in f_coeffs.items():
                    tot_c[in_name] = tot_c.get(in_name, Fraction(0, 1)) + g_c_q * _to_exact_fraction(f_c)
            composed[out_k] = (tot_bias, tot_c)
        return composed

    composed_affine = _compose_exact_maps(f.affine_bounds, g.affine_bounds)
    all_steps_exact = bool(
        deductive_inclusion
        and f._all_step_obligations_exact_bound
        and g._all_step_obligations_exact_bound
        and f._bound_exact_affine is not None
        and g._bound_exact_affine is not None
    )
    composed_bound = (
        _compose_exact_maps(f._bound_exact_affine, g._bound_exact_affine)
        if all_steps_exact
        else None
    )

    # Preserve EVERY prefix intermediate codomain obligation `(D_X, prefix_spec_k, mid_cod_k)`
    # from `f`, plus pull back every intermediate & final obligation of `g` along `f`'s affine map
    # so `compose_sequential(..., verify_admissibility=False)` can NEVER erase `f(D_X) <= D_Y`!
    step_obligations: List[
        Tuple[TypedInterfaceObject, Dict[str, Tuple[Fraction, Dict[str, Fraction]]], TypedInterfaceObject]
    ] = list(f._affine_step_obligations)
    base_f_map = f._bound_exact_affine if f._bound_exact_affine is not None else f.affine_bounds
    if base_f_map is not None and g._affine_step_obligations:
        for _, g_step_map, g_step_cod in g._affine_step_obligations:
            pulled = _compose_exact_maps(base_f_map, g_step_map)
            if pulled is not None:
                step_obligations.append((f.dom, pulled, g_step_cod))
            else:
                all_steps_exact = False
                composed_bound = None
    elif composed_bound is not None:
        step_obligations.append((f.dom, composed_bound, g.cod))
    elif composed_affine is not None:
        step_obligations.append((f.dom, composed_affine, g.cod))

    def _composed_fwd(state: Mapping[str, Any]) -> Dict[str, Any]:
        y_raw = f.forward_fn(state)
        if not f.cod.contains(y_raw):
            raise ValueError(f"Intermediate image {y_raw} violated {f.cod.name}.")
        y_aligned = _rename_state_by_position(y_raw, f.cod, g.dom)
        if not g.dom.contains(y_aligned):
            raise ValueError(f"codomain_exceeds_next_domain: {y_aligned} outside {g.dom.name}.")
        return g.forward_fn(y_aligned)

    return CategoricalLawMorphism(
        name=f"({g.name} o {f.name})",
        dom=f.dom,
        cod=g.cod,
        forward_fn=_composed_fwd,
        affine_bounds=composed_affine,
        provenance=f"{f.provenance} -> {g.provenance}",
        atomic_laws=tuple(f.atomic_laws) + tuple(g.atomic_laws),
        _bound_exact_affine=composed_bound,
        _affine_step_obligations=tuple(step_obligations),
        _all_step_obligations_exact_bound=all_steps_exact and (composed_bound is not None),
    )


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
    """
    if prefix_a == prefix_b:
        raise ValueError(f"Tensor prefixes must be distinct, got {prefix_a!r} == {prefix_b!r}.")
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
            if inv_a is not None:
                sub_a = {q.name: state[f"{prefix_a}.{q.name}"] for q in qs_a if f"{prefix_a}.{q.name}" in state}
                if len(sub_a) != len(qs_a) or not bool(inv_a(sub_a)):
                    return False
            if inv_b is not None:
                sub_b = {q.name: state[f"{prefix_b}.{q.name}"] for q in qs_b if f"{prefix_b}.{q.name}" in state}
                if len(sub_b) != len(qs_b) or not bool(inv_b(sub_b)):
                    return False
            return True

        inv_prod = _combined_invariant

    return TypedInterfaceObject(
        name=f"({obj_a.name} (x) {obj_b.name})",
        quantities=tuple(qs),
        invariant_fn=inv_prod,
    )


def compose_parallel_tensor(
    f: CategoricalLawMorphism,
    g: CategoricalLawMorphism,
) -> CategoricalLawMorphism:
    """Symmetric Monoidal parallel composition `f (x) g` (FormalGen Fig. 2c)."""
    dom_prod = tensor_interface_objects(f.dom, g.dom, prefix_a="L", prefix_b="R")
    cod_prod = tensor_interface_objects(f.cod, g.cod, prefix_a="L", prefix_b="R")

    def _tensor_fwd(state: Mapping[str, Any]) -> Dict[str, Any]:
        s_l = {q.name: state[f"L.{q.name}"] for q in f.dom.quantities}
        s_r = {q.name: state[f"R.{q.name}"] for q in g.dom.quantities}
        out_l = f.forward_fn(s_l)
        out_r = g.forward_fn(s_r)
        merged: Dict[str, Any] = {}
        for k, v in out_l.items():
            merged[f"L.{k}"] = v
        for k, v in out_r.items():
            merged[f"R.{k}"] = v
        return merged

    def _tensor_exact_maps(
        map_l: Optional[Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]]],
        map_r: Optional[Mapping[str, Tuple[ExactScalar, Mapping[str, ExactScalar]]]],
    ) -> Optional[Dict[str, Tuple[Fraction, Dict[str, Fraction]]]]:
        if map_l is None or map_r is None or not map_l or not map_r:
            return None
        out_m: Dict[str, Tuple[Fraction, Dict[str, Fraction]]] = {}
        for k, (b, cs) in map_l.items():
            out_m[f"L.{k}"] = (_to_exact_fraction(b), {f"L.{ik}": _to_exact_fraction(iv) for ik, iv in cs.items()})
        for k, (b, cs) in map_r.items():
            out_m[f"R.{k}"] = (_to_exact_fraction(b), {f"R.{ik}": _to_exact_fraction(iv) for ik, iv in cs.items()})
        return out_m

    aff_prod = _tensor_exact_maps(f.affine_bounds, g.affine_bounds)
    both_exact = bool(
        f._all_step_obligations_exact_bound
        and g._all_step_obligations_exact_bound
        and f._bound_exact_affine is not None
        and g._bound_exact_affine is not None
    )
    bound_prod = _tensor_exact_maps(f._bound_exact_affine, g._bound_exact_affine) if both_exact else None

    tensor_obligations: List[
        Tuple[TypedInterfaceObject, Dict[str, Tuple[Fraction, Dict[str, Fraction]]], TypedInterfaceObject]
    ] = []
    for pfx, factor_obs in (("L", f._affine_step_obligations), ("R", g._affine_step_obligations)):
        for _, s_map, s_cod in factor_obs:
            if s_cod is (f.cod if pfx == "L" else g.cod) and (bound_prod is not None or aff_prod is not None):
                continue
            pref_qs = tuple(
                dataclasses.replace(q, name=f"{pfx}.{q.name}", quantity_family=q.canonical_quantity_family)
                for q in s_cod.quantities
            )
            inv_sub = s_cod.invariant_fn
            orig_qs = s_cod.quantities
            pref_inv: Optional[Callable[[Mapping[str, Any]], bool]] = None
            if inv_sub is not None:
                def _make_pref_inv(
                    _inv: Callable[[Mapping[str, Any]], bool],
                    _qs: Tuple[QuantitySpec, ...],
                    _p: str,
                ) -> Callable[[Mapping[str, Any]], bool]:
                    return lambda st: bool(_inv({q.name: st[f"{_p}.{q.name}"] for q in _qs if f"{_p}.{q.name}" in st}))

                pref_inv = _make_pref_inv(inv_sub, orig_qs, pfx)
            pref_cod = TypedInterfaceObject(name=f"{pfx}[{s_cod.name}]", quantities=pref_qs, invariant_fn=pref_inv)
            pref_map = {
                f"{pfx}.{ok}": (_to_exact_fraction(ob), {f"{pfx}.{ik}": _to_exact_fraction(iv) for ik, iv in ocs.items()})
                for ok, (ob, ocs) in s_map.items()
            }
            tensor_obligations.append((dom_prod, pref_map, pref_cod))

    if bound_prod is not None:
        tensor_obligations.append((dom_prod, bound_prod, cod_prod))
    elif aff_prod is not None:
        tensor_obligations.append((dom_prod, aff_prod, cod_prod))

    return CategoricalLawMorphism(
        name=f"({f.name} (x) {g.name})",
        dom=dom_prod,
        cod=cod_prod,
        forward_fn=_tensor_fwd,
        affine_bounds=aff_prod,
        provenance=f"({f.provenance} || {g.provenance})",
        atomic_laws=tuple(f.atomic_laws) + tuple(g.atomic_laws),
        _bound_exact_affine=bound_prod,
        _affine_step_obligations=tuple(tensor_obligations),
        _all_step_obligations_exact_bound=both_exact and (bound_prod is not None),
    )


def copy_diagonal_morphism(obj: TypedInterfaceObject) -> CategoricalLawMorphism:
    """
    Comonoid shared-input copying diagonal `Delta_X : (X, D_X) -> (X (x) X, D_X x D_X)`.
    """
    cod = tensor_interface_objects(obj, obj, prefix_a="L", prefix_b="R")
    has_discrete = any(q.kind == "discrete_topology" for q in obj.quantities)
    aff: Dict[str, Tuple[Fraction, Dict[str, Fraction]]] = {}
    for q in obj.quantities:
        if q.kind != "discrete_topology":
            aff[f"L.{q.name}"] = (Fraction(0, 1), {q.name: Fraction(1, 1)})
            aff[f"R.{q.name}"] = (Fraction(0, 1), {q.name: Fraction(1, 1)})

    def _copy_fwd(state: Mapping[str, Any]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for q in obj.quantities:
            out[f"L.{q.name}"] = state[q.name]
            out[f"R.{q.name}"] = state[q.name]
        return out

    return CategoricalLawMorphism(
        name=f"Delta[{obj.name}]",
        dom=obj,
        cod=cod,
        forward_fn=_copy_fwd,
        affine_bounds=aff if aff else None,
        provenance="comonoid_copy_diagonal",
        atomic_laws=(),
        _bound_exact_affine=aff if (aff and not has_discrete and obj.invariant_fn is None) else None,
    )


def project_morphism(
    obj_left: TypedInterfaceObject,
    obj_right: TypedInterfaceObject,
    *,
    keep: str = "left",
) -> CategoricalLawMorphism:
    """Comonoid projection `pi_1 : X (x) Y -> X` (`keep='left'`) or `pi_2 : X (x) Y -> Y` (`keep='right'`)."""
    if keep not in ("left", "right"):
        raise ValueError("keep must be 'left' or 'right'")
    dom = tensor_interface_objects(obj_left, obj_right, prefix_a="L", prefix_b="R")
    target = obj_left if keep == "left" else obj_right
    pfx = "L" if keep == "left" else "R"
    has_discrete = any(q.kind == "discrete_topology" for q in dom.quantities)
    aff: Dict[str, Tuple[Fraction, Dict[str, Fraction]]] = {
        q.name: (Fraction(0, 1), {f"{pfx}.{q.name}": Fraction(1, 1)})
        for q in target.quantities
        if q.kind != "discrete_topology"
    }
    return CategoricalLawMorphism(
        name=f"pi_{keep}[{dom.name}]",
        dom=dom,
        cod=target,
        forward_fn=lambda s: {q.name: s[f"{pfx}.{q.name}"] for q in target.quantities},
        affine_bounds=aff if aff else None,
        provenance="comonoid_projection",
        atomic_laws=(),
        _bound_exact_affine=aff if (aff and not has_discrete and dom.invariant_fn is None) else None,
    )


def verify_diagram_commutativity(
    path_a: CategoricalLawMorphism,
    path_b: CategoricalLawMorphism,
    *,
    tol: float = 1e-5,
    grid_points_per_dim: int = 5,
) -> Dict[str, Any]:
    """
    Check diagram commutativity `path_a == path_b` within `tol`:
      1. Verifies matching domain & codomain wire signatures (including `canonical_quantity_family`).
      2. Checks exact `Fraction` / Z3 affine difference bounds (without denominator truncation).
      3. Evaluates both callbacks across non-empty admissible grid samples (rejecting empty grids).

    Never issues `universal_proved=True` or `z3_proved=True` on black-box Python callbacks,
    partial/empty `affine_bounds`, discrete wires, or empty grids.
    """
    if isinstance(tol, bool) or not math.isfinite(tol) or tol < 0.0:
        raise ValueError("Commutativity tolerance `tol` must be finite and non-negative.")

    dom_ok, dom_err = path_a.dom.is_wire_compatible_with(path_b.dom)
    cod_ok, cod_err = path_a.cod.is_wire_compatible_with(path_b.cod)
    if not dom_ok or not cod_ok:
        return {
            "commutes": False,
            "universal_proved": False,
            "z3_proved": False,
            "proof_scope": "finite_grid_check",
            "omitted_nonlinear_constraints": True,
            "lean_kernel_verified": False,
            "reason": f"boundary_signature_mismatch:dom={dom_err},cod={cod_err}",
        }

    both_bound_affine = (
        path_a.has_full_bound_exact_affine_coverage()
        and path_b.has_full_bound_exact_affine_coverage()
        and all(
            qa.lower == qb.lower and qa.upper == qb.upper
            for qa, qb in zip(path_a.dom.quantities, path_b.dom.quantities)
        )
    )
    omitted_nonlinear = not both_bound_affine
    z3_checked = False
    affine_checked = False
    solver_backend = "finite_grid_commutativity_audit"
    b_to_a_in = {qb_in.name: qa_in.name for qa_in, qb_in in zip(path_a.dom.quantities, path_b.dom.quantities)}

    aff_a = path_a._bound_exact_affine if path_a._bound_exact_affine is not None else path_a.affine_bounds
    aff_b = path_b._bound_exact_affine if path_b._bound_exact_affine is not None else path_b.affine_bounds
    numeric_pairs = [
        (qa, qb)
        for qa, qb in zip(path_a.cod.quantities, path_b.cod.quantities)
        if qa.kind != "discrete_topology"
    ]
    has_discrete_cod = any(qa.kind == "discrete_topology" for qa in path_a.cod.quantities)
    complete_numeric_affine = bool(
        numeric_pairs
        and not has_discrete_cod
        and path_a.dom.invariant_fn is None
        and path_b.dom.invariant_fn is None
        and aff_a is not None
        and aff_b is not None
        and len(aff_a) > 0
        and len(aff_b) > 0
        and all(qa.name in aff_a and qb.name in aff_b for qa, qb in numeric_pairs)
    )

    if aff_a is not None and aff_b is not None and len(aff_a) > 0 and len(aff_b) > 0:
        q_in_map = {q.name: q for q in path_a.dom.quantities if q.kind != "discrete_topology"}
        tol_f = _to_exact_fraction(tol, field_name="tol")
        for qa, qb in numeric_pairs:
            if qa.name not in aff_a or qb.name not in aff_b:
                continue
            ba, ca = aff_a[qa.name]
            bb, cb = aff_b[qb.name]
            diff_bias = _to_exact_fraction(ba) - _to_exact_fraction(bb)
            diff_coeffs: Dict[str, Fraction] = {k: _to_exact_fraction(v) for k, v in ca.items()}
            for k, v in cb.items():
                ak = b_to_a_in.get(k, k)
                diff_coeffs[ak] = diff_coeffs.get(ak, Fraction(0, 1)) - _to_exact_fraction(v)

            min_d = diff_bias
            max_d = diff_bias
            unbounded = False
            for k_in, dc in diff_coeffs.items():
                if dc == 0:
                    continue
                if k_in not in q_in_map:
                    unbounded = True
                    break
                qin = q_in_map[k_in]
                if not math.isfinite(qin.lower) or not math.isfinite(qin.upper) or qin.lower > qin.upper:
                    unbounded = True
                    break
                lo_f = _to_exact_fraction(qin.lower)
                hi_f = _to_exact_fraction(qin.upper)
                if dc > 0:
                    min_d += dc * lo_f
                    max_d += dc * hi_f
                else:
                    min_d += dc * hi_f
                    max_d += dc * lo_f
            if unbounded or abs(min_d) > tol_f or abs(max_d) > tol_f:
                return {
                    "commutes": False,
                    "universal_proved": False,
                    "z3_proved": False,
                    "proof_scope": "finite_grid_check",
                    "omitted_nonlinear_constraints": omitted_nonlinear,
                    "lean_kernel_verified": False,
                    "solver_backend": "exact_rational_affine_commutativity_check",
                    "reason": f"exact_rational_commutativity_violation_on_{qa.name}",
                }

        if complete_numeric_affine:
            try:
                import z3  # type: ignore

                x_vars = {
                    q.name: z3.Real(f"x_{q.name}")
                    for q in path_a.dom.quantities
                    if q.kind != "discrete_topology"
                }
                dom_cs = []
                for q in path_a.dom.quantities:
                    if q.name in x_vars:
                        if math.isfinite(q.lower):
                            dom_cs.append(x_vars[q.name] >= z3.RealVal(_to_exact_fraction(q.lower)))
                        if math.isfinite(q.upper):
                            dom_cs.append(x_vars[q.name] <= z3.RealVal(_to_exact_fraction(q.upper)))

                tol_q = z3.RealVal(tol_f)
                all_unsat = True
                for qa, qb in numeric_pairs:
                    ba, ca = aff_a[qa.name]
                    bb, cb = aff_b[qb.name]
                    ea = z3.RealVal(_to_exact_fraction(ba))
                    for k, v in ca.items():
                        ea = ea + z3.RealVal(_to_exact_fraction(v)) * x_vars[k]
                    eb = z3.RealVal(_to_exact_fraction(bb))
                    for k, v in cb.items():
                        ea_key = b_to_a_in.get(k, k)
                        eb = eb + z3.RealVal(_to_exact_fraction(v)) * x_vars[ea_key]

                    s = z3.Solver()
                    s.add(*dom_cs)
                    s.add(z3.Or((ea - eb) > tol_q, (eb - ea) > tol_q))
                    chk = s.check()
                    if chk == z3.sat:
                        return {
                            "commutes": False,
                            "universal_proved": False,
                            "z3_proved": False,
                            "proof_scope": "finite_grid_check",
                            "omitted_nonlinear_constraints": omitted_nonlinear,
                            "lean_kernel_verified": False,
                            "solver_backend": "z3_smt_affine_commutativity_check",
                            "reason": f"z3_commutativity_counterexample_on_{qa.name}",
                            "counterexample": str(s.model()),
                        }
                    if chk != z3.unsat:
                        all_unsat = False
                if all_unsat:
                    z3_checked = True
                    affine_checked = True
                    solver_backend = "z3_smt_affine_commutativity_check"
            except ImportError:
                affine_checked = True
                solver_backend = "exact_rational_affine_commutativity_check"

    samples = path_a.dom.sample_admissible_grid(points_per_dim=grid_points_per_dim)
    if not samples:
        return {
            "commutes": False,
            "universal_proved": False,
            "z3_proved": False,
            "proof_scope": "finite_grid_check",
            "omitted_nonlinear_constraints": omitted_nonlinear,
            "lean_kernel_verified": False,
            "solver_backend": solver_backend,
            "reason": "empty_admissible_grid",
            "checked_grid_points": 0,
        }

    max_diff = 0.0
    for pt in samples:
        pt_b = _rename_state_by_position(pt, path_a.dom, path_b.dom)
        if not path_b.dom.contains(pt_b):
            return {
                "commutes": False,
                "universal_proved": False,
                "z3_proved": False,
                "proof_scope": "finite_grid_check",
                "omitted_nonlinear_constraints": omitted_nonlinear,
                "lean_kernel_verified": False,
                "solver_backend": solver_backend,
                "reason": "domain_mismatch_on_sample",
                "sample": pt,
            }
        out_a = path_a.forward_fn(pt)
        out_b = path_b.forward_fn(pt_b)
        for qa, qb in zip(path_a.cod.quantities, path_b.cod.quantities):
            va, vb = out_a[qa.name], out_b[qb.name]
            if qa.kind == "discrete_topology":
                if str(va) != str(vb):
                    return {
                        "commutes": False,
                        "universal_proved": False,
                        "z3_proved": False,
                        "proof_scope": "finite_grid_check",
                        "omitted_nonlinear_constraints": omitted_nonlinear,
                        "lean_kernel_verified": False,
                        "reason": f"discrete_mismatch:{va}!={vb}",
                        "sample": pt,
                    }
            else:
                fa, fb = float(va), float(vb)
                diff = abs(fa - fb)
                if not (math.isfinite(fa) and math.isfinite(fb) and math.isfinite(diff)) or diff > tol:
                    return {
                        "commutes": False,
                        "universal_proved": False,
                        "z3_proved": False,
                        "proof_scope": "finite_grid_check",
                        "omitted_nonlinear_constraints": omitted_nonlinear,
                        "lean_kernel_verified": False,
                        "max_discrepancy": diff,
                        "reason": f"numeric_discrepancy_exceeds_tol:{diff}>{tol}",
                        "sample": pt,
                    }
                max_diff = max(max_diff, diff)

    restricted_affine_verified = bool(both_bound_affine and affine_checked)
    proof_scope = (
        "bounded_exact_affine_domain_check"
        if restricted_affine_verified
        else "finite_grid_check"
    )
    return {
        "commutes": True,
        "universal_proved": False,
        "z3_proved": False,
        "bounded_affine_commutativity_verified": restricted_affine_verified,
        "affine_numeric_bounds_checked": affine_checked,
        "affine_z3_checked": z3_checked,
        "proof_scope": proof_scope,
        "omitted_nonlinear_constraints": omitted_nonlinear,
        "lean_kernel_verified": False,
        "solver_backend": solver_backend,
        "max_discrepancy": round(max_diff, 8),
        "checked_grid_points": len(samples),
    }


def verify_associativity_and_identity(
    f: CategoricalLawMorphism,
    g: CategoricalLawMorphism,
    h: CategoricalLawMorphism,
    *,
    tol: float = 1e-6,
) -> Dict[str, Any]:
    """Check `(h o g) o f == h o (g o f)` and `f o id_X == f == id_Y o f` on the verifier's declared scope."""
    left_assoc = (f >> g) >> h
    right_assoc = f >> (g >> h)
    assoc_res = verify_diagram_commutativity(left_assoc, right_assoc, tol=tol)
    left_id = identity_morphism(f.dom) >> f
    right_id = f >> identity_morphism(f.cod)
    lid_res = verify_diagram_commutativity(left_id, f, tol=tol)
    rid_res = verify_diagram_commutativity(right_id, f, tol=tol)
    return {
        "category_axioms_verified": bool(assoc_res["commutes"] and lid_res["commutes"] and rid_res["commutes"]),
        "associativity": assoc_res,
        "left_identity": lid_res,
        "right_identity": rid_res,
    }


_INHIBITORY_CASCADE_METALS = frozenset(
    {
        frozenset({"MG", "CA"}),
        frozenset({"MN", "CA"}),
        frozenset({"ZN", "CU"}),
    }
)


def _finite_nonbool_float(val: Any) -> Optional[float]:
    if isinstance(val, bool) or val is None:
        return None
    try:
        fv = float(val)
    except (TypeError, ValueError):
        return None
    return fv if math.isfinite(fv) else None


def _finite_ordered_pair(raw: Any) -> Optional[Tuple[float, float]]:
    if not isinstance(raw, (tuple, list)) or len(raw) != 2:
        return None
    lo = _finite_nonbool_float(raw[0])
    hi = _finite_nonbool_float(raw[1])
    if lo is None or hi is None or lo > hi:
        return None
    return (lo, hi)


@dataclasses.dataclass(frozen=True)
class DNAEndChemistryState:
    """
    Exact discrete DNA substrate/product state mirroring `FormalBio.DNAState` in Lean 4:
      - `topology`: `intact_dsDNA` | `lesion_dsDNA` | `ap_site_dsDNA` | `nicked_dsDNA` |
                    `gapped_dsDNA` | `ssDNA` | `r_loop` | `holliday_junction`
      - `end5`    : `intact_5p` | `po4_5p` | `oh_5p` | `drp_5p` | `adenylated_5p`
      - `end3`    : `intact_3p` | `oh_3p` | `po4_3p` | `pua_3p`
      - `lesion`  : `none` | `uracil` | `oxog8` | `abasic` | `methyl_c5` | `methyl_n6`
    """

    topology: str
    end5: str = "intact_5p"
    end3: str = "intact_3p"
    lesion: str = "none"

    def __post_init__(self) -> None:
        from FormalZym.verification.lean_bio_kernel import (
            VALID_END3_CHEM,
            VALID_END5_CHEM,
            VALID_LESION_TAGS,
            VALID_STRAND_TOPOLOGIES,
        )

        if self.topology not in VALID_STRAND_TOPOLOGIES:
            raise ValueError(f"Unsupported DNA strand topology {self.topology!r}.")
        if self.end5 not in VALID_END5_CHEM:
            raise ValueError(f"Unsupported 5'-end chemistry {self.end5!r}.")
        if self.end3 not in VALID_END3_CHEM:
            raise ValueError(f"Unsupported 3'-end chemistry {self.end3!r}.")
        if self.lesion not in VALID_LESION_TAGS:
            raise ValueError(f"Unsupported DNA lesion tag {self.lesion!r}.")

    def to_dict(self) -> Dict[str, str]:
        return {
            "topology": self.topology,
            "end5": self.end5,
            "end3": self.end3,
            "lesion": self.lesion,
        }


@dataclasses.dataclass(frozen=True)
class ElementaryEnzymaticMorphism:
    """Typed elementary DNA-processing enzymatic transformation with end-chemistry & buffer window."""

    name: str
    substrate: DNAEndChemistryState
    product: DNAEndChemistryState
    family_id: str = "dna_repair_glycosylases"
    ec_number: str = "3.2.2.27"
    delta_g_kcal_mol: float = -4.5
    ph_range: Tuple[float, float] = (7.0, 8.2)
    temp_c_range: Tuple[float, float] = (25.0, 42.0)
    ionic_strength_m_range: Tuple[float, float] = (0.05, 0.25)
    required_metals: Tuple[str, ...] = ("MG",)
    cofactor_consumed: Optional[str] = None
    cofactor_produced: Optional[str] = None

    @property
    def input(self) -> DNAEndChemistryState:
        return self.substrate

    @property
    def output(self) -> DNAEndChemistryState:
        return self.product

    def to_step_dict(self) -> Dict[str, Any]:
        return {
            "name": self.name,
            "family_id": self.family_id,
            "ec_number": self.ec_number,
            "input": self.substrate.to_dict(),
            "output": self.product.to_dict(),
            "delta_g_kcal_mol": self.delta_g_kcal_mol,
            "ph_range": self.ph_range,
            "temp_c_range": self.temp_c_range,
            "ionic_strength_m_range": self.ionic_strength_m_range,
            "required_metals": tuple(self.required_metals),
            "cofactor_consumed": self.cofactor_consumed,
            "cofactor_produced": self.cofactor_produced,
        }


def _require_conformal_rational(val: Any, field_name: str) -> Fraction:
    """Validate finite non-boolean physical scalar and convert to exact `Fraction` without truncation."""
    return _to_exact_fraction(val, field_name=field_name)


def _require_conformal_range_pair(raw: Any, field_name: str) -> Tuple[float, float]:
    if (
        isinstance(raw, (bool, str, bytes, Mapping))
        or not isinstance(raw, Sequence)
        or len(raw) != 2
    ):
        raise ValueError(f"{field_name} must be a 2-element ordered numeric interval, got {raw!r}.")
    lo_q = _require_conformal_rational(raw[0], f"{field_name}[0]")
    hi_q = _require_conformal_rational(raw[1], f"{field_name}[1]")
    if lo_q > hi_q:
        raise ValueError(f"{field_name} lower bound {float(lo_q)} exceeds upper bound {float(hi_q)}.")
    return (float(lo_q), float(hi_q))


@dataclasses.dataclass(frozen=True)
class ConformalEnzymeEnvelope:
    """
    Split-Conformal kinetic & thermodynamic envelope for one enzyme in a multi-step cascade:
      - `vmax_lo_um_s`, `vmax_hi_um_s`: `(1 - alpha)` conformal interval `[Vmax^lo, Vmax^hi]` (`uM / s`)
      - `km_lo_um`, `km_hi_um`        : `(1 - alpha)` conformal interval `[KM^lo, KM^hi]` (`uM`)
      - `alpha`                       : per-enzyme conformal miscoverage rate in `(0, 1)`
      - `delta_g_kcal_mol`            : standard reaction Gibbs free-energy change (`< 0 kcal/mol`)
      - `enzyme_conc_um`              : optional total active enzyme concentration `[E]_0 > 0` (`uM`)
    """

    name: str
    substrate: DNAEndChemistryState
    product: DNAEndChemistryState
    vmax_lo_um_s: float
    vmax_hi_um_s: float
    km_lo_um: float
    km_hi_um: float
    alpha: float = 0.05
    delta_g_kcal_mol: float = -5.0
    ph_range: Tuple[float, float] = (7.0, 8.2)
    temp_c_range: Tuple[float, float] = (25.0, 42.0)
    ionic_strength_m_range: Tuple[float, float] = (0.05, 0.25)
    required_metals: Tuple[str, ...] = ("MG",)
    family_id: str = "dna_repair_glycosylases"
    ec_number: str = "3.2.2.27"
    enzyme_conc_um: Optional[float] = None

    def __post_init__(self) -> None:
        label = str(self.name or "ConformalEnzymeEnvelope")
        if not isinstance(self.substrate, DNAEndChemistryState):
            if isinstance(self.substrate, Mapping):
                object.__setattr__(self, "substrate", _coerce_dna_end_state(self.substrate))
            else:
                raise ValueError(f"{label}.substrate must be DNAEndChemistryState or Mapping.")
        if not isinstance(self.product, DNAEndChemistryState):
            if isinstance(self.product, Mapping):
                object.__setattr__(self, "product", _coerce_dna_end_state(self.product))
            else:
                raise ValueError(f"{label}.product must be DNAEndChemistryState or Mapping.")

        vlo_q = _require_conformal_rational(self.vmax_lo_um_s, f"{label}.vmax_lo_um_s")
        vhi_q = _require_conformal_rational(self.vmax_hi_um_s, f"{label}.vmax_hi_um_s")
        if vlo_q <= 0 or vhi_q <= 0 or vlo_q > vhi_q:
            raise ValueError(
                f"{label}: require 0 < vmax_lo_um_s <= vmax_hi_um_s, "
                f"got [{self.vmax_lo_um_s!r}, {self.vmax_hi_um_s!r}]."
            )

        klo_q = _require_conformal_rational(self.km_lo_um, f"{label}.km_lo_um")
        khi_q = _require_conformal_rational(self.km_hi_um, f"{label}.km_hi_um")
        if klo_q < 0 or khi_q <= 0 or klo_q > khi_q:
            raise ValueError(
                f"{label}: require 0 <= km_lo_um <= km_hi_um with km_hi_um > 0, "
                f"got [{self.km_lo_um!r}, {self.km_hi_um!r}]."
            )

        if self.enzyme_conc_um is not None:
            econc_q = _require_conformal_rational(self.enzyme_conc_um, f"{label}.enzyme_conc_um")
            if econc_q <= 0:
                raise ValueError(f"{label}: require enzyme_conc_um > 0, got {self.enzyme_conc_um!r}.")

        alp_q = _require_conformal_rational(self.alpha, f"{label}.alpha")
        if not (Fraction(0, 1) < alp_q < Fraction(1, 1)):
            raise ValueError(
                f"{label}: conformal miscoverage alpha must satisfy 0 < alpha < 1, got {self.alpha!r}."
            )

        dg_q = _require_conformal_rational(self.delta_g_kcal_mol, f"{label}.delta_g_kcal_mol")
        if dg_q >= 0:
            raise ValueError(
                f"{label}: thermodynamic forward dissipation requires delta_g_kcal_mol < 0, "
                f"got {self.delta_g_kcal_mol!r}."
            )

        _require_conformal_range_pair(self.ph_range, f"{label}.ph_range")
        _require_conformal_range_pair(self.temp_c_range, f"{label}.temp_c_range")
        _require_conformal_range_pair(self.ionic_strength_m_range, f"{label}.ionic_strength_m_range")

        if isinstance(self.required_metals, (bool, str, bytes)) or not isinstance(self.required_metals, Sequence):
            raise ValueError(f"{label}.required_metals must be a tuple/list of metal symbols.")

    @property
    def vmax_lo(self) -> float:
        return self.vmax_lo_um_s

    @property
    def vmax_hi(self) -> float:
        return self.vmax_hi_um_s

    @property
    def km_lo(self) -> float:
        return self.km_lo_um

    @property
    def km_hi(self) -> float:
        return self.km_hi_um


def _coerce_dna_end_state(raw: Union[DNAEndChemistryState, Mapping[str, Any]]) -> DNAEndChemistryState:
    if isinstance(raw, DNAEndChemistryState):
        return raw
    if not isinstance(raw, Mapping):
        raise TypeError(f"Expected DNAEndChemistryState or Mapping, got {type(raw).__name__}.")
    return DNAEndChemistryState(
        topology=str(raw.get("topology") or ""),
        end5=str(raw.get("end5") or "intact_5p"),
        end3=str(raw.get("end3") or "intact_3p"),
        lesion=str(raw.get("lesion") or "none"),
    )


def _coerce_elementary_step(
    raw: Union[ElementaryEnzymaticMorphism, Mapping[str, Any]],
    idx: int,
) -> ElementaryEnzymaticMorphism:
    if isinstance(raw, ElementaryEnzymaticMorphism):
        return raw
    if not isinstance(raw, Mapping):
        raise TypeError(f"step[{idx}] must be ElementaryEnzymaticMorphism or Mapping.")
    sub_raw = raw.get("substrate") if raw.get("substrate") is not None else raw.get("input")
    prod_raw = raw.get("product") if raw.get("product") is not None else raw.get("output")
    return ElementaryEnzymaticMorphism(
        name=str(raw.get("name") or f"step_{idx}"),
        substrate=_coerce_dna_end_state(sub_raw),  # type: ignore[arg-type]
        product=_coerce_dna_end_state(prod_raw),  # type: ignore[arg-type]
        family_id=str(raw.get("family_id") or "dna_repair_glycosylases"),
        ec_number=str(raw.get("ec_number") or "3.2.2.27"),
        delta_g_kcal_mol=raw.get("delta_g_kcal_mol", -4.5),
        ph_range=tuple(raw.get("ph_range", (7.0, 8.2))),  # type: ignore[arg-type]
        temp_c_range=tuple(raw.get("temp_c_range", (25.0, 42.0))),  # type: ignore[arg-type]
        ionic_strength_m_range=tuple(raw.get("ionic_strength_m_range", (0.05, 0.25))),  # type: ignore[arg-type]
        required_metals=tuple(raw.get("required_metals", ("MG",))),
        cofactor_consumed=raw.get("cofactor_consumed"),
        cofactor_produced=raw.get("cofactor_produced"),
    )


def verify_dna_end_chemistry_cascade(
    steps: Sequence[Union[ElementaryEnzymaticMorphism, Mapping[str, Any]]],
    *,
    verify_with_lean: bool = True,
    verify_lean: Optional[bool] = None,
) -> Dict[str, Any]:
    """
    Verify sequential DNA topology, 5'/3' end-chemistry, lesion-tag, buffer/metal compatibility,
    and Gibbs free-energy dissipation across an ordered enzymatic pathway, backed by real
    Lean 4.12.0 `FormalBio` theorem proving (both positive proofs and `¬ composable` refutations).
    Whenever `eff_verify_lean=True` and Lean is unverified (`not_executed` or `execution_failed`),
    top-level `verified`, `composable`, and `formal_end_chemistry_valid` are set to `False`.
    """
    from FormalZym.verification.lean_bio_kernel import prove_dna_end_chemistry_chain_in_lean

    eff_verify_lean = verify_with_lean if verify_lean is None else bool(verify_lean)

    if not steps:
        return {
            "verified": False,
            "composable": False,
            "formal_end_chemistry_valid": False,
            "python_chemistry_composable": False,
            "end_chemistry_matched": False,
            "execution_status": "execution_failed",
            "eligible_as_formal_evidence": False,
            "lean_kernel_verified": False,
            "lean_refutation_verified": False,
            "failure_stage": "empty_cascade",
            "mismatch_stage": "empty_cascade",
            "first_mismatch": None,
            "mismatch_reason": "empty_enzymatic_cascade",
        }

    try:
        parsed_steps = [_coerce_elementary_step(s, idx) for idx, s in enumerate(steps)]
    except (TypeError, ValueError) as exc:
        return {
            "verified": False,
            "composable": False,
            "formal_end_chemistry_valid": False,
            "python_chemistry_composable": False,
            "end_chemistry_matched": False,
            "execution_status": "execution_failed",
            "eligible_as_formal_evidence": False,
            "lean_kernel_verified": False,
            "lean_refutation_verified": False,
            "failure_stage": "invalid_dna_state_or_step_schema",
            "mismatch_stage": "invalid_dna_state_or_step_schema",
            "first_mismatch": None,
            "mismatch_reason": str(exc),
        }

    ph_lo, ph_hi = -math.inf, math.inf
    t_lo, t_hi = -math.inf, math.inf
    i_lo, i_hi = -math.inf, math.inf
    all_metals: set[str] = set()
    total_dg_q = Fraction(0, 1)
    dissipative = True

    for idx, st in enumerate(parsed_steps):
        dg_f = _finite_nonbool_float(st.delta_g_kcal_mol)
        ph_pair = _finite_ordered_pair(st.ph_range)
        t_pair = _finite_ordered_pair(st.temp_c_range)
        i_pair = _finite_ordered_pair(st.ionic_strength_m_range)
        if dg_f is None or ph_pair is None or t_pair is None or i_pair is None:
            return {
                "verified": False,
                "composable": False,
                "formal_end_chemistry_valid": False,
                "python_chemistry_composable": False,
                "end_chemistry_matched": False,
                "execution_status": "execution_failed",
                "eligible_as_formal_evidence": False,
                "lean_kernel_verified": False,
                "lean_refutation_verified": False,
                "failure_stage": "non_finite_step_parameter",
                "mismatch_stage": "non_finite_step_parameter",
                "first_mismatch": None,
                "mismatch_index": idx,
                "mismatch_reason": f"non_finite_or_inverted_bounds_at_step_{idx}:{st.name}",
            }
        if dg_f >= 0.0:
            dissipative = False
        total_dg_q += _to_exact_fraction(dg_f)
        ph_lo, ph_hi = max(ph_lo, ph_pair[0]), min(ph_hi, ph_pair[1])
        t_lo, t_hi = max(t_lo, t_pair[0]), min(t_hi, t_pair[1])
        i_lo, i_hi = max(i_lo, i_pair[0]), min(i_hi, i_pair[1])
        for m in st.required_metals:
            ms = str(m).strip().upper()
            if ms and ms != "NONE":
                all_metals.add(ms)

    buffer_ok = bool(ph_lo <= ph_hi and t_lo <= t_hi and i_lo <= i_hi and i_hi >= 0.0)
    metals_ok = True
    metal_conflict: Optional[str] = None
    metals_sorted = sorted(all_metals)
    for i_m, ma in enumerate(metals_sorted):
        for mb in metals_sorted[i_m + 1 :]:
            if frozenset({ma, mb}) in _INHIBITORY_CASCADE_METALS:
                metals_ok = False
                metal_conflict = f"inhibitory_metal_conflict:{ma}_vs_{mb}"
                break

    mismatch_idx: Optional[int] = None
    mismatch_reason: Optional[str] = None
    first_mismatch: Optional[Dict[str, Any]] = None
    for idx in range(len(parsed_steps) - 1):
        out_st = parsed_steps[idx].product
        in_next = parsed_steps[idx + 1].substrate
        if out_st != in_next:
            mismatch_idx = idx
            diffs: List[str] = []
            for attr in ("topology", "end5", "end3", "lesion"):
                v_out = getattr(out_st, attr)
                v_in = getattr(in_next, attr)
                if v_out != v_in:
                    diffs.append(f"{attr}:{v_out}!={v_in}")
            mismatch_reason = (
                f"end_chemistry_mismatch_between_{parsed_steps[idx].name}_and_{parsed_steps[idx + 1].name}:"
                + ",".join(diffs)
            )
            first_mismatch = {
                "junction_index": idx,
                "upstream_step": parsed_steps[idx].name,
                "downstream_step": parsed_steps[idx + 1].name,
                "upstream_product": out_st.to_dict(),
                "downstream_substrate": in_next.to_dict(),
                "mismatched_fields": diffs,
                "reason": mismatch_reason,
            }
            break

    end_chem_ok = mismatch_idx is None
    thermo_dissipative_ok = bool(dissipative and total_dg_q < 0)
    pre_lean_ok = bool(end_chem_ok and thermo_dissipative_ok and buffer_ok and metals_ok)
    mismatch_stage: Optional[str] = None
    if not end_chem_ok:
        mismatch_stage = "end_chemistry"
    elif not metals_ok:
        mismatch_stage = "metal_cofactor_conflict"
    elif not buffer_ok:
        mismatch_stage = "buffer_window_disjoint"
    elif not thermo_dissipative_ok:
        mismatch_stage = "non_dissipative_thermodynamics"
    overall_ok = pre_lean_ok
    execution_status = "computation_completed" if pre_lean_ok else "execution_failed"
    step_dicts = [st.to_step_dict() for st in parsed_steps]

    lean_verified = False
    lean_refutation = False
    lean_digest: Optional[str] = None
    lean_audit: Optional[Dict[str, Any]] = None

    if eff_verify_lean:
        if pre_lean_ok:
            lean_audit = prove_dna_end_chemistry_chain_in_lean(
                step_dicts,
                expected_final_state=parsed_steps[-1].product.to_dict(),
                expect_composable=True,
            )
            lean_verified = bool(lean_audit.get("lean_kernel_verified", False))
            lean_digest = lean_audit.get("lean_proof_digest")
            if lean_verified:
                overall_ok = True
                execution_status = "software_integrity_passed"
            else:
                overall_ok = False
                raw_exec = str(lean_audit.get("execution_status") or "execution_failed")
                execution_status = "not_executed" if raw_exec == "not_executed" else "execution_failed"
        elif not end_chem_ok and dissipative:
            overall_ok = False
            lean_audit = prove_dna_end_chemistry_chain_in_lean(
                step_dicts,
                expect_composable=False,
            )
            lean_refutation = bool(lean_audit.get("lean_kernel_verified", False))
            lean_digest = lean_audit.get("lean_proof_digest")
            raw_exec = str(lean_audit.get("execution_status") or "execution_failed")
            execution_status = "not_executed" if raw_exec == "not_executed" else "execution_failed"
        else:
            overall_ok = False
            execution_status = "execution_failed"

    failure_reason = (
        None
        if overall_ok
        else (
            mismatch_reason
            or metal_conflict
            or ("empty_buffer_assay_intersection" if not buffer_ok else None)
            or (
                "non_dissipative_gibbs_free_energy"
                if (not dissipative or total_dg_q >= 0)
                else str((lean_audit or {}).get("status_reason") or "lean_verification_failed")
            )
        )
    )

    return {
        "verified": overall_ok,
        "composable": overall_ok,
        "formal_end_chemistry_valid": overall_ok,
        "python_chemistry_composable": pre_lean_ok,
        "end_chemistry_matched": end_chem_ok,
        "buffer_window_nonempty": buffer_ok,
        "metals_compatible": metals_ok,
        "thermodynamically_dissipative": thermo_dissipative_ok,
        "execution_status": execution_status,
        "eligible_as_formal_evidence": bool(
            eff_verify_lean and overall_ok and lean_verified and execution_status == "software_integrity_passed"
        ),
        "initial_state": parsed_steps[0].substrate.to_dict(),
        "final_state": parsed_steps[-1].product.to_dict() if end_chem_ok else None,
        "total_delta_g_kcal_mol": round(float(total_dg_q), 4),
        "assay_overlap": (
            {
                "ph_range": (round(ph_lo, 2), round(ph_hi, 2)),
                "temp_c_range": (round(t_lo, 1), round(t_hi, 1)),
                "ionic_strength_m_range": (round(i_lo, 3), round(i_hi, 3)),
            }
            if buffer_ok
            else None
        ),
        "mismatch_stage": mismatch_stage,
        "first_mismatch": first_mismatch,
        "mismatch_index": mismatch_idx,
        "mismatch_reason": failure_reason,
        "lean_kernel_verified": lean_verified,
        "lean_refutation_verified": lean_refutation,
        "lean_proof_digest": lean_digest,
        "lean_audit": lean_audit,
    }


def _coerce_conformal_envelope(
    raw: Union[ConformalEnzymeEnvelope, Mapping[str, Any]],
    idx: int,
) -> ConformalEnzymeEnvelope:
    if isinstance(raw, ConformalEnzymeEnvelope):
        return raw
    if not isinstance(raw, Mapping):
        raise ValueError(f"envelope[{idx}] must be ConformalEnzymeEnvelope or Mapping, got {type(raw).__name__}.")
    name = str(raw.get("name") or f"enzyme_{idx}")
    sub_raw = raw["substrate"] if "substrate" in raw else raw.get("input")
    prod_raw = raw["product"] if "product" in raw else raw.get("output")
    try:
        sub_state = _coerce_dna_end_state(sub_raw)  # type: ignore[arg-type]
        prod_state = _coerce_dna_end_state(prod_raw)  # type: ignore[arg-type]
    except TypeError as exc:
        raise ValueError(f"envelope[{idx}] ({name}): invalid DNA end-chemistry state ({exc}).") from exc

    e_conc: Any = None
    for ec_key in ("enzyme_conc_um", "enzyme_conc", "e0_um"):
        if ec_key in raw:
            e_conc = raw[ec_key]
            if e_conc is None:
                raise ValueError(f"envelope[{idx}] ({name}).{ec_key} cannot be None when explicitly specified.")
            break

    v_lo = raw["vmax_lo_um_s"] if "vmax_lo_um_s" in raw else raw.get("vmax_lo")
    v_hi = raw["vmax_hi_um_s"] if "vmax_hi_um_s" in raw else raw.get("vmax_hi")
    if v_lo is None and v_hi is None and e_conc is not None and ("kcat_lo_s_inv" in raw or "kcat_lo" in raw):
        ec_q = _require_conformal_rational(e_conc, f"envelope[{idx}].enzyme_conc_um")
        if ec_q <= 0:
            raise ValueError(f"envelope[{idx}] ({name}): require enzyme_conc > 0, got {e_conc!r}.")
        kc_lo_raw = raw["kcat_lo_s_inv"] if "kcat_lo_s_inv" in raw else raw.get("kcat_lo")
        kc_hi_raw = raw["kcat_hi_s_inv"] if "kcat_hi_s_inv" in raw else raw.get("kcat_hi")
        kc_lo_q = _require_conformal_rational(kc_lo_raw, f"envelope[{idx}].kcat_lo")
        kc_hi_q = _require_conformal_rational(kc_hi_raw, f"envelope[{idx}].kcat_hi")
        v_lo = kc_lo_q * ec_q
        v_hi = kc_hi_q * ec_q

    k_lo = raw["km_lo_um"] if "km_lo_um" in raw else raw.get("km_lo")
    k_hi = raw["km_hi_um"] if "km_hi_um" in raw else raw.get("km_hi")

    ph_pair = _require_conformal_range_pair(raw["ph_range"] if "ph_range" in raw else (7.0, 8.2), f"{name}.ph_range")
    t_pair = _require_conformal_range_pair(raw["temp_c_range"] if "temp_c_range" in raw else (25.0, 42.0), f"{name}.temp_c_range")
    i_pair = _require_conformal_range_pair(
        raw["ionic_strength_m_range"] if "ionic_strength_m_range" in raw else (0.05, 0.25),
        f"{name}.ionic_strength_m_range",
    )
    metals_raw = raw["required_metals"] if "required_metals" in raw else ("MG",)
    if isinstance(metals_raw, (bool, str, bytes)) or not isinstance(metals_raw, Sequence):
        raise ValueError(f"{name}.required_metals must be a sequence of metal symbols.")

    return ConformalEnzymeEnvelope(
        name=name,
        substrate=sub_state,
        product=prod_state,
        vmax_lo_um_s=v_lo,  # type: ignore[arg-type]
        vmax_hi_um_s=v_hi,  # type: ignore[arg-type]
        km_lo_um=k_lo,  # type: ignore[arg-type]
        km_hi_um=k_hi,  # type: ignore[arg-type]
        alpha=raw["alpha"] if "alpha" in raw else 0.05,
        delta_g_kcal_mol=raw["delta_g_kcal_mol"] if "delta_g_kcal_mol" in raw else -5.0,
        ph_range=ph_pair,
        temp_c_range=t_pair,
        ionic_strength_m_range=i_pair,
        required_metals=tuple(str(m) for m in metals_raw),
        family_id=str(raw.get("family_id") or "dna_repair_glycosylases"),
        ec_number=str(raw.get("ec_number") or "3.2.2.27"),
        enzyme_conc_um=e_conc,
    )


def _resolve_cytotoxic_caps(
    caps_raw: Optional[Union[Sequence[Any], Mapping[Any, Any], float, int]],
    envs: Sequence[ConformalEnzymeEnvelope],
) -> List[Fraction]:
    n_junc = max(0, len(envs) - 1)
    if n_junc == 0:
        return []
    if caps_raw is None:
        return [Fraction(1, 1) for _ in range(n_junc)]
    if isinstance(caps_raw, bool):
        raise ValueError("cytotoxic_intermediate_caps_um cannot be a boolean.")
    if isinstance(caps_raw, (int, float, Fraction)):
        q = _require_conformal_rational(caps_raw, "cytotoxic_intermediate_caps_um")
        if q <= 0:
            raise ValueError(f"cytotoxic_intermediate_caps_um must be > 0, got {caps_raw!r}.")
        return [q for _ in range(n_junc)]
    if isinstance(caps_raw, Mapping):
        for k_map, v_map in caps_raw.items():
            q_chk = _require_conformal_rational(v_map, f"cytotoxic_intermediate_caps_um[{k_map!r}]")
            if q_chk <= 0:
                raise ValueError(
                    f"cytotoxic_intermediate_caps_um[{k_map!r}] must be > 0, got {v_map!r}."
                )
        resolved: List[Fraction] = []
        for idx in range(n_junc):
            inter_state = envs[idx].product
            val: Any = None
            for cand_k in (
                idx,
                str(idx),
                envs[idx].name,
                f"{envs[idx].name}->{envs[idx + 1].name}",
                inter_state.topology,
                inter_state.end5,
                inter_state.end3,
                inter_state.lesion,
                "default",
            ):
                if cand_k in caps_raw:
                    val = caps_raw[cand_k]
                    break
            if val is None:
                val = 1.0
            q_val = _require_conformal_rational(val, f"cytotoxic_intermediate_caps_um[{idx}]")
            if q_val <= 0:
                raise ValueError(f"cytotoxic_intermediate_caps_um[{idx}] must be > 0, got {val!r}.")
            resolved.append(q_val)
        return resolved
    if isinstance(caps_raw, (str, bytes)):
        raise ValueError("cytotoxic_intermediate_caps_um cannot be a string or bytes.")
    if isinstance(caps_raw, Sequence):
        if len(caps_raw) != n_junc:
            raise ValueError(
                f"cytotoxic_intermediate_caps_um length ({len(caps_raw)}) must match "
                f"cascade junction count ({n_junc})."
            )
        resolved = []
        for idx, item in enumerate(caps_raw):
            q_item = _require_conformal_rational(item, f"cytotoxic_intermediate_caps_um[{idx}]")
            if q_item <= 0:
                raise ValueError(
                    f"cytotoxic_intermediate_caps_um[{idx}] must be > 0, got {item!r}."
                )
            resolved.append(q_item)
        return resolved
    raise ValueError(f"Unsupported cytotoxic_intermediate_caps_um container type: {type(caps_raw).__name__}.")


def compose_conformal_kinetic_cascade(
    envelopes: Sequence[Union[ConformalEnzymeEnvelope, Mapping[str, Any]]],
    *,
    cytotoxic_intermediate_caps_um: Optional[Union[Sequence[Any], Mapping[Any, Any], float, int]] = None,
    initial_substrate_um: Optional[float] = None,
    calibration_mode: str = "joint_box",
    verify_with_lean: bool = True,
    verify_lean: Optional[bool] = None,
) -> Dict[str, Any]:
    """
    Compose an `m`-enzyme Split-Conformal Michaelis-Menten cascade with triple exact
    `fractions.Fraction` + `z3-solver` + `Lean 4.12.0` verification of:
      1. Sequential DNA 5'/3' end-chemistry, topology, metal, and buffer-window intersection,
      2. Steady-state clearance capacity `Vmax_k^hi < Vmax_{k+1}^lo`, saturating flux capacity
         `J_sat = min_k Vmax_k^lo` alongside optional substrate-conditioned Michaelis-Menten
         steady-state flux `J_MM^lo([S]_0) = min(Vmax_1^lo * [S]_0 / (KM_1^hi + [S]_0), J_sat)`,
         and cytotoxic intermediate concentration upper bounds
         `[I_k]* <= (KM_{k+1}^hi * Vmax_k^hi) / (Vmax_{k+1}^lo - Vmax_k^hi) <= I_{crit,k}`,
      3. Conformal confidence lower bound `1 - sum_{k=1}^m alpha_{eff,k} > 0` under either
         joint 2D box calibration (`calibration_mode="joint_box"`, `alpha_{eff,k} = alpha_k`)
         or independent marginal `(1 - alpha_k)` intervals (`calibration_mode="separate_marginal"`,
         2-parameter Bonferroni budget `alpha_{eff,k} = 2 * alpha_k`),
      4. Monotonic Haldane / Gibbs free-energy dissipation `DeltaG_k < 0` at every step.

    Whenever `eff_verify_lean=True` and Lean is unverified (`not_executed` or `execution_failed`),
    returns `verified=False, composable=False, conformal_flux_safe=False, feasible=False` with
    honest `execution_status` (`"not_executed"` or `"execution_failed"`).
    """
    from FormalZym.verification.lean_bio_kernel import prove_conformal_cascade_flux_in_lean

    eff_verify_lean = verify_with_lean if verify_lean is None else bool(verify_lean)

    if not isinstance(calibration_mode, str) or calibration_mode not in ("joint_box", "separate_marginal"):
        raise ValueError(
            f"Unsupported calibration_mode={calibration_mode!r}; expected 'joint_box' or 'separate_marginal'."
        )

    s0_q: Optional[Fraction] = None
    if initial_substrate_um is not None:
        if isinstance(initial_substrate_um, (bool, str, bytes)) or not isinstance(
            initial_substrate_um, (int, float, Fraction)
        ):
            raise ValueError(
                f"initial_substrate_um must be a finite positive real number, got {initial_substrate_um!r}."
            )
        s0_q = _require_conformal_rational(initial_substrate_um, "initial_substrate_um")
        if s0_q <= 0:
            raise ValueError(
                f"initial_substrate_um must be finite and > 0, got {initial_substrate_um!r}."
            )

    if envelopes is None:
        raise ValueError("envelopes cannot be None; conformal kinetic cascade requires at least 2 steps.")
    if isinstance(envelopes, (Mapping, str, bytes)):
        raise TypeError("envelopes must be an ordered sequence of step envelopes, not a Mapping or string.")
    try:
        raw_envelopes = list(envelopes)
    except TypeError as exc:
        raise TypeError("envelopes must be an iterable sequence of step envelopes.") from exc

    if len(raw_envelopes) < 2:
        raise ValueError(
            f"Conformal kinetic cascade requires at least 2 enzymatic steps, got {len(raw_envelopes)}."
        )

    envs = [_coerce_conformal_envelope(e, idx) for idx, e in enumerate(raw_envelopes)]

    vmax_lo_qs: List[Fraction] = []
    vmax_hi_qs: List[Fraction] = []
    km_lo_qs: List[Fraction] = []
    km_hi_qs: List[Fraction] = []
    alpha_qs: List[Fraction] = []
    dg_qs: List[Fraction] = []

    for idx, env in enumerate(envs):
        vmax_lo_qs.append(_require_conformal_rational(env.vmax_lo_um_s, f"step[{idx}].vmax_lo_um_s"))
        vmax_hi_qs.append(_require_conformal_rational(env.vmax_hi_um_s, f"step[{idx}].vmax_hi_um_s"))
        km_lo_qs.append(_require_conformal_rational(env.km_lo_um, f"step[{idx}].km_lo_um"))
        km_hi_qs.append(_require_conformal_rational(env.km_hi_um, f"step[{idx}].km_hi_um"))
        alpha_qs.append(_require_conformal_rational(env.alpha, f"step[{idx}].alpha"))
        dg_qs.append(_require_conformal_rational(env.delta_g_kcal_mol, f"step[{idx}].delta_g_kcal_mol"))

    if calibration_mode == "separate_marginal":
        eff_alpha_qs = [Fraction(2, 1) * a_q for a_q in alpha_qs]
    else:
        eff_alpha_qs = list(alpha_qs)

    total_alpha_q = sum(eff_alpha_qs, Fraction(0, 1))
    if any(a_q >= Fraction(1, 1) for a_q in eff_alpha_qs) or total_alpha_q >= Fraction(1, 1):
        raise ValueError(
            f"Joint conformal miscoverage budget exhausted ({calibration_mode}): "
            f"total_alpha = {float(total_alpha_q):.6f} >= 1.0."
        )

    caps_qs = _resolve_cytotoxic_caps(cytotoxic_intermediate_caps_um, envs)

    # Check 1: Sequential DNA 5'/3' end-chemistry, buffer intersection, & metal compatibility
    elem_steps = [
        ElementaryEnzymaticMorphism(
            name=e.name,
            substrate=e.substrate,
            product=e.product,
            family_id=e.family_id,
            ec_number=e.ec_number,
            delta_g_kcal_mol=e.delta_g_kcal_mol,
            ph_range=e.ph_range,
            temp_c_range=e.temp_c_range,
            ionic_strength_m_range=e.ionic_strength_m_range,
            required_metals=e.required_metals,
        )
        for e in envs
    ]
    end_chem_rep = verify_dna_end_chemistry_cascade(elem_steps, verify_with_lean=eff_verify_lean)
    if not end_chem_rep["composable"]:
        phys_chem_ok = bool(
            end_chem_rep.get("end_chemistry_matched")
            and end_chem_rep.get("buffer_window_nonempty")
            and end_chem_rep.get("metals_compatible")
            and end_chem_rep.get("thermodynamically_dissipative")
        )
        raw_ec_exec = str(end_chem_rep.get("execution_status") or "execution_failed")
        if eff_verify_lean and phys_chem_ok:
            eff_exec = "not_executed" if raw_ec_exec == "not_executed" else "execution_failed"
            fail_stage = "lean4_not_executed" if eff_exec == "not_executed" else "lean4_kernel_rejected"
        else:
            eff_exec = "execution_failed"
            fail_stage = "end_chemistry_or_buffer_incompatible"
        return {
            "verified": False,
            "composable": False,
            "conformal_flux_safe": False,
            "feasible": False,
            "calibration_mode": calibration_mode,
            "execution_status": eff_exec,
            "eligible_as_formal_evidence": False,
            "steady_state_flux_lower_bound_um_s": None,
            "saturating_vmax_capacity_lower_bound_um_s": None,
            "flux_lower_bound_regime": None,
            "initial_substrate_um": round(float(s0_q), 6) if s0_q is not None else None,
            "max_intermediate_upper_bound_um": None,
            "joint_conformal_confidence_lower_bound": None,
            "total_alpha_budget": round(float(total_alpha_q), 6),
            "total_delta_g_kcal_mol": round(float(sum(dg_qs, Fraction(0, 1))), 4),
            "junctions": [],
            "assay_overlap": end_chem_rep.get("assay_overlap"),
            "initial_state": end_chem_rep.get("initial_state"),
            "final_state": end_chem_rep.get("final_state"),
            "z3_verified": False,
            "lean_kernel_verified": False,
            "lean_proof_digest": end_chem_rep.get("lean_proof_digest"),
            "failure_stage": fail_stage,
            "failed_junction_index": end_chem_rep.get("mismatch_index"),
            "reason": end_chem_rep.get("mismatch_reason") or "end_chemistry_mismatch",
            "end_chemistry_report": end_chem_rep,
            "lean_flux_audit": None,
        }

    # Check 2: Exact rational steady-state clearance capacity & cytotoxic intermediate bounds
    junction_reports: List[Dict[str, Any]] = []
    junction_obligations: List[Dict[str, Fraction]] = []
    for k in range(len(envs) - 1):
        v_up_hi = vmax_hi_qs[k]
        v_dn_lo = vmax_lo_qs[k + 1]
        km_dn_hi = km_hi_qs[k + 1]
        i_cap = caps_qs[k]

        if v_up_hi >= v_dn_lo:
            return {
                "verified": False,
                "composable": False,
                "conformal_flux_safe": False,
                "feasible": False,
                "calibration_mode": calibration_mode,
                "execution_status": "execution_failed",
                "eligible_as_formal_evidence": False,
                "steady_state_flux_lower_bound_um_s": None,
                "saturating_vmax_capacity_lower_bound_um_s": None,
                "flux_lower_bound_regime": None,
                "initial_substrate_um": round(float(s0_q), 6) if s0_q is not None else None,
                "max_intermediate_upper_bound_um": None,
                "joint_conformal_confidence_lower_bound": None,
                "total_alpha_budget": round(float(total_alpha_q), 6),
                "total_delta_g_kcal_mol": round(float(sum(dg_qs, Fraction(0, 1))), 4),
                "junctions": junction_reports,
                "assay_overlap": end_chem_rep.get("assay_overlap"),
                "initial_state": end_chem_rep.get("initial_state"),
                "final_state": end_chem_rep.get("final_state"),
                "z3_verified": False,
                "lean_kernel_verified": False,
                "lean_proof_digest": None,
                "failure_stage": "downstream_clearance_bottleneck",
                "failed_junction_index": k,
                "reason": (
                    f"upstream_vmax_hi({float(v_up_hi):.4f})>=downstream_vmax_lo({float(v_dn_lo):.4f})"
                    f"_at_{envs[k].name}->{envs[k + 1].name}"
                ),
                "end_chemistry_report": end_chem_rep,
                "lean_flux_audit": None,
            }

        i_upper_q = (km_dn_hi * v_up_hi) / (v_dn_lo - v_up_hi)
        if i_upper_q > i_cap:
            return {
                "verified": False,
                "composable": False,
                "conformal_flux_safe": False,
                "feasible": False,
                "calibration_mode": calibration_mode,
                "execution_status": "execution_failed",
                "eligible_as_formal_evidence": False,
                "steady_state_flux_lower_bound_um_s": None,
                "saturating_vmax_capacity_lower_bound_um_s": None,
                "flux_lower_bound_regime": None,
                "initial_substrate_um": round(float(s0_q), 6) if s0_q is not None else None,
                "max_intermediate_upper_bound_um": round(float(i_upper_q), 6),
                "joint_conformal_confidence_lower_bound": None,
                "total_alpha_budget": round(float(total_alpha_q), 6),
                "total_delta_g_kcal_mol": round(float(sum(dg_qs, Fraction(0, 1))), 4),
                "junctions": junction_reports,
                "assay_overlap": end_chem_rep.get("assay_overlap"),
                "initial_state": end_chem_rep.get("initial_state"),
                "final_state": end_chem_rep.get("final_state"),
                "z3_verified": False,
                "lean_kernel_verified": False,
                "lean_proof_digest": None,
                "failure_stage": "cytotoxic_intermediate_cap_exceeded",
                "failed_junction_index": k,
                "intermediate_upper_bound_um": round(float(i_upper_q), 6),
                "cytotoxic_cap_um": round(float(i_cap), 6),
                "reason": (
                    f"steady_state_intermediate_upper_bound({float(i_upper_q):.4f}uM)"
                    f">cap({float(i_cap):.4f}uM)_at_{envs[k].name}->{envs[k + 1].name}"
                ),
                "end_chemistry_report": end_chem_rep,
                "lean_flux_audit": None,
            }

        junction_obligations.append(
            {
                "vmax_up_hi": v_up_hi,
                "vmax_down_lo": v_dn_lo,
                "km_down_hi": km_dn_hi,
                "i_crit_um": i_cap,
            }
        )
        junction_reports.append(
            {
                "junction_index": k,
                "upstream_enzyme": envs[k].name,
                "downstream_enzyme": envs[k + 1].name,
                "intermediate_state": envs[k].product.to_dict(),
                "vmax_up_hi_um_s": round(float(v_up_hi), 6),
                "vmax_down_lo_um_s": round(float(v_dn_lo), 6),
                "clearance_margin_um_s": round(float(v_dn_lo - v_up_hi), 6),
                "km_down_hi_um": round(float(km_dn_hi), 6),
                "steady_state_intermediate_upper_um": round(float(i_upper_q), 6),
                "cytotoxic_cap_um": round(float(i_cap), 6),
            }
        )

    j_sat_q = min(vmax_lo_qs)
    if s0_q is not None:
        j_first_mm_q = (vmax_lo_qs[0] * s0_q) / (km_hi_qs[0] + s0_q)
        j_steady_q = min(j_first_mm_q, j_sat_q)
        flux_regime = "substrate_conditioned_michaelis_menten"
    else:
        j_steady_q = j_sat_q
        flux_regime = "saturating_vmax_capacity_limit"

    # Check 3: Real Z3 5.5.0 SMT verification of universal worst-case envelope safety
    z3_verified = False
    try:
        import z3  # type: ignore

        all_junc_unsat = True
        for k, job in enumerate(junction_obligations):
            s = z3.Solver()
            v1_var = z3.Real(f"v_up_{k}")
            v2_var = z3.Real(f"v_dn_{k}")
            km_var = z3.Real(f"km_dn_{k}")
            i_var = z3.Real(f"i_ss_{k}")

            s.add(v1_var >= z3.RealVal(vmax_lo_qs[k]), v1_var <= z3.RealVal(vmax_hi_qs[k]))
            s.add(v2_var >= z3.RealVal(vmax_lo_qs[k + 1]), v2_var <= z3.RealVal(vmax_hi_qs[k + 1]))
            s.add(km_var >= z3.RealVal(km_lo_qs[k + 1]), km_var <= z3.RealVal(km_hi_qs[k + 1]))
            s.add(i_var >= z3.RealVal(0))
            s.add((v2_var - v1_var) * i_var == v1_var * km_var)
            s.add(z3.Or(v1_var >= v2_var, i_var > z3.RealVal(job["i_crit_um"])))
            chk = s.check()
            if chk == z3.sat:
                return {
                    "verified": False,
                    "composable": False,
                    "conformal_flux_safe": False,
                    "feasible": False,
                    "calibration_mode": calibration_mode,
                    "execution_status": "execution_failed",
                    "eligible_as_formal_evidence": False,
                    "steady_state_flux_lower_bound_um_s": None,
                    "saturating_vmax_capacity_lower_bound_um_s": None,
                    "flux_lower_bound_regime": None,
                    "initial_substrate_um": round(float(s0_q), 6) if s0_q is not None else None,
                    "max_intermediate_upper_bound_um": None,
                    "joint_conformal_confidence_lower_bound": None,
                    "total_alpha_budget": round(float(total_alpha_q), 6),
                    "total_delta_g_kcal_mol": round(float(sum(dg_qs, Fraction(0, 1))), 4),
                    "junctions": junction_reports,
                    "assay_overlap": end_chem_rep.get("assay_overlap"),
                    "initial_state": end_chem_rep.get("initial_state"),
                    "final_state": end_chem_rep.get("final_state"),
                    "z3_verified": False,
                    "lean_kernel_verified": False,
                    "lean_proof_digest": None,
                    "failure_stage": "z3_smt_counterexample",
                    "failed_junction_index": k,
                    "reason": f"z3_found_steady_state_violation:{s.model()}",
                    "end_chemistry_report": end_chem_rep,
                    "lean_flux_audit": None,
                }
            if chk != z3.unsat:
                all_junc_unsat = False

        if s0_q is not None and all_junc_unsat:
            s_mm = z3.Solver()
            v0_var = z3.Real("v_step0")
            km0_var = z3.Real("km_step0")
            s_mm.add(v0_var >= z3.RealVal(vmax_lo_qs[0]), v0_var <= z3.RealVal(vmax_hi_qs[0]))
            s_mm.add(km0_var >= z3.RealVal(km_lo_qs[0]), km0_var <= z3.RealVal(km_hi_qs[0]))
            s_mm.add(
                v0_var * z3.RealVal(s0_q)
                < z3.RealVal(j_steady_q) * (km0_var + z3.RealVal(s0_q))
            )
            chk_mm = s_mm.check()
            if chk_mm != z3.unsat:
                all_junc_unsat = False

        z3_verified = all_junc_unsat
    except ImportError:
        z3_verified = False

    # Check 4: Real Lean 4.12.0 machine-checked proof of flux, cytotoxic caps, coverage & dissipation
    lean_verified = False
    lean_flux_audit: Optional[Dict[str, Any]] = None
    if eff_verify_lean:
        lean_flux_audit = prove_conformal_cascade_flux_in_lean(
            junction_obligations,
            delta_g_list=dg_qs,
            alpha_list=eff_alpha_qs,
        )
        lean_verified = bool(
            lean_flux_audit.get("lean_kernel_verified", False)
            and end_chem_rep.get("lean_kernel_verified", False)
        )
        if not lean_verified:
            flux_exec = str(lean_flux_audit.get("execution_status") or "execution_failed")
            ec_exec = str(end_chem_rep.get("execution_status") or "execution_failed")
            eff_exec = "not_executed" if ("not_executed" in (flux_exec, ec_exec)) else "execution_failed"
            return {
                "verified": False,
                "composable": False,
                "conformal_flux_safe": False,
                "feasible": False,
                "calibration_mode": calibration_mode,
                "execution_status": eff_exec,
                "eligible_as_formal_evidence": False,
                "steady_state_flux_lower_bound_um_s": None,
                "saturating_vmax_capacity_lower_bound_um_s": None,
                "flux_lower_bound_regime": flux_regime,
                "initial_substrate_um": round(float(s0_q), 6) if s0_q is not None else None,
                "max_intermediate_upper_bound_um": None,
                "joint_conformal_confidence_lower_bound": None,
                "total_alpha_budget": round(float(total_alpha_q), 6),
                "total_delta_g_kcal_mol": round(float(sum(dg_qs, Fraction(0, 1))), 4),
                "junctions": junction_reports,
                "assay_overlap": end_chem_rep.get("assay_overlap"),
                "initial_state": end_chem_rep.get("initial_state"),
                "final_state": end_chem_rep.get("final_state"),
                "z3_verified": z3_verified,
                "lean_kernel_verified": False,
                "lean_proof_digest": (lean_flux_audit or {}).get("lean_proof_digest"),
                "failure_stage": "lean4_not_executed" if eff_exec == "not_executed" else "lean4_kernel_rejected",
                "failed_junction_index": None,
                "reason": str(lean_flux_audit.get("status_reason") or "lean_verification_failed"),
                "end_chemistry_report": end_chem_rep,
                "lean_flux_audit": lean_flux_audit,
            }

    joint_conf_q = Fraction(1, 1) - total_alpha_q
    total_dg_q = sum(dg_qs, Fraction(0, 1))

    return {
        "verified": True,
        "composable": True,
        "conformal_flux_safe": True,
        "feasible": True,
        "execution_status": "software_integrity_passed" if (eff_verify_lean and lean_verified) else "computation_completed",
        "eligible_as_formal_evidence": bool(eff_verify_lean and lean_verified),
        "steady_state_flux_lower_bound_um_s": round(float(j_steady_q), 6),
        "saturating_vmax_capacity_lower_bound_um_s": round(float(j_sat_q), 6),
        "flux_lower_bound_regime": flux_regime,
        "initial_substrate_um": round(float(s0_q), 6) if s0_q is not None else None,
        "calibration_mode": calibration_mode,
        "max_intermediate_upper_bound_um": round(
            max(r["steady_state_intermediate_upper_um"] for r in junction_reports), 6
        ),
        "joint_conformal_confidence_lower_bound": round(float(joint_conf_q), 6),
        "total_alpha_budget": round(float(total_alpha_q), 6),
        "total_delta_g_kcal_mol": round(float(total_dg_q), 4),
        "junctions": junction_reports,
        "assay_overlap": end_chem_rep["assay_overlap"],
        "initial_state": end_chem_rep["initial_state"],
        "final_state": end_chem_rep["final_state"],
        "z3_verified": z3_verified,
        "lean_kernel_verified": lean_verified,
        "lean_proof_digest": (lean_flux_audit or {}).get("lean_proof_digest"),
        "failure_stage": None,
        "failed_junction_index": None,
        "reason": None,
        "end_chemistry_report": end_chem_rep,
        "lean_flux_audit": lean_flux_audit,
    }

compose_conformal_michaelis_menten_cascade = compose_conformal_kinetic_cascade


def build_ber_end_chemistry_cascade_diagram(
    *,
    bifunctional_lyase_branch: bool = False,
    verify_with_lean: bool = True,
    verify_lean: Optional[bool] = None,
) -> Dict[str, Any]:
    """
    Build and formally verify either:
      - Standard 4-step monofunctional BER (`UDG >> APE1 >> PolB_dRP_Lyase_Pol >> DNA_Ligase`), or
      - Bifunctional glycosylase/AP-lyase BER (`NEIL1/EndoIII (3.2.2.-; 4.2.99.18) >> APE1_3p_PDE >> PolB >> DNA_Ligase`),
    combining discrete 5'/3' end-chemistry proofs with exact rational affine thermodynamic box proofs in Lean 4.12.0.
    """
    eff_verify_lean = verify_with_lean if verify_lean is None else bool(verify_lean)

    if not bifunctional_lyase_branch:
        steps = [
            ElementaryEnzymaticMorphism(
                name="UDG_Glycosylase_EC_3.2.2.27",
                family_id="dna_repair_glycosylases",
                ec_number="3.2.2.27",
                substrate=DNAEndChemistryState("lesion_dsDNA", "intact_5p", "intact_3p", "uracil"),
                product=DNAEndChemistryState("ap_site_dsDNA", "intact_5p", "intact_3p", "abasic"),
                delta_g_kcal_mol=-4.5,
                required_metals=(),
            ),
            ElementaryEnzymaticMorphism(
                name="APE1_AP_Endonuclease_EC_3.1.25.1",
                family_id="nucleases_dnase",
                ec_number="3.1.25.1",
                substrate=DNAEndChemistryState("ap_site_dsDNA", "intact_5p", "intact_3p", "abasic"),
                product=DNAEndChemistryState("gapped_dsDNA", "drp_5p", "oh_3p", "none"),
                delta_g_kcal_mol=-5.0,
                required_metals=("MG",),
            ),
            ElementaryEnzymaticMorphism(
                name="PolBeta_dRP_Lyase_Polymerase_EC_2.7.7.7",
                family_id="dna_polymerases_rt",
                ec_number="2.7.7.7",
                substrate=DNAEndChemistryState("gapped_dsDNA", "drp_5p", "oh_3p", "none"),
                product=DNAEndChemistryState("nicked_dsDNA", "po4_5p", "oh_3p", "none"),
                delta_g_kcal_mol=-7.5,
                required_metals=("MG",),
                cofactor_consumed="dNTP",
                cofactor_produced="PPi",
            ),
            ElementaryEnzymaticMorphism(
                name="DNA_Ligase_EC_6.5.1.1",
                family_id="dna_ligases",
                ec_number="6.5.1.1",
                substrate=DNAEndChemistryState("nicked_dsDNA", "po4_5p", "oh_3p", "none"),
                product=DNAEndChemistryState("intact_dsDNA", "intact_5p", "intact_3p", "none"),
                delta_g_kcal_mol=-9.0,
                required_metals=("MG",),
                cofactor_consumed="ATP",
                cofactor_produced="AMP+PPi",
            ),
        ]
        dg_boxes = [(-5.0, 5.0), (-12.0, 2.0), (-20.0, -1.0), (-30.0, -5.0), (-45.0, -12.0)]
    else:
        steps = [
            ElementaryEnzymaticMorphism(
                name="NEIL1_EndoIII_Bifunctional_EC_3.2.2.-_4.2.99.18",
                family_id="dna_repair_glycosylases",
                ec_number="3.2.2.-; 4.2.99.18",
                substrate=DNAEndChemistryState("lesion_dsDNA", "intact_5p", "intact_3p", "oxog8"),
                product=DNAEndChemistryState("gapped_dsDNA", "po4_5p", "pua_3p", "none"),
                delta_g_kcal_mol=-5.2,
                required_metals=(),
            ),
            ElementaryEnzymaticMorphism(
                name="APE1_3p_Phosphodiesterase_EC_3.1.25.1",
                family_id="nucleases_dnase",
                ec_number="3.1.25.1",
                substrate=DNAEndChemistryState("gapped_dsDNA", "po4_5p", "pua_3p", "none"),
                product=DNAEndChemistryState("gapped_dsDNA", "po4_5p", "oh_3p", "none"),
                delta_g_kcal_mol=-3.8,
                required_metals=("MG",),
            ),
            ElementaryEnzymaticMorphism(
                name="PolBeta_CleanGapFill_EC_2.7.7.7",
                family_id="dna_polymerases_rt",
                ec_number="2.7.7.7",
                substrate=DNAEndChemistryState("gapped_dsDNA", "po4_5p", "oh_3p", "none"),
                product=DNAEndChemistryState("nicked_dsDNA", "po4_5p", "oh_3p", "none"),
                delta_g_kcal_mol=-6.8,
                required_metals=("MG",),
                cofactor_consumed="dNTP",
                cofactor_produced="PPi",
            ),
            ElementaryEnzymaticMorphism(
                name="DNA_Ligase_EC_6.5.1.1",
                family_id="dna_ligases",
                ec_number="6.5.1.1",
                substrate=DNAEndChemistryState("nicked_dsDNA", "po4_5p", "oh_3p", "none"),
                product=DNAEndChemistryState("intact_dsDNA", "intact_5p", "intact_3p", "none"),
                delta_g_kcal_mol=-9.0,
                required_metals=("MG",),
                cofactor_consumed="ATP",
                cofactor_produced="AMP+PPi",
            ),
        ]
        dg_boxes = [(-5.0, 5.0), (-12.0, 1.0), (-18.0, -2.0), (-28.0, -6.0), (-45.0, -12.0)]

    end_chem_cert = verify_dna_end_chemistry_cascade(steps, verify_with_lean=eff_verify_lean)

    def _make_thermo_box(idx_s: int, lo_g: float, hi_g: float) -> TypedInterfaceObject:
        return TypedInterfaceObject(
            name=f"BER_ThermoState_{idx_s}",
            quantities=(
                QuantitySpec("ph", "pH", lower=7.0, upper=8.2, quantity_family="acidity_ph"),
                QuantitySpec("temp_c", "degC", lower=25.0, upper=42.0, quantity_family="temperature"),
                QuantitySpec("delta_g", "kcal/mol", lower=lo_g, upper=hi_g, quantity_family="gibbs_free_energy"),
            ),
        )

    boxes = [_make_thermo_box(i, lo, hi) for i, (lo, hi) in enumerate(dg_boxes)]
    aff_morphisms: List[CategoricalLawMorphism] = []
    for idx_m, st in enumerate(steps):
        dg_q = _to_exact_fraction(st.delta_g_kcal_mol)
        aff_morphisms.append(
            CategoricalLawMorphism.from_exact_affine(
                st.name,
                boxes[idx_m],
                boxes[idx_m + 1],
                {
                    "ph": (Fraction(0, 1), {"ph": Fraction(1, 1)}),
                    "temp_c": (Fraction(0, 1), {"temp_c": Fraction(1, 1)}),
                    "delta_g": (dg_q, {"delta_g": Fraction(1, 1)}),
                },
                provenance=f"BER_exact_affine_step_{idx_m + 1}",
            )
        )

    thermo_chain = aff_morphisms[0] >> aff_morphisms[1] >> aff_morphisms[2] >> aff_morphisms[3]
    thermo_adm = thermo_chain.verify_domain_admissibility(verify_with_lean=eff_verify_lean)
    axioms_cert = verify_associativity_and_identity(
        aff_morphisms[0], aff_morphisms[1], aff_morphisms[2] >> aff_morphisms[3]
    )

    both_lean = bool(
        eff_verify_lean
        and end_chem_cert.get("lean_kernel_verified", False)
        and thermo_adm.get("lean_kernel_verified", False)
    )
    if eff_verify_lean and not both_lean:
        ec_exec = str(end_chem_cert.get("execution_status") or "execution_failed")
        th_exec = str(thermo_adm.get("execution_status") or "execution_failed")
        exec_status = "not_executed" if ("not_executed" in (ec_exec, th_exec)) else "execution_failed"
        is_verified = False
    else:
        is_verified = bool(end_chem_cert["composable"] and thermo_adm["admissible"])
        exec_status = (
            ("software_integrity_passed" if eff_verify_lean else "computation_completed")
            if is_verified
            else "execution_failed"
        )

    return {
        "branch": "bifunctional_ap_lyase_ber" if bifunctional_lyase_branch else "monofunctional_ber",
        "steps": steps,
        "verified": is_verified,
        "composable": is_verified,
        "formal_end_chemistry_valid": bool(is_verified and end_chem_cert["formal_end_chemistry_valid"]),
        "execution_status": exec_status,
        "initial_state": end_chem_cert["initial_state"],
        "final_state": end_chem_cert["final_state"],
        "total_delta_g_kcal_mol": end_chem_cert["total_delta_g_kcal_mol"],
        "end_chemistry_certificate": end_chem_cert,
        "thermodynamic_morphism": thermo_chain,
        "thermodynamic_admissibility": thermo_adm,
        "axioms_certificate": axioms_cert,
        "lean_kernel_verified": both_lean,
        "lean_proof_digest": end_chem_cert.get("lean_proof_digest"),
    }


def build_ber_pathway_string_diagram(
    verify_with_lean: bool = True,
    *,
    verify_lean: Optional[bool] = None,
) -> Dict[str, Any]:
    """
    Construct and audit the canonical 4-enzyme Base-Excision Repair (BER) string diagram
    combining exact bounded-affine physiological `(pH, temp_c, delta_g)` morphisms with
    machine-verified 5'/3' DNA end-chemistry contracts in Lean 4.12.0.
    """
    eff_verify_lean = verify_with_lean if verify_lean is None else bool(verify_lean)
    formal_ber = build_ber_end_chemistry_cascade_diagram(
        bifunctional_lyase_branch=False,
        verify_with_lean=eff_verify_lean,
    )

    def _make_state_obj(name: str, topo: str, dg_lo: float, dg_hi: float) -> TypedInterfaceObject:
        return TypedInterfaceObject(
            name=name,
            quantities=(
                QuantitySpec("topology", "dna_state", kind="discrete_topology", allowed_discrete=(topo,), quantity_family="dna_topology"),
                QuantitySpec("ph", "pH", lower=7.0, upper=8.2, quantity_family="acidity_ph"),
                QuantitySpec("temp_c", "degC", lower=25.0, upper=42.0, quantity_family="temperature"),
                QuantitySpec("delta_g", "kcal/mol", lower=dg_lo, upper=dg_hi, quantity_family="gibbs_free_energy"),
            ),
        )

    s0 = _make_state_obj("UracilDamaged_dsDNA", "lesion_dsDNA", -5.0, 5.0)
    s1 = _make_state_obj("AbasicSite_dsDNA", "ap_site_dsDNA", -12.0, 2.0)
    s2 = _make_state_obj("SingleNucleotideGap_dsDNA", "gapped_dsDNA", -20.0, -1.0)
    s3 = _make_state_obj("Nick3OH5P_dsDNA", "nicked_dsDNA", -30.0, -5.0)
    s4 = _make_state_obj("Intact_dsDNA", "intact_dsDNA", -45.0, -12.0)

    udg = CategoricalLawMorphism(
        "UDG_Glycosylase_EC_3.2.2.27",
        s0,
        s1,
        forward_fn=lambda x: {"topology": "ap_site_dsDNA", "ph": x["ph"], "temp_c": x["temp_c"], "delta_g": x["delta_g"] - 4.5},
        affine_bounds={"ph": (0.0, {"ph": 1.0}), "temp_c": (0.0, {"temp_c": 1.0}), "delta_g": (-4.5, {"delta_g": 1.0})},
        provenance="BER_step1_base_excision",
    )
    ape1 = CategoricalLawMorphism(
        "APE1_Endonuclease_EC_3.1.25.1",
        s1,
        s2,
        forward_fn=lambda x: {"topology": "gapped_dsDNA", "ph": x["ph"], "temp_c": x["temp_c"], "delta_g": x["delta_g"] - 5.0},
        affine_bounds={"ph": (0.0, {"ph": 1.0}), "temp_c": (0.0, {"temp_c": 1.0}), "delta_g": (-5.0, {"delta_g": 1.0})},
        provenance="BER_step2_hydrolytic_ap_cleavage",
    )
    polb = CategoricalLawMorphism(
        "PolBeta_GapFill_EC_2.7.7.7",
        s2,
        s3,
        forward_fn=lambda x: {"topology": "nicked_dsDNA", "ph": x["ph"], "temp_c": x["temp_c"], "delta_g": x["delta_g"] - 7.5},
        affine_bounds={"ph": (0.0, {"ph": 1.0}), "temp_c": (0.0, {"temp_c": 1.0}), "delta_g": (-7.5, {"delta_g": 1.0})},
        provenance="BER_step3_dntp_incorporation",
    )
    lig = CategoricalLawMorphism(
        "DNALigase_Seal_EC_6.5.1.1",
        s3,
        s4,
        forward_fn=lambda x: {"topology": "intact_dsDNA", "ph": x["ph"], "temp_c": x["temp_c"], "delta_g": x["delta_g"] - 9.0},
        affine_bounds={"ph": (0.0, {"ph": 1.0}), "temp_c": (0.0, {"temp_c": 1.0}), "delta_g": (-9.0, {"delta_g": 1.0})},
        provenance="BER_step4_phosphodiester_ligation",
    )

    full_ber = udg >> ape1 >> polb >> lig
    adm = full_ber.verify_domain_admissibility()
    adm["thermodynamic_bounded_affine_certificate"] = formal_ber["thermodynamic_admissibility"]
    adm["end_chemistry_certificate"] = formal_ber["end_chemistry_certificate"]
    if formal_ber.get("lean_proof_digest") is not None:
        adm["lean_proof_digest"] = formal_ber["lean_proof_digest"]

    is_verified = bool(adm["admissible"] and formal_ber["verified"])
    if eff_verify_lean and not formal_ber["lean_kernel_verified"]:
        is_verified = False
        exec_status = str(formal_ber["execution_status"])
        adm["verified"] = False
        adm["admissible"] = False
        adm["execution_status"] = exec_status
    else:
        exec_status = str(formal_ber["execution_status"]) if is_verified else "execution_failed"
        adm["verified"] = is_verified
        adm["execution_status"] = exec_status

    axioms = verify_associativity_and_identity(udg, ape1, polb >> lig)
    return {
        "verified": is_verified,
        "composable": is_verified,
        "execution_status": exec_status,
        "pathway_morphism": full_ber,
        "admissibility_certificate": adm,
        "axioms_certificate": axioms,
        "thermodynamic_morphism": formal_ber["thermodynamic_morphism"],
        "thermodynamic_admissibility": formal_ber["thermodynamic_admissibility"],
        "end_chemistry_certificate": formal_ber["end_chemistry_certificate"],
        "lean_kernel_verified": formal_ber["lean_kernel_verified"],
    }


def main(argv: Optional[Tuple[str, ...]] = None) -> int:
    parser = argparse.ArgumentParser(description="Report diagram verifier results and their evidence limits.")
    _ = parser.parse_args(list(argv) if argv is not None else None)
    ber = build_ber_pathway_string_diagram()
    ber_certificate = ber["admissibility_certificate"]
    print(
        json.dumps(
            {
                "ber_admissible": ber_certificate["admissible"],
                "ber_universal_proof": None,
                "ber_universal_proof_status": "not_established",
                "ber_reported_verifier_flag": ber_certificate.get("universal_proof"),
                "lean_kernel_verified": ber.get("lean_kernel_verified", False),
                "execution_status": ber.get("execution_status", "not_executed"),
                "admissibility_evidence": "verifier_output_not_independent_validation",
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
