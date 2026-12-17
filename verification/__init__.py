"""Mathematical verification utilities with lazy Python imports.

Standalone proof sources are package data; importing this module does not run Lean.
"""

from typing import Any

_LEAN_KERNEL_EXPORTS = {
    "ALLOWED_LEAN_AXIOMS",
    "CORE_FORMAL_BIO_THEOREMS",
    "FORBIDDEN_LEAN_TOKENS",
    "FORMAL_BIO_LEAN_PATH",
    "FORMAL_BIO_PRELUDE_PATH",
    "find_lean4_binary",
    "sanitize_lean_source",
    "to_exact_fraction",
}
_CATEGORICAL_EXPORTS = {
    "CategoricalLawMorphism",
    "QuantitySpec",
    "TypedInterfaceObject",
    "compose_parallel_tensor",
    "compose_sequential",
    "copy_diagonal_morphism",
    "identity_morphism",
    "project_morphism",
    "tensor_interface_objects",
    "verify_associativity_and_identity",
    "verify_diagram_commutativity",
}
_GEOMETRY_EXPORTS = {
    "check_ball_box_relaxation",
    "check_ball_halfspace",
}
_CONNECTION_EXPORTS = {
    "GAS_CONSTANT_KCAL_MOL_K",
    "marko_siggia_wlc_force_kcal_mol_per_a",
    "marko_siggia_wlc_free_energy_kcal_mol",
}
_CONFORMAL_EXPORTS = {
    "Conformal",
}

__all__ = sorted(
    _LEAN_KERNEL_EXPORTS
    | _CATEGORICAL_EXPORTS
    | _GEOMETRY_EXPORTS
    | _CONNECTION_EXPORTS
    | _CONFORMAL_EXPORTS
)

def __getattr__(name: str) -> Any:
    if name in _LEAN_KERNEL_EXPORTS:
        from FormalZym.verification import lean_bio_kernel as _m

        return getattr(_m, name)
    if name in _CATEGORICAL_EXPORTS:
        from FormalZym.verification import categorical_diagrams as _m

        return getattr(_m, name)
    if name in _GEOMETRY_EXPORTS:
        from FormalZym.verification import geometric_relaxation as _m

        return getattr(_m, name)
    if name in _CONNECTION_EXPORTS:
        from FormalZym.verification import connection_screen_z3 as _m

        return getattr(_m, name)
    if name in _CONFORMAL_EXPORTS:
        from FormalZym.verification import conformal_kinetics as _m

        return getattr(_m, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
