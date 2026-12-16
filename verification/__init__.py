"""
FormalZym.verification - Formal Compositional Enzymology, Zero-sorryAx Lean 4.12.0 + Z3 5.5.0
Proof Kernel, & Multi-Physics Verification Layer (FormalZym v1.0.0).

Uses PEP 562 lazy submodule attribute resolution so `python3 -W error::RuntimeWarning -m
FormalZym.verification.<module>` executes cleanly with zero eager-import `RuntimeWarning`.
"""

from typing import Any

_BIO_FAULT_EXPORTS = {
    "BIO_FAULT_TYPES",
    "default_multiphysics_fault_verifier",
    "detect_pdb_interresidue_clashes",
    "evaluate_verifier_on_bio_fault_suite",
    "generate_bio_fault_suite",
}
_LEAN_KERNEL_EXPORTS = {
    "ALLOWED_LEAN_AXIOMS",
    "CORE_FORMAL_BIO_THEOREMS",
    "DEFAULT_LEAN_MAX_HEARTBEATS",
    "FORBIDDEN_LEAN_TOKENS",
    "FORMAL_BIO_LEAN_PATH",
    "FORMAL_BIO_PRELUDE_PATH",
    "VALID_END3_CHEM",
    "VALID_END5_CHEM",
    "VALID_LESION_TAGS",
    "VALID_STRAND_TOPOLOGIES",
    "find_lean4_binary",
    "prove_affine_box_inclusion_in_lean",
    "prove_conformal_cascade_flux_in_lean",
    "prove_dna_end_chemistry_chain_in_lean",
    "prove_se3_linker_inequalities_in_lean",
    "sanitize_lean_source",
    "to_exact_fraction",
    "verify_formal_bio_lean_kernel",
    "verify_lean4_obligation",
}
_CATEGORICAL_EXPORTS = {
    "CategoricalLawMorphism",
    "ConformalEnzymeEnvelope",
    "DNAEndChemistryState",
    "ElementaryEnzymaticMorphism",
    "QuantitySpec",
    "TypedInterfaceObject",
    "build_ber_end_chemistry_cascade_diagram",
    "build_ber_pathway_string_diagram",
    "compose_conformal_kinetic_cascade",
    "compose_conformal_michaelis_menten_cascade",
    "compose_parallel_tensor",
    "compose_sequential",
    "copy_diagonal_morphism",
    "identity_morphism",
    "project_morphism",
    "tensor_interface_objects",
    "verify_associativity_and_identity",
    "verify_diagram_commutativity",
    "verify_dna_end_chemistry_cascade",
}
_CONNECTION_EXPORTS = {
    "DomainPortSpec",
    "GAS_CONSTANT_KCAL_MOL_K",
    "SE3_WLC_CLAIM_SCOPE",
    "WLC_CONTOUR_PER_AA_A",
    "WLC_MAX_EXTENSION_RATIO",
    "WLC_PERSISTENCE_LENGTH_A",
    "apply_categorical_domain_operator",
    "evaluate_se3_bdna_helical_pullback",
    "marko_siggia_wlc_force_kcal_mol_per_a",
    "marko_siggia_wlc_free_energy_kcal_mol",
    "normalize_assay_window",
    "screen_domain_bank",
    "screen_domain_pair",
    "screen_domain_pair_universal_fiber",
}
_CERTIFICATE_EXPORTS = {
    "ALLOWED_DNA_ENZYME_FAMILIES",
    "ALLOWED_PRODUCTION_ORACLES",
    "HEURISTIC_FALLBACK_AXIOMS",
    "PhysicsVerificationCertificate",
    "audit_design_task_scope",
    "infer_formal_dna_chemistry_contract",
    "issue_physics_certificate",
}
_SUPERVISOR_EXPORTS = {
    "IMMUTABLE_GATE0_THRESHOLDS",
    "ConditionAwareConformalKinetics",
    "attribute_failure_and_route_revisit",
}

__all__ = sorted(
    _BIO_FAULT_EXPORTS
    | _LEAN_KERNEL_EXPORTS
    | _CATEGORICAL_EXPORTS
    | _CONNECTION_EXPORTS
    | _CERTIFICATE_EXPORTS
    | _SUPERVISOR_EXPORTS
)


def __getattr__(name: str) -> Any:
    if name in _BIO_FAULT_EXPORTS:
        from FormalZym.verification import bio_fault_benchmark as _m

        return getattr(_m, name)
    if name in _LEAN_KERNEL_EXPORTS:
        from FormalZym.verification import lean_bio_kernel as _m

        return getattr(_m, name)
    if name in _CATEGORICAL_EXPORTS:
        from FormalZym.verification import categorical_diagrams as _m

        return getattr(_m, name)
    if name in _CONNECTION_EXPORTS:
        from FormalZym.verification import connection_screen_z3 as _m

        return getattr(_m, name)
    if name in _CERTIFICATE_EXPORTS:
        from FormalZym.verification import physics_certificate as _m

        return getattr(_m, name)
    if name in _SUPERVISOR_EXPORTS:
        from FormalZym.verification import supervisor_revisit as _m

        return getattr(_m, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
