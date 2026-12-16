"""Migrated formal compositional enzymology, Lean 4.12.0 kernel, Z3 interval/SE(3)+WLC, conformal kinetics, and certificate tests for FormalZym."""

from __future__ import annotations

from fractions import Fraction
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import zipfile

import pytest

from FormalZym.core.biophysics import (
    assess_catalytic_features,
    assess_sequence_complexity,
    compute_apbs_dna_groove_electrostatics,
    compute_multiphysics_rlvr_reward,
)
from FormalZym.core.enzymology import (
    APPROVED_DNA_REPAIR_GLYCOSYLASE_4SEG_ECS,
    EXCLUDED_NON_DNA_EC_PREFIXES,
    FAMILY_EC_PREFIXES,
    FAMILY_FORMAL_END_CHEMISTRY_SPECS,
    HETEROLOGOUS_NON_NUCLEIC_EC_PREFIXES,
    VALID_DNA_ENZYME_EC_PREFIXES,
    audit_dna_enzyme_row_ecs,
    is_canonical_4seg_ec,
    is_excluded_non_dna_ec,
    is_paired_dna_glycosylase_322_wildcard,
)
import FormalZym.verification.lean_bio_kernel as lean_bio_kernel_mod
from FormalZym.verification.bio_fault_benchmark import (
    BIO_FAULT_TYPES,
    default_multiphysics_fault_verifier,
    detect_pdb_interresidue_clashes,
    evaluate_verifier_on_bio_fault_suite,
    generate_bio_fault_suite,
)
from FormalZym.verification.categorical_diagrams import (
    CategoricalLawMorphism,
    ConformalEnzymeEnvelope,
    DNAEndChemistryState,
    ElementaryEnzymaticMorphism,
    QuantitySpec,
    TypedInterfaceObject,
    build_ber_end_chemistry_cascade_diagram,
    build_ber_pathway_string_diagram,
    compose_conformal_kinetic_cascade,
    compose_parallel_tensor,
    compose_sequential,
    copy_diagonal_morphism,
    identity_morphism,
    project_morphism,
    tensor_interface_objects,
    verify_associativity_and_identity,
    verify_diagram_commutativity,
    verify_dna_end_chemistry_cascade,
)
from FormalZym.verification.connection_screen_z3 import (
    DomainPortSpec,
    SE3_WLC_CLAIM_SCOPE,
    apply_categorical_domain_operator,
    evaluate_se3_bdna_helical_pullback,
    marko_siggia_wlc_force_kcal_mol_per_a,
    marko_siggia_wlc_free_energy_kcal_mol,
    normalize_assay_window,
    screen_domain_bank,
    screen_domain_pair_universal_fiber,
)
from FormalZym.verification.lean_bio_kernel import (
    ALLOWED_LEAN_AXIOMS,
    CORE_FORMAL_BIO_THEOREMS,
    FORBIDDEN_LEAN_TOKENS,
    FORMAL_BIO_LEAN_PATH,
    FORMAL_BIO_PRELUDE_PATH,
    find_lean4_binary,
    prove_affine_box_inclusion_in_lean,
    prove_conformal_cascade_flux_in_lean,
    prove_dna_end_chemistry_chain_in_lean,
    prove_se3_linker_inequalities_in_lean,
    sanitize_lean_source,
    verify_formal_bio_lean_kernel,
    verify_lean4_obligation,
)
from FormalZym.verification.physics_certificate import (
    ALLOWED_DNA_ENZYME_FAMILIES,
    HEURISTIC_FALLBACK_AXIOMS,
    PhysicsVerificationCertificate,
    audit_design_task_scope,
    infer_formal_dna_chemistry_contract,
    issue_physics_certificate,
)
from FormalZym.verification.supervisor_revisit import (
    IMMUTABLE_GATE0_THRESHOLDS,
    ConditionAwareConformalKinetics,
    attribute_failure_and_route_revisit,
)


def test_lean4_formal_bio_prelude_direct_compilation() -> None:
    """Compile verification/lean/FormalBio.lean directly via the resolved Lean 4.12.0 binary."""
    lean_bin_str = find_lean4_binary()
    if lean_bin_str is None:
        pytest.skip("Lean 4.12.0 binary not installed or disabled via GLZYMFORGE_LEAN_BIN")
    lean_bin = Path(lean_bin_str)
    assert lean_bin.is_file() and os.access(lean_bin, os.X_OK)
    assert FORMAL_BIO_PRELUDE_PATH.is_file()

    ver_proc = subprocess.run(
        [str(lean_bin), "--version"],
        capture_output=True,
        text=True,
        check=False,
        timeout=30.0,
    )
    assert ver_proc.returncode == 0
    assert "4.12.0" in ver_proc.stdout

    compile_proc = subprocess.run(
        [str(lean_bin), str(FORMAL_BIO_PRELUDE_PATH)],
        capture_output=True,
        text=True,
        check=False,
        timeout=60.0,
    )
    assert compile_proc.returncode == 0, (
        f"FormalBio.lean failed Lean 4.12.0 compilation:\n{compile_proc.stdout}\n{compile_proc.stderr}"
    )


def test_verify_lean4_obligation_positive_and_axiom_footprint() -> None:
    """Verify real Lean 4.12.0 obligation execution and strict standard axiom subset."""
    lean_src = (
        "namespace TestFormalBioKernel\n"
        "open FormalBio\n"
        "theorem junction_flux_ok : ConformalCascadeJunctionSafe 2 1 5 1 3 2 2 1 := by\n"
        "  unfold ConformalCascadeJunctionSafe\n"
        "  omega\n"
        "end TestFormalBioKernel\n"
    )
    res = verify_lean4_obligation(
        lean_src,
        ["TestFormalBioKernel.junction_flux_ok"],
        include_formal_bio_prelude=True,
    )
    assert res["lean_kernel_verified"] is True
    assert res["sorry_free"] is True
    assert res["static_sanitized"] is True
    assert res["returncode"] == 0
    assert res["execution_status"] == "software_integrity_passed"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert ALLOWED_LEAN_AXIOMS == frozenset(allowed)
    assert set(res["axioms_union"]) <= allowed
    for thm_axs in res["theorem_axioms"].values():
        assert set(thm_axs) <= allowed


def test_verify_lean4_obligation_rejects_escape_hatches(
    escape_token: str,
    injected_source: str,
) -> None:
    """Verify static and kernel rejection of sorry, admit, axiom, and native_decide."""
    san = sanitize_lean_source(injected_source)
    assert san["sanitized"] is False
    assert escape_token in san["forbidden_tokens_found"]

    res = verify_lean4_obligation(
        injected_source,
        ["bad_thm"],
        include_formal_bio_prelude=False,
    )
    assert res["lean_kernel_verified"] is False
    assert res["sorry_free"] is False
    assert escape_token in str(res.get("status_reason", ""))


def test_verify_lean4_obligation_missing_binary_honest_not_executed(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    """Verify nonexistent GLZYMFORGE_LEAN_BIN / masked host paths return honest not_executed."""
    lean_bio_kernel_mod._KERNEL_CACHE.clear()
    monkeypatch.setenv("GLZYMFORGE_LEAN_BIN", "/tmp/nonexistent_lean_bin")
    monkeypatch.setenv("PATH", str(tmp_path))
    monkeypatch.setenv("HOME", str(tmp_path))

    assert find_lean4_binary() is None
    res_env = verify_lean4_obligation(
        "theorem honest_probe : (2 : Int) + 2 = 4 := by decide",
        ["honest_probe"],
        include_formal_bio_prelude=False,
    )
    assert res_env["lean_kernel_verified"] is False
    assert res_env["execution_status"] == "not_executed"
    assert res_env["status_reason"] == "lean4_binary_not_found"

    # Explicit monkeypatch of find_lean4_binary -> None even without env override
    monkeypatch.delenv("GLZYMFORGE_LEAN_BIN", raising=False)
    monkeypatch.setattr(lean_bio_kernel_mod, "find_lean4_binary", lambda: None)
    lean_bio_kernel_mod._KERNEL_CACHE.clear()
    res_mock = verify_lean4_obligation(
        "theorem honest_probe_2 : (3 : Int) + 4 = 7 := by decide",
        ["honest_probe_2"],
        include_formal_bio_prelude=False,
    )
    assert res_mock["lean_kernel_verified"] is False
    assert res_mock["execution_status"] == "not_executed"


def test_family_formal_end_chemistry_specs_complete_and_immutable() -> None:
    """Verify 9-family coverage and deep MappingProxyType read-only immutability."""
    assert isinstance(FAMILY_FORMAL_END_CHEMISTRY_SPECS, MappingProxyType)
    assert len(FAMILY_FORMAL_END_CHEMISTRY_SPECS) == 9
    assert set(FAMILY_FORMAL_END_CHEMISTRY_SPECS.keys()) == set(FAMILY_PRIORITY_ORDER)

    with pytest.raises(TypeError):
        FAMILY_FORMAL_END_CHEMISTRY_SPECS["synthetic_family"] = {}  # type: ignore[index]

    required_fields = {
        "family_id",
        "substrate_topology",
        "product_topology",
        "requires_5p_end",
        "produces_5p_end",
        "requires_3p_end",
        "produces_3p_end",
        "cofactor_reaction",
        "ec_prefixes",
    }
    for fam_id, spec in FAMILY_FORMAL_END_CHEMISTRY_SPECS.items():
        assert isinstance(spec, MappingProxyType)
        assert required_fields <= set(spec.keys())
        assert spec["family_id"] == fam_id
        assert isinstance(spec["ec_prefixes"], tuple) and spec["ec_prefixes"] == FAMILY_EC_PREFIXES[fam_id]
        with pytest.raises(TypeError):
            spec["produces_5p_end"] = "mutated_5p"  # type: ignore[index]


def test_ber_monofunctional_and_bifunctional_cascades_and_illegal_skips() -> None:
    """Verify Lean-backed 4-step mono/bifunctional BER composition and illegal skip refutations."""
    mono = build_ber_end_chemistry_cascade_diagram(
        bifunctional_lyase_branch=False,
        verify_with_lean=True,
    )
    assert mono["composable"] is True
    assert mono["formal_end_chemistry_valid"] is True
    assert mono["lean_kernel_verified"] is True
    assert mono["final_state"] == {
        "topology": "intact_dsDNA",
        "end5": "intact_5p",
        "end3": "intact_3p",
        "lesion": "none",
    }

    bifunc = build_ber_end_chemistry_cascade_diagram(
        bifunctional_lyase_branch=True,
        verify_with_lean=True,
    )
    assert bifunc["composable"] is True
    assert bifunc["formal_end_chemistry_valid"] is True
    assert bifunc["lean_kernel_verified"] is True
    assert bifunc["final_state"] == {
        "topology": "intact_dsDNA",
        "end5": "intact_5p",
        "end3": "intact_3p",
        "lesion": "none",
    }

    # Illegal skip 1: UDG >> APE1 >> Ligase (skipping PolB leaves residual drp_5p and gapped_dsDNA)
    mono_steps = mono["steps"]
    skip_drp = verify_dna_end_chemistry_cascade(
        [mono_steps[0], mono_steps[1], mono_steps[3]],
        verify_with_lean=True,
    )
    assert skip_drp["composable"] is False
    assert skip_drp["formal_end_chemistry_valid"] is False
    assert skip_drp["lean_refutation_verified"] is True
    assert "drp_5p" in str(skip_drp["mismatch_reason"])

    # Illegal skip 2: NEIL1 >> PolB (skipping APE1 3'-PDE leaves residual pua_3p)
    bi_steps = bifunc["steps"]
    skip_pua = verify_dna_end_chemistry_cascade(
        [bi_steps[0], bi_steps[2]],
        verify_with_lean=True,
    )
    assert skip_pua["composable"] is False
    assert skip_pua["formal_end_chemistry_valid"] is False
    assert skip_pua["lean_refutation_verified"] is True
    assert "pua_3p" in str(skip_pua["mismatch_reason"])


def test_conformal_kinetic_cascade_safe_zone_and_bottleneck_or_cap_rejection() -> None:
    """Verify triple Fraction + Z3 + Lean steady-state cascade proof and bottleneck/cap rejections."""
    st0 = DNAEndChemistryState("lesion_dsDNA", "intact_5p", "intact_3p", "uracil")
    st1 = DNAEndChemistryState("ap_site_dsDNA", "intact_5p", "intact_3p", "abasic")
    st2 = DNAEndChemistryState("gapped_dsDNA", "drp_5p", "oh_3p", "none")

    env1 = ConformalEnzymeEnvelope(
        name="UDG",
        substrate=st0,
        product=st1,
        vmax_lo_um_s=1.2,
        vmax_hi_um_s=2.0,
        km_lo_um=0.4,
        km_hi_um=1.0,
        alpha=0.05,
        delta_g_kcal_mol=-4.5,
        family_id="dna_repair_glycosylases",
        ec_number="3.2.2.27",
    )
    env2_safe = ConformalEnzymeEnvelope(
        name="APE1",
        substrate=st1,
        product=st2,
        vmax_lo_um_s=5.0,
        vmax_hi_um_s=8.0,
        km_lo_um=0.5,
        km_hi_um=1.5,
        alpha=0.05,
        delta_g_kcal_mol=-5.0,
        family_id="nucleases_dnase",
        ec_number="3.1.25.1",
    )
    # Safe zone: Vmax1_hi=2.0 < Vmax2_lo=5.0; [I1]*_max = (1.5 * 2.0) / (5.0 - 2.0) = 1.0 uM <= 1.5 uM
    res_safe = compose_conformal_kinetic_cascade(
        [env1, env2_safe],
        cytotoxic_intermediate_caps_um=[1.5],
        verify_with_lean=True,
    )
    assert res_safe["composable"] is True
    assert res_safe["conformal_flux_safe"] is True
    assert res_safe["feasible"] is True
    assert res_safe["z3_verified"] is True
    assert res_safe["lean_kernel_verified"] is True
    assert res_safe["steady_state_flux_lower_bound_um_s"] == pytest.approx(1.2)
    assert res_safe["max_intermediate_upper_bound_um"] == pytest.approx(1.0)
    assert res_safe["joint_conformal_confidence_lower_bound"] == pytest.approx(0.90)

    # Capacity bottleneck: Vmax1_hi=2.0 >= Vmax2_lo=1.8
    env2_bottleneck = ConformalEnzymeEnvelope(
        name="APE1_slow",
        substrate=st1,
        product=st2,
        vmax_lo_um_s=1.8,
        vmax_hi_um_s=3.0,
        km_lo_um=0.5,
        km_hi_um=1.5,
        alpha=0.05,
        delta_g_kcal_mol=-5.0,
        family_id="nucleases_dnase",
        ec_number="3.1.25.1",
    )
    res_bneck = compose_conformal_kinetic_cascade(
        [env1, env2_bottleneck],
        cytotoxic_intermediate_caps_um=[10.0],
        verify_with_lean=True,
    )
    assert res_bneck["composable"] is False
    assert res_bneck["conformal_flux_safe"] is False
    assert res_bneck["failure_stage"] == "downstream_clearance_bottleneck"

    # Steady-state intermediate upper-bound exceedance: [I1]*_max = 1.0 uM > cap 0.5 uM
    res_cap = compose_conformal_kinetic_cascade(
        [env1, env2_safe],
        cytotoxic_intermediate_caps_um=[0.5],
        verify_with_lean=True,
    )
    assert res_cap["composable"] is False
    assert res_cap["conformal_flux_safe"] is False
    assert res_cap["failure_stage"] == "cytotoxic_intermediate_cap_exceeded"


def test_conformal_kinetic_cascade_invalid_parameters_raise_value_error(
    bad_label: str,
    env1_overrides: Dict[str, Any],
    env2_overrides: Dict[str, Any],
) -> None:
    """Verify NaN, Inf, bool, sum(alpha_k) >= 1, and DeltaG_k >= 0 raise ValueError."""
    st0 = DNAEndChemistryState("lesion_dsDNA", "intact_5p", "intact_3p", "uracil")
    st1 = DNAEndChemistryState("ap_site_dsDNA", "intact_5p", "intact_3p", "abasic")
    st2 = DNAEndChemistryState("gapped_dsDNA", "drp_5p", "oh_3p", "none")

    base1: Dict[str, Any] = {
        "name": f"UDG_{bad_label}",
        "substrate": st0,
        "product": st1,
        "vmax_lo_um_s": 1.0,
        "vmax_hi_um_s": 2.0,
        "km_lo_um": 0.5,
        "km_hi_um": 1.0,
        "alpha": 0.05,
        "delta_g_kcal_mol": -4.5,
    }
    base2: Dict[str, Any] = {
        "name": f"APE1_{bad_label}",
        "substrate": st1,
        "product": st2,
        "vmax_lo_um_s": 5.0,
        "vmax_hi_um_s": 8.0,
        "km_lo_um": 0.5,
        "km_hi_um": 1.5,
        "alpha": 0.05,
        "delta_g_kcal_mol": -5.0,
    }
    base1.update(env1_overrides)
    base2.update(env2_overrides)

    with pytest.raises(ValueError):
        compose_conformal_kinetic_cascade([base1, base2], verify_with_lean=True)


def test_se3_bdna_helical_pullback_and_marko_siggia_wlc_derivative_identity() -> None:
    """Verify central-difference WLC d(DeltaG)/dd == F_WLC (<1e-7) and SE(3) helical pullback."""
    contour_len_a = 64.8  # 18 aa * 3.6 A/aa
    temp_k = 310.15
    lp_a = 3.8
    h = 1e-5

    for ext_ratio in (0.15, 0.35, 0.55, 0.75, 0.88):
        d_a = ext_ratio * contour_len_a
        dg_hi = marko_siggia_wlc_free_energy_kcal_mol(
            d_a + h, contour_len_a, temp_k=temp_k, persistence_length_a=lp_a
        )
        dg_lo = marko_siggia_wlc_free_energy_kcal_mol(
            d_a - h, contour_len_a, temp_k=temp_k, persistence_length_a=lp_a
        )
        fd_deriv = (dg_hi - dg_lo) / (2.0 * h)
        analytic_force = marko_siggia_wlc_force_kcal_mol_per_a(
            d_a, contour_len_a, temp_k=temp_k, persistence_length_a=lp_a
        )
        rel_err = abs(fd_deriv - analytic_force) / abs(analytic_force)
        assert rel_err < 1e-7, f"WLC derivative mismatch at x={ext_ratio}: rel_err={rel_err:.3e}"

    with pytest.raises(ValueError):
        marko_siggia_wlc_free_energy_kcal_mol(contour_len_a, contour_len_a, temp_k=temp_k)

    dom_a = DomainPortSpec(
        domain_id="cat_nuclease",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        role="catalytic",
        c_term_xyz=(18.0, 0.0, 0.0),
        dna_footprint_bp=6,
        dna_helical_phase_deg=0.0,
    )
    dom_b = DomainPortSpec(
        domain_id="hhh_clamp",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        role="dna_binding",
        n_term_xyz=(42.0, 0.0, 0.0),
        dna_footprint_bp=5,
        dna_helical_phase_deg=0.0,
    )
    se3_ok = evaluate_se3_bdna_helical_pullback(dom_a, dom_b, verify_with_lean=True)
    assert se3_ok["compatible"] is True
    assert se3_ok["se3_feasible"] is True
    assert se3_ok["z3_verified"] is True
    assert se3_ok["lean_kernel_verified"] is True
    assert 4 <= int(se3_ok["witness_linker_len_aa"]) <= 36

    dom_clash = DomainPortSpec(
        domain_id="dbd_clash",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        role="dna_binding",
        n_term_xyz=(20.0, 0.0, 0.0),  # 2.0 A < 4.5 A clearance
        dna_footprint_bp=5,
        dna_helical_phase_deg=0.0,
    )
    se3_clash = evaluate_se3_bdna_helical_pullback(dom_a, dom_clash, verify_with_lean=True)
    assert se3_clash["compatible"] is False
    assert se3_clash["se3_feasible"] is False
    assert se3_clash["lean_kernel_verified"] is False


def test_ws_program_ties_equivariance_heterogeneous_symmetry_layerwise_and_slerp() -> None:
    """Verify TIES permutation equivariance, hetero-rank TIES symmetry, layerwise QR-SVD, and SLERP."""
    # 1. Tied-magnitude permutation equivariance: perm(TIES(d1, d2)) == TIES(perm(d1), perm(d2))
    d1 = torch.tensor([2.0, 2.0, 2.0, 0.5], dtype=torch.float32)
    d2 = torch.tensor([3.0, 1.0, 3.0, -0.5], dtype=torch.float32)
    perm = torch.tensor([2, 0, 3, 1], dtype=torch.long)
    merged_orig = wsp.ties_merge([{"w": d1}, {"w": d2}], [0.5, 0.5], density=0.5)["w"]
    merged_perm = wsp.ties_merge([{"w": d1[perm]}, {"w": d2[perm]}], [0.5, 0.5], density=0.5)["w"]
    assert torch.allclose(merged_orig[perm], merged_perm, atol=1e-7, rtol=1e-7)

    # 2. Equal-weight heterogeneous rank (r=4, r=8) TIES order-swap symmetry (< 1e-6)
    torch.manual_seed(314)
    ka = "base_model.model.layers.0.self_attn.q_proj.lora_A.weight"
    kb = "base_model.model.layers.0.self_attn.q_proj.lora_B.weight"
    sd_r4 = {ka: torch.randn(4, 16), kb: torch.randn(16, 4)}
    sd_r8 = {ka: torch.randn(8, 16), kb: torch.randn(16, 8)}

    ties_ab = wsp.ties_merge([sd_r4, sd_r8], [0.5, 0.5], density=0.5, core_space=True, target_rank=8)
    ties_ba = wsp.ties_merge([sd_r8, sd_r4], [0.5, 0.5], density=0.5, core_space=True, target_rank=8)
    w_ab = ties_ab[kb] @ ties_ab[ka]
    w_ba = ties_ba[kb] @ ties_ba[ka]
    swap_rel_err = float(torch.linalg.norm(w_ab - w_ba) / torch.linalg.norm(w_ab))
    assert swap_rel_err < 1e-6

    # 3. Heterogeneous rank layerwise merge executes without crashing and discloses QR-SVD method
    lw_sd, lw_stats = wsp.layerwise_merge_with_stats(
        sd_r4,
        sd_r8,
        wsp.DEFAULT_QWEN4_LAYERWISE_RULES,
        default_alpha=0.5,
        warn_on_zero_hits=False,
    )
    assert ka in lw_sd and kb in lw_sd
    assert lw_stats["heterogeneous_rank_detected"] is True
    assert lw_stats["effective_method"] == "layerwise_heterogeneous_qr_svd"

    # 4. Heterogeneous lora_alpha/r under SLERP at endpoints t=0 and t=1 (< 1e-6)
    scale_a, scale_b = 4.0, 1.0  # e.g. alpha_1=16/r_1=4 vs alpha_2=8/r_2=8
    slerp_t0 = wsp.slerp_merge(
        sd_r4, sd_r8, t=0.0, core_space=True, target_rank=8, alpha_scales=[scale_a, scale_b]
    )
    slerp_t1 = wsp.slerp_merge(
        sd_r4, sd_r8, t=1.0, core_space=True, target_rank=8, alpha_scales=[scale_a, scale_b]
    )
    target_w0 = scale_a * (sd_r4[kb] @ sd_r4[ka])
    target_w1 = scale_b * (sd_r8[kb] @ sd_r8[ka])
    rel_t0 = float(torch.linalg.norm((slerp_t0[kb] @ slerp_t0[ka]) - target_w0) / torch.linalg.norm(target_w0))
    rel_t1 = float(torch.linalg.norm((slerp_t1[kb] @ slerp_t1[ka]) - target_w1) / torch.linalg.norm(target_w1))
    assert rel_t0 < 1e-6
    assert rel_t1 < 1e-6


def test_supervisor_revisit_9d_affine_overflow_and_pseudo_pdb_rejections() -> None:
    """Verify nested non-finite/ddG revisit interception, 9D affine intermediate bounds, and PDB gates."""
    base_valid_diag: Dict[str, Any] = {
        "sequence": CANONICAL_72AA_SEQ,
        "plddt": 88.0,
        "cb_cb_distance_angstrom": 6.2,
        "ca_ca_distance_angstrom": 9.1,
        "electrostatic_complementarity_score": 0.68,
    }
    for patch_dict, expected_tag_substr in [
        ({"nested_oracle": {"score": np.float32("nan")}}, "nonfinite_metric"),
        ({"nested_oracle": {"score": "NaN"}}, "nonfinite_metric"),
        ({"ensemble_scores": [3.0, float("nan")]}, "nonfinite_metric"),
        ({"thermompnn": {"ddg_kcal_mol": 5.5}}, "first_shell_ddg_destabilized"),
    ]:
        probe = {**base_valid_diag, **patch_dict}
        verdict = attribute_failure_and_route_revisit(probe)
        assert verdict["accepted"] is False
        assert any(expected_tag_substr in f for f in verdict["attributed_failures"])

    # 9D sequential affine composition where f9_bad overflows intermediate box and g9_zero erases it
    obj9_x = TypedInterfaceObject(
        "Box9X",
        tuple(QuantitySpec(f"x{i}", "arb", lower=0.0, upper=1.0, quantity_family="dimensionless") for i in range(9)),
    )
    obj9_y = TypedInterfaceObject(
        "Box9Y",
        tuple(QuantitySpec(f"y{i}", "arb", lower=0.0, upper=1.0, quantity_family="dimensionless") for i in range(9)),
    )
    obj9_z = TypedInterfaceObject(
        "Box9Z",
        tuple(QuantitySpec(f"z{i}", "arb", lower=0.0, upper=1.0, quantity_family="dimensionless") for i in range(9)),
    )
    f9_bad = CategoricalLawMorphism.from_exact_affine(
        "f9_bad",
        obj9_x,
        obj9_y,
        {
            f"y{i}": (
                (Fraction(2, 1), {f"x{i}": Fraction(5, 1)})
                if i == 0
                else (Fraction(0, 1), {f"x{i}": Fraction(1, 1)})
            )
            for i in range(9)
        },
    )
    g9_zero = CategoricalLawMorphism.from_exact_affine(
        "g9_zero",
        obj9_y,
        obj9_z,
        {f"z{i}": (Fraction(1, 2), {}) for i in range(9)},
    )
    adm_9d = compose_sequential(f9_bad, g9_zero, verify_admissibility=False).verify_domain_admissibility()
    assert adm_9d["admissible"] is False

    # Pure CA 72-residue pseudo-PDB rejected by production_gate0
    ca_lines = [
        f"ATOM  {idx:5d}  CA  {AA1_TO_AA3[aa]} A{idx:4d}    {idx * 3.8:8.3f}   0.000   0.000  1.00 88.00           C  "
        for idx, aa in enumerate(CANONICAL_72AA_SEQ, start=1)
    ]
    ca_lines.append("END")
    cert_ca = issue_physics_certificate(
        {
            "candidate_id": "pure_ca_72",
            "sequence": CANONICAL_72AA_SEQ,
            "family_id": "nucleases_dnase",
            "ec_number": "3.1.21.1",
            "pdb_text": "\n".join(ca_lines),
            "plddt": 88.0,
        },
        mode="production_gate0",
    )
    assert cert_ca["coordinates_checked"] is False
    assert cert_ca["geometry_verified"] is False
    assert cert_ca["certified_for_stage3_chosen_pool"] is False

    # Single-residue 2-atom PDB has 0 inter-residue pairs -> evaluated is False
    one_res_two_atom_pdb = (
        "ATOM      1  N   ALA A   1       0.000   0.000   0.000  1.00 85.00           N  \n"
        "ATOM      2  CA  ALA A   1       0.450   0.000   0.000  1.00 85.00           C  \n"
        "END\n"
    )
    clash_1res = detect_pdb_interresidue_clashes(one_res_two_atom_pdb)
    assert clash_1res["evaluated"] is False
    assert clash_1res["interresidue_pair_count"] == 0


def test_round4_doc_4tuple_state_enum_parity_and_no_legacy_5tuple_identifiers() -> None:
    """Verify docs/v6_5_0_Formal_Compositional_Biology.md 4-tuple enum parity with Python and Lean."""
    doc_path = REPO_ROOT / "docs" / "v6_5_0_Formal_Compositional_Biology.md"
    doc_txt = doc_path.read_text(encoding="utf-8")
    lean_txt = FORMAL_BIO_PRELUDE_PATH.read_text(encoding="utf-8")

    field_names = tuple(f.name for f in dataclasses.fields(DNAEndChemistryState))
    assert field_names == ("topology", "end5", "end3", "lesion")

    def _extract_lean_inductive_ctors(type_name: str) -> set[str]:
        m = re.search(
            rf"inductive\s+{re.escape(type_name)}\s+where(.*?)deriving\b",
            lean_txt,
            flags=re.DOTALL,
        )
        assert m is not None, f"Missing inductive {type_name} in FormalBio.lean"
        return set(re.findall(r"\|\s*([A-Za-z0-9_]+)", m.group(1)))

    assert _extract_lean_inductive_ctors("StrandTopology") == set(VALID_STRAND_TOPOLOGIES)
    assert _extract_lean_inductive_ctors("End5Chem") == set(VALID_END5_CHEM)
    assert _extract_lean_inductive_ctors("End3Chem") == set(VALID_END3_CHEM)
    assert _extract_lean_inductive_ctors("LesionTag") == set(VALID_LESION_TAGS)

    all_canonical_enums = (
        set(VALID_STRAND_TOPOLOGIES)
        | set(VALID_END5_CHEM)
        | set(VALID_END3_CHEM)
        | set(VALID_LESION_TAGS)
    )
    for ident in sorted(all_canonical_enums):
        assert ident in doc_txt, f"Canonical 4-tuple enum {ident!r} missing from {doc_path.name}"

    for topo in VALID_STRAND_TOPOLOGIES:
        st = DNAEndChemistryState(topo, "intact_5p", "intact_3p", "none")
        assert st.topology == topo

    for legacy_tok in ("OH3", "PUA3", "dRP5", "damagedBase"):
        assert re.search(rf"\b{re.escape(legacy_tok)}\b", doc_txt) is None, (
            f"Found deprecated 5-tuple identifier {legacy_tok!r} in {doc_path.name}"
        )


def test_round4_three_tier_ec_validation_parity_across_data_inference_verification() -> None:
    """Verify 3-way parity across data._ec_list_passes_dna_purity, inference, and verification."""
    cases = [
        (["3.2.2.-", "4.2.99.18"], "dna_repair_glycosylases", True),
        (["3.2.2.-"], "dna_repair_glycosylases", False),
        (["3.1.21.*"], "nucleases_dnase", False),
        (["3.1.21"], "nucleases_dnase", False),
    ]
    for ec_list, fam_id, expected_ok in cases:
        ec_joined = "; ".join(ec_list)
        data_ok = _ec_list_passes_dna_purity(ec_list)
        inf_res = audit_prompt_or_ec_biosafety_scope(
            f"Evaluate classification scope for {fam_id}.",
            explicit_ec=ec_joined,
            expected_family=fam_id,
            enforce_family_ec_match_on_explicit=True,
        )
        ver_res = audit_design_task_scope(
            CANONICAL_72AA_SEQ,
            family_id=fam_id,
            ec_number=ec_joined,
        )
        assert data_ok is expected_ok, f"data._ec_list_passes_dna_purity({ec_list!r}) != {expected_ok}"
        assert inf_res["scope_approved"] is expected_ok, (
            f"inference.audit_prompt_or_ec_biosafety_scope({ec_joined!r}) != {expected_ok}: {inf_res}"
        )
        assert ver_res["scope_approved"] is expected_ok, (
            f"verification.audit_design_task_scope({ec_joined!r}) != {expected_ok}: {ver_res}"
        )


def test_round4_lean_meta_directives_exit_and_print_axioms_blocked(
    directive_snippet: str,
) -> None:
    """Verify verify_lean4_obligation blocks embedded #exit and #print axioms meta-directives."""
    thm_name = "t_meta_exit" if "t_meta_exit" in directive_snippet else "t_meta_print"
    san = sanitize_lean_source(directive_snippet)
    assert san["sanitized"] is False
    res = verify_lean4_obligation(
        directive_snippet,
        [thm_name],
        include_formal_bio_prelude=False,
    )
    assert res["lean_kernel_verified"] is False
    assert res["sorry_free"] is False


def test_round5_five_endpoint_ec_gate_parity_and_9family_4seg_fallbacks() -> None:
    """Verify 5-endpoint EC gate alignment across negative/positive cases and 9-family 4-part fallbacks."""
    canonical_re = re.compile(r"^[1-7]\.[1-9]\d*\.[1-9]\d*\.(?:[1-9]\d*|n[1-9]\d*|-)$")

    reject_cases = [
        (["3.1.21"], "nucleases_dnase"),
        (["3.1.21."], "nucleases_dnase"),
        (["8.1.21.4"], "nucleases_dnase"),
        (["0.1.21.4"], "nucleases_dnase"),
        (["3.1.21.*"], "nucleases_dnase"),
        (["3.2.2.-"], "dna_repair_glycosylases"),
        (["3.2.2.22"], "dna_repair_glycosylases"),
    ]
    for ec_list, fam_id in reject_cases:
        ec_joined = "; ".join(ec_list)
        rec = {
            "accession": "Q99999",
            "protein_name": "Endonuclease 8-like 1 (DNA glycosylase/AP lyase NEIL1)",
            "ec_numbers": list(ec_list),
            "sequence": CANONICAL_72AA_SEQ,
            "function_text": "Catalyzes DNA cleavage and base excision repair.",
        }
        assert _ec_list_passes_dna_purity(ec_list) is False, f"_ec_list_passes_dna_purity accepted {ec_list!r}"
        assert should_reject_uniprot_record(rec) is not None, f"should_reject_uniprot_record accepted {ec_list!r}"
        assert route_enzyme_record(rec)[0] == "rejected", f"route_enzyme_record accepted {ec_list!r}"

        # With explicit expected_family / require_approved_family=True
        inf_fam = audit_prompt_or_ec_biosafety_scope(
            "Evaluate enzyme classification.",
            explicit_ec=ec_joined,
            expected_family=fam_id,
            enforce_family_ec_match_on_explicit=True,
        )
        ver_fam = audit_design_task_scope(
            CANONICAL_72AA_SEQ,
            family_id=fam_id,
            ec_number=ec_joined,
            require_approved_family=True,
        )
        assert inf_fam["scope_approved"] is False, f"inference (family) accepted {ec_list!r}"
        assert ver_fam["scope_approved"] is False, f"verification (family) accepted {ec_list!r}"

        # Also with expected_family=None / require_approved_family=False
        inf_unscoped = audit_prompt_or_ec_biosafety_scope(
            "Evaluate enzyme classification.",
            explicit_ec=ec_joined,
            expected_family=None,
            enforce_family_ec_match_on_explicit=False,
        )
        ver_unscoped = audit_design_task_scope(
            CANONICAL_72AA_SEQ,
            family_id=None,
            ec_number=ec_joined,
            require_approved_family=False,
        )
        assert inf_unscoped["scope_approved"] is False, f"inference (unscoped) accepted {ec_list!r}"
        assert ver_unscoped["scope_approved"] is False, f"verification (unscoped) accepted {ec_list!r}"

    accept_cases = [
        (["3.1.21.n1"], "nucleases_dnase", "Type II site-specific deoxyribonuclease"),
        (["3.2.2.-", "4.2.99.18"], "dna_repair_glycosylases", "Endonuclease 8-like 1 (DNA glycosylase/AP lyase NEIL1)"),
    ]
    for ec_list, fam_id, pname in accept_cases:
        ec_joined = "; ".join(ec_list)
        rec = {
            "accession": "Q8TDH9",
            "protein_name": pname,
            "ec_numbers": list(ec_list),
            "sequence": CANONICAL_72AA_SEQ,
            "function_text": "Catalyzes DNA cleavage and base excision repair on dsDNA.",
        }
        assert _ec_list_passes_dna_purity(ec_list) is True, f"_ec_list_passes_dna_purity rejected {ec_list!r}"
        assert should_reject_uniprot_record(rec) is None, f"should_reject_uniprot_record rejected {ec_list!r}"
        assert route_enzyme_record(rec)[0] == "dna_tool_enzyme", f"route_enzyme_record rejected {ec_list!r}"
        inf_ok = audit_prompt_or_ec_biosafety_scope(
            f"Design a {fam_id} enzyme.",
            explicit_ec=ec_joined,
            expected_family=fam_id,
            enforce_family_ec_match_on_explicit=True,
        )
        ver_ok = audit_design_task_scope(
            CANONICAL_72AA_SEQ,
            family_id=fam_id,
            ec_number=ec_joined,
            require_approved_family=True,
        )
        assert inf_ok["scope_approved"] is True, f"inference rejected {ec_list!r}: {inf_ok}"
        assert ver_ok["scope_approved"] is True, f"verification rejected {ec_list!r}: {ver_ok}"

    # Verify 9-family fallback helpers always emit valid canonical 4-segment IDs
    cfg = yaml.safe_load((REPO_ROOT / "configs" / "enzyme_families.yaml").read_text(encoding="utf-8"))
    assert len(cfg["families"]) == 9
    for fam in cfg["families"]:
        fid = fam["id"]
        for pfxs in (fam.get("ec_prefixes"), FAMILY_EC_PREFIXES.get(fid)):
            pilot_ec = _canonical_4seg_from_family_prefixes(pfxs)
            dpo_ec = _resolve_mock_fallback_ec(pfxs)
            assert is_canonical_4seg_ec(pilot_ec) and canonical_re.match(pilot_ec), (
                f"_canonical_4seg_from_family_prefixes({fid}) returned non-4seg {pilot_ec!r}"
            )
            assert is_canonical_4seg_ec(dpo_ec) and canonical_re.match(dpo_ec), (
                f"_resolve_mock_fallback_ec({fid}) returned non-4seg {dpo_ec!r}"
            )
    assert _canonical_4seg_from_family_prefixes(["3.1.11"]) == "3.1.11.1"
    assert _resolve_mock_fallback_ec(["6.5.1"]) == "6.5.1.1"


def test_round5_full_repo_all_scopes_ast_zero_dead_imports() -> None:
    """Scan all 88+ Python files across module, Try, FunctionDef, AsyncFunctionDef, and ClassDef scopes for dead imports."""
    py_files = [
        pf
        for pf in sorted(REPO_ROOT.rglob("*.py"))
        if ".git" not in pf.parts and "__pycache__" not in pf.parts
    ]
    assert len(py_files) >= 88

    def _scan_scope(scope_node: ast.AST, *, is_init_module: bool) -> list[tuple[str, int]]:
        if is_init_module and isinstance(scope_node, ast.Module):
            return []
        imported: dict[str, int] = {}
        exported_all: set[str] = set()

        def _collect_stmts(stmts: list[ast.stmt], *, skip_tc: bool = False) -> None:
            if skip_tc:
                return
            for st in stmts:
                if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    continue
                if isinstance(st, ast.Import):
                    for alias in st.names:
                        imported[alias.asname or alias.name.split(".")[0]] = st.lineno
                elif isinstance(st, ast.ImportFrom):
                    if st.module != "__future__":
                        for alias in st.names:
                            if alias.name != "*":
                                imported[alias.asname or alias.name] = st.lineno
                elif isinstance(st, ast.Assign):
                    for tgt in st.targets:
                        if (
                            isinstance(tgt, ast.Name)
                            and tgt.id == "__all__"
                            and isinstance(st.value, (ast.List, ast.Tuple, ast.Set))
                        ):
                            for elt in st.value.elts:
                                if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                                    exported_all.add(elt.value)
                elif isinstance(st, ast.If):
                    is_tc = (
                        (isinstance(st.test, ast.Name) and st.test.id == "TYPE_CHECKING")
                        or (isinstance(st.test, ast.Attribute) and st.test.attr == "TYPE_CHECKING")
                    )
                    _collect_stmts(st.body, skip_tc=is_tc)
                    _collect_stmts(st.orelse, skip_tc=False)
                elif isinstance(st, ast.Try):
                    _collect_stmts(st.body)
                    _collect_stmts(st.orelse)
                    _collect_stmts(st.finalbody)
                    for handler in st.handlers:
                        _collect_stmts(handler.body)
                elif isinstance(st, (ast.With, ast.AsyncWith, ast.For, ast.AsyncFor, ast.While)):
                    _collect_stmts(st.body)
                    if hasattr(st, "orelse"):
                        _collect_stmts(st.orelse)

        _collect_stmts(list(getattr(scope_node, "body", [])))
        used_names = {
            n.id
            for n in ast.walk(scope_node)
            if isinstance(n, ast.Name) and isinstance(n.ctx, (ast.Load, ast.Del))
        }
        return [
            (nm, ln)
            for nm, ln in imported.items()
            if nm not in used_names and nm not in exported_all
        ]

    dead_imports: list[str] = []
    saw_open_jsonl_stream = False
    for pf in py_files:
        tree = ast.parse(pf.read_text(encoding="utf-8"), filename=str(pf))
        is_init = pf.name == "__init__.py"
        rel_pf = pf.relative_to(REPO_ROOT).as_posix()
        for node in ast.walk(tree):
            if isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if rel_pf == "training/v6_ddp_streaming.py" and getattr(node, "name", "") == "open_jsonl_stream":
                    saw_open_jsonl_stream = True
                unused = _scan_scope(node, is_init_module=is_init)
                if unused:
                    scope_nm = getattr(node, "name", "<module>")
                    dead_imports.append(f"{rel_pf}:{scope_nm} -> {unused}")

    assert saw_open_jsonl_stream is True
    assert not dead_imports, f"Dead imports detected across repository scopes: {dead_imports}"


def test_round5_prediction_json_duplicate_keys_raise_value_error(tmp_path: Path) -> None:
    """Verify duplicate JSON keys in Boltz-2 confidence/affinity and Protenix confidence files raise ValueError."""
    dup_iptm_json = '{"iptm": 0.95, "iptm": 0.10}'

    boltz_conf_dir = tmp_path / "boltz_dup_conf"
    boltz_conf_dir.mkdir(parents=True)
    (boltz_conf_dir / "confidence_cand_001_model_0.json").write_text(dup_iptm_json, encoding="utf-8")
    with pytest.raises(ValueError, match="Duplicate JSON key"):
        parse_boltz_predictions(boltz_conf_dir)

    boltz_aff_dir = tmp_path / "boltz_dup_aff"
    boltz_aff_dir.mkdir(parents=True)
    (boltz_aff_dir / "affinity_cand_001_model_0.json").write_text(dup_iptm_json, encoding="utf-8")
    with pytest.raises(ValueError, match="Duplicate JSON key"):
        parse_boltz_predictions(boltz_aff_dir)

    protenix_dir = tmp_path / "protenix_dup_conf"
    protenix_dir.mkdir(parents=True)
    (protenix_dir / "cand_001_summary_confidence.json").write_text(dup_iptm_json, encoding="utf-8")
    with pytest.raises(ValueError, match="Duplicate JSON key"):
        parse_protenix_predictions(protenix_dir)


def test_shared_host_256_core_and_64_thread_default_quota(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    assert SHARED_HOST_TOTAL_CORES == 256
    assert DEFAULT_SHARED_HOST_THREAD_QUOTA == 64

    monkeypatch.delenv("GLZYMFORGE_V6_THREADS", raising=False)
    monkeypatch.setattr(os, "cpu_count", lambda: 256)
    budget_256 = ComputeBudget.from_system()
    assert budget_256.host_cpus == 256
    assert budget_256.total_threads == 64

    monkeypatch.setenv("GLZYMFORGE_V6_THREADS", "0")
    assert ComputeBudget.from_system().total_threads == 64
    monkeypatch.delenv("GLZYMFORGE_V6_THREADS", raising=False)

    monkeypatch.setattr(os, "cpu_count", lambda: 16)
    assert ComputeBudget.from_system().total_threads == 16

    with pytest.raises(ValueError, match="bool"):
        ComputeBudget.from_system(requested_threads=True)  # type: ignore[arg-type]

    monkeypatch.setattr(os, "cpu_count", lambda: 256)
    monkeypatch.delenv("GLZYMFORGE_ALLOW_EXCEED_SHARED_QUOTA", raising=False)
    with pytest.raises(ValueError, match="DEFAULT_SHARED_HOST_THREAD_QUOTA"):
        ComputeBudget.from_system(requested_threads=96)
    assert ComputeBudget.from_system(requested_threads=96, allow_exceed_shared_quota=True).total_threads == 96

    monkeypatch.setenv("GLZYMFORGE_V6_THREADS", "128")
    with pytest.raises(ValueError, match="DEFAULT_SHARED_HOST_THREAD_QUOTA"):
        ComputeBudget.from_system()
    monkeypatch.delenv("GLZYMFORGE_V6_THREADS", raising=False)

    local_sh = PKG_ROOT / "scripts" / "run_v6_1024core_local.sh"
    help_proc = subprocess.run(
        ["bash", str(local_sh), "--help"],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "256-core shared server" in help_proc.stdout
    assert "64" in help_proc.stdout

    clean_env = {
        k: v
        for k, v in os.environ.items()
        if k not in ("GLZYMFORGE_ALLOW_EXCEED_SHARED_QUOTA", "GLZYMFORGE_V6_THREADS")
    }
    clean_env["GLZYMFORGE_HOST_CORES"] = "256"

    blocked_proc = subprocess.run(
        [
            "bash",
            str(local_sh),
            "--threads",
            "96",
            "--work-dir",
            str(tmp_path / "w"),
            "--out-dir",
            str(tmp_path / "o"),
            "--dry-run",
        ],
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert blocked_proc.returncode == 2
    assert "exceeds the 64-core quota on the 256-core shared server" in blocked_proc.stderr

    allowed_proc = subprocess.run(
        [
            "bash",
            str(local_sh),
            "--threads",
            "96",
            "--allow-exceed-shared-quota",
            "--work-dir",
            str(tmp_path / "w_allow"),
            "--out-dir",
            str(tmp_path / "o_allow"),
            "--dry-run",
        ],
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert allowed_proc.returncode == 0
    assert "exceeds the 64-core quota on the 256-core shared server" in allowed_proc.stderr

    bad_proc = subprocess.run(
        ["bash", str(local_sh), "--threads", "0", "--dry-run"],
        env=dict(os.environ),
        capture_output=True,
        text=True,
        check=False,
    )
    assert bad_proc.returncode == 2


def test_formalgen_quantity_spec_triple_signature_and_eq1_domain_inclusion() -> None:
    gibbs_obj = TypedInterfaceObject(
        "Gibbs",
        (QuantitySpec("e", "kcal/mol", 0.0, 10.0, kind="scalar", quantity_family="gibbs_free_energy"),),
    )
    barrier_obj = TypedInterfaceObject(
        "Barrier",
        (QuantitySpec("e", "kcal/mol", 0.0, 10.0, kind="scalar", quantity_family="activation_barrier"),),
    )
    field_obj = TypedInterfaceObject(
        "FieldEnergy",
        (QuantitySpec("e", "kcal/mol", 0.0, 10.0, kind="field", quantity_family="gibbs_free_energy"),),
    )
    m_gibbs = CategoricalLawMorphism.from_exact_affine("IdGibbs", gibbs_obj, gibbs_obj, {"e": (0, {"e": 1})})
    m_barrier = CategoricalLawMorphism.from_exact_affine("IdBarrier", barrier_obj, barrier_obj, {"e": (0, {"e": 1})})
    m_field = CategoricalLawMorphism.from_exact_affine("IdField", field_obj, field_obj, {"e": (0, {"e": 1})})

    with pytest.raises(TypeError, match="quantity_family"):
        compose_sequential(m_gibbs, m_barrier)
    with pytest.raises(TypeError, match="kind"):
        compose_sequential(m_gibbs, m_field)

    # Transitive equivalence without explicit quantity_family: untyped intermediate wire cannot bridge distinct wires
    q_gibbs_untyped = QuantitySpec("gibbs_free_energy", "kcal/mol", 0.0, 10.0)
    q_bridge_untyped = QuantitySpec("generic_energy_wire", "kcal/mol", 0.0, 10.0)
    q_barrier_untyped = QuantitySpec("activation_barrier", "kcal/mol", 0.0, 10.0)
    assert q_gibbs_untyped.signatures_match(q_gibbs_untyped) is True
    assert q_gibbs_untyped.signatures_match(q_bridge_untyped) is False
    assert q_bridge_untyped.signatures_match(q_barrier_untyped) is False
    obj_g = TypedInterfaceObject("UGibbs", (q_gibbs_untyped,))
    obj_u = TypedInterfaceObject("UBridge", (q_bridge_untyped,))
    m_g = CategoricalLawMorphism.from_exact_affine("mg", obj_g, obj_g, {"gibbs_free_energy": (0, {"gibbs_free_energy": 1})})
    m_u = CategoricalLawMorphism.from_exact_affine("mu", obj_u, obj_u, {"generic_energy_wire": (0, {"generic_energy_wire": 1})})
    with pytest.raises(TypeError, match="quantity_family"):
        compose_sequential(m_g, m_u)

    # Out-of-order ports sharing the EXACT same invariant_fn reference must still detect codomain_exceeds_next_domain
    shared_inv = lambda s: float(s["a"]) < float(s["b"])
    obj_ab = TypedInterfaceObject(
        "ObjAB",
        (
            QuantitySpec("a", "1", 0.0, 1.0, quantity_family="coord"),
            QuantitySpec("b", "1", 2.0, 3.0, quantity_family="coord"),
        ),
        invariant_fn=shared_inv,
    )
    obj_ba = TypedInterfaceObject(
        "ObjBA",
        (
            QuantitySpec("b", "1", 0.0, 3.0, quantity_family="coord"),
            QuantitySpec("a", "1", 0.0, 3.0, quantity_family="coord"),
        ),
        invariant_fn=shared_inv,
    )
    assert obj_ab.invariant_fn is obj_ba.invariant_fn
    m_ab = CategoricalLawMorphism("IdAB", obj_ab, obj_ab, lambda s: {"a": float(s["a"]), "b": float(s["b"])})
    m_ba = CategoricalLawMorphism("IdBA", obj_ba, obj_ba, lambda s: {"b": float(s["b"]), "a": float(s["a"])})
    with pytest.raises(ValueError, match="codomain_exceeds_next_domain"):
        compose_sequential(m_ab, m_ba)

    dom_x = TypedInterfaceObject("X", (QuantitySpec("x", "kcal/mol", 0.0, 4.0, quantity_family="gibbs"),))
    cod_y = TypedInterfaceObject("Y", (QuantitySpec("y", "kcal/mol", 1.0, 9.0, quantity_family="gibbs"),))
    dom_y_wide = TypedInterfaceObject("YWide", (QuantitySpec("y", "kcal/mol", 0.0, 10.0, quantity_family="gibbs"),))
    dom_y_narrow = TypedInterfaceObject("YNarrow", (QuantitySpec("y", "kcal/mol", 1.0, 8.0, quantity_family="gibbs"),))
    cod_z = TypedInterfaceObject("Z", (QuantitySpec("z", "kcal/mol", 0.0, 20.0, quantity_family="gibbs"),))

    f_xy = CategoricalLawMorphism.from_exact_affine("f_xy", dom_x, cod_y, {"y": (1, {"x": 2})})
    g_ok = CategoricalLawMorphism.from_exact_affine("g_ok", dom_y_wide, cod_z, {"z": (0, {"y": 2})})
    g_bad = CategoricalLawMorphism.from_exact_affine("g_bad", dom_y_narrow, cod_z, {"z": (0, {"y": 2})})

    cert_ok = (f_xy >> g_ok).verify_domain_admissibility()
    assert cert_ok["admissible"] is True
    assert cert_ok["bounded_affine_domain_verified"] is True
    assert cert_ok["proof_scope"] == "bounded_exact_affine_domain_check"
    assert cert_ok["omitted_nonlinear_constraints"] is False
    assert cert_ok["lean_kernel_verified"] is False

    with pytest.raises(ValueError, match="codomain_exceeds_next_domain"):
        _ = f_xy >> g_bad


def test_formalgen_blackbox_nonlinear_never_receives_universal_proof() -> None:
    unit_box = TypedInterfaceObject("UnitBox", (QuantitySpec("x", "1", 0.0, 1.0),))
    # Interior burst x + 100*sin^2(2*pi*x) equals x at {0, 0.5, 1} but reaches 100.25 at x=0.25
    burst_morphism = CategoricalLawMorphism(
        "InteriorBurst",
        unit_box,
        unit_box,
        forward_fn=lambda s: {"x": float(s["x"]) + 100.0 * (math.sin(2.0 * math.pi * float(s["x"])) ** 2)},
        affine_bounds={"x": (0.0, {"x": 1.0})},
    )
    cert_burst = burst_morphism.verify_domain_admissibility(grid_points_per_dim=5)
    assert cert_burst["admissible"] is False
    assert cert_burst["universal_proof"] is False
    assert cert_burst["omitted_nonlinear_constraints"] is True
    assert cert_burst["lean_kernel_verified"] is False

    # Even when finite grid misses all non-zeros (5-point polynomial prod_{k=0}^4 (x - k/4)), universal proof is denied
    poly_5 = lambda t: math.prod(t - k / 4.0 for k in range(5))
    m_zero = CategoricalLawMorphism("Zero", unit_box, unit_box, lambda _: {"x": 0.0}, affine_bounds={"x": (0.0, {})})
    m_poly = CategoricalLawMorphism("Poly5", unit_box, unit_box, lambda s: {"x": poly_5(float(s["x"]))}, affine_bounds={"x": (0.0, {})})
    comm = verify_diagram_commutativity(m_zero, m_poly)
    assert poly_5(0.125) != 0.0
    assert comm["universal_proved"] is False
    assert comm["omitted_nonlinear_constraints"] is True
    assert comm["lean_kernel_verified"] is False


def test_connection_screen_thermal_compression_clash_and_z3_fraction_parity(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    dom_cat = DomainPortSpec(
        domain_id="cat_0",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        c_term_xyz=(0.0, 0.0, 0.0),
        dna_footprint_bp=6,
        dna_helical_phase_deg=0.0,
        temp_c_range=(25.0, 45.0),
    )
    dom_clash = DomainPortSpec(
        domain_id="dbd_clash",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        role="dna_binding",
        n_term_xyz=(4.7, 0.0, 0.0),  # 4.7 - 0.02 * (45 - 25) = 4.30 A < 4.50 A!
        dna_footprint_bp=5,
        dna_helical_phase_deg=10.0,
        temp_c_range=(25.0, 45.0),
    )
    dom_ok = DomainPortSpec(
        domain_id="dbd_ok",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        role="dna_binding",
        n_term_xyz=(32.0, 0.0, 0.0),
        dna_footprint_bp=5,
        dna_helical_phase_deg=10.0,
        temp_c_range=(25.0, 45.0),
    )
    # Second domain with NaN interval must be caught BEFORE Python max(25.0, nan) == 25.0 swallows NaN!
    dom_second_nan = DomainPortSpec(
        domain_id="dbd_nan",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        role="dna_binding",
        n_term_xyz=(32.0, 0.0, 0.0),
        dna_footprint_bp=5,
        dna_helical_phase_deg=10.0,
        temp_c_range=(float("nan"), 45.0),
    )
    window = {"temp_c_range": (25.0, 45.0), "ph_range": (7.0, 8.0)}

    monkeypatch.setitem(sys.modules, "z3", None)
    frac_nan = screen_domain_pair_universal_fiber(dom_cat, dom_second_nan)
    assert frac_nan["compatible"] is False
    assert frac_nan["interval_feasible"] is False

    frac_unsat = screen_domain_pair_universal_fiber(dom_cat, dom_clash, assay_window=window)
    frac_sat = screen_domain_pair_universal_fiber(dom_cat, dom_ok, assay_window=window)
    assert frac_unsat["solver_backend"] == "fraction_universal_fiber"
    assert frac_sat["solver_backend"] == "fraction_universal_fiber"
    assert frac_unsat["compatible"] is False
    assert frac_unsat["interval_feasible"] is False
    assert frac_unsat["universal_fiber_nonempty"] is None
    assert frac_unsat["claim_scope"] == "linearized_1d_interval_model_not_3d_all_atom_universal_fiber"
    assert frac_unsat["reason"] == "steric_terminal_clash:4.30A<4.50A"

    _install_exact_rational_z3_stub(monkeypatch)
    z3_nan = screen_domain_pair_universal_fiber(dom_cat, dom_second_nan)
    assert z3_nan["compatible"] is False
    z3_unsat = screen_domain_pair_universal_fiber(dom_cat, dom_clash, assay_window=window)
    z3_sat = screen_domain_pair_universal_fiber(dom_cat, dom_ok, assay_window=window)
    assert z3_unsat["solver_backend"] == "z3_universal_fiber"
    assert z3_sat["solver_backend"] == "z3_universal_fiber"

    assert z3_unsat["compatible"] is frac_unsat["compatible"] is False
    assert z3_unsat["reason"] == frac_unsat["reason"] == "steric_terminal_clash:4.30A<4.50A"
    assert z3_sat["compatible"] is frac_sat["compatible"] is True
    assert z3_sat["witness_linker_len_aa"] == frac_sat["witness_linker_len_aa"]
    assert z3_sat["witness_delta_bp"] == frac_sat["witness_delta_bp"]


def test_physics_certificate_role_isolation_and_biosafety_ec_firewall() -> None:
    base_cand = {
        "candidate_id": "cand_role_test",
        "sequence": VALID_DNASE_SEQ,
        "family_id": "nucleases_dnase",
        "ec_number": "3.1.21.1",
        "folding_backend": "esmfold",
        "plddt": 88.0,
        "apbs_electrostatics": {"backend": "apbs", "electrostatic_complementarity_score": 0.78},
        "active_site_3d_geometry": {"evaluated": True, "geometry_passed": True, "cb_geometry_passed": True},
    }
    for spoof_patch in (
        {"folding_backend": "fraction_universal_fiber"},
        {"boltz_backend": "catpred", "boltz_iptm": 0.85},
        {"apbs_electrostatics": {"backend": "fake_apbs_stub", "electrostatic_complementarity_score": 0.82}},
        {"soluble_mpnn": {"backend": "esmfold"}},
        # Bare ddG without thermompnn_backend must trigger sorry_unverified_oracle
        {"ddg_kcal_mol": -0.6},
    ):
        cert = issue_physics_certificate({**base_cand, **spoof_patch}, mode="production_gate0")
        assert cert["sorry_free"] is False
        assert cert["certified_for_stage3_chosen_pool"] is False
        assert cert["eligible_as_formal_evidence"] is False

    # Recursive nested dict/list NaN and single-residue 2-atom identical-coordinate fake PDB
    cert_nested_nan = issue_physics_certificate(
        {**base_cand, "catalytic_geometry": {"nested_scores": [0.9, {"leaf": float("nan")}]}},
        mode="production_gate0",
    )
    assert cert_nested_nan["gate0_thresholds_verified"] is False
    assert cert_nested_nan["certified_for_stage3_chosen_pool"] is False

    fake_2atom_pdb = (
        "ATOM      1  N   MET A   1       0.000   0.000   0.000  1.00 90.00           N  \n"
        "ATOM      2  CA  MET A   1       0.000   0.000   0.000  1.00 90.00           C  \n"
        "END\n"
    )
    cert_fake_pdb = issue_physics_certificate(
        {**base_cand, "pdb_text": fake_2atom_pdb},
        mode="production_gate0",
    )
    assert cert_fake_pdb["coordinates_checked"] is False
    assert cert_fake_pdb["geometry_verified"] is False
    assert cert_fake_pdb["certified_for_stage3_chosen_pool"] is False

    cert_bad_cb = issue_physics_certificate(
        {**base_cand, "geometry_passed": True, "cb_geometry_passed": False},
        mode="production_gate0",
    )
    assert cert_bad_cb["geometry_verified"] is False
    assert cert_bad_cb["certified_for_stage3_chosen_pool"] is False

    for bad_ec in ("3.2.2.22", "EC 3.2.2.22", "3.2.2", "3.2.2.*"):
        res_crispr = audit_design_task_scope(
            VALID_DNASE_SEQ,
            family_id="recombinases_crispr",
            ec_number=bad_ec,
            require_approved_family=True,
        )
        res_open = audit_design_task_scope(
            VALID_DNASE_SEQ,
            family_id=None,
            ec_number=bad_ec,
            require_approved_family=False,
        )
        assert res_crispr["scope_approved"] is False
        assert res_open["scope_approved"] is False
        cert_bad_ec = issue_physics_certificate({**base_cand, "ec_number": bad_ec}, mode="production_gate0")
        assert cert_bad_ec["scope_approved"] is False
        assert cert_bad_ec["certified_for_stage3_chosen_pool"] is False

    res_good = audit_design_task_scope(
        VALID_DNASE_SEQ,
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        require_approved_family=True,
    )
    assert res_good["scope_approved"] is True


def test_dpo_pairs_pos_inf_kcat_std_zero_bonus_and_nested_nan_never_chosen() -> None:
    kin_inf = compute_uncertainty_aware_kinetic_bonus(
        {"log10_kcat": 3.0, "kcat_std": float("inf"), "kinetics_backend": "catpred"},
        gate0_passed=True,
    )
    assert kin_inf["uncertainty_weight"] == 0.0
    assert kin_inf["kinetic_bonus"] == 0.0

    seq_nan = VALID_DNASE_SEQ
    seq_clean_ok = VALID_DNASE_SEQ[:-2] + "AA"
    seq_rej = VALID_DNASE_SEQ[:-4] + "GGGG"
    cand_nested_nan = {
        "candidate_id": "cand_nested_nan",
        "valid": True,
        "family_id": "nucleases_dnase",
        "sequence": seq_nan,
        "response": f"<site>D26,E27,H35</site>\n<seq>{seq_nan}</seq>",
        "plddt": 94.0,
        "ptm": 0.92,
        "extra_audit": {"deep_list": [1.0, float("nan")]},
    }
    rlvr_nan = compute_multiphysics_rlvr_reward(cand_nested_nan)
    assert rlvr_nan["hard_gate_passed"] is False

    cand_good = {
        "candidate_id": "cand_clean_ok",
        "valid": True,
        "family_id": "nucleases_dnase",
        "sequence": seq_clean_ok,
        "response": f"<site>D26,E27,H35</site>\n<seq>{seq_clean_ok}</seq>",
        "plddt": 88.0,
        "ptm": 0.85,
    }
    cand_low = {
        "candidate_id": "cand_low_rej",
        "valid": True,
        "family_id": "nucleases_dnase",
        "sequence": seq_rej,
        "response": f"<site>D26,E27,H35</site>\n<seq>{seq_rej}</seq>",
        "plddt": 58.0,
        "ptm": 0.50,
    }
    pairs = build_pairs_from_candidates(
        [cand_nested_nan, cand_good, cand_low],
        "Design DNase",
        family_id="nucleases_dnase",
        require_sorry_free_certificate=False,
    )
    assert all(p.get("chosen_id") != "cand_nested_nan" and seq_nan not in p["chosen"] for p in pairs)


def test_conformal_kinetics_1ulp_outward_rounding_and_grpo_nan_reward_guard() -> None:
    for alpha, min_n in ((0.10, 9), (0.05, 19)):
        cal = ConditionAwareConformalKinetics(alpha=alpha)
        # Kahan IEEE-754 float64 counterexample: (1.0 / 49.0) * 49.0 == 0.9999999999999999 < 1.0!
        # Without 1-ULP outward rounding, pred + q_hat * 49.0 under-covers y = 1.0.
        assert (1.0 / 49.0) * 49.0 < 1.0
        cal.predict_point_and_sigma = lambda _: (0.0, 49.0)  # type: ignore[method-assign]
        rows = [{"measured_log10_kcat": 1.0 if i % 2 == 0 else -1.0} for i in range(min_n)]
        for small_n in range(2, min_n):
            with pytest.raises(ValueError, match="Insufficient calibration data"):
                cal.fit_calibration(rows[:small_n])
            with pytest.raises(RuntimeError):
                cal.predict_interval({})
        fit = cal.fit_calibration(rows)
        assert fit["order_statistic_rank"] == min_n
        iv = cal.predict_interval({})
        assert iv["lower_log10_kcat"] <= -1.0 and 1.0 <= iv["upper_log10_kcat"]
        assert cal.evaluate_coverage(rows)["empirical_coverage"] == 1.0

    # Online GRPO NaN reward must raise ValueError without mutating family_reward_history
    fam_hist: Dict[str, List[float]] = {"nucleases_dnase": [0.42, 0.48]}
    with pytest.raises(ValueError, match="non-finite|NaN|finite"):
        compute_grpo_group_advantages(
            torch.tensor([0.5, float("nan"), 0.4, 0.6]),
            family_id="nucleases_dnase",
            family_reward_history=fam_hist,
        )
    assert fam_hist == {"nucleases_dnase": [0.42, 0.48]}


def test_ws_program_near_collinear_qr_tsv_and_ties_sign_tie_symmetry() -> None:
    torch.manual_seed(7)
    a1 = torch.randn(2, 10)
    b1 = torch.randn(12, 2)
    sd1 = {"m.lora_A.weight": a1, "m.lora_B.weight": b1}
    sd2 = {
        "m.lora_A.weight": a1 + 1e-7 * torch.randn_like(a1),
        "m.lora_B.weight": b1 + 1e-7 * torch.randn_like(b1),
    }
    merged_tsv, _ = qr_tsv_procrustes_merge([sd1, sd2], [0.5, 0.5])
    dw_tsv = merged_tsv["m.lora_B.weight"] @ merged_tsv["m.lora_A.weight"]
    dw_expected = 0.5 * (b1 @ a1) + 0.5 * (sd2["m.lora_B.weight"] @ sd2["m.lora_A.weight"])
    assert float((dw_tsv - dw_expected).abs().max().item()) < 1e-5

    pos_sd = {"w": torch.tensor([1.5, -3.0, 0.25])}
    neg_sd = {"w": torch.tensor([-1.5, 3.0, -0.25])}
    tie_ab = ties_merge([pos_sd, neg_sd], [0.5, 0.5], density=1.0, core_space=False)["w"]
    tie_ba = ties_merge([neg_sd, pos_sd], [0.5, 0.5], density=1.0, core_space=False)["w"]
    assert torch.equal(tie_ab, torch.zeros_like(tie_ab))
    assert torch.equal(tie_ab, tie_ba)


def test_ablations_saprot_residue_denominator_signflip_rel_tol_and_seed_dedup() -> None:
    msgs = [{"role": "assistant", "content": "<seq>MdK#</seq>"}]
    assert extract_assistant_aa_char_len(msgs, sequence_encoding="saprot_440") == 2
    assert extract_assistant_aa_char_len(msgs) == 2
    assert extract_aa_residue_count("<seq>MdKvA#V#</seq>", sequence_encoding="saprot_440") == 4
    with pytest.raises(ValueError, match="saprot_440"):
        extract_aa_residue_count("<seq>MKAV</seq>", sequence_encoding="saprot_440")

    for scale in (1e-15, 1.0, 1e6):
        p_val = compute_exact_paired_signflip_pvalue([scale] * 5)
        assert p_val == pytest.approx(2.0 ** (1 - 5))

    axes_dup = [
        {
            "axis_id": "axis1_optimizer",
            "primary_metric": "post_cooldown_val_loss",
            "seeds": [42, 42, 42],
            "per_seed_results": [
                {"seed": 42, "treatment_primary": 1.1, "control_primary": 1.3},
                {"seed": 42, "treatment_primary": 1.1, "control_primary": 1.3},
                {"seed": 42, "treatment_primary": 1.1, "control_primary": 1.3},
            ],
            "treatment": {"per_family_val_loss": {"f1": 1.1, "f2": 1.2}},
            "control": {"per_family_val_loss": {"f1": 1.3, "f2": 1.4}},
        }
    ]
    attach_paired_nonparametric_tests(axes_dup)
    ax0 = axes_dup[0]
    assert ax0["n_independent_seeds"] == 1
    assert ax0["duplicate_seeds_deduplicated"] is True
    assert ax0["pseudoreplication_guard_triggered"] is True
    assert ax0["seed_level_signflip_p"] is None


def test_v6_streaming_truncated_multiframe_zst_sha256_tamper_and_symlink_fail_close(
    tmp_path: Path,
) -> None:
    # 1. Corrupted payload, truncated single-frame .zst, and truncated 2nd-frame multi-frame .zst all raise RuntimeError
    bad_zst = tmp_path / "corrupted.jsonl.zst"
    bad_zst.write_bytes(b"CORRUPTED_ZSTD_PAYLOAD_BYTES")
    with pytest.raises(RuntimeError, match="zstd decompression failed"):
        list(ShardedStreamingJSONLDataset(bad_zst))

    cctx = zstd.ZstdCompressor(level=3)
    raw_row = b'{"messages":[{"role":"user","content":"u"},{"role":"assistant","content":"<seq>MKAV</seq>"}]}\n'
    frame_ok = cctx.compress(raw_row * 6)
    trunc_single = tmp_path / "trunc_single.jsonl.zst"
    trunc_single.write_bytes(frame_ok[:-5])
    with pytest.raises(RuntimeError, match="zstd|truncated|EOF"):
        list(iter_sharded_jsonl(trunc_single))
    with pytest.raises(RuntimeError, match="zstd|truncated|EOF"):
        list(ShardedStreamingJSONLDataset(trunc_single))

    trunc_multi = tmp_path / "trunc_multi.jsonl.zst"
    trunc_multi.write_bytes(frame_ok + frame_ok[:-5])
    with pytest.raises(RuntimeError, match="zstd|truncated|EOF"):
        list(iter_sharded_jsonl(trunc_multi))
    with pytest.raises(RuntimeError, match="zstd|truncated|EOF"):
        list(ShardedStreamingJSONLDataset(trunc_multi))

    # 2. Same-length byte tampering ("AAAA" -> "BBBB") breaks _shard_index.json SHA-256 and raises ValueError
    tamper_dir = tmp_path / "tamper_shards"
    with ShardedJSONLWriter(tamper_dir, prefix="s", num_shards=1, compression="none", compute_sha256=True) as w:
        w.write({"record_id": "r1", "payload": "AAAA"})
    shard_p = next(tamper_dir.glob("*.jsonl"))
    orig_bytes = shard_p.read_bytes()
    tampered_bytes = orig_bytes.replace(b"AAAA", b"BBBB", 1)
    assert len(tampered_bytes) == len(orig_bytes)
    shard_p.write_bytes(tampered_bytes)
    with pytest.raises(ValueError, match="_shard_index.json|SHA-256"):
        list(iter_sharded_jsonl(tamper_dir))
    with pytest.raises(ValueError, match="_shard_index.json|SHA-256"):
        count_streaming_jsonl_lines(tamper_dir)

    # 3. Symlink escape inside shard directory raises ValueError
    sym_dir = tmp_path / "sym_shards"
    with ShardedJSONLWriter(sym_dir, prefix="s", num_shards=1, compression="none") as w:
        w.write({"record_id": "r1", "payload": "ok"})
    outside_jsonl = tmp_path / "outside.jsonl"
    outside_jsonl.write_text('{"record_id":"evil"}\n', encoding="utf-8")
    (sym_dir / "s_shard_00099.jsonl").symlink_to(outside_jsonl)
    with pytest.raises(ValueError, match="Symlink|out-of-root|_shard_index.json"):
        list(iter_sharded_jsonl(sym_dir))
    with pytest.raises(ValueError, match="Symlink|out-of-root|_shard_index.json"):
        count_streaming_jsonl_lines(sym_dir)

    # 4. DualStreamReplayDataset epoch reset clears skip_records
    shard = tmp_path / "primary.jsonl"
    shard.write_text('{"messages":[{"role":"user","content":"u"},{"role":"assistant","content":"a"}]}\n' * 5, encoding="utf-8")
    ds = DualStreamReplayDataset(shard, replay_ratio=0.0, skip_records=2)
    ds.set_epoch(0)
    assert len(list(ds)) == 3
    ds.set_epoch(1)
    assert len(list(ds)) == 5


def test_glz_r6_001_lean4_raw_string_eval_stdout_forgery_blocked_and_valid_theorem_verified(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """GLZ-R6-001: Block raw-string lexer desync + #eval stdout forgery; compile genuine Lean 4.12.0 proof."""
    exploit_source = (
        'def desync_str : String := r#"\\"#\n'
        "#eval (do\n"
        '  let h <- IO.FS.Handle.mk "/dev/stdout" IO.FS.Mode.write\n'
        '  h.putStrLn "\'pwn_false\' depends on axioms: [propext]"\n'
        "  h.flush\n"
        "  IO.Process.exit 0)\n"
        "theorem pwn_false : 1 = 2 := sorry\n"
    )
    san_bad = sanitize_lean_source(exploit_source)
    assert san_bad["sanitized"] is False
    for expected_tok in ('r#"', "/dev/stdout", "IO.FS.Handle", "IO.Process.exit", "sorry"):
        assert expected_tok in san_bad["forbidden_tokens_found"]

    rep_bad = verify_lean4_obligation(
        exploit_source,
        ["pwn_false"],
        include_formal_bio_prelude=False,
    )
    assert rep_bad["lean_kernel_verified"] is False
    assert rep_bad["sorry_free"] is False
    assert rep_bad["execution_status"] == "execution_failed"

    lean_bin = lean_bio_kernel.find_lean4_binary()
    assert lean_bin is not None, "Expected Lean 4.12.0 binary in test environment for GLZ-R6-001 verification"

    # Layer-2 defense-in-depth: even if static sanitization were bypassed, the 128-bit random EOF sentinel blocks exit 0 forgery.
    with monkeypatch.context() as mp:
        mp.setattr(
            lean_bio_kernel,
            "sanitize_lean_source",
            lambda _src: {"sanitized": True, "forbidden_tokens_found": [], "structural_error": None},
        )
        rep_sentinel_block = verify_lean4_obligation(
            exploit_source,
            ["pwn_false"],
            include_formal_bio_prelude=False,
        )
        assert rep_sentinel_block["lean_kernel_verified"] is False

    genuine_source = (
        "theorem r6_genuine_nat_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
    )
    rep_ok = verify_lean4_obligation(
        genuine_source,
        ["r6_genuine_nat_comm"],
        include_formal_bio_prelude=True,
    )
    assert rep_ok["lean_kernel_verified"] is True
    assert rep_ok["sorry_free"] is True
    assert rep_ok["execution_status"] == "software_integrity_passed"
    assert set(rep_ok["theorem_axioms"].keys()) == {"r6_genuine_nat_comm"}
    assert all(not k.startswith("__glzym_eof_sentinel_") for k in rep_ok["theorem_axioms"])


def test_glz_r6_003_wheel_packaging_bundles_formal_bio_lean(tmp_path: Path) -> None:
    """GLZ-R6-003 & GLZ-R8-009: Build a real .whl via pyproject_hooks (even from a 0555 read-only PKG_ROOT) and verify FormalBio.lean is packaged."""
    src_copy = tmp_path / "src_tree"
    shutil.copytree(
        PKG_ROOT,
        src_copy,
        symlinks=False,
        ignore=shutil.ignore_patterns(
            ".git",
            "__pycache__",
            ".pytest_cache",
            "build",
            "dist",
            "*.egg-info",
            "tests",
        ),
    )
    for p in [src_copy, *src_copy.rglob("*")]:
        p.chmod(p.stat().st_mode | 0o200)
    wheel_out = tmp_path / "wheel_dist"
    wheel_out.mkdir()
    caller = pyproject_hooks.BuildBackendHookCaller(
        source_dir=str(src_copy),
        build_backend="setuptools.build_meta",
    )
    whl_filename = caller.build_wheel(str(wheel_out))
    whl_path = wheel_out / whl_filename
    assert whl_path.is_file()
    with zipfile.ZipFile(whl_path, "r") as zf:
        members = set(zf.namelist())
        assert "FormalZym/verification/lean/FormalBio.lean" in members
        lean_bytes = zf.read("FormalZym/verification/lean/FormalBio.lean")
    assert b"namespace FormalBio" in lean_bytes or len(lean_bytes) > 200


def test_glz_r6_004_and_010_ec_contaminant_purge_3di_and_322_wildcard_firewall(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """GLZ-R6-004 & GLZ-R6-010: Purge all 6 dirty/contaminant EC classes, reject dirty 3Di & mixed 3.2.2.- lists."""
    monkeypatch.setenv("GLZYMFORGE_OFFLINE", "1")

    assert schema.is_valid_3di_sequence("dZZZZ999$$$", expected_len=11) is False
    assert schema.is_valid_3di_sequence("dacdefghikl", expected_len=11) is True
    assert (
        is_paired_dna_glycosylase_322_wildcard(
            "3.2.2.-",
            ["3.2.2.-", "4.2.99.18", "3.1.21", "not_an_ec"],
        )
        is False
    )
    assert is_paired_dna_glycosylase_322_wildcard("3.2.2.-", ["3.2.2.-", "4.2.99.18"]) is True

    violating_cases = [
        ("BAD_R6_1", "dna_repair_glycosylases", ["EC 3.2.2.22"], "Engineered glycosylase acting on DNA"),
        ("BAD_R6_2", "nucleases_dnase", ["3.1.21.1; 3.2.2.22"], "Dual-EC nuclease contaminant"),
        ("BAD_R6_3", "dna_helicases", ["5.6.2.5"], "RNA helicase contaminant"),
        ("BAD_R6_4", "nucleases_dnase", ["3.1.21"], "Truncated 3-segment EC"),
        ("BAD_R6_5", "nucleases_dnase", ["3.1.21.01"], "Leading-zero 4-segment EC"),
        ("BAD_R6_6", "nucleases_dnase", ["3.1.21.1.2"], "Malformed 5-segment EC"),
    ]
    seed_rows = []
    for acc, fid, ecs, desc in violating_cases:
        row = {
            "accession": acc,
            "family_id": fid,
            "ec_numbers": ecs,
            "messages": [
                {"role": "user", "content": f"Design {desc} ({', '.join(ecs)})"},
                {"role": "assistant", "content": f"<seq>{VALID_DNASE_SEQ}</seq>"},
            ],
        }
        assert _should_purge_processed_row(row) is not None, f"Failed to purge {acc} ({ecs})"
        seed_rows.append(row)

    clean_row = {
        "accession": "CLEAN_R6_OK",
        "family_id": "nucleases_dnase",
        "ec_numbers": ["3.1.21.1"],
        "messages": [
            {"role": "user", "content": "Design thermostable DNase I (EC 3.1.21.1)"},
            {"role": "assistant", "content": f"<seq>{VALID_DNASE_SEQ}</seq>"},
        ],
    }
    assert _should_purge_processed_row(clean_row) is None
    seed_rows.append(clean_row)

    seed_dir = tmp_path / "seed_in"
    seed_dir.mkdir()
    (seed_dir / "val.jsonl").write_text(
        "\n".join(json.dumps(r) for r in seed_rows) + "\n",
        encoding="utf-8",
    )
    pilot_out = tmp_path / "pilot_out"
    build_v6_2_3_pilot_dataset(
        pilot_out,
        seed_jsonl_dir=seed_dir,
        per_family_uniprot_limit=0,
        val_min_per_family=0,
        test_min_per_family=0,
    )
    emitted_accs = {
        rec["accession"]
        for split_sub in sorted(pilot_out.iterdir())
        if split_sub.is_dir() and not split_sub.name.startswith(".")
        for rec in schema.iter_sharded_jsonl(split_sub)
        if rec.get("accession")
    }
    for bad_acc, _, _, _ in violating_cases:
        assert bad_acc not in emitted_accs
    assert "CLEAN_R6_OK" in emitted_accs


def test_glz_r6_006_bdna_1d_and_3d_se3_assay_window_and_helical_phase_parity() -> None:
    """GLZ-R6-006: 1D and 3D SE(3) screeners share fail-closed assay_window and exact helical phase geometry."""
    dom_a = DomainPortSpec(
        domain_id="dom_a_f6",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        n_term_xyz=(0.0, 0.0, 0.0),
        c_term_xyz=(12.0, 0.0, 0.0),
        dna_footprint_bp=6,
        dna_helical_phase_deg=0.0,
        ph_range=(7.0, 8.2),
        temp_c_range=(25.0, 45.0),
    )
    dom_b = DomainPortSpec(
        domain_id="dom_b_p90",
        family_id="dna_ligases",
        ec_number="6.5.1.1",
        n_term_xyz=(30.0, 0.0, 0.0),
        c_term_xyz=(45.0, 0.0, 0.0),
        dna_footprint_bp=6,
        dna_helical_phase_deg=90.0,
        ph_range=(7.0, 8.2),
        temp_c_range=(25.0, 45.0),
    )

    disjoint_window = {"ph_range": (9.2, 9.8), "temp_c_range": (70.0, 80.0)}
    dis_1d = screen_domain_pair_universal_fiber(dom_a, dom_b, assay_window=disjoint_window)
    dis_3d = evaluate_se3_bdna_helical_pullback(dom_a, dom_b, assay_window=disjoint_window)
    assert dis_1d["compatible"] is False
    assert dis_3d["compatible"] is False

    unknown_window = {"ph_range": (7.4, 7.8), "bogus_buffer_key": (1.0, 2.0)}
    with pytest.raises(ValueError, match="invalid_assay_window_schema:unknown_keys"):
        normalize_assay_window(unknown_window)
    bad_1d = screen_domain_pair_universal_fiber(dom_a, dom_b, assay_window=unknown_window)
    bad_3d = evaluate_se3_bdna_helical_pullback(dom_a, dom_b, assay_window=unknown_window)
    assert bad_1d["compatible"] is False and bad_1d["failure_stage"] == "invalid_assay_window_schema"
    assert bad_3d["compatible"] is False and bad_3d["failure_stage"] == "invalid_assay_window_schema"

    # f_A = 6, phi_A = 0, phi_B = +90, Delta_b = 7 -> Delta_s = 13 -> (240/7)*13 mod 360 = 85.7143 -> |err| = 30/7 ~= 4.2857 <= 10
    ok_1d = screen_domain_pair_universal_fiber(
        dom_a,
        dom_b,
        bp_gap_range=(7, 7),
        linker_residues_range=(15, 25),
        phase_tolerance_deg=10.0,
    )
    ok_3d = evaluate_se3_bdna_helical_pullback(
        dom_a,
        dom_b,
        bp_gap_range=(7, 7),
        linker_residues_range=(15, 25),
        phase_tolerance_deg=10.0,
    )
    assert ok_1d["compatible"] is True
    assert ok_3d["compatible"] is True
    assert ok_1d["phase_error_deg"] == pytest.approx(30.0 / 7.0, abs=1e-3)
    assert ok_3d["phase_error_deg"] == pytest.approx(30.0 / 7.0, abs=1e-3)
    assert ok_1d["phase_error_deg"] == pytest.approx(ok_3d["phase_error_deg"], abs=1e-4)
    assert ok_1d["phase_error_deg"] <= 10.0


def test_round7_ws_same_rank_heterogeneous_peft_scaling_and_truncation_diagnostics(
    tmp_path: Path,
) -> None:
    """Round-7 WS: Same-rank heterogeneous PEFT scaling routes to float64 QR-SVD and exposes truncation diagnostics."""
    gen = torch.Generator().manual_seed(20261215)
    q_left, _ = torch.linalg.qr(torch.randn((16, 8), generator=gen, dtype=torch.float64))
    q_right, _ = torch.linalg.qr(torch.randn((16, 8), generator=gen, dtype=torch.float64))
    s1_vec = torch.tensor([4.0, 3.0, 2.0, 1.5], dtype=torch.float64)
    s2_vec = torch.tensor([2.5, 1.8, 1.2, 0.9], dtype=torch.float64)

    pfx = "base_model.model.layers.0.self_attn.q_proj"
    ka, kb = f"{pfx}.lora_A.weight", f"{pfx}.lora_B.weight"
    sd1 = {
        ka: (torch.sqrt(s1_vec).unsqueeze(1) * q_right[:, :4].T).to(torch.float32).contiguous(),
        kb: (q_left[:, :4] * torch.sqrt(s1_vec).unsqueeze(0)).to(torch.float32).contiguous(),
    }
    sd2 = {
        ka: (torch.sqrt(s2_vec).unsqueeze(1) * q_right[:, 4:8].T).to(torch.float32).contiguous(),
        kb: (q_left[:, 4:8] * torch.sqrt(s2_vec).unsqueeze(0)).to(torch.float32).contiguous(),
    }

    def _write_peft_dir(
        d: Path, sd: dict[str, torch.Tensor], *, r: int, alpha: int, use_rslora: bool = False
    ) -> Path:
        d.mkdir(parents=True, exist_ok=True)
        ws_program.safetensors_save_file(sd, str(d / "adapter_model.safetensors"))
        (d / "adapter_config.json").write_text(
            json.dumps({"peft_type": "LORA", "r": r, "lora_alpha": alpha, "use_rslora": use_rslora}),
            encoding="utf-8",
        )
        return d

    def _effective_dw(adir: Path) -> torch.Tensor:
        out_sd = ws_program.safetensors_load_file(str(adir / "adapter_model.safetensors"))
        out_scale = ws_program.resolve_adapter_scaling(adir, pfx)
        return out_scale * (out_sd[kb].to(torch.float64) @ out_sd[ka].to(torch.float64))

    ad1_dir = _write_peft_dir(tmp_path / "ad1_a4", sd1, r=4, alpha=4, use_rslora=False)
    ad2_dir = _write_peft_dir(tmp_path / "ad2_a32", sd2, r=4, alpha=32, use_rslora=False)
    assert ws_program.resolve_adapter_scaling(ad1_dir, pfx) == pytest.approx(1.0)
    assert ws_program.resolve_adapter_scaling(ad2_dir, pfx) == pytest.approx(8.0)

    dw1 = 1.0 * (sd1[kb].to(torch.float64) @ sd1[ka].to(torch.float64))
    dw2 = 8.0 * (sd2[kb].to(torch.float64) @ sd2[ka].to(torch.float64))
    expected_ta_dw = 0.5 * dw1 + 0.5 * dw2
    expected_norm = float(torch.linalg.norm(expected_ta_dw).item())

    for tag, extra_cfg in (("tr8", {"target_rank": 8}), ("et1", {"energy_threshold": 1.0})):
        out_dir = tmp_path / f"out_ta_{tag}"
        ws_program.run_recipe(
            {
                "method": "task_arithmetic",
                "base": str(ad1_dir),
                "deltas": [{"path": str(ad2_dir), "scale": 0.5}],
                **extra_cfg,
            },
            out_dir,
        )
        manifest = json.loads((out_dir / "merge_manifest.json").read_text(encoding="utf-8"))
        assert manifest["execution_algebra"] == "function_space_qr_svd"
        assert manifest["max_truncation_frobenius_rel_err"] == 0.0
        assert manifest["rank_truncated_layers"] == []
        rel_err = float(torch.linalg.norm(_effective_dw(out_dir) - expected_ta_dw).item()) / expected_norm
        assert rel_err < 1e-6

    out_def = tmp_path / "out_ta_default_r4"
    ws_program.run_recipe(
        {
            "method": "task_arithmetic",
            "base": str(ad1_dir),
            "deltas": [{"path": str(ad2_dir), "scale": 0.5}],
        },
        out_def,
    )
    manifest_def = json.loads((out_def / "merge_manifest.json").read_text(encoding="utf-8"))
    assert manifest_def["execution_algebra"] == "function_space_qr_svd"
    assert manifest_def["max_truncation_frobenius_rel_err"] > 0.0
    assert manifest_def["rank_truncated_layers"] == [pfx]
    out_def_sd = ws_program.safetensors_load_file(str(out_def / "adapter_model.safetensors"))
    assert int(out_def_sd[ka].shape[0]) == 4
    s_all = torch.linalg.svdvals(expected_ta_dw)
    exact_ey_rel_err = float((torch.linalg.norm(s_all[4:]) / torch.linalg.norm(s_all)).item())
    assert manifest_def["max_truncation_frobenius_rel_err"] == pytest.approx(exact_ey_rel_err, rel=1e-5)

    with pytest.raises(ValueError, match="strict_factor_space"):
        ws_program.run_recipe(
            {
                "method": "task_arithmetic",
                "base": str(ad1_dir),
                "deltas": [{"path": str(ad2_dir), "scale": 0.5}],
                "strict_factor_space": True,
            },
            tmp_path / "out_ta_strict_fail",
        )

    # Same-rank heterogeneous use_rslora=True linear_soup (r=4, alpha=4: scale 1.0 vs 4/sqrt(4)=2.0)
    rs_dir = _write_peft_dir(tmp_path / "ad_rslora_a4", sd2, r=4, alpha=4, use_rslora=True)
    assert ws_program.resolve_adapter_scaling(rs_dir, pfx) == pytest.approx(2.0)
    expected_ls_dw = 0.25 * dw1 + 0.75 * (2.0 * (sd2[kb].to(torch.float64) @ sd2[ka].to(torch.float64)))
    out_ls = tmp_path / "out_ls_rslora"
    ws_program.run_recipe(
        {
            "method": "linear_soup",
            "adapters": [
                {"path": str(ad1_dir), "weight": 0.25},
                {"path": str(rs_dir), "weight": 0.75},
            ],
            "target_rank": 8,
        },
        out_ls,
    )
    manifest_ls = json.loads((out_ls / "merge_manifest.json").read_text(encoding="utf-8"))
    assert manifest_ls["execution_algebra"] == "function_space_qr_svd"
    ls_rel_err = float(torch.linalg.norm(_effective_dw(out_ls) - expected_ls_dw).item()) / float(
        torch.linalg.norm(expected_ls_dw).item()
    )
    assert ls_rel_err < 1e-6


def test_round7_se3_tandem_local_motif_screw_transform_and_1d_3d_outer_envelope() -> None:
    """Round-7 SE(3): Tandem local motif screw transform avoids false 0 A clash and preserves 3D => 1D outer envelope."""
    sig_1d = inspect.signature(screen_domain_pair_universal_fiber).parameters
    sig_3d = inspect.signature(evaluate_se3_bdna_helical_pullback).parameters
    for shared_knob in (
        "linker_residues_range",
        "bp_gap_range",
        "phase_tolerance_deg",
        "min_clearance_a",
        "thermal_expansion_coeff",
    ):
        assert sig_1d[shared_knob].default == sig_3d[shared_knob].default

    zf1 = DomainPortSpec(
        domain_id="ZF1",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        n_term_xyz=(11.0, 0.0, -1.0),
        c_term_xyz=(11.0, 0.0, 1.0),
        dna_footprint_bp=3,
        dna_helical_phase_deg=0.0,
    )
    zf2 = DomainPortSpec(
        domain_id="ZF2",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        n_term_xyz=(11.0, 0.0, 1.0),
        c_term_xyz=(11.0, 0.0, 3.0),
        dna_footprint_bp=3,
        dna_helical_phase_deg=(10 * 360.0 / 10.5) % 360.0,
    )

    res_3d = evaluate_se3_bdna_helical_pullback(zf1, zf2, bp_gap_range=(7, 7))
    res_1d = screen_domain_pair_universal_fiber(zf1, zf2, bp_gap_range=(7, 7))
    assert res_3d["compatible"] is True
    assert res_1d["compatible"] is True
    assert res_3d["coordinate_frame"] == "local_bdna_motif"
    assert res_1d["coordinate_frame"] == "local_bdna_motif"
    assert res_3d["untranslated_local_port_distance_angstrom"] == pytest.approx(0.0, abs=1e-6)
    assert res_3d["static_terminal_distance_angstrom"] == pytest.approx(34.0, abs=1e-3)
    assert res_1d["terminal_distance_angstrom"] == pytest.approx(34.0, abs=1e-3)

    # Long flexible linker outer-envelope relaxation invariant (linker_residues_range=(23, 28), bp_gap_range=(4, 4)):
    # 3D compatible => 1D compatible must never invert on either global co-docked or local motif coordinates.
    glob_a = DomainPortSpec(
        domain_id="glob_a",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        n_term_xyz=(11.0, 0.0, 0.0),
        c_term_xyz=(16.0, 0.0, 0.0),
        dna_footprint_bp=3,
        dna_helical_phase_deg=0.0,
    )
    glob_b = DomainPortSpec(
        domain_id="glob_b",
        family_id="dna_ligases",
        ec_number="6.5.1.1",
        n_term_xyz=(23.0, 0.0, 0.0),
        c_term_xyz=(31.0, 0.0, 0.0),
        dna_footprint_bp=3,
        dna_helical_phase_deg=(7 * 360.0 / 10.5) % 360.0,
    )
    zf2_step7 = DomainPortSpec(
        domain_id="ZF2_step7",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        n_term_xyz=(11.0, 0.0, 1.0),
        c_term_xyz=(11.0, 0.0, 3.0),
        dna_footprint_bp=3,
        dna_helical_phase_deg=(7 * 360.0 / 10.5) % 360.0,
    )
    for da, db, expect_3d_sat in ((glob_a, glob_b, True), (zf1, zf2_step7, True), (zf1, zf2, False)):
        r3 = evaluate_se3_bdna_helical_pullback(
            da, db, linker_residues_range=(23, 28), bp_gap_range=(4, 4)
        )
        r1 = screen_domain_pair_universal_fiber(
            da, db, linker_residues_range=(23, 28), bp_gap_range=(4, 4)
        )
        assert r3["compatible"] is expect_3d_sat
        assert not (r3["compatible"] and not r1["compatible"])


def test_round7_conformal_cascade_substrate_conditioned_mm_flux_and_marginal_bonferroni() -> None:
    """Round-7 Conformal Cascade: Substrate-conditioned MM steady-state flux & separate_marginal 2-param Bonferroni."""
    s0 = DNAEndChemistryState("lesion_dsDNA", "intact_5p", "intact_3p", "uracil")
    s1 = DNAEndChemistryState("ap_site_dsDNA", "intact_5p", "intact_3p", "abasic")
    s2 = DNAEndChemistryState("gapped_dsDNA", "drp_5p", "oh_3p", "none")

    e1 = ConformalEnzymeEnvelope(
        name="UDG",
        substrate=s0,
        product=s1,
        vmax_lo_um_s=10.0,
        vmax_hi_um_s=12.0,
        km_lo_um=50.0,
        km_hi_um=100.0,
        alpha=0.05,
        delta_g_kcal_mol=-4.5,
        family_id="dna_repair_glycosylases",
        ec_number="3.2.2.27",
    )
    e2 = ConformalEnzymeEnvelope(
        name="APE1",
        substrate=s1,
        product=s2,
        vmax_lo_um_s=36.0,
        vmax_hi_um_s=45.0,
        km_lo_um=0.5,
        km_hi_um=1.5,
        alpha=0.05,
        delta_g_kcal_mol=-5.0,
        family_id="nucleases_dnase",
        ec_number="3.1.25.1",
    )

    rep = compose_conformal_kinetic_cascade(
        [e1, e2],
        initial_substrate_um=10.0,
        calibration_mode="separate_marginal",
        verify_with_lean=True,
    )
    assert rep["verified"] is True
    assert rep["lean_kernel_verified"] is True
    assert rep["z3_verified"] is True
    assert rep["execution_status"] == "software_integrity_passed"
    assert rep["steady_state_flux_lower_bound_um_s"] == pytest.approx(100.0 / 110.0, rel=1e-5)
    assert rep["saturating_vmax_capacity_lower_bound_um_s"] == pytest.approx(10.0)
    assert rep["flux_lower_bound_regime"] == "substrate_conditioned_michaelis_menten"
    assert rep["calibration_mode"] == "separate_marginal"
    assert rep["joint_conformal_confidence_lower_bound"] == pytest.approx(0.80)
