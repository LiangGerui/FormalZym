"""Pure formal compositional theory, Lean 4.12.0 zero-sorryAx kernel, Z3/Fraction affine & interval solvers, Split-Conformal quantile algebra, and SE(3)+WLC geometric math tests."""

from __future__ import annotations

import ast

import dataclasses

from pip._vendor import pyproject_hooks

import inspect

import math

import os

from pathlib import Path

import re

import shutil

import subprocess

import sys

from types import MappingProxyType

import zipfile

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]

PKG_ROOT = REPO_ROOT

from FormalZym.core.enzymology import (
    FAMILY_EC_PREFIXES,
    FAMILY_FORMAL_END_CHEMISTRY_SPECS,
    FAMILY_PRIORITY_ORDER,
)

import FormalZym.verification.lean_bio_kernel as lean_bio_kernel_mod

from FormalZym.verification.categorical_diagrams import (
    CategoricalLawMorphism,
    ConformalEnzymeEnvelope,
    DNAEndChemistryState,
    QuantitySpec,
    TypedInterfaceObject,
    build_ber_end_chemistry_cascade_diagram,
    compose_conformal_kinetic_cascade,
    compose_sequential,
    verify_diagram_commutativity,
    verify_dna_end_chemistry_cascade,
)

from FormalZym.verification.conformal_kinetics import ConditionAwareConformalKinetics

from FormalZym.verification.connection_screen_z3 import (
    DomainPortSpec,
    evaluate_se3_bdna_helical_pullback,
    marko_siggia_wlc_force_kcal_mol_per_a,
    marko_siggia_wlc_free_energy_kcal_mol,
    normalize_assay_window,
    screen_domain_pair_universal_fiber,
)

from FormalZym.verification.lean_bio_kernel import (
    ALLOWED_LEAN_AXIOMS,
    FORMAL_BIO_PRELUDE_PATH,
    VALID_END3_CHEM,
    VALID_END5_CHEM,
    VALID_LESION_TAGS,
    VALID_STRAND_TOPOLOGIES,
    find_lean4_binary,
    sanitize_lean_source,
    verify_lean4_obligation,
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

@pytest.mark.parametrize(
    ("escape_token", "injected_source"),
    [
        ("sorry", "theorem bad_thm : (1 : Int) = 2 := by sorry"),
        ("admit", "theorem bad_thm : (1 : Int) = 2 := by admit"),
        ("axiom", "axiom bad_ax : (1 : Int) = 2\ntheorem bad_thm : (1 : Int) = 2 := bad_ax"),
        ("native_decide", "theorem bad_thm : (1 : Int) = 1 := by native_decide"),
    ],
)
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

@pytest.mark.parametrize(
    ("bad_label", "env1_overrides", "env2_overrides"),
    [
        ("vmax_nan", {"vmax_lo_um_s": float("nan")}, {}),
        ("km_pos_inf", {"km_hi_um": float("inf")}, {}),
        ("vmax_bool", {"vmax_lo_um_s": True}, {}),
        ("alpha_sum_ge_1", {"alpha": 0.60}, {"alpha": 0.40}),
        ("delta_g_non_negative", {"delta_g_kcal_mol": 0.0}, {}),
    ],
)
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

def test_round4_doc_4tuple_state_enum_parity_and_no_legacy_5tuple_identifiers() -> None:
    """Verify docs/Formal_Compositional_Enzymology_Spec.md 4-tuple enum parity with Python and Lean."""
    doc_path = REPO_ROOT / "docs" / "Formal_Compositional_Enzymology_Spec.md"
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

@pytest.mark.parametrize(
    "directive_snippet",
    [
        "theorem t_meta_exit : (1 : Int) + 1 = 2 := by decide\n#exit",
        "theorem t_meta_print : (1 : Int) + 1 = 2 := by decide\n#print axioms t_meta_print",
    ],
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

def test_round5_full_repo_all_scopes_ast_zero_dead_imports() -> None:
    """Scan all 88+ Python files across module, Try, FunctionDef, AsyncFunctionDef, and ClassDef scopes for dead imports."""
    py_files = [
        pf
        for pf in sorted(REPO_ROOT.rglob("*.py"))
        if ".git" not in pf.parts and "__pycache__" not in pf.parts
    ]
    assert len(py_files) >= 12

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
                if rel_pf == "verification/lean_bio_kernel.py" and getattr(node, "name", "") == "verify_lean4_obligation":
                    saw_open_jsonl_stream = True
                unused = _scan_scope(node, is_init_module=is_init)
                if unused:
                    scope_nm = getattr(node, "name", "<module>")
                    dead_imports.append(f"{rel_pf}:{scope_nm} -> {unused}")

    assert saw_open_jsonl_stream is True
    assert not dead_imports, f"Dead imports detected across repository scopes: {dead_imports}"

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

    lean_bin = lean_bio_kernel_mod.find_lean4_binary()
    assert lean_bin is not None, "Expected Lean 4.12.0 binary in test environment for GLZ-R6-001 verification"

    # Layer-2 defense-in-depth: even if static sanitization were bypassed, the 128-bit random EOF sentinel blocks exit 0 forgery.
    with monkeypatch.context() as mp:
        mp.setattr(
            lean_bio_kernel_mod,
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

def test_split_conformal_1ulp_outward_rounding_and_rank_floor() -> None:
    for alpha, min_n in ((0.10, 9), (0.05, 19)):
        cal = ConditionAwareConformalKinetics(alpha=alpha)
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

def test_connection_screen_thermal_compression_clash_and_z3_vs_fraction_parity(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    dom_a = DomainPortSpec(
        domain_id="dom_a",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        c_term_xyz=(0.0, 0.0, 0.0),
        dna_footprint_bp=6,
        dna_helical_phase_deg=0.0,
        temp_c_range=(25.0, 45.0),
    )
    dom_clash = DomainPortSpec(
        domain_id="dom_clash",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        role="dna_binding",
        n_term_xyz=(4.7, 0.0, 0.0),
        dna_footprint_bp=5,
        dna_helical_phase_deg=10.0,
        temp_c_range=(25.0, 45.0),
    )
    dom_ok = DomainPortSpec(
        domain_id="dom_ok",
        family_id="nucleases_dnase",
        ec_number="3.1.21.1",
        role="dna_binding",
        n_term_xyz=(32.0, 0.0, 0.0),
        dna_footprint_bp=5,
        dna_helical_phase_deg=10.0,
        temp_c_range=(25.0, 45.0),
    )
    window = {"temp_c_range": (25.0, 45.0), "ph_range": (7.0, 8.0)}

    z3_unsat = screen_domain_pair_universal_fiber(dom_a, dom_clash, assay_window=window)
    z3_sat = screen_domain_pair_universal_fiber(dom_a, dom_ok, assay_window=window)
    assert z3_unsat["solver_backend"] == "z3_universal_fiber"
    assert z3_sat["solver_backend"] == "z3_universal_fiber"

    monkeypatch.setitem(sys.modules, "z3", None)
    frac_unsat = screen_domain_pair_universal_fiber(dom_a, dom_clash, assay_window=window)
    frac_sat = screen_domain_pair_universal_fiber(dom_a, dom_ok, assay_window=window)
    assert frac_unsat["solver_backend"] == "fraction_universal_fiber"
    assert frac_sat["solver_backend"] == "fraction_universal_fiber"
    assert z3_unsat["compatible"] == frac_unsat["compatible"] is False
    assert z3_sat["compatible"] == frac_sat["compatible"] is True
