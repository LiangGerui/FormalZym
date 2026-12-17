"""Tests for fixed Lean proofs, rational affine checks, numerical routines and packaging."""

from __future__ import annotations

import ast
import base64
import csv
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import secrets
import shutil
import stat
import subprocess
import sys
import symtable
import zipfile

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]

PKG_ROOT = REPO_ROOT



from FormalZym.verification.categorical_diagrams import (
    CategoricalLawMorphism,
    QuantitySpec,
    TypedInterfaceObject,
    compose_sequential,
    verify_diagram_commutativity,
)

from FormalZym.verification.conformal_kinetics import Conformal

from FormalZym.verification.connection_screen_z3 import (
    marko_siggia_wlc_force_kcal_mol_per_a,
    marko_siggia_wlc_free_energy_kcal_mol,
)

from FormalZym.verification.lean_bio_kernel import (
    ALLOWED_LEAN_AXIOMS,
    CORE_FORMAL_BIO_THEOREMS,
    FORMAL_BIO_PRELUDE_PATH,
)

LEAN_PROOF_ASSETS = {
    "FormalBio.lean": "04666c48625c6e3f3285459751bb416bb1709bdc91cf9da87ec51780aa2bc29b",
    "ExactSplit.lean": "76b0e0a040e48820f43c73fa16e719c64cce7f00fd86a1d71984deffa769bfa8",
    "TypedPaths.lean": "615b01d0ff6950706bc1d0a05b9c2aaa9764d8e990a40a3c4f4e44f1a26a256c",
    "RationalBounds.lean": "85860a22f922ce5491e5467af5f938f58da01a72dbad6865e32ba84dcbfaa7f1",
    "GeometricRelaxation.lean": "ceca7c74f96e4a9779a0840357d2b453ce408a78daa48bdfc654a0856e7bcb98",
}

# Fixed review inventory, independent of what the subprocess prints.
LEAN_PUBLIC_THEOREMS = {
    "FormalBio.lean": (
        "FormalBio.BoundedBioMorphism.ext",
        "FormalBio.BoundedBioMorphism.comp_maps_into",
        "FormalBio.BoundedBioMorphism.comp_assoc",
        "FormalBio.BoundedBioMorphism.id_comp",
        "FormalBio.BoundedBioMorphism.comp_id",
        "FormalBio.conformal_cascade_steady_state_safe",
    ),
    "ExactSplit.lean": (
        "ExactSplit.ceilDiv_le_iff",
        "ExactSplit.rank_pos",
        "ExactSplit.rank_le_succ",
        "ExactSplit.rank_le_iff",
        "ExactSplit.rank_eq_succ_iff",
        "ExactSplit.rank_bracket",
        "ExactSplit.finite_iff_cross",
        "ExactSplit.finite_rank_iff",
        "ExactSplit.sharp_boundary",
        "ExactSplit.lookup_none_iff",
        "ExactSplit.lookup_some_iff",
        "ExactSplit.inside_of_widen",
        "ExactSplit.inside_of_larger_radius",
        "ExactSplit.tenth_boundary",
        "ExactSplit.twentieth_boundary",
        "ExactSplit.nonunit_and_unreduced",
        "ExactSplit.zero_and_singleton",
        "ExactSplit.no_clipping",
        "ExactSplit.endpoint_example",
    ),
    "TypedPaths.lean": (
        "TypedPaths.walk_nil",
        "TypedPaths.walk_append",
        "TypedPaths.walk_append_iff",
        "TypedPaths.comp_left_id",
        "TypedPaths.comp_right_id",
        "TypedPaths.comp_assoc",
        "TypedPaths.act_id",
        "TypedPaths.act_comp",
        "TypedPaths.act_faithful",
        "TypedPaths.act_injective",
        "TypedPaths.run_nil",
        "TypedPaths.run_iff",
        "TypedPaths.run_iff_walk",
        "TypedPaths.succeeds_iff",
        "TypedPaths.exists_run_iff",
        "TypedPaths.run_append",
        "TypedPaths.run_append_iff",
        "TypedPaths.weight_nil",
        "TypedPaths.weight_singleton",
        "TypedPaths.weight_append",
        "TypedPaths.weight_comp",
        "TypedPaths.Counterexample.value_injective",
        "TypedPaths.Counterexample.collision",
    ),
    "RationalBounds.lean": (
        "RationalBounds.le_refl",
        "RationalBounds.lt_iff_sub_pos",
        "RationalBounds.drop_positive_factor",
        "RationalBounds.le_trans",
        "RationalBounds.plus_mono",
        "RationalBounds.times_mono_nonneg",
        "RationalBounds.clear_positive_divisor",
        "RationalBounds.lower_gap_iff",
        "RationalBounds.ratio_bound",
        "RationalBounds.sum_mono_of_pointwise",
        "RationalBounds.sum_uniform_bound",
        "RationalBounds.hypotheses_inhabited",
        "RationalBounds.positive_gap_not_sufficient",
        "RationalBounds.negative_and_mixed_examples",
    ),
    "GeometricRelaxation.lean": (
        "GeometricRelaxation.square_nonneg",
        "GeometricRelaxation.normSq_nonneg",
        "GeometricRelaxation.coordinate_le_of_square_le",
        "GeometricRelaxation.ball_subset_box",
        "GeometricRelaxation.prove_on_ball_from_box",
        "GeometricRelaxation.no_ball_witness_of_no_box_witness",
        "GeometricRelaxation.the_relaxation_is_inhabited",
        "GeometricRelaxation.closed_boundary_is_included",
        "GeometricRelaxation.strict_box_counterexample",
        "GeometricRelaxation.witness_converse_fails",
    ),
}

_LEAN_AX = re.compile(
    rb"'([A-Za-z][A-Za-z0-9_.]*)' "
    rb"(?:does not depend on any axioms|depends on axioms: "
    rb"\[([A-Za-z][A-Za-z0-9_.]*(?:, [A-Za-z][A-Za-z0-9_.]*)*)\])"
)
_FIXED_ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def _sha256(content: bytes) -> str:
    return hashlib.sha256(content).hexdigest()


def _lean_binary() -> tuple[Path, str]:
    """Require a local binary and a digest independently supplied by the runner."""
    configured = os.environ.get("GLZYMFORGE_LEAN_BIN", "")
    expected = os.environ.get("FORMALZYM_LEAN_SHA256", "")
    if not configured or not re.fullmatch(r"[0-9a-f]{64}", expected):
        raise ValueError(
            "Lean evidence not executed: set GLZYMFORGE_LEAN_BIN to an absolute "
            "Lean 4.12.0 binary and FORMALZYM_LEAN_SHA256 to its independently verified SHA-256."
        )
    path = Path(configured)
    if not path.is_absolute():
        raise ValueError("GLZYMFORGE_LEAN_BIN must be an absolute path.")
    binary = path.resolve(strict=True)
    if not binary.is_file() or not os.access(binary, os.X_OK):
        raise ValueError("Configured Lean path is not executable.")
    if _sha256(binary.read_bytes()) != expected:
        raise ValueError("Configured Lean binary SHA-256 does not match the supplied pin.")
    return binary, expected


def _child_environment(sandbox: Path) -> dict[str, str]:
    """Preserve host command lookup without inheriting Python/Lean/pip overlays."""
    home = sandbox / "home"
    temp = sandbox / "tmp"
    home.mkdir()
    temp.mkdir()
    env = {
        key: value
        for key, value in os.environ.items()
        if not key.upper().startswith(("PYTHON", "PIP_", "LEAN_", "ELAN_", "DYLD_"))
        and key.upper() not in {"LD_PRELOAD", "LD_LIBRARY_PATH", "VIRTUAL_ENV", "__PYVENV_LAUNCHER__"}
    }
    env.update(
        HOME=str(home), USERPROFILE=str(home), TMPDIR=str(temp), TEMP=str(temp), TMP=str(temp),
        PIP_CONFIG_FILE=os.devnull, PIP_NO_INDEX="1", PIP_DISABLE_PIP_VERSION_CHECK="1",
        PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1",
    )
    return env


def _process_stdout(proc: subprocess.CompletedProcess[bytes], label: str) -> bytes:
    if proc.returncode != 0:
        raise ValueError(
            f"{label}: nonzero or abnormal exit {proc.returncode}. "
            f"stdout={proc.stdout[-1200:]!r} stderr={proc.stderr[-1200:]!r}"
        )
    if proc.stderr:
        raise ValueError(f"{label}: unexpected stderr {proc.stderr[-1200:]!r}")
    return proc.stdout


def _lean_expected_audit_names(name: str, source_text: str) -> tuple[str, ...]:
    module = name.removesuffix(".lean")
    expected = LEAN_PUBLIC_THEOREMS[name]
    declarations = re.findall(r"(?m)^theorem\s+([A-Za-z][A-Za-z0-9_]*)", source_text)
    directives = re.findall(r"(?m)^#print axioms ([A-Za-z][A-Za-z0-9_.]*)$", source_text)
    normalized = tuple(entry if "." in entry else f"{module}.{entry}" for entry in directives)
    assert len(expected) == len(set(expected))
    assert normalized == expected, (name, normalized, expected)
    assert declarations == [entry.rsplit(".", 1)[-1] for entry in expected], name
    return expected


def _check_lean_axiom_log(
    proc: subprocess.CompletedProcess[bytes], expected: tuple[str, ...], *, marker: str | None = None,
) -> dict[str, frozenset[str]]:
    label = "Lean transitive axiom report"
    stdout = _process_stdout(proc, label)
    if not stdout or not stdout.endswith(b"\n"):
        raise ValueError(f"{label}: missing terminal newline or empty output.")
    lines = stdout[:-1].split(b"\n")
    required = expected + (marker,) if marker is not None else expected
    observed: dict[str, frozenset[str]] = {}
    for line in lines:
        match = _LEAN_AX.fullmatch(line)
        if match is None:
            raise ValueError(f"{label}: unexplained or malformed stdout line {line!r}")
        declaration = match[1].decode("ascii")
        if declaration in observed:
            raise ValueError(f"{label}: duplicate declaration {declaration}")
        atoms = match[2].decode("ascii").split(", ") if match[2] else []
        distinct = frozenset(atoms)
        if len(atoms) != len(distinct) or not distinct <= _FIXED_ALLOWED_AXIOMS:
            raise ValueError(f"{label}: duplicate or unapproved dependencies for {declaration}: {atoms}")
        observed[declaration] = distinct
    if tuple(observed) != required:
        raise ValueError(f"{label}: incomplete, extraneous, or out-of-order declarations: {tuple(observed)}")
    if marker is not None:
        if observed.pop(marker):
            raise ValueError(f"{label}: the termination marker itself has dependencies.")
    return observed


def _run(
    argv: list[str], cwd: Path, env: dict[str, str], *, timeout: float,
) -> subprocess.CompletedProcess[bytes]:
    try:
        return subprocess.run(
            argv, cwd=cwd, env=env, check=False, stdin=subprocess.DEVNULL,
            capture_output=True, timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise ValueError(f"Timed out before obtaining complete subprocess evidence: {argv[0]}") from exc


def test_lean4_fixed_assets_and_fail_closed_compilation(tmp_path: Path) -> None:
    lean, binary_sha = _lean_binary()
    assert ALLOWED_LEAN_AXIOMS == _FIXED_ALLOWED_AXIOMS
    assert set(LEAN_PUBLIC_THEOREMS["FormalBio.lean"]) == set(CORE_FORMAL_BIO_THEOREMS)
    assert set(LEAN_PUBLIC_THEOREMS) == set(LEAN_PROOF_ASSETS)
    lean_folder = FORMAL_BIO_PRELUDE_PATH.parent
    assert {path.name for path in lean_folder.glob("*.lean")} == set(LEAN_PROOF_ASSETS)
    env = _child_environment(tmp_path)
    direct_dir = tmp_path / "exact"
    derivative_dir = tmp_path / "derivative"
    direct_dir.mkdir()
    derivative_dir.mkdir()
    version = _process_stdout(_run([str(lean), "--version"], tmp_path, env, timeout=30), "Lean version")
    assert re.fullmatch(
        rb"Lean \(version 4\.12\.0, [A-Za-z0-9_.-]+, commit dc2533473114, Release\)\n", version
    ), version
    for name, expected_sha in LEAN_PROOF_ASSETS.items():
        assert _sha256(lean.read_bytes()) == binary_sha
        source = lean_folder / name
        assert source.is_file() and not source.is_symlink()
        source_bytes = source.read_bytes()
        assert _sha256(source_bytes) == expected_sha, name
        expected = _lean_expected_audit_names(name, source_bytes.decode("utf-8"))
        direct = direct_dir / name
        direct.write_bytes(source_bytes)
        ordinary = _run([str(lean), name], direct_dir, env, timeout=60)
        deps = _check_lean_axiom_log(ordinary, expected)
        # A fresh, source-bound final theorem in a separate derivative tests end
        # completion. It is not direct frozen output or publisher authentication.
        marker = f"FormalZymAuditDone_{expected_sha[:16]}_{secrets.token_hex(16)}"
        trailer = f"\n\ntheorem {marker} : True := True.intro\n#print axioms {marker}\n".encode("ascii")
        derivative = derivative_dir / name
        derivative.write_bytes(source_bytes + trailer)
        with_marker = _run([str(lean), name], derivative_dir, env, timeout=60)
        assert _check_lean_axiom_log(with_marker, expected, marker=marker) == deps
        assert with_marker.stdout == ordinary.stdout + (
            f"'{marker}' does not depend on any axioms\n".encode("ascii")
        ), name
        assert derivative.read_bytes() == source_bytes + trailer
        assert _sha256(direct.read_bytes()) == _sha256(source.read_bytes()) == expected_sha
        assert _sha256(lean.read_bytes()) == binary_sha


_TEST_AXIOM_LINE = b"'M.first' depends on axioms: [propext, Quot.sound]\n"
_TEST_EMPTY_LINE = b"'M.second' does not depend on any axioms\n"
_TEST_MARKER = b"'AuditDone' does not depend on any axioms\n"
_TEST_COMPLETE = _TEST_AXIOM_LINE + _TEST_EMPTY_LINE + _TEST_MARKER


def test_lean_evidence_accepts_only_exact_allowed_fixture() -> None:
    parsed = _check_lean_axiom_log(
        subprocess.CompletedProcess(["fixture"], 0, _TEST_COMPLETE, b""),
        ("M.first", "M.second"), marker="AuditDone",
    )
    assert parsed == {"M.first": frozenset({"propext", "Quot.sound"}), "M.second": frozenset()}


@pytest.mark.parametrize(
    ("code", "stdout", "stderr"),
    [
        pytest.param(0, _TEST_COMPLETE, b"unexpected stderr\n", id="unexpected-stderr"),
        pytest.param(1, _TEST_COMPLETE, b"", id="nonzero-exit"),
        pytest.param(-9, _TEST_COMPLETE, b"", id="abnormal-exit"),
        pytest.param(0, _TEST_AXIOM_LINE + _TEST_EMPTY_LINE, b"", id="missing-completion"),
        pytest.param(0, _TEST_COMPLETE[:-1], b"", id="truncated-final-newline"),
        pytest.param(0, _TEST_AXIOM_LINE + _TEST_MARKER, b"", id="missing-declaration"),
        pytest.param(0, _TEST_AXIOM_LINE + _TEST_COMPLETE, b"", id="duplicate-declaration"),
        pytest.param(0, _TEST_EMPTY_LINE + _TEST_AXIOM_LINE + _TEST_MARKER, b"", id="reordered-declarations"),
        pytest.param(0, _TEST_COMPLETE.replace(b"M.second", b"M.third"), b"", id="unknown-declaration"),
        pytest.param(0, _TEST_COMPLETE + b"malformed dependency record\n", b"", id="trailing-garbage"),
        pytest.param(0, _TEST_COMPLETE + b"\n", b"", id="trailing-blank"),
        pytest.param(0, _TEST_COMPLETE.replace(b"propext,", b"propext,,"), b"", id="malformed-dependencies"),
        pytest.param(0, _TEST_COMPLETE.replace(b"Quot.sound", b"propext"), b"", id="duplicate-dependency"),
        pytest.param(0, _TEST_COMPLETE.replace(b"Quot.sound", b"sorryAx"), b"", id="forbidden-dependency"),
        pytest.param(0, _TEST_COMPLETE.replace(b"Quot.sound", b"M.unknown"), b"", id="unknown-dependency"),
        pytest.param(0, _TEST_COMPLETE.replace(b"AuditDone", b"WrongDone"), b"", id="incorrect-completion"),
        pytest.param(0, _TEST_COMPLETE.replace(b"AuditDone' does not depend on any axioms",
                                              b"AuditDone' depends on axioms: [propext]"),
                     b"", id="completion-with-dependency"),
    ],
)
def test_lean_evidence_rejects_incomplete_or_invalid_records(code: int, stdout: bytes, stderr: bytes) -> None:
    with pytest.raises(ValueError):
        _check_lean_axiom_log(
            subprocess.CompletedProcess(["fixture"], code, stdout, stderr),
            ("M.first", "M.second"), marker="AuditDone",
        )


def test_lean_path_is_not_implicitly_substituted(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("GLZYMFORGE_LEAN_BIN", raising=False)
    monkeypatch.delenv("FORMALZYM_LEAN_SHA256", raising=False)
    with pytest.raises(ValueError, match="Lean evidence not executed"):
        _lean_binary()


def test_lean_wrong_digest_is_rejected_before_execution(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path,
) -> None:
    binary = tmp_path / "inert-file"
    binary.write_bytes(b"not a Lean executable")
    binary.chmod(0o700)
    monkeypatch.setenv("GLZYMFORGE_LEAN_BIN", str(binary))
    monkeypatch.setenv("FORMALZYM_LEAN_SHA256", "0" * 64)
    with pytest.raises(ValueError, match="SHA-256 does not match"):
        _lean_binary()


def test_timed_out_evidence_is_not_accepted(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    def timeout(*_args: object, **_kwargs: object) -> subprocess.CompletedProcess[bytes]:
        raise subprocess.TimeoutExpired("fixture", timeout=1, output=_TEST_COMPLETE)

    monkeypatch.setattr(subprocess, "run", timeout)
    with pytest.raises(ValueError, match="Timed out"):
        _run(["fixture"], tmp_path, {}, timeout=1)

def test_marko_siggia_wlc_derivative_identity() -> None:
    """Verify central-difference WLC d(DeltaG)/dd == F_WLC (<1e-7)."""
    contour_len_a = 64.8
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



def _unused_lexical_imports(source: str, filename: str, *, is_init: bool = False) -> list[tuple[str, str, int]]:
    """Check namespace bindings, not control-flow liveness or dynamic imports.

    Type hints count as source references. For this scan only, make the current
    tree's standalone future-annotations statement inert without moving lines.
    Neither the source nor any reference is executed.
    """
    tree = ast.parse(source, filename=filename)
    analysis_lines = source.splitlines(keepends=True)
    for statement in tree.body:
        if (
            isinstance(statement, ast.ImportFrom) and statement.module == "__future__"
            and len(statement.names) == 1 and statement.names[0].name == "annotations"
            and statement.end_lineno == statement.lineno
            and re.fullmatch(r"from\s+__future__\s+import\s+annotations\s*(?:#[^\n]*)?\n?",
                             analysis_lines[statement.lineno - 1])
        ):
            analysis_lines[statement.lineno - 1] = "\n"
    symbols = symtable.symtable("".join(analysis_lines), filename, "exec")
    named_scope = (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
    issues: list[tuple[str, str, int]] = []

    def collect(node: ast.AST) -> tuple[list[ast.AST], list[tuple[str, int]], set[str]]:
        child_scopes: list[ast.AST] = []
        imports: list[tuple[str, int]] = []
        exported: set[str] = set()

        def visit(st: ast.AST, collect_imports: bool) -> None:
            if isinstance(st, named_scope):
                child_scopes.append(st)
                return
            if isinstance(st, ast.Import) and collect_imports:
                imports.extend((a.asname or a.name.split(".")[0], st.lineno) for a in st.names)
            elif isinstance(st, ast.ImportFrom) and collect_imports and st.module != "__future__":
                imports.extend((a.asname or a.name, st.lineno) for a in st.names if a.name != "*")
            elif isinstance(st, ast.Assign) and isinstance(node, ast.Module):
                if (
                    any(isinstance(t, ast.Name) and t.id == "__all__" for t in st.targets)
                    and isinstance(st.value, (ast.List, ast.Tuple, ast.Set))
                ):
                    exported.update(e.value for e in st.value.elts
                                    if isinstance(e, ast.Constant) and isinstance(e.value, str))
            if isinstance(st, ast.If) and (
                (isinstance(st.test, ast.Name) and st.test.id == "TYPE_CHECKING")
                or (isinstance(st.test, ast.Attribute) and st.test.attr == "TYPE_CHECKING")
            ):
                for statement in st.body:
                    visit(statement, False)
                for statement in st.orelse:
                    visit(statement, collect_imports)
                return
            for child in ast.iter_child_nodes(st):
                visit(child, collect_imports)

        for statement in node.body:
            visit(statement, True)
        return child_scopes, imports, exported

    def scan(table: symtable.SymbolTable, node: ast.AST | None) -> tuple[set[str], set[str]]:
        ast_children, imported, exported = collect(node) if node is not None else ([], [], set())
        remaining = {(child.name, child.lineno): child for child in ast_children}
        names = {entry.get_name(): entry for entry in table.get_symbols()}
        referenced = {name for name, entry in names.items() if entry.is_referenced()}
        global_reads = {name for name in referenced if names[name].is_global()}
        free_reads = {name for name in referenced if names[name].is_free() or names[name].is_nonlocal()}
        from_closures: set[str] = set()
        for child in table.get_children():
            child_node = remaining.pop((child.get_name(), child.get_lineno()), None)
            child_globals, child_frees = scan(child, child_node)
            global_reads.update(child_globals)
            for name in child_frees:
                entry = names.get(name)
                if table.get_type() == "function" and entry is not None and entry.is_local():
                    from_closures.add(name)
                else:
                    free_reads.add(name)
        assert not remaining, f"Unable to pair lexical scopes in {filename}: {sorted(remaining)}"
        # Class scopes are not ordinary closure providers for methods.
        used = referenced | from_closures | exported
        if isinstance(node, ast.Module):
            used.update(global_reads)
        if not (is_init and isinstance(node, ast.Module)):
            label = table.get_name() if node is not tree else "<module>"
            issues.extend((label, name, line) for name, line in imported if name not in used)
        return global_reads, free_reads

    scan(symbols, tree)
    return issues


def test_source_tree_import_names_have_lexical_references() -> None:
    """Check lexically referenced source imports across the current Python tree."""
    py_files = [
        pf
        for pf in sorted(REPO_ROOT.rglob("*.py"))
        if ".git" not in pf.parts and "__pycache__" not in pf.parts
    ]
    assert len(py_files) >= 12
    dead = []
    for pf in py_files:
        findings = _unused_lexical_imports(
            pf.read_text(encoding="utf-8"), str(pf), is_init=pf.name == "__init__.py",
        )
        rel = pf.relative_to(REPO_ROOT).as_posix()
        dead.extend(f"{rel}:{label}:{line} unused {name}" for label, name, line in findings)
    assert not dead, f"Lexically unreferenced imports: {dead}"


def test_lexical_import_scan_distinguishes_shadowing_and_real_closures() -> None:
    shadowed = (
        "import math as outer\n"
        "def child(outer):\n"
        "    return outer\n"
        "def parent():\n"
        "    import math as hidden\n"
        "    def nested(hidden):\n"
        "        return hidden\n"
        "    return nested\n"
    )
    assert _unused_lexical_imports(shadowed, "shadowed.py") == [
        ("parent", "hidden", 5), ("<module>", "outer", 1),
    ]

    used = (
        "from __future__ import annotations\n"
        "from typing import Sequence\n"
        "import math as shared\n"
        "def parent(values: Sequence[int]):\n"
        "    import math as captured\n"
        "    class Carrier:\n"
        "        def apply(self):\n"
        "            return captured.pi + shared.pi\n"
        "    return Carrier, values\n"
    )
    assert _unused_lexical_imports(used, "used.py") == []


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


def _wheel_bytes(wheel_path: Path) -> dict[str, bytes]:
    with zipfile.ZipFile(wheel_path) as wheel:
        names = wheel.namelist()
        assert len(names) == len(set(names))
        for member in wheel.infolist():
            path = PurePosixPath(member.filename)
            assert not path.is_absolute() and ".." not in path.parts and chr(92) not in member.filename
            assert not stat.S_ISLNK(member.external_attr >> 16)
            assert not member.filename.endswith((".pth", "/sitecustomize.py", "/usercustomize.py"))
        record, = [name for name in names if name.endswith(".dist-info/RECORD")]
        payload: dict[str, bytes] = {}
        for name, encoded_hash, size in csv.reader(wheel.read(record).decode("utf-8").splitlines()):
            assert name not in payload
            body = wheel.read(name)
            payload[name] = body
            if name == record:
                assert encoded_hash == size == ""
            else:
                digest = base64.urlsafe_b64encode(hashlib.sha256(body).digest()).decode("ascii").rstrip("=")
                assert encoded_hash == "sha256=" + digest and size == str(len(body)), name
        assert set(payload) == {name for name in names if not name.endswith("/")}
        return payload


def _pip_argv(python: Path) -> list[str]:
    return [
        str(python), "-I", "-B", "-m", "pip", "--disable-pip-version-check",
        "--no-cache-dir", "--no-input",
    ]


def test_offline_wheel_preserves_proof_bytes_and_import_origin(tmp_path: Path) -> None:
    """Build once, inspect RECORD and check a non-editable, no-deps install from outside the tree."""
    env = _child_environment(tmp_path)
    other = tmp_path / "standalone"
    other.mkdir()
    src_copy = tmp_path / "source" / "FormalZym"
    src_copy.parent.mkdir()
    shutil.copytree(
        PKG_ROOT,
        src_copy,
        symlinks=False,
        ignore=shutil.ignore_patterns(".git", "__pycache__", ".pytest_cache", "build", "dist",
                                     "*.egg-info", "tests", ".agents", "SCIENTIFIC_INTEGRITY.md"),
    )
    for path in (src_copy, *src_copy.rglob("*")):
        path.chmod(path.stat().st_mode | stat.S_IWUSR)
    wheel_out = tmp_path / "wheel_dist"
    wheel_out.mkdir()
    result = _run(
        [*_pip_argv(Path(sys.executable)), "wheel", "--no-index", "--no-deps",
         "--no-build-isolation", "--wheel-dir", str(wheel_out), str(src_copy)],
        other, env, timeout=120,
    )
    _process_stdout(result, "offline wheel build")
    wheel_path, = list(wheel_out.iterdir())
    assert wheel_path.is_file() and not wheel_path.is_symlink() and wheel_path.suffix == ".whl"
    archived = _wheel_bytes(wheel_path)
    # pyproject explicitly packages FormalZym, FormalZym.core and
    # FormalZym.verification, plus verification/lean/*.lean package data.
    expected = {
        "FormalZym/" + source.relative_to(PKG_ROOT).as_posix(): source.read_bytes()
        for folder in (PKG_ROOT, PKG_ROOT / "core", PKG_ROOT / "verification")
        for source in folder.glob("*.py")
    }
    assert {"FormalZym/__init__.py", "FormalZym/core/__init__.py",
            "FormalZym/verification/__init__.py"} <= set(expected)
    for name, digest in LEAN_PROOF_ASSETS.items():
        original = (FORMAL_BIO_PRELUDE_PATH.parent / name).read_bytes()
        assert _sha256(original) == digest, name
        expected[f"FormalZym/verification/lean/{name}"] = original
    assert {name for name in archived if name.startswith("FormalZym/")} == set(expected)
    assert all(archived[name] == body for name, body in expected.items())
    metadata_root, = {
        PurePosixPath(name).parent for name in archived if name.endswith(".dist-info/RECORD")
    }
    required_metadata = {(metadata_root / name).as_posix() for name in ("METADATA", "WHEEL", "RECORD")}
    allowed_metadata = required_metadata | {(metadata_root / "top_level.txt").as_posix()}
    assert required_metadata <= set(archived) - set(expected) <= allowed_metadata

    venv = tmp_path / "installed"
    _process_stdout(_run(
        [sys.executable, "-I", "-B", "-m", "venv", str(venv)], other, env, timeout=120,
    ), "fresh install environment")
    python = venv / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
    pristine = (
        "import importlib.util, sys; "
        "assert sys.prefix != sys.base_prefix and importlib.util.find_spec('FormalZym') is None"
    )
    _process_stdout(_run(
        [str(python), "-I", "-B", "-c", pristine], other, env, timeout=30,
    ), "pristine environment origin")
    _process_stdout(_run(
        [*_pip_argv(python), "install", "--no-index", "--no-deps", str(wheel_path)], other, env, timeout=90,
    ), "offline archive installation")
    probe = """import hashlib
import importlib
import importlib.metadata as md
import importlib.resources as resources
import json
from pathlib import Path
import sys
import sysconfig

assert sys.flags.isolated and sys.prefix != sys.base_prefix
assert not any(Path.cwd().iterdir())
assets, wheel_digest = json.loads(sys.argv[1]), sys.argv[2]
dist = md.distribution("FormalZym")
site_packages = Path(sysconfig.get_path("purelib")).resolve()
assert site_packages.is_relative_to(Path(sys.prefix).resolve())
metadata = json.loads(dist.read_text("direct_url.json"))
assert metadata["archive_info"]["hashes"]["sha256"] == wheel_digest
assert not metadata.get("dir_info", {}).get("editable", False)
for item, digest in assets.items():
    asset = (site_packages / item).resolve()
    assert asset == site_packages / item
    actual = asset.read_bytes()
    assert hashlib.sha256(actual).hexdigest() == digest, item
    if item.endswith(".py"):
        name = item.removesuffix(".py").replace("/", ".").removesuffix(".__init__")
        module = importlib.import_module(name)
        assert Path(module.__file__).resolve() == asset
    else:
        assert item.endswith(".lean")
        assert resources.files("FormalZym.verification").joinpath("lean").joinpath(asset.name).read_bytes() == actual
print("independent wheel import and byte verification")
"""
    completed = _run(
        [str(python), "-I", "-B", "-W", "error", "-c", probe,
         json.dumps({name: _sha256(body) for name, body in expected.items()}),
         _sha256(wheel_path.read_bytes())],
        other, env, timeout=60,
    )
    assert _process_stdout(completed, "independent wheel import and bytes") == (
        b"independent wheel import and byte verification\n"
    )


def test_split_conformal_1ulp_outward_rounding_and_rank_floor() -> None:
    for alpha, min_n in ((0.10, 9), (0.05, 19)):
        cal = Conformal(alpha=alpha)
        assert (1.0 / 49.0) * 49.0 < 1.0
        cal.predict_point_and_sigma = lambda _: (0.0, 49.0)  # type: ignore[method-assign]
        rows = [{"measured": 1.0 if i % 2 == 0 else -1.0} for i in range(min_n)]
        for small_n in range(2, min_n):
            with pytest.raises(ValueError, match="Insufficient calibration data"):
                cal.fit_calibration(rows[:small_n])
            with pytest.raises(RuntimeError):
                cal.predict_interval({})
        fit = cal.fit_calibration(rows)
        assert fit["order_statistic_rank"] == min_n
        iv = cal.predict_interval({})
        assert iv["lower"] <= -1.0 and 1.0 <= iv["upper"]
        assert cal.evaluate_coverage(rows)["empirical_coverage"] == 1.0


def test_conformal_metrics_remain_finite_when_naive_squares_and_sums_overflow() -> None:
    cal = Conformal(alpha=0.5, min_sigma=1.0)
    fit = cal.fit_calibration([{"basal": 0.0, "measured": 0.0}] * 2)
    assert fit["q_hat"] == 0.0

    result = cal.evaluate_coverage([{"basal": 0.0, "measured": 1e308}] * 2)
    assert result["mae"] == 1e308
    assert result["rmse"] == 1e308
    assert math.isfinite(result["mean_interval_width"])

    with pytest.raises(ValueError, match="MAE"):
        cal.evaluate_coverage([{"basal": -1e308, "measured": 1e308}] * 2)

    max_f = math.nextafter(math.inf, 0.0)
    tiny = math.ldexp(math.ulp(max_f), -3)
    assert max_f + tiny == max_f
    with pytest.raises(ValueError, match="MAE"):
        cal.evaluate_coverage([{"basal": -tiny, "measured": max_f}])

    residuals = [{"basal": 0.0, "measured": math.nextafter(0.0, math.inf)}]
    residuals += [{"basal": 0.0, "measured": 0.0}] * 4
    with pytest.raises(ValueError, match="underflow"):
        cal.evaluate_coverage(residuals)

    custom = Conformal(alpha=0.5)
    custom.predict_point_and_sigma = lambda _: (0.0, 49.0)
    sample = [{"measured": -1.0}, {"measured": 1.0}]
    assert custom.fit_calibration(sample)["nominal_coverage"] is None
    empirical = custom.evaluate_coverage(sample)
    assert empirical["empirical_coverage"] == 1.0
    assert empirical["nominal_coverage"] is None
    assert empirical["coverage_calibration_error"] is None


def test_conformal_scaled_residual_is_finite_despite_raw_subtraction_overflow() -> None:
    cal = Conformal(alpha=0.5, min_sigma=1.0)
    record = {"basal": -1e308, "measured": 1e308, "std": 1e308}
    result = cal.fit_calibration([record, record])
    assert result["q_hat"] == 2.0
    interval = cal.predict_interval({"basal": 0.0, "std": 1.0})
    assert interval["lower"] <= -2.0 <= 2.0 <= interval["upper"]


@pytest.mark.parametrize("attribute,value", [("q_hat", 0.0), ("min_sigma", 2.0), ("alpha", 0.25)])
def test_conformal_does_not_report_coverage_after_fitted_state_changes(attribute, value) -> None:
    cal = Conformal(alpha=0.5, min_sigma=1.0)
    records = [{"basal": 0.0, "measured": 2.0}] * 2
    assert cal.fit_calibration(records)["q_hat"] == 2.0
    assert cal.predict_interval({"basal": 0.0})["nominal_coverage"] == 0.5

    setattr(cal, attribute, value)
    with pytest.raises(ValueError, match="refit"):
        cal.predict_interval({"basal": 0.0})
    with pytest.raises(ValueError, match="refit"):
        cal.evaluate_coverage(records)
