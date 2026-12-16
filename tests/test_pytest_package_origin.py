"""Test the pytest bootstrap with inert temporary packages only."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import patch

BOOTSTRAP = Path(__file__).with_name("conftest.py")
PROBE = textwrap.dedent("""\
    import os
    from pathlib import Path
    import runpy
    import sys
    from types import ModuleType

    mode, first, second, expected_optimize = sys.argv[1:]
    if str(sys.flags.optimize) != expected_optimize:
        raise AssertionError("origin probe did not inherit the test's optimization level")
    if mode in {"foreign", "matching", "symlink", "foreign-child", "orphan-child",
                "altered-search", "altered-subpackage", "nested-foreign", "local-namespace", "orphan-namespace", "nested-orphan-namespace"}:
        import_parent = first if mode in {"foreign", "orphan-child", "foreign-child"} else second
        sys.path.insert(0, import_parent)
        if mode == "symlink":
            import_parent = Path(second).parent / "alias-parent"
            import_parent.mkdir()
            (import_parent / "FormalZym").symlink_to(Path(second) / "FormalZym", target_is_directory=True)
            sys.path.insert(0, str(import_parent))
        import FormalZym
        if mode in {"foreign-child", "orphan-child"}:
            import FormalZym.child
            del sys.modules["FormalZym"]
            if mode == "foreign-child":
                sys.path.insert(0, second)
                import FormalZym
        elif mode == "altered-search":
            FormalZym.__path__.insert(0, str(Path(first) / "FormalZym"))
        elif mode == "altered-subpackage":
            import FormalZym.sub
            FormalZym.sub.__path__.insert(0, str(Path(first) / "FormalZym" / "sub"))
        elif mode == "nested-foreign":
            import importlib.util
            nested = Path(second) / "FormalZym" / "other" / "FormalZym"
            nested.mkdir(parents=True)
            (nested / "child.py").write_text("MARKER = 'nested foreign'\\n", encoding="utf-8")
            spec = importlib.util.spec_from_file_location("FormalZym.child", nested / "child.py")
            module = importlib.util.module_from_spec(spec)
            sys.modules["FormalZym.child"] = module
            spec.loader.exec_module(module)
        elif mode in {"local-namespace", "orphan-namespace", "nested-orphan-namespace"}:
            import FormalZym.namespace
            if mode == "orphan-namespace":
                del sys.modules["FormalZym"]
            if mode == "nested-orphan-namespace":
                import importlib
                import FormalZym.namespace.child
                importlib.reload(FormalZym.namespace)
                del sys.modules["FormalZym"]
    elif mode == "order":
        sys.path[:0] = [first, second, second]
        os.environ["PYTHONPATH"] = os.pathsep.join([first, second, second])
    elif mode == "anonymous":
        sys.modules["FormalZym"] = ModuleType("FormalZym")
    elif mode == "blocked":
        sys.modules["FormalZym"] = None

    boot = Path(second) / "FormalZym" / "tests" / "conftest.py"
    if mode == "foreign-init":
        init = boot.parent.parent / "__init__.py"
        init.unlink()
        init.symlink_to(Path(first) / "FormalZym" / "__init__.py")
    if mode == "missing-init":
        boot.parent.parent.joinpath("__init__.py").unlink()
        for _ in range(2):
            try:
                runpy.run_path(str(boot))
            except FileNotFoundError:
                if "FormalZym" in sys.modules:
                    raise AssertionError("failed import left a cached FormalZym")
            else:
                raise AssertionError("missing package initializer was accepted")
        print("both attempts failed cleanly")
        raise SystemExit(0)

    if mode == "failed-init-with-child":
        import builtins
        checkout = boot.parent.parent
        (checkout / "child.py").write_text("MARKER = 'cached child'\\n", encoding="utf-8")
        error = RuntimeError("initializer stopped")
        builtins._probe_error = error
        (checkout / "__init__.py").write_text(
            "import builtins\\nfrom .child import MARKER\\nraise builtins._probe_error\\n",
            encoding="utf-8",
        )
        try:
            runpy.run_path(str(boot))
        except RuntimeError as exc:
            if exc is not error:
                raise
        else:
            raise AssertionError("initializer unexpectedly completed")
        cached_child = sys.modules["FormalZym.child"]
        if "FormalZym" in sys.modules:
            raise AssertionError("failed initialization cached its parent")
        (checkout / "__init__.py").write_text("from .child import MARKER\\n", encoding="utf-8")
        saved_path, saved_env = list(sys.path), dict(os.environ)
        try:
            runpy.run_path(str(boot))
        except ImportError as exc:
            if "Run pytest in a fresh Python process." not in str(exc):
                raise
        else:
            raise AssertionError("retry accepted a child cached by the failed initializer")
        if "FormalZym" in sys.modules or sys.modules.get("FormalZym.child") is not cached_child:
            raise AssertionError("rejected bootstrap changed the import cache")
        if sys.path != saved_path or dict(os.environ) != saved_env:
            raise AssertionError("rejected bootstrap changed import paths")
        print("retry rejected without changing process state")
        raise SystemExit(0)

    saved_path, saved_env, saved_module = list(sys.path), dict(os.environ), sys.modules.get("FormalZym")
    try:
        runpy.run_path(str(boot))
    except ImportError as exc:
        if sys.path != saved_path or dict(os.environ) != saved_env:
            raise AssertionError("rejected bootstrap changed process state")
        if sys.modules.get("FormalZym") is not saved_module:
            raise AssertionError("rejected bootstrap replaced the cached module")
        print(str(exc), file=sys.stderr)
        raise SystemExit(3) from None
    import FormalZym
    print(FormalZym.MARKER)
    if mode == "order":
        if sys.path[0] != second or sys.path.count(second) != 1:
            raise AssertionError("target checkout is not first and unique on sys.path")
        env_path = os.environ["PYTHONPATH"].split(os.pathsep)
        if env_path[:2] != [second, first] or env_path.count(second) != 1:
            raise AssertionError("target checkout is not first and unique on PYTHONPATH")
        import subprocess
        optimize = ["-" + "O" * sys.flags.optimize] if sys.flags.optimize else []
        env = os.environ.copy()
        env.pop("PYTHONOPTIMIZE", None)  # Keep PYTHONPATH (the subject of this check).
        child_code = "import sys; import FormalZym; print(FormalZym.MARKER); print(sys.flags.optimize)"
        child = subprocess.check_output(
            [sys.executable, "-B", "-S", *optimize, "-c", child_code],
            cwd=Path(first).parent, text=True, env=env,
        ).splitlines()
        if len(child) != 2 or child[1] != expected_optimize:
            raise AssertionError("nested origin probe did not inherit the test's optimization level")
        print(child[0])
""")


class PytestPackageOriginTests(unittest.TestCase):
    def probe(self, mode):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            first, second = root / "first", root / "second"
            for folder, marker in ((first, "A"), (second, "B")):
                checkout = folder / "FormalZym"
                (checkout / "tests").mkdir(parents=True)
                (checkout / "__init__.py").write_text(f"MARKER = {marker!r}\n", encoding="utf-8")
                (checkout / "child.py").write_text(f"MARKER = {marker!r}\n", encoding="utf-8")
                (checkout / "sub").mkdir()
                (checkout / "sub" / "__init__.py").touch()
                (checkout / "namespace" / "child").mkdir(parents=True)
                (checkout / "tests" / "conftest.py").write_bytes(BOOTSTRAP.read_bytes())
            optimize = ["-" + "O" * sys.flags.optimize] if sys.flags.optimize else []
            return subprocess.run(
                [sys.executable, "-I", "-B", *optimize, "-c", PROBE, mode,
                 str(first), str(second), str(sys.flags.optimize)],
                capture_output=True, text=True, check=False, timeout=10,
            )

    def test_foreign_anonymous_and_blocked_modules_fail_before_mutation(self):
        for mode in ("foreign", "anonymous", "blocked", "foreign-child", "orphan-child",
                     "altered-search", "altered-subpackage", "nested-foreign", "orphan-namespace",
                     "nested-orphan-namespace"):
            with self.subTest(mode=mode):
                result = self.probe(mode)
                self.assertEqual(result.returncode, 3, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertIn("Run pytest in a fresh Python process.", result.stderr)

    def test_clean_and_matching_packages_are_accepted(self):
        for mode in ("clean", "matching", "local-namespace"):
            with self.subTest(mode=mode):
                result = self.probe(mode)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), "B")

    def test_failed_bootstrap_does_not_create_successful_retry(self):
        result = self.probe("missing-init")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "both attempts failed cleanly")

    def test_retry_rejects_child_cached_by_failed_initializer(self):
        result = self.probe("failed-init-with-child")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "retry rejected without changing process state")

    def test_checkout_precedes_existing_python_paths(self):
        for ambient in ("0", "2"):
            with self.subTest(ambient=ambient), patch.dict(os.environ, PYTHONOPTIMIZE=ambient):
                result = self.probe("order")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), ["B", "B"])

    def test_symlink_to_same_checkout_is_accepted(self):
        with tempfile.TemporaryDirectory() as tmp:
            link = Path(tmp) / "link"
            try:
                link.symlink_to(tmp, target_is_directory=True)
            except (OSError, NotImplementedError) as exc:
                self.skipTest(f"requires directory symlink support: {exc}")
        result = self.probe("symlink")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), "B")
        foreign_init = self.probe("foreign-init")
        self.assertEqual(foreign_init.returncode, 3, foreign_init.stderr)
        self.assertEqual(foreign_init.stdout, "")
        self.assertIn("package initializer", foreign_init.stderr)


if __name__ == "__main__":
    unittest.main()
