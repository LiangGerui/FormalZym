"""Exercise subprocess import paths with empty temporary packages."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory, gettempdir
from textwrap import dedent
import unittest
from unittest.mock import patch

BOOTSTRAP = Path(__file__).with_name("conftest.py")
PROBE = dedent("""\
    import os
    from pathlib import Path
    import runpy
    import subprocess
    import sys
    import tempfile

    bootstrap, pool, stale, expected_optimize = sys.argv[1:]
    if str(sys.flags.optimize) != expected_optimize:
        raise AssertionError("portable probe did not inherit the test's optimization level")
    tempfile.tempdir = pool
    os.environ["PYTHONPATH"] = stale
    before = list(sys.path), dict(os.environ)
    try:
        runpy.run_path(bootstrap)
    except ImportError as exc:
        if before != (list(sys.path), dict(os.environ)) or "FormalZym" in sys.modules:
            raise AssertionError("failed bridge setup mutated process state")
        if list(Path(pool).iterdir()):
            raise AssertionError("failed bridge setup left temporary entries")
        print(str(exc), file=sys.stderr)
        raise SystemExit(3) from None
    import FormalZym
    print(FormalZym.MARKER)
    optimize = ["-" + "O" * sys.flags.optimize] if sys.flags.optimize else []
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)  # Keep the portable checkout in PYTHONPATH.
    child_code = "import sys; import FormalZym; print(FormalZym.MARKER); print(sys.flags.optimize)"
    child = subprocess.check_output(
        [sys.executable, "-B", "-S", *optimize, "-c", child_code], text=True, env=env,
    ).splitlines()
    if len(child) != 2 or child[1] != expected_optimize:
        raise AssertionError("nested portable probe did not inherit the test's optimization level")
    print(child[0])
""")


class PytestPortableParentTests(unittest.TestCase):
    def probe(self, *, unsafe_temp):
        fallback = None
        if not unsafe_temp and os.pathsep in gettempdir():
            if os.name != "posix":
                self.skipTest("requires a temporary root encodable in PYTHONPATH")
            fallback = "/tmp"
        try:
            workspace = TemporaryDirectory(dir=fallback)
        except OSError as exc:
            if fallback is None:
                raise
            self.skipTest(f"requires a temporary root encodable in PYTHONPATH: {exc}")
        with workspace as tmp:
            root = Path(tmp)
            if not unsafe_temp and os.pathsep in tmp:
                self.skipTest("requires a temporary root encodable in PYTHONPATH")
            stale = root / "stale"
            current = root / ("checkout" + os.pathsep + "renamed")
            pool = root / ("temp" + os.pathsep + "unsafe" if unsafe_temp else "temp")
            pool.mkdir()
            if not unsafe_temp:
                probe = root / "symlink-check"
                try:
                    probe.symlink_to(root, target_is_directory=True)
                except (OSError, NotImplementedError) as exc:
                    self.skipTest(f"requires directory symlink support: {exc}")
            for parent, marker in ((stale, "stale"), (current, "current")):
                checkout = parent / "FormalZym"
                (checkout / "tests").mkdir(parents=True)
                (checkout / "__init__.py").write_text(f"MARKER = {marker!r}\n", encoding="utf-8")
            bootstrap = current / "FormalZym/tests/conftest.py"
            bootstrap.write_bytes(BOOTSTRAP.read_bytes())
            optimize = ["-" + "O" * sys.flags.optimize] if sys.flags.optimize else []
            return subprocess.run(
                [sys.executable, "-I", "-B", *optimize, "-c", PROBE,
                 str(bootstrap), str(pool), str(stale), str(sys.flags.optimize)],
                cwd=root, capture_output=True, text=True, check=False, timeout=15,
                stdin=subprocess.DEVNULL,
            )

    def test_child_and_parent_use_current_checkout_instead_of_stale_copy(self):
        for ambient in ("0", "2"):
            with self.subTest(ambient=ambient), patch.dict(os.environ, PYTHONOPTIMIZE=ambient):
                result = self.probe(unsafe_temp=False)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.splitlines(), ["current", "current"])

    def test_unrepresentable_temporary_path_is_rejected_before_use(self):
        result = self.probe(unsafe_temp=True)
        self.assertEqual(result.returncode, 3, result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertIn("Cannot encode the temporary checkout path in PYTHONPATH", result.stderr)


if __name__ == "__main__":
    unittest.main()
