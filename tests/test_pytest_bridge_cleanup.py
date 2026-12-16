"""The pytest import bridge owns only the directory it allocates."""
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from textwrap import dedent
import unittest

BOOTSTRAP = Path(__file__).with_name("conftest.py")
PROBE = dedent("""\
    import atexit
    from contextlib import ExitStack
    import importlib.util
    import json
    import os
    from pathlib import Path
    import runpy
    import shutil
    import sys
    import tempfile
    from unittest.mock import patch

    mode, bootstrap, pool = sys.argv[1:]
    error = KeyboardInterrupt("interrupted setup") if mode in {"interrupt", "register"} else OSError("setup failed")
    cleanup_error = RuntimeError("cleanup denied")
    primary_cause = ValueError("original cause")
    before = list(sys.path), dict(os.environ)
    callbacks = []

    def register(callback, *args):
        callbacks.append((callback, args))
        if mode == "register":
            raise error

    def unregister(callback):
        callbacks[:] = [item for item in callbacks if item[0] is not callback]

    with ExitStack() as stack:
        stack.enter_context(patch.object(tempfile, "tempdir", pool))
        if mode in {"link", "interrupt", "cleanup-denied"}:
            stack.enter_context(patch.object(Path, "symlink_to", side_effect=error))
        if mode in {"register", "relocated", "reload"}:
            # Represent a successfully installed link with an inert marker on all hosts.
            stack.enter_context(patch.object(Path, "symlink_to", autospec=True,
                                             side_effect=lambda link, *a, **kw: link.touch()))
            stack.enter_context(patch.object(atexit, "register", side_effect=register))
            stack.enter_context(patch.object(atexit, "unregister", side_effect=unregister))
        if mode == "cleanup-denied":
            error.__cause__ = primary_cause
            stack.enter_context(patch.object(shutil, "rmtree", side_effect=cleanup_error))
        try:
            if mode == "reload":
                spec = importlib.util.spec_from_file_location("inert_pytest_fixture", bootstrap)
                module = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(module)
                spec.loader.exec_module(module)
            else:
                runpy.run_path(bootstrap)
        except BaseException as exc:
            print(json.dumps({
                "original_error": exc is error,
                "cleanup_error": exc.__cause__ is cleanup_error,
                "original_cause_kept": cleanup_error.__cause__ is primary_cause,
                "leftovers": len(list(Path(pool).glob("formalzym_pkg_bridge_*"))),
                "unmodified_process": before == (list(sys.path), dict(os.environ)),
                "module_loaded": "FormalZym" in sys.modules,
                "callbacks": len(callbacks),
            }))
        else:
            if mode == "reload":
                for callback, args in callbacks:
                    callback(*args)
                print(json.dumps({
                    "leftovers": len(list(Path(pool).glob("formalzym_pkg_bridge_*"))),
                    "callbacks": len(callbacks),
                }))
                raise SystemExit(0)
            if mode != "relocated":
                raise AssertionError("expected the injected bridge setup failure")
            allocated, = Path(pool).glob("formalzym_pkg_bridge_*")
            relocated = Path(pool) / "relocated"
            allocated.rename(relocated)
            allocated.mkdir()
            marker = allocated / "innocent-marker"
            marker.touch()
            for callback, args in callbacks:
                callback(*args)
            print(json.dumps({
                "another_directory_kept": marker.is_file(),
                "relocated_directory_untouched": (relocated / "FormalZym").is_file(),
            }))
""")


class PytestBridgeCleanupTests(unittest.TestCase):
    def test_failed_setup_only_cleans_its_own_bridge_and_preserves_diagnostics(self):
        for mode in ("link", "interrupt", "register", "cleanup-denied", "relocated", "reload"):
            with self.subTest(mode=mode), TemporaryDirectory() as tmp:
                root = Path(tmp)
                checkout = root / "renamed-checkout"
                boot = checkout / "tests/conftest.py"
                boot.parent.mkdir(parents=True)
                boot.write_bytes(BOOTSTRAP.read_bytes())
                marker = checkout / "__init__.py"
                marker.write_text("# inert package\n", encoding="utf-8")
                pool = root / "local-temp"
                pool.mkdir()
                sentinel = pool / "unrelated"
                sentinel.write_bytes(b"preserve me")
                optimize = ["-" + ("O" * sys.flags.optimize)] if sys.flags.optimize else []
                result = subprocess.run([sys.executable, "-I", "-B", *optimize,
                                         "-c", PROBE, mode, str(boot), str(pool)],
                                        stdin=subprocess.DEVNULL,
                                        capture_output=True, text=True, timeout=10, check=False)
                self.assertEqual(result.returncode, 0, result.stderr)
                if mode == "reload":
                    self.assertEqual(json.loads(result.stdout), {"leftovers": 0, "callbacks": 2})
                elif mode == "relocated":
                    self.assertEqual(json.loads(result.stdout), {
                        "another_directory_kept": True, "relocated_directory_untouched": True,
                    })
                else:
                    self.assertEqual(json.loads(result.stdout), {
                        "original_error": True, "cleanup_error": mode == "cleanup-denied",
                        "original_cause_kept": mode == "cleanup-denied",
                        "leftovers": int(mode == "cleanup-denied"), "unmodified_process": True,
                        "module_loaded": False, "callbacks": 0,
                    })
                self.assertEqual(marker.read_text(encoding="utf-8"), "# inert package\n")
                self.assertEqual(sentinel.read_bytes(), b"preserve me")


if __name__ == "__main__":
    unittest.main()
