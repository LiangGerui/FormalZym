"""Portable pytest bootstrap registering the repository root as package `FormalZym` regardless of directory name."""
from __future__ import annotations

import atexit
import importlib.machinery
import importlib.util
import os
import shutil
import sys
import tempfile
from pathlib import Path

_REPO_ROOT = Path(__file__).resolve().parents[1]
_EXPECTED_INIT = _REPO_ROOT / "__init__.py"

if _EXPECTED_INIT.resolve(strict=True) != _EXPECTED_INIT:
    raise ImportError(f"FormalZym package initializer must not resolve outside {_EXPECTED_INIT}")

# Check parents first: a namespace's dynamic path can look up its ancestors.
for _name, _module in sorted(
    (name, module) for name, module in tuple(sys.modules.items())
    if isinstance(name, str) and (name == "FormalZym" or name.startswith("FormalZym."))
):
    _origin = getattr(_module, "__file__", None)
    _source = Path(_origin).resolve() if isinstance(_origin, str) else None
    _parts = _name.split(".")[1:]
    _expected = _REPO_ROOT.joinpath(*_parts)
    _locations = getattr(_module, "__path__", None)
    if not _parts:
        _local = _source == _EXPECTED_INIT and _locations is not None and [
            Path(entry).resolve() for entry in _locations
        ] == [_REPO_ROOT]
    elif getattr(sys.modules.get(_name.rpartition(".")[0]), "__path__", None) is None:
        # A failed parent import can leave successfully imported children cached.
        _local = False
    elif _locations is None:
        _local = _source in {
            _expected.with_name(_expected.name + suffix) for suffix in importlib.machinery.all_suffixes()
        }
    else:
        _local = [Path(entry).resolve() for entry in _locations] == [_expected] and (
            _origin is None or _source in {
                _expected / ("__init__" + suffix) for suffix in importlib.machinery.all_suffixes()
            }
        )
    if not _local:
        raise ImportError(
            f"{_name} has an incompatible import cache entry ({_origin!r}); "
            f"expected {_REPO_ROOT}. Run pytest in a fresh Python process."
        )

# Do not keep the last cache entry alive through this module's globals.
_module = _locations = None

_direct_parent = _REPO_ROOT.parent
_direct_package = _direct_parent / "FormalZym"
# A sys.path entry may be legal yet impossible to encode as a single PYTHONPATH entry.
if (os.pathsep not in str(_direct_parent)
        and _direct_package.exists() and _direct_package.resolve() == _REPO_ROOT):
    PORTABLE_REPO_PARENT = _direct_parent
else:
    _bridge_tmp = Path(tempfile.mkdtemp(prefix="formalzym_pkg_bridge_"))
    # Do not remove a different directory left at this name.
    _bridge_identity = _bridge_tmp.lstat()

    def _remove_bridge(ignore_errors: bool = False, *,
                       path=_bridge_tmp, identity=_bridge_identity) -> None:
        try:
            if os.path.samestat(identity, path.lstat()):
                shutil.rmtree(path)
        except FileNotFoundError:
            pass
        except OSError:
            if not ignore_errors:
                raise

    try:
        if os.pathsep in str(_bridge_tmp):
            raise ImportError(
                "Cannot encode the temporary checkout path in PYTHONPATH. "
                f"Choose a temporary directory without {os.pathsep!r}."
            )
        (_bridge_tmp / "FormalZym").symlink_to(_REPO_ROOT, target_is_directory=True)
        atexit.register(_remove_bridge, True)
    except BaseException as setup_error:
        # Registration may have installed the callback before interruption.
        atexit.unregister(_remove_bridge)
        try:
            _remove_bridge()
        except Exception as cleanup_error:
            if cleanup_error.__cause__ is None:
                cleanup_error.__cause__ = setup_error.__cause__
            raise setup_error from cleanup_error
        raise
    PORTABLE_REPO_PARENT = _bridge_tmp

_parent = str(PORTABLE_REPO_PARENT)
os.environ["FORMALZYM_PORTABLE_PARENT"] = _parent
_py_parts = os.environ.get("PYTHONPATH", "").split(os.pathsep)
os.environ["PYTHONPATH"] = os.pathsep.join([_parent, *(p for p in _py_parts if p and p != _parent)])
sys.path[:] = [_parent, *(p for p in sys.path if p != _parent)]

if "FormalZym" not in sys.modules:
    _spec = importlib.util.spec_from_file_location(
        "FormalZym",
        _EXPECTED_INIT,
        submodule_search_locations=[str(_REPO_ROOT)],
    )
    if _spec is None or _spec.loader is None:
        raise ImportError(f"Could not create the FormalZym import spec for {_EXPECTED_INIT}")
    _pkg = importlib.util.module_from_spec(_spec)
    sys.modules["FormalZym"] = _pkg
    try:
        _spec.loader.exec_module(_pkg)
    except BaseException:
        if sys.modules.get("FormalZym") is _pkg:
            del sys.modules["FormalZym"]
        raise
