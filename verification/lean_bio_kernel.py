from __future__ import annotations

from fractions import Fraction
import math
import os
from pathlib import Path
import re
import shutil
from typing import Any, Dict, FrozenSet, List, Optional, Tuple, Union

from FormalZym.core.enzymology import _snapshot_plain_fraction


ALLOWED_LEAN_AXIOMS: FrozenSet[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_LEAN_TOKENS: Tuple[str, ...] = (
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "constant",
    "opaque",
    "unsafe",
    "native_decide",
    "run_tac",
    "run_elab",
    "run_cmd",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "notation",
    "local",
    "scoped",
    "initialize",
    "builtin_initialize",
    "extern",
    "implemented_by",
    "export",
    "IO.Process.exit",
    "IO.FS.Handle",
    "/dev/stdout",
    "/dev/stderr",
)

_FORBIDDEN_IDENT_TOKENS: Tuple[str, ...] = tuple(
    tok for tok in FORBIDDEN_LEAN_TOKENS if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", tok)
)
_FORBIDDEN_TOKEN_RE = re.compile(
    r"\b(?:" + "|".join(re.escape(tok) for tok in _FORBIDDEN_IDENT_TOKENS) + r")\b"
)
_FORBIDDEN_IO_PATTERNS: Tuple[Tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bIO\s*\.\s*Process\s*\.\s*exit\b"), "IO.Process.exit"),
    (re.compile(r"\bIO\s*\.\s*FS\s*\.\s*Handle\b"), "IO.FS.Handle"),
    (re.compile(r"/dev/stdout"), "/dev/stdout"),
    (re.compile(r"/dev/stderr"), "/dev/stderr"),
)
_RAW_STRING_LITERAL_RE = re.compile(r'\br#*"')
_INTERP_STRING_PREFIX_RE = re.compile(r'[A-Za-z0-9_\']*!"')
_GUILLEMET_IDENT_RE = re.compile(r"[«»]")

_FORBIDDEN_META_DIRECTIVE_RE = re.compile(
    r"(?<![A-Za-z0-9_'])"
    r"#(?:eval|reduce|exit|print|check|check_failure|synth|guard_msgs|whnf|time|version|[A-Za-z_][A-Za-z0-9_']*)\b"
)
_LEAN_CHAR_LITERAL_RE = re.compile(
    r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'"
)

FORMAL_BIO_PRELUDE_PATH: Path = Path(__file__).resolve().parent / "lean" / "FormalBio.lean"
FORMAL_BIO_LEAN_PATH: Path = FORMAL_BIO_PRELUDE_PATH
CORE_FORMAL_BIO_THEOREMS: Tuple[str, ...] = (
    "FormalBio.BoundedBioMorphism.ext",
    "FormalBio.BoundedBioMorphism.comp_maps_into",
    "FormalBio.BoundedBioMorphism.comp_assoc",
    "FormalBio.BoundedBioMorphism.id_comp",
    "FormalBio.BoundedBioMorphism.comp_id",
    "FormalBio.conformal_cascade_steady_state_safe",
)




def _to_exact_fraction(value: Any, *, field_name: str = "value") -> Fraction:
    """Exact model for affine and geometry APIs (not the binary64 metric API).

    Plain integers are unbounded. Plain Fractions require plain integer
    components and a positive denominator; a fresh canonical Fraction is
    returned. Plain finite floats use their shortest decimal spelling, not
    the exact binary64 ratio. Plain rational strings are parsed directly,
    with bounded exponent expansion. Booleans and subclasses are not accepted.
    """
    kind = type(value)
    if kind is bool:
        raise ValueError(f"{field_name} cannot be a Boolean.")
    if kind is Fraction:
        try:
            return _snapshot_plain_fraction(value)
        except ValueError as exc:
            raise ValueError(f"{field_name} must be a Fraction with plain integer components and a positive denominator.") from exc
    if kind is int:
        return Fraction(value)
    if kind is float:
        if not math.isfinite(value):
            raise ValueError(f"{field_name} must be finite.")
        return Fraction(str(value))
    if kind is str:
        token = value.strip()
        exponent = re.search(r"[Ee]([+-]?[\d_]+)$", token)
        try:
            if exponent is not None and abs(int(exponent[1])) > 4096:
                raise ValueError("expansion limit")
            return Fraction(token)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{field_name} is not a supported rational literal.") from exc
    raise ValueError(f"{field_name} must be a plain integer, Fraction, finite float, or rational string.")


to_exact_fraction = _to_exact_fraction




def _is_executable_file(cand: Union[str, Path]) -> bool:
    """Probe candidate binary path safely without leaking `PermissionError` on `/root/.elan`."""
    try:
        p = Path(cand)
        return p.is_file() and os.access(p, os.X_OK)
    except OSError:
        return False


def _resolve_elan_or_system_binary() -> Optional[str]:
    """Resolve `lean` from `PATH` or standard elan locations with `OSError`-safe probing."""
    which_lean = shutil.which("lean")
    if which_lean and _is_executable_file(which_lean):
        return str(which_lean)

    candidates: List[Path] = []
    try:
        candidates.append(Path.home() / ".elan" / "bin" / "lean")
    except (RuntimeError, OSError):
        pass
    candidates.extend(
        (
            Path("/opt/elan/bin/lean"),
            Path("/root/.elan/bin/lean"),
        )
    )
    for cand in candidates:
        if _is_executable_file(cand):
            return str(cand)
    return None


def find_lean4_binary() -> Optional[str]:
    """Locate a candidate executable path for Lean without invoking it.

    Discovery checks only whether the path names an executable file. It does not
    validate that it is Lean, check its version, digest or provenance, or check
    whether it can run. The formal-evidence runner separately requires an
    independently pinned executable and verifies its digest and reported version.

    A non-blank `GLZYMFORGE_LEAN_BIN` override is tried first. A disabled value,
    missing path, or non-executable file returns `None` without host fallback.
    Without an override, try `lean` on PATH, then the home directory's
    `.elan/bin/lean`, `/opt/elan/bin/lean`, and `/root/.elan/bin/lean`, in order.
    """
    env_override = os.environ.get("GLZYMFORGE_LEAN_BIN")
    if env_override is not None and env_override.strip() != "":
        raw = env_override.strip()
        if raw.lower() in ("none", "0", "false", "disable", "disabled", "off"):
            return None
        if _is_executable_file(raw):
            return str(Path(raw))
        return None

    return _resolve_elan_or_system_binary()


def _strip_lean_comments_and_strings(source: str) -> Tuple[str, Optional[str]]:
    r"""
    Strip Lean 4 `--` line comments, nested `/- ... -/` block comments, `"..."` normal string
    literals, and `r#*"..."#*` raw string literals (matching equal-length `#` closing delimiter
    with non-escaping `\`), rejecting unclosed block comments, strings, or raw strings.
    """
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False
    in_raw_string = False
    raw_hash_count = 0

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if (i + 1) < n else ""

        if in_raw_string:
            if ch == '"':
                end_hashes = i + 1 + raw_hash_count
                if end_hashes <= n and source[i + 1 : end_hashes] == ("#" * raw_hash_count):
                    in_raw_string = False
                    out.append(" ")
                    i = end_hashes
                    continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            if ch == "\\" and (i + 1) < n:
                if nxt == "\n":
                    out.append("\n")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
                i += 1
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "'" and not (
            i > 0 and (source[i - 1].isalnum() or source[i - 1] in "_'")
        ):
            m_char = _LEAN_CHAR_LITERAL_RE.match(source, i)
            if m_char is not None:
                out.append(" ")
                i = m_char.end()
                continue
        if ch == "r" and not (
            i > 0 and (source[i - 1].isalnum() or source[i - 1] in "_'")
        ):
            k = 0
            while (i + 1 + k) < n and source[i + 1 + k] == "#":
                k += 1
            if (i + 1 + k) < n and source[i + 1 + k] == '"':
                in_raw_string = True
                raw_hash_count = k
                out.append(" ")
                i = i + 2 + k
                continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    if block_depth != 0:
        return "", "unclosed_lean_block_comment"
    if in_raw_string:
        return "", "unclosed_lean_raw_string_literal"
    if in_string:
        return "", "unclosed_lean_string_literal"
    return "".join(out), None


def sanitize_lean_source(lean_source: str) -> Dict[str, Any]:
    """
    Statically audit Lean 4 source code with dual raw-source + lexer-stripped defense:
      1. Raw-source scan unconditionally rejects Lean 4 raw string literals (`r#*"`), string
         interpolation prefixes (`[A-Za-z0-9_']*!"`), guillemet identifier escapes (`«`, `»`),
         and process/stdio handles (`IO.Process.exit`, `IO.FS.Handle`, `/dev/stdout`, `/dev/stderr`).
      2. The lightweight `_strip_lean_comments_and_strings` strips comments and strings (including
         a raw string state machine), then looks for `FORBIDDEN_LEAN_TOKENS` and
         `#` meta-directives (`#eval`, `#reduce`, `#exit`, `#print`, `#check`, `#synth`, ...).
    This is a conservative lexical risk filter, not a Lean parser, a sandbox,
    evidence that a file may be executed, or proof of kernel acceptance.
    """
    metadata = {
        "execution_status": "execution_failed",
        "lean_kernel_verified": False,
        "independently_scientifically_validated": False,
        "proof_scope": "static_risk_filter_only",
    }
    if not isinstance(lean_source, str) or not lean_source.strip():
        return {
            **metadata,
            "sanitized": False,
            "forbidden_tokens_found": ["empty_or_non_string_lean_source"],
            "structural_error": "empty_or_non_string_lean_source",
        }

    found: List[str] = []

    def _record(tok: str) -> None:
        if tok and tok not in found:
            found.append(tok)

    # Layer 1: Raw source lexical & process/stdio prohibition scan
    for m in _RAW_STRING_LITERAL_RE.finditer(lean_source):
        _record(m.group(0))
    for m in _INTERP_STRING_PREFIX_RE.finditer(lean_source):
        _record(m.group(0))
    for m in _GUILLEMET_IDENT_RE.finditer(lean_source):
        _record(m.group(0))
    for pat, label in _FORBIDDEN_IO_PATTERNS:
        if pat.search(lean_source):
            _record(label)
    for m in re.finditer(r"\b(?:sorry|sorryAx|admit)\b", lean_source):
        _record(m.group(0))

    # Layer 2: Full comment & string (including raw string) lexical stripping + token/directive scan
    stripped, struct_err = _strip_lean_comments_and_strings(lean_source)
    if struct_err is not None:
        _record(struct_err)
        return {
            **metadata,
            "sanitized": False,
            "forbidden_tokens_found": found,
            "structural_error": struct_err,
        }

    for m in _FORBIDDEN_TOKEN_RE.finditer(stripped):
        _record(m.group(0))
    for pat, label in _FORBIDDEN_IO_PATTERNS:
        if pat.search(stripped):
            _record(label)
    for m in _FORBIDDEN_META_DIRECTIVE_RE.finditer(stripped):
        _record(m.group(0))

    return {
        **metadata,
        "execution_status": "execution_failed" if found else "computation_completed",
        "sanitized": len(found) == 0,
        "forbidden_tokens_found": found,
        "structural_error": None,
    }


__all__ = [
    "ALLOWED_LEAN_AXIOMS",
    "CORE_FORMAL_BIO_THEOREMS",
    "FORBIDDEN_LEAN_TOKENS",
    "FORMAL_BIO_LEAN_PATH",
    "FORMAL_BIO_PRELUDE_PATH",
    "find_lean4_binary",
    "sanitize_lean_source",
    "to_exact_fraction",
]
