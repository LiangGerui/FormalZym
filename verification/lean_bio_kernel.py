#!/usr/bin/env python3
"""
lean_bio_kernel.py - Zero-`sorryAx` Lean 4.12.0 Kernel Verification Bridge & Formal Biology
Proof Obligation Generators (FormalZym v1.0.0).

Modeled on MIT `FormalGen/formalgen/lean_static.py` with defense-in-depth hardening:
  1. Raw-source + lexer-complete static sanitizer blocking:
       - Lean 4 raw string literals (`r#*"..."#*`), string interpolation (`s!"..."`), and
         guillemet-escaped identifiers (`«...»`),
       - Escape hatches & metaprogramming declarations (`sorry`, `sorryAx`, `admit`, `axiom`,
         `constant`, `opaque`, `unsafe`, `native_decide`, `run_tac`, `run_elab`, `run_cmd`,
         `elab`, `elab_rules`, `macro`, `macro_rules`, `syntax`, `notation`, `local`, `scoped`,
         `initialize`, `builtin_initialize`, `extern`, `implemented_by`, `export`),
       - Process / stdio spoofing primitives (`IO.Process.exit`, `IO.FS.Handle`, `/dev/stdout`,
         `/dev/stderr`) and `#` meta-directives (`#eval`, `#reduce`, `#exit`, `#print`, ...).
  2. Scope-exact user `theorem` declaration auditing (`_extract_declared_user_theorems`) BEFORE
     concatenating `FormalBio.lean` prelude:
       - Tracks `namespace <N>` (including dotted `namespace A.B`), `section [S]`, `mutual`,
         and `end [N|S]` scope stacks at bracket depth 0, failing closed on any unmatched `end`,
         named `end` for anonymous `section`, anonymous `end` for `namespace` / named `section`,
         anonymous `namespace`, or unclosed `namespace`/`section` at EOF;
       - Collects ONLY `theorem` declarations (rejecting `def`, `abbrev`, `opaque`, `constant`
         so Lean 4's kernel guarantees every obligation inhabits `: Prop`), enforcing exact
         fully-qualified user-declared theorem matching and blocking prelude theft or
         cross-namespace bare-name shadowing.
  3. Real Lean 4.12.0 subprocess kernel execution (`set_option maxHeartbeats 400000`) with a
     128-bit cryptographic random EOF nonce sentinel (`__glzym_eof_sentinel_{nonce}`) appended
     after all user declarations and `#print axioms`, preventing any compile-time stdout forgery
     or early `exit 0` truncation, and verifying every target theorem depends ONLY on standard
     foundational axioms `{"propext", "Classical.choice", "Quot.sound"}`.
  4. Honest hardware/environment reporting (`OSError`-safe binary probing): if `lean` is absent
     on the host, returns `lean_kernel_verified=False, execution_status="not_executed",
     status_reason="lean4_binary_not_found"`.
  5. Domain-specific proof generators for:
       - Universally quantified rational affine box inclusion (`FormalGen` Eq. (1) & transitive composition),
       - Discrete DNA topology & 5'/3' end-chemistry pathway composability / non-composability,
       - Split-Conformal Michaelis-Menten cascade steady-state flux & cytotoxic intermediate caps,
       - B-DNA `SE(3)` helical screw clearance & Marko-Siggia WLC finite-extensibility bounds.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import math
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import tempfile
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple, Union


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
_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")

_LEAN_RESERVED_WORDS: FrozenSet[str] = frozenset(
    {
        "namespace",
        "section",
        "end",
        "mutual",
        "open",
        "export",
        "universe",
        "universes",
        "variable",
        "variables",
        "include",
        "omit",
        "set_option",
        "attribute",
        "prelude",
        "import",
        "private",
        "protected",
        "noncomputable",
        "partial",
        "unsafe",
        "scoped",
        "local",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "opaque",
        "constant",
        "axiom",
        "example",
        "instance",
        "class",
        "structure",
        "inductive",
        "coinductive",
        "deriving",
        "where",
        "by",
        "in",
        "let",
        "have",
        "fun",
        "match",
        "with",
        "if",
        "then",
        "else",
        "do",
        "for",
        "return",
        "try",
        "catch",
        "finally",
        "show",
        "suffices",
        "from",
        "nomatch",
        "nofun",
        "at",
    }
)
_DISALLOWED_THEOREM_MODIFIERS: FrozenSet[str] = frozenset(
    {"partial", "unsafe", "local", "scoped"}
)
_BRACKET_PAIRS: Mapping[str, str] = {
    "(": ")",
    "[": "]",
    "{": "}",
    "⟨": "⟩",
}
_CLOSING_BRACKETS: FrozenSet[str] = frozenset(_BRACKET_PAIRS.values())
_LEAN_SCOPE_TOKEN_RE = re.compile(
    r"`[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
    r"|`(?=[(\[{])"
    r"|\.[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*"
    r"|[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
    r"|[0-9]+(?:\.[0-9]+)?"
    r"|:=|[()\[\]{}⟨⟩]|[^\sA-Za-z0-9_'`()\[\]{}⟨⟩]"
    r"|`"
)

FORMAL_BIO_PRELUDE_PATH: Path = Path(__file__).resolve().parent / "lean" / "FormalBio.lean"
FORMAL_BIO_LEAN_PATH: Path = FORMAL_BIO_PRELUDE_PATH
CORE_FORMAL_BIO_THEOREMS: Tuple[str, ...] = (
    "FormalBio.monofunctional_ber_composable",
    "FormalBio.bifunctional_ber_composable",
    "FormalBio.illegal_ber_skip_polb_not_composable",
    "FormalBio.illegal_ber_skip_ape1_3p_cleaning_not_composable",
    "FormalBio.conformal_cascade_steady_state_safe",
)
DEFAULT_LEAN_MAX_HEARTBEATS: int = 400_000

VALID_STRAND_TOPOLOGIES: FrozenSet[str] = frozenset(
    {
        "intact_dsDNA",
        "lesion_dsDNA",
        "ap_site_dsDNA",
        "nicked_dsDNA",
        "gapped_dsDNA",
        "ssDNA",
        "r_loop",
        "holliday_junction",
    }
)
VALID_END5_CHEM: FrozenSet[str] = frozenset(
    {"intact_5p", "po4_5p", "oh_5p", "drp_5p", "adenylated_5p"}
)
VALID_END3_CHEM: FrozenSet[str] = frozenset(
    {"intact_3p", "oh_3p", "po4_3p", "pua_3p"}
)
VALID_LESION_TAGS: FrozenSet[str] = frozenset(
    {"none", "uracil", "oxog8", "abasic", "methyl_c5", "methyl_n6"}
)

_KERNEL_CACHE: Dict[Tuple[str, str, Tuple[str, ...]], Dict[str, Any]] = {}


def _to_exact_fraction(value: Any, *, field_name: str = "value") -> Fraction:
    """
    Authoritative exact-rational converter without denominator truncation:
      - Rejects `bool`, `None`, `NaN`, `±Inf`, and malformed/zero-denominator strings with `ValueError`,
      - Existing `Fraction` instances are preserved verbatim,
      - Integers map to `Fraction(value, 1)`,
      - Finite Python floats map via `Fraction(str(fv))` to their exact shortest round-trip
        decimal rational representation, eliminating IEEE-754 `2^k` denominator inflation.
    """
    if isinstance(value, bool) or value is None:
        raise ValueError(f"{field_name} must be a finite real or Fraction, got {value!r}.")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, str):
        s = value.strip()
        if not s:
            raise ValueError(f"{field_name} cannot be empty.")
        if "/" not in s:
            try:
                fv_check = float(s)
            except ValueError as exc:
                raise ValueError(f"{field_name} could not be parsed as a finite scalar: {value!r}.") from exc
            if not math.isfinite(fv_check):
                raise ValueError(f"{field_name} must be finite, got {value!r}.")
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{field_name} could not be parsed as an exact rational: {value!r}.") from exc
    try:
        fv = float(value)
    except (TypeError, ValueError) as exc:
        raise ValueError(f"{field_name} must be a finite real or Fraction, got {value!r}.") from exc
    if not math.isfinite(fv):
        raise ValueError(f"{field_name} must be finite, got {value!r}.")
    return Fraction(str(fv))


to_exact_fraction = _to_exact_fraction


def _coprime_cross_le(lo_q: Fraction, hi_q: Fraction) -> Tuple[int, int]:
    """Return coprime integer pair `(lhs, rhs)` encoding `lo_q <= hi_q` via `lhs <= rhs`."""
    lhs = int(lo_q.numerator) * int(hi_q.denominator)
    rhs = int(hi_q.numerator) * int(lo_q.denominator)
    g = math.gcd(abs(lhs), abs(rhs))
    if g > 1:
        lhs //= g
        rhs //= g
    return lhs, rhs


def _lean_int_literal(n: int) -> str:
    val = int(n)
    return f"({val} : Int)"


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
    """
    Probe for a working Lean 4 binary in strict priority order:
      1. `GLZYMFORGE_LEAN_BIN` environment variable (if set to a disabled/nonexistent/inaccessible
         path, returns `None` directly without silent host fallback so missing-binary behavior is testable),
      2. `shutil.which("lean")`,
      3. `Path.home() / ".elan" / "bin" / "lean"`,
      4. `Path("/opt/elan/bin/lean")` and `Path("/root/.elan/bin/lean")` (`OSError`-safe).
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
      2. Lexer-complete `_strip_lean_comments_and_strings` strips comments and strings (including
         full `r#*"..."#*` raw string state machine) and blocks all `FORBIDDEN_LEAN_TOKENS` and
         `#` meta-directives (`#eval`, `#reduce`, `#exit`, `#print`, `#check`, `#synth`, ...).
    """
    if not isinstance(lean_source, str) or not lean_source.strip():
        return {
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
        "sanitized": len(found) == 0,
        "forbidden_tokens_found": found,
        "structural_error": None,
    }


def _is_valid_scope_ident(tok: str) -> bool:
    if not _LEAN_IDENT_RE.match(tok):
        return False
    parts = tok.split(".")
    return all(seg not in _LEAN_RESERVED_WORDS and seg != "_root_" for seg in parts)


def _extract_declared_user_theorems(stripped_user: str) -> Tuple[Set[str], Optional[str]]:
    """
    Parse comment/string-stripped user Lean 4 source (`stripped_user`) BEFORE prelude concatenation
    to extract exact fully-qualified names of all top-level `theorem` declarations:
      - Tracks `namespace <N>` (supporting dotted `namespace A.B`), `section [S]`, `mutual`, and
        `end [N|S]` on a scope stack at bracket depth 0 (`()`, `[]`, `{}`, `⟨⟩`).
      - Fails closed on any unmatched `end`, named `end` closing an anonymous `section`/`mutual`,
        nameless `end` closing a `namespace` (including dotted `namespace A.B`) or named `section`,
        anonymous/invalid `namespace`, unbalanced brackets, or unclosed scopes at EOF.
      - Collects ONLY `theorem` declarations (supporting leading `private` / `protected` /
        `noncomputable` modifiers while strictly excluding `def`, `abbrev`, `opaque`, `constant`),
        forcing Lean 4's kernel to verify every obligation's type belongs to `: Prop`.
    """
    tokens: List[Tuple[str, int, int]] = []
    bracket_stack: List[str] = []
    line_no = 1
    last_pos = 0

    for m in _LEAN_SCOPE_TOKEN_RE.finditer(stripped_user):
        line_no += stripped_user.count("\n", last_pos, m.start())
        last_pos = m.end()
        tok = m.group(0)
        cur_depth = len(bracket_stack)
        if tok in _BRACKET_PAIRS:
            bracket_stack.append(_BRACKET_PAIRS[tok])
            tokens.append((tok, cur_depth, line_no))
        elif tok in _CLOSING_BRACKETS:
            if not bracket_stack or bracket_stack[-1] != tok:
                return set(), f"mismatched_lean_bracket:{tok}"
            bracket_stack.pop()
            tokens.append((tok, len(bracket_stack), line_no))
        else:
            tokens.append((tok, cur_depth, line_no))

    if bracket_stack:
        return set(), f"unclosed_lean_bracket:{bracket_stack[-1]}"

    scope_stack: List[Tuple[str, Optional[str]]] = []
    declared: Set[str] = set()
    n_toks = len(tokens)
    idx = 0

    while idx < n_toks:
        tok, depth, cur_line = tokens[idx]
        if depth != 0:
            idx += 1
            continue

        if tok == "namespace":
            if (idx + 1) >= n_toks:
                return set(), "anonymous_or_invalid_lean_namespace"
            nxt_tok, nxt_depth, _ = tokens[idx + 1]
            if nxt_depth != 0 or not _is_valid_scope_ident(nxt_tok):
                return set(), f"anonymous_or_invalid_lean_namespace:{nxt_tok}"
            for seg in nxt_tok.split("."):
                scope_stack.append(("namespace", seg))
            idx += 2
            continue

        if tok == "section":
            if (idx + 1) < n_toks:
                nxt_tok, nxt_depth, nxt_line = tokens[idx + 1]
                if nxt_depth == 0 and _is_valid_scope_ident(nxt_tok):
                    for seg in nxt_tok.split("."):
                        scope_stack.append(("section", seg))
                    idx += 2
                    continue
                if nxt_line == cur_line and nxt_tok not in _LEAN_RESERVED_WORDS and nxt_tok != "@":
                    return set(), f"invalid_lean_section_identifier:{nxt_tok}"
            scope_stack.append(("section", None))
            idx += 1
            continue

        if tok == "mutual":
            scope_stack.append(("mutual", None))
            idx += 1
            continue

        if tok == "end":
            if (idx + 1) < n_toks:
                nxt_tok, nxt_depth, nxt_line = tokens[idx + 1]
                if nxt_depth == 0 and _is_valid_scope_ident(nxt_tok):
                    parts = nxt_tok.split(".")
                    if len(scope_stack) < len(parts):
                        return set(), f"unmatched_lean_end:{nxt_tok}"
                    tail = scope_stack[-len(parts) :]
                    if any(nm is None for _, nm in tail) or [nm for _, nm in tail] != parts:
                        return set(), f"mismatched_lean_end_target:{nxt_tok}"
                    del scope_stack[-len(parts) :]
                    idx += 2
                    continue
                if nxt_line == cur_line and nxt_tok not in _LEAN_RESERVED_WORDS and nxt_tok != "@":
                    return set(), f"mismatched_lean_end_target:{nxt_tok}"

            if not scope_stack:
                return set(), "unmatched_lean_end:<anonymous>"
            _, top_name = scope_stack[-1]
            if top_name is not None:
                return set(), f"mismatched_lean_end_target:expected_{top_name}_got_anonymous_end"
            scope_stack.pop()
            idx += 1
            continue

        if tok == "theorem":
            if idx > 0 and tokens[idx - 1][1] == 0 and tokens[idx - 1][0] in _DISALLOWED_THEOREM_MODIFIERS:
                return set(), f"disallowed_lean_theorem_modifier:{tokens[idx - 1][0]}"
            if (idx + 1) >= n_toks:
                return set(), "invalid_lean_theorem_identifier:<eof>"
            thm_tok, thm_depth, _ = tokens[idx + 1]
            if thm_depth != 0 or not _LEAN_IDENT_RE.match(thm_tok):
                return set(), f"invalid_lean_theorem_identifier:{thm_tok}"
            thm_parts = thm_tok.split(".")
            if thm_parts[0] == "_root_":
                rest = thm_parts[1:]
                if not rest or any(seg in _LEAN_RESERVED_WORDS or seg == "_root_" for seg in rest):
                    return set(), f"invalid_lean_theorem_identifier:{thm_tok}"
                fq_name = ".".join(rest)
            else:
                if any(seg in _LEAN_RESERVED_WORDS or seg == "_root_" for seg in thm_parts):
                    return set(), f"invalid_lean_theorem_identifier:{thm_tok}"
                ns_prefix = [nm for kind, nm in scope_stack if kind == "namespace" and nm is not None]
                fq_name = ".".join([*ns_prefix, thm_tok])
            declared.add(fq_name)
            idx += 2
            continue

        idx += 1

    if scope_stack:
        remaining = ",".join(
            f"{kind}:{nm if nm is not None else '<anonymous>'}" for kind, nm in scope_stack
        )
        return set(), f"unclosed_lean_scope:{remaining}"

    return declared, None


def _parse_printed_axioms(compiler_output: str, theorem_names: Sequence[str]) -> Dict[str, List[str]]:
    """Parse Lean 4 `#print axioms <thm>` lines matching MIT FormalGen `lean_static._axioms`."""
    dependencies: Dict[str, List[str]] = {}
    for thm in theorem_names:
        pattern = (
            r"'(?:_private\.[^'\s]+\.0\.)?"
            + re.escape(thm)
            + r"' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))"
        )
        matches = re.findall(pattern, compiler_output, flags=re.S)
        if len(matches) == 1:
            raw_list, no_ax = matches[0]
            if no_ax:
                dependencies[thm] = []
            else:
                dependencies[thm] = [ax.strip() for ax in raw_list.split(",") if ax.strip()]
    return dependencies


def verify_lean4_obligation(
    lean_source: str,
    theorem_names: Sequence[str],
    *,
    include_formal_bio_prelude: bool = True,
    timeout_sec: float = 30.0,
    max_heartbeats: int = DEFAULT_LEAN_MAX_HEARTBEATS,
) -> Dict[str, Any]:
    """
    Compile `lean_source` (optionally prefixed with `verification/lean/FormalBio.lean`) using
    the real Lean 4.12.0 kernel, append `#print axioms <thm>` for every theorem in `theorem_names`
    followed by a 128-bit cryptographic random EOF nonce sentinel theorem, and certify
    `lean_kernel_verified=True` ONLY when:
      1. Static sanitization finds zero forbidden tokens (`sorry`, `elab`, `r#*"`, `#eval`, ...),
      2. Every theorem in `theorem_names` is explicitly declared via `theorem` at its exact
         fully-qualified namespace path inside `lean_source` itself (never stolen from prelude,
         never shadowed across namespaces, and never declared as `def`/`abbrev`),
      3. `lean` exits with `returncode == 0`,
      4. `__glzym_eof_sentinel_{nonce}` is present in `#print axioms` stdout with `[]` axioms,
      5. Every target theorem's printed axiom footprint is a subset of `ALLOWED_LEAN_AXIOMS`.
    """
    raw_thms = [str(t).strip() for t in (theorem_names or ()) if str(t).strip()]
    clean_theorems = list(dict.fromkeys(raw_thms))
    if not clean_theorems:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": False,
            "execution_status": "execution_failed",
            "status_reason": "empty_theorem_names",
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": None,
        }
    for thm in clean_theorems:
        if not _LEAN_IDENT_RE.match(thm) or thm.startswith("__glzym_eof_sentinel_"):
            return {
                "ok": False,
                "lean_kernel_verified": False,
                "sorry_free": False,
                "static_sanitized": False,
                "execution_status": "execution_failed",
                "status_reason": f"invalid_theorem_identifier:{thm}",
                "theorem_axioms": {},
                "axioms_union": [],
                "lean_proof_digest": None,
            }

    scan_user = sanitize_lean_source(lean_source)
    if not scan_user["sanitized"]:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": False,
            "forbidden_tokens_found": scan_user["forbidden_tokens_found"],
            "execution_status": "execution_failed",
            "status_reason": f"forbidden_lean_tokens:{','.join(scan_user['forbidden_tokens_found'])}",
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": None,
        }

    stripped_user, struct_err_user = _strip_lean_comments_and_strings(lean_source)
    if struct_err_user is not None:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": False,
            "execution_status": "execution_failed",
            "status_reason": f"user_structural_error:{struct_err_user}",
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": None,
        }

    declared_user_thms, scope_err = _extract_declared_user_theorems(stripped_user)
    if scope_err is not None:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": False,
            "execution_status": "execution_failed",
            "status_reason": scope_err,
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": None,
        }

    for thm in clean_theorems:
        if thm not in declared_user_thms:
            return {
                "ok": False,
                "lean_kernel_verified": False,
                "sorry_free": False,
                "static_sanitized": True,
                "execution_status": "execution_failed",
                "status_reason": f"undeclared_or_non_theorem_obligation:{thm}",
                "theorem_axioms": {},
                "axioms_union": [],
                "lean_proof_digest": None,
            }

    prelude_text = ""
    if include_formal_bio_prelude:
        if not FORMAL_BIO_PRELUDE_PATH.is_file():
            return {
                "ok": False,
                "lean_kernel_verified": False,
                "sorry_free": False,
                "static_sanitized": True,
                "execution_status": "execution_failed",
                "status_reason": f"formal_bio_prelude_missing:{FORMAL_BIO_PRELUDE_PATH}",
                "theorem_axioms": {},
                "axioms_union": [],
                "lean_proof_digest": None,
            }
        prelude_text = FORMAL_BIO_PRELUDE_PATH.read_text(encoding="utf-8")
        scan_prelude = sanitize_lean_source(prelude_text)
        if not scan_prelude["sanitized"]:
            return {
                "ok": False,
                "lean_kernel_verified": False,
                "sorry_free": False,
                "static_sanitized": False,
                "forbidden_tokens_found": scan_prelude["forbidden_tokens_found"],
                "execution_status": "execution_failed",
                "status_reason": f"corrupt_prelude_tokens:{','.join(scan_prelude['forbidden_tokens_found'])}",
                "theorem_axioms": {},
                "axioms_union": [],
                "lean_proof_digest": None,
            }

    combined_body = f"{prelude_text}\n\n{lean_source}" if prelude_text else lean_source
    _, struct_err_body = _strip_lean_comments_and_strings(combined_body)
    if struct_err_body is not None:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": False,
            "execution_status": "execution_failed",
            "status_reason": f"combined_structural_error:{struct_err_body}",
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": None,
        }

    hb = max(50_000, int(max_heartbeats))
    print_ax_lines = "\n".join(f"#print axioms {thm}" for thm in clean_theorems)
    canonical_source = f"set_option maxHeartbeats {hb}\n\n{combined_body}\n\n{print_ax_lines}\n"
    proof_digest = hashlib.sha256(canonical_source.encode("utf-8")).hexdigest()

    lean_bin = find_lean4_binary()
    if lean_bin is None:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": True,
            "execution_status": "not_executed",
            "status_reason": "lean4_binary_not_found",
            "lean_binary": None,
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": proof_digest,
        }

    cache_key = (lean_bin, proof_digest, tuple(clean_theorems))
    cached = _KERNEL_CACHE.get(cache_key)
    if cached is not None:
        return dict(cached)

    nonce = secrets.token_hex(16)
    sentinel_thm = f"__glzym_eof_sentinel_{nonce}"
    assembled_source = (
        f"{canonical_source}\n"
        f"theorem {sentinel_thm} : True := True.intro\n"
        f"#print axioms {sentinel_thm}\n"
    )

    try:
        with tempfile.TemporaryDirectory(prefix="glzym_lean4_") as tmp_dir:
            lean_file = Path(tmp_dir) / "Obligation.lean"
            lean_file.write_text(assembled_source, encoding="utf-8")
            proc = subprocess.run(
                [lean_bin, str(lean_file)],
                capture_output=True,
                text=True,
                timeout=max(1.0, float(timeout_sec)),
                check=False,
            )
    except subprocess.TimeoutExpired:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": True,
            "execution_status": "execution_failed",
            "status_reason": f"lean4_kernel_timeout_after_{timeout_sec}s",
            "lean_binary": lean_bin,
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": proof_digest,
        }
    except OSError as exc:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": True,
            "execution_status": "execution_failed",
            "status_reason": f"lean4_os_error:{type(exc).__name__}:{exc}",
            "lean_binary": lean_bin,
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": proof_digest,
        }

    stdout_txt = proc.stdout or ""
    compiler_out = f"{stdout_txt}\n{proc.stderr or ''}".strip()
    if "using 'exit' to interrupt Lean" in compiler_out:
        res_exit_fail = {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": True,
            "execution_status": "execution_failed",
            "status_reason": "lean4_interrupted_by_exit_directive",
            "lean_binary": lean_bin,
            "returncode": proc.returncode,
            "compiler_output": compiler_out[:2000],
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": proof_digest,
        }
        _KERNEL_CACHE[cache_key] = dict(res_exit_fail)
        return res_exit_fail

    if proc.returncode != 0:
        res_fail = {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": True,
            "execution_status": "execution_failed",
            "status_reason": f"lean4_kernel_rejected_rc_{proc.returncode}",
            "lean_binary": lean_bin,
            "returncode": proc.returncode,
            "compiler_output": compiler_out[:2000],
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": proof_digest,
        }
        _KERNEL_CACHE[cache_key] = dict(res_fail)
        return res_fail

    parsed_all = _parse_printed_axioms(stdout_txt, [*clean_theorems, sentinel_thm])
    if sentinel_thm not in parsed_all or parsed_all[sentinel_thm] != []:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": True,
            "execution_status": "execution_failed",
            "status_reason": "missing_or_tainted_eof_nonce_sentinel",
            "lean_binary": lean_bin,
            "returncode": proc.returncode,
            "compiler_output": compiler_out[:2000],
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": proof_digest,
        }

    parsed_axioms = {k: v for k, v in parsed_all.items() if k != sentinel_thm}
    missing_thms = [t for t in clean_theorems if t not in parsed_axioms]
    if missing_thms:
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": True,
            "execution_status": "execution_failed",
            "status_reason": f"missing_axiom_footprint_for:{','.join(missing_thms)}",
            "lean_binary": lean_bin,
            "returncode": proc.returncode,
            "compiler_output": compiler_out[:2000],
            "theorem_axioms": parsed_axioms,
            "axioms_union": [],
            "lean_proof_digest": proof_digest,
        }

    all_axioms_set = {ax for ax_list in parsed_axioms.values() for ax in ax_list}
    disallowed = sorted(all_axioms_set - ALLOWED_LEAN_AXIOMS)
    sorry_free = ("sorryAx" not in all_axioms_set) and (len(disallowed) == 0)
    if disallowed:
        res_ax_fail = {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": True,
            "execution_status": "execution_failed",
            "status_reason": f"disallowed_kernel_axioms:{','.join(disallowed)}",
            "lean_binary": lean_bin,
            "returncode": proc.returncode,
            "theorem_axioms": parsed_axioms,
            "axioms_union": sorted(all_axioms_set),
            "disallowed_axioms": disallowed,
            "lean_proof_digest": proof_digest,
        }
        _KERNEL_CACHE[cache_key] = dict(res_ax_fail)
        return res_ax_fail

    res_ok = {
        "ok": True,
        "lean_kernel_verified": True,
        "sorry_free": sorry_free,
        "static_sanitized": True,
        "execution_status": "software_integrity_passed",
        "status_reason": "verified_by_lean4_kernel",
        "lean_binary": lean_bin,
        "returncode": 0,
        "theorem_axioms": parsed_axioms,
        "axioms_union": sorted(all_axioms_set),
        "lean_proof_digest": proof_digest,
    }
    _KERNEL_CACHE[cache_key] = dict(res_ok)
    return res_ok


def prove_affine_box_inclusion_in_lean(
    obligations: Sequence[Any],
    *,
    morphism_name: str = "affine_morphism",
    timeout_sec: float = 30.0,
) -> Dict[str, Any]:
    """
    Generate and machine-verify universally quantified Lean 4 Presburger arithmetic theorems
    proving `forall x in D_X, L_out <= b + sum_i c_i * x_i <= U_out` across every intermediate
    and terminal affine step obligation `(step_dom, step_affine_map, step_cod)`.

    Per-row exact integer reduction:
      - Inactive input dimensions (`c_j == 0`) are excluded from the row obligation;
      - Point-fixed active dimensions (`in_lo_j == in_hi_j`) are folded exactly into `eff_bias_q`,
        and fully constant / scalar threshold rows reduce directly to coprime cross-multiplied
        integer inequalities without redundant `lcm^2` scaling;
      - Non-degenerate active intervals clear denominators row-locally using only the active row
        `row_lcm` (linear in `row_lcm`, never `row_lcm^2`) and divide the entire row by `math.gcd`.
    """
    if not obligations:
        return {
            "admissible": False,
            "lean_kernel_verified": False,
            "execution_status": "execution_failed",
            "status_reason": "empty_affine_obligations",
        }

    lean_blocks: List[str] = ["namespace AffineBoxObligations"]
    theorem_names: List[str] = []

    for step_idx, raw_ob in enumerate(obligations):
        if isinstance(raw_ob, Mapping):
            in_bounds_raw = raw_ob["input_bounds"]
            aff_map_raw = raw_ob["affine_map"]
            out_bounds_raw = raw_ob["output_bounds"]
            in_specs = [
                (
                    str(k),
                    _to_exact_fraction(v[0], field_name=f"in_lo_{k}"),
                    _to_exact_fraction(v[1], field_name=f"in_hi_{k}"),
                )
                for k, v in in_bounds_raw.items()
            ]
            out_specs = [
                (
                    str(k),
                    _to_exact_fraction(v[0], field_name=f"out_lo_{k}"),
                    _to_exact_fraction(v[1], field_name=f"out_hi_{k}"),
                )
                for k, v in out_bounds_raw.items()
            ]
        else:
            step_dom, aff_map_raw, step_cod = raw_ob
            if not step_dom.has_bounded_continuous_box_only() or not step_cod.has_bounded_continuous_box_only():
                return {
                    "admissible": False,
                    "lean_kernel_verified": False,
                    "execution_status": "execution_failed",
                    "status_reason": "unbounded_or_non_box_interface_in_obligation",
                }
            in_specs = [
                (q.name, _to_exact_fraction(q.lower, field_name=q.name), _to_exact_fraction(q.upper, field_name=q.name))
                for q in step_dom.quantities
            ]
            out_specs = [
                (q.name, _to_exact_fraction(q.lower, field_name=q.name), _to_exact_fraction(q.upper, field_name=q.name))
                for q in step_cod.quantities
            ]

        if not in_specs or not out_specs:
            return {
                "admissible": False,
                "lean_kernel_verified": False,
                "execution_status": "execution_failed",
                "status_reason": "empty_domain_or_codomain_wires",
            }

        in_idx_map = {name: i for i, (name, _, _) in enumerate(in_specs)}
        for _, lo_q, hi_q in in_specs:
            if lo_q > hi_q:
                return {
                    "admissible": False,
                    "lean_kernel_verified": False,
                    "execution_status": "execution_failed",
                    "status_reason": "empty_input_box",
                }

        for out_idx, (out_wire, out_lo_q, out_hi_q) in enumerate(out_specs):
            if out_wire not in aff_map_raw or out_lo_q > out_hi_q:
                return {
                    "admissible": False,
                    "lean_kernel_verified": False,
                    "execution_status": "execution_failed",
                    "status_reason": f"missing_or_invalid_output_wire:{out_wire}",
                }
            bias_raw, coeffs_raw = aff_map_raw[out_wire]
            bias_q = _to_exact_fraction(bias_raw, field_name=f"bias_{out_wire}")
            coeffs_q: Dict[int, Fraction] = {}
            min_v = bias_q
            max_v = bias_q
            for k_in, c_raw in coeffs_raw.items():
                if str(k_in) not in in_idx_map:
                    return {
                        "admissible": False,
                        "lean_kernel_verified": False,
                        "execution_status": "execution_failed",
                        "status_reason": f"unknown_input_wire:{k_in}",
                    }
                cf = _to_exact_fraction(c_raw, field_name=f"coeff_{k_in}")
                idx_i = in_idx_map[str(k_in)]
                coeffs_q[idx_i] = coeffs_q.get(idx_i, Fraction(0, 1)) + cf
            for idx_i, (_, ilo, ihi) in enumerate(in_specs):
                cf = coeffs_q.get(idx_i, Fraction(0, 1))
                if cf > 0:
                    min_v += cf * ilo
                    max_v += cf * ihi
                elif cf < 0:
                    min_v += cf * ihi
                    max_v += cf * ilo
            if min_v < out_lo_q or max_v > out_hi_q:
                return {
                    "admissible": False,
                    "lean_kernel_verified": False,
                    "execution_status": "execution_failed",
                    "status_reason": f"affine_image_exceeds_codomain_on_{out_wire}",
                    "failed_output_wire": out_wire,
                    "min_image_bound": float(min_v),
                    "max_image_bound": float(max_v),
                }

            eff_bias_q = bias_q
            var_active: List[Tuple[int, Fraction, Fraction, Fraction]] = []
            for idx_i, (_, ilo, ihi) in enumerate(in_specs):
                cf = coeffs_q.get(idx_i, Fraction(0, 1))
                if cf == 0:
                    continue
                if ilo == ihi:
                    eff_bias_q += cf * ilo
                else:
                    var_active.append((idx_i, ilo, ihi, cf))

            thm_bare = f"affine_step_{step_idx}_wire_{out_idx}_box_inclusion"
            thm_full = f"AffineBoxObligations.{thm_bare}"
            theorem_names.append(thm_full)

            if not var_active:
                lo_lhs, lo_rhs = _coprime_cross_le(out_lo_q, eff_bias_q)
                hi_lhs, hi_rhs = _coprime_cross_le(eff_bias_q, out_hi_q)
                lean_blocks.append(
                    f"theorem {thm_bare} :\n"
                    f"    ({_lean_int_literal(lo_lhs)} ≤ {_lean_int_literal(lo_rhs)}) ∧ "
                    f"({_lean_int_literal(hi_lhs)} ≤ {_lean_int_literal(hi_rhs)}) := by\n"
                    f"  omega\n"
                )
                continue

            row_lcm = math.lcm(
                eff_bias_q.denominator,
                out_lo_q.denominator,
                out_hi_q.denominator,
                *(cf.denominator for _, _, _, cf in var_active),
            )
            b_int = int(eff_bias_q * row_lcm)
            ylo_int = int(out_lo_q * row_lcm)
            yhi_int = int(out_hi_q * row_lcm)
            c_ints = [int(cf * row_lcm) for _, _, _, cf in var_active]
            row_gcd = math.gcd(abs(b_int), abs(ylo_int), abs(yhi_int), *(abs(c) for c in c_ints))
            if row_gcd > 1:
                b_int //= row_gcd
                ylo_int //= row_gcd
                yhi_int //= row_gcd
                c_ints = [c // row_gcd for c in c_ints]

            var_decls = " ".join(f"(p_{k} : Int)" for k in range(len(var_active)))
            hyp_decls_parts: List[str] = ["(hq : q > 0)"]
            for k, (_, ilo, ihi, _) in enumerate(var_active):
                hyp_decls_parts.append(
                    f"(hlo_{k} : {_lean_int_literal(ilo.numerator)} * q ≤ {_lean_int_literal(ilo.denominator)} * p_{k})"
                )
                hyp_decls_parts.append(
                    f"(hhi_{k} : {_lean_int_literal(ihi.denominator)} * p_{k} ≤ {_lean_int_literal(ihi.numerator)} * q)"
                )

            expr_terms: List[str] = []
            if b_int != 0:
                expr_terms.append(f"{_lean_int_literal(b_int)} * q")
            for k, c_int in enumerate(c_ints):
                expr_terms.append(f"{_lean_int_literal(c_int)} * p_{k}")
            expr_str = " + ".join(expr_terms) if expr_terms else "(0 : Int)"
            lhs_lo = f"{_lean_int_literal(ylo_int)} * q"
            rhs_hi = f"{_lean_int_literal(yhi_int)} * q"

            lean_blocks.append(
                f"theorem {thm_bare} (q : Int) {var_decls}\n"
                f"    {' '.join(hyp_decls_parts)} :\n"
                f"    ({lhs_lo} ≤ {expr_str}) ∧ ({expr_str} ≤ {rhs_hi}) := by\n"
                f"  omega\n"
            )

    lean_blocks.append("end AffineBoxObligations\n")
    lean_src = "\n".join(lean_blocks)
    k_res = verify_lean4_obligation(
        lean_src,
        theorem_names,
        include_formal_bio_prelude=False,
        timeout_sec=timeout_sec,
    )
    return {
        **k_res,
        "admissible": bool(k_res.get("lean_kernel_verified", False)),
        "morphism": morphism_name,
        "verified_theorems": theorem_names if k_res.get("lean_kernel_verified") else [],
    }


def _validate_dna_state_dict(state: Mapping[str, Any], label: str) -> Tuple[str, str, str, str]:
    topo = str(state.get("topology") or "").strip()
    end5 = str(state.get("end5") or "").strip()
    end3 = str(state.get("end3") or "").strip()
    lesion = str(state.get("lesion") or "none").strip()
    if topo not in VALID_STRAND_TOPOLOGIES:
        raise ValueError(f"{label}.topology={topo!r} not in {sorted(VALID_STRAND_TOPOLOGIES)}")
    if end5 not in VALID_END5_CHEM:
        raise ValueError(f"{label}.end5={end5!r} not in {sorted(VALID_END5_CHEM)}")
    if end3 not in VALID_END3_CHEM:
        raise ValueError(f"{label}.end3={end3!r} not in {sorted(VALID_END3_CHEM)}")
    if lesion not in VALID_LESION_TAGS:
        raise ValueError(f"{label}.lesion={lesion!r} not in {sorted(VALID_LESION_TAGS)}")
    return topo, end5, end3, lesion


def prove_dna_end_chemistry_chain_in_lean(
    steps: Sequence[Mapping[str, Any]],
    *,
    expected_final_state: Optional[Mapping[str, Any]] = None,
    expect_composable: bool = True,
    timeout_sec: float = 30.0,
) -> Dict[str, Any]:
    """
    Generate and machine-verify a Lean 4 theorem over `FormalBio.EnzymeStepContract`
    proving either `composable chain` + `executeChain` + `totalDeltaGCenti < 0`
    (`expect_composable=True`) or `¬ composable chain` (`expect_composable=False`).
    """
    if not steps:
        return {
            "lean_kernel_verified": False,
            "execution_status": "execution_failed",
            "status_reason": "empty_enzymatic_steps",
        }

    lines: List[str] = ["namespace DynamicEndChemObligation", "open FormalBio"]
    step_defs: List[str] = []

    for idx, step in enumerate(steps):
        sname = re.sub(r"[^A-Za-z0-9_]", "_", str(step.get("name") or f"step_{idx}")).strip("_")
        if not sname or sname == "r":
            sname = f"step_{idx}_{sname or 'op'}"
        in_t, in_5, in_3, in_l = _validate_dna_state_dict(step["input"], f"step[{idx}].input")
        out_t, out_5, out_3, out_l = _validate_dna_state_dict(step["output"], f"step[{idx}].output")
        dg_q = _to_exact_fraction(step.get("delta_g_kcal_mol", -1.0), field_name=f"step[{idx}].delta_g_kcal_mol")
        if dg_q >= 0:
            return {
                "lean_kernel_verified": False,
                "execution_status": "execution_failed",
                "status_reason": f"non_dissipative_step_delta_g:{sname}:{float(dg_q)}",
            }
        dg_centi = min(-1, int(round(float(dg_q) * 100.0)))
        def_id = f"step_contract_{idx}"
        step_defs.append(def_id)
        lines.append(
            f"def {def_id} : EnzymeStepContract where\n"
            f"  stepId := \"{sname}\"\n"
            f"  input := {{ topology := .{in_t}, end5 := .{in_5}, end3 := .{in_3}, lesion := .{in_l} }}\n"
            f"  output := {{ topology := .{out_t}, end5 := .{out_5}, end3 := .{out_3}, lesion := .{out_l} }}\n"
            f"  deltaGCenti := {dg_centi}\n"
            f"  dissipative := by omega\n"
        )

    chain_expr = "[" + ", ".join(step_defs) + "]"
    lines.append(f"def target_chain : List EnzymeStepContract := {chain_expr}\n")
    thms: List[str] = []

    if expect_composable:
        lines.append("theorem chain_is_composable : composable target_chain := by decide\n")
        thms.append("DynamicEndChemObligation.chain_is_composable")
        lines.append("theorem chain_is_dissipative : totalDeltaGCenti target_chain < 0 := by decide\n")
        thms.append("DynamicEndChemObligation.chain_is_dissipative")
        if expected_final_state is not None:
            ft, f5, f3, fl = _validate_dna_state_dict(expected_final_state, "expected_final_state")
            lines.append(
                f"theorem chain_reaches_expected_terminal :\n"
                f"    executeChain target_chain {step_defs[0]}.input =\n"
                f"    some {{ topology := .{ft}, end5 := .{f5}, end3 := .{f3}, lesion := .{fl} }} := by\n"
                f"  decide\n"
            )
            thms.append("DynamicEndChemObligation.chain_reaches_expected_terminal")
    else:
        lines.append("theorem chain_is_not_composable : ¬ composable target_chain := by decide\n")
        thms.append("DynamicEndChemObligation.chain_is_not_composable")

    lines.append("end DynamicEndChemObligation\n")
    return verify_lean4_obligation(
        "\n".join(lines),
        thms,
        include_formal_bio_prelude=True,
        timeout_sec=timeout_sec,
    )


def prove_conformal_cascade_flux_in_lean(
    junctions: Sequence[Mapping[str, Any]],
    *,
    delta_g_list: Optional[Sequence[Any]] = None,
    alpha_list: Optional[Sequence[Any]] = None,
    timeout_sec: float = 30.0,
) -> Dict[str, Any]:
    """
    Generate and machine-verify exact cleared-denominator Lean 4 theorems over
    `FormalBio.ConformalCascadeJunctionSafe` proving:
      1. `Vmax_k^hi < Vmax_{k+1}^lo` and `[I_k]* <= I_{crit,k}` at every cascade junction,
      2. Cumulative and per-step Gibbs free energy dissipation `DeltaG_k < 0`, `sum DeltaG_k < 0`,
      3. Joint Split-Conformal confidence bound `1 - sum_k alpha_k > 0`.
    """
    if not junctions and not delta_g_list:
        return {
            "lean_kernel_verified": False,
            "execution_status": "execution_failed",
            "status_reason": "empty_conformal_cascade_obligation",
        }

    lines: List[str] = ["namespace ConformalCascadeObligation", "open FormalBio"]
    thms: List[str] = []

    for idx, junc in enumerate(junctions):
        v1_q = _to_exact_fraction(junc["vmax_up_hi"], field_name=f"junction[{idx}].vmax_up_hi")
        v2_q = _to_exact_fraction(junc["vmax_down_lo"], field_name=f"junction[{idx}].vmax_down_lo")
        km_q = _to_exact_fraction(junc["km_down_hi"], field_name=f"junction[{idx}].km_down_hi")
        ic_q = _to_exact_fraction(junc["i_crit_um"], field_name=f"junction[{idx}].i_crit_um")

        p1, q1 = v1_q.numerator, v1_q.denominator
        p2, q2 = v2_q.numerator, v2_q.denominator
        pK, qK = km_q.numerator, km_q.denominator
        pI, qI = ic_q.numerator, ic_q.denominator

        if not (
            p1 > 0
            and q1 > 0
            and p2 > 0
            and q2 > 0
            and pK >= 0
            and qK > 0
            and pI >= 0
            and qI > 0
            and (p1 * q2 < p2 * q1)
            and (pK * p1 * q2 * qI <= pI * qK * (p2 * q1 - p1 * q2))
        ):
            return {
                "lean_kernel_verified": False,
                "execution_status": "execution_failed",
                "status_reason": f"junction_{idx}_violates_conformal_flux_or_cytotoxic_bound",
            }

        tname = f"junction_{idx}_flux_and_intermediate_safe"
        thms.append(f"ConformalCascadeObligation.{tname}")
        lines.append(
            f"theorem {tname} :\n"
            f"    ConformalCascadeJunctionSafe {_lean_int_literal(p1)} {_lean_int_literal(q1)} "
            f"{_lean_int_literal(p2)} {_lean_int_literal(q2)} "
            f"{_lean_int_literal(pK)} {_lean_int_literal(qK)} "
            f"{_lean_int_literal(pI)} {_lean_int_literal(qI)} := by\n"
            f"  unfold ConformalCascadeJunctionSafe\n"
            f"  omega\n"
        )

    if delta_g_list:
        dg_qs = [_to_exact_fraction(g, field_name="delta_g") for g in delta_g_list]
        if any(g >= 0 for g in dg_qs):
            return {
                "lean_kernel_verified": False,
                "execution_status": "execution_failed",
                "status_reason": "non_negative_step_delta_g",
            }
        lcm_g = 1
        for g in dg_qs:
            lcm_g = math.lcm(lcm_g, g.denominator)
        scaled_gs = [int(g * lcm_g) for g in dg_qs]
        g_dg = math.gcd(*(abs(v) for v in scaled_gs))
        if g_dg > 1:
            scaled_gs = [v // g_dg for v in scaled_gs]
        sum_expr = " + ".join(_lean_int_literal(v) for v in scaled_gs)
        step_conj = " ∧ ".join(f"({_lean_int_literal(v)} < 0)" for v in scaled_gs)
        lines.append(
            f"theorem cascade_gibbs_dissipation :\n"
            f"    ({step_conj}) ∧ (({sum_expr}) < 0) := by\n"
            f"  omega\n"
        )
        thms.append("ConformalCascadeObligation.cascade_gibbs_dissipation")

    if alpha_list:
        a_qs = [_to_exact_fraction(a, field_name="alpha") for a in alpha_list]
        if any(a <= 0 or a >= 1 for a in a_qs) or sum(a_qs, Fraction(0, 1)) >= Fraction(1, 1):
            return {
                "lean_kernel_verified": False,
                "execution_status": "execution_failed",
                "status_reason": "invalid_conformal_alpha_budget",
            }
        lcm_a = 1
        for a in a_qs:
            lcm_a = math.lcm(lcm_a, a.denominator)
        scaled_as = [int(a * lcm_a) for a in a_qs]
        g_a = math.gcd(abs(lcm_a), *(abs(v) for v in scaled_as))
        if g_a > 1:
            lcm_a //= g_a
            scaled_as = [v // g_a for v in scaled_as]
        sum_a_expr = " + ".join(_lean_int_literal(v) for v in scaled_as)
        lines.append(
            f"theorem joint_conformal_coverage_positive :\n"
            f"    ({_lean_int_literal(lcm_a)} - ({sum_a_expr}) > 0) := by\n"
            f"  omega\n"
        )
        thms.append("ConformalCascadeObligation.joint_conformal_coverage_positive")

    lines.append("end ConformalCascadeObligation\n")
    return verify_lean4_obligation(
        "\n".join(lines),
        thms,
        include_formal_bio_prelude=True,
        timeout_sec=timeout_sec,
    )


def prove_se3_linker_inequalities_in_lean(
    *,
    d_min_a: Any,
    d_eff_a: Any = None,
    d_req_a: Any = None,
    min_clearance_a: Any,
    linker_len_aa: int,
    contour_per_aa_a: Any = Fraction(18, 5),
    max_extension_ratio: Any = Fraction(23, 25),
    wlc_dg_kcal_mol: Optional[Any] = None,
    max_wlc_dg_kcal_mol: Optional[Any] = None,
    axis_radial_clearance_a: Optional[Any] = None,
    min_helix_axis_clearance_a: Optional[Any] = None,
    timeout_sec: float = 30.0,
) -> Dict[str, Any]:
    """
    Machine-verify rationalized `SE(3)` helical screw clearance (including transverse
    B-DNA helix-axis radial clearance when provided) and Marko-Siggia WLC
    finite-extensibility / free-energy budget inequalities in Lean 4.12.0.
    """
    if isinstance(linker_len_aa, bool) or not isinstance(linker_len_aa, int) or linker_len_aa <= 0:
        return {
            "lean_kernel_verified": False,
            "execution_status": "execution_failed",
            "status_reason": "invalid_linker_len_aa",
        }

    dmin_q = _to_exact_fraction(d_min_a, field_name="d_min_a")
    eff_in = d_eff_a if d_eff_a is not None else d_req_a
    deff_q = _to_exact_fraction(eff_in, field_name="d_eff_a")
    clr_q = _to_exact_fraction(min_clearance_a, field_name="min_clearance_a")
    caa_q = _to_exact_fraction(contour_per_aa_a, field_name="contour_per_aa_a")
    xmax_q = _to_exact_fraction(max_extension_ratio, field_name="max_extension_ratio")
    lc_q = caa_q * Fraction(linker_len_aa, 1)
    max_reach_q = xmax_q * lc_q

    if dmin_q < clr_q or deff_q > max_reach_q or xmax_q <= 0 or xmax_q >= 1:
        return {
            "lean_kernel_verified": False,
            "execution_status": "execution_failed",
            "status_reason": "se3_clearance_or_wlc_extension_inequality_violated",
        }

    clr_lhs, dmin_rhs = _coprime_cross_le(clr_q, dmin_q)
    deff_lhs, reach_rhs = _coprime_cross_le(deff_q, max_reach_q)
    clauses: List[str] = [
        f"({_lean_int_literal(dmin_rhs)} ≥ {_lean_int_literal(clr_lhs)})",
        f"({_lean_int_literal(deff_lhs)} ≤ {_lean_int_literal(reach_rhs)})",
        f"({_lean_int_literal(xmax_q.numerator)} < {_lean_int_literal(xmax_q.denominator)})",
    ]
    if axis_radial_clearance_a is not None and min_helix_axis_clearance_a is not None:
        ax_clr_q = _to_exact_fraction(axis_radial_clearance_a, field_name="axis_radial_clearance_a")
        ax_min_q = _to_exact_fraction(min_helix_axis_clearance_a, field_name="min_helix_axis_clearance_a")
        if ax_min_q > 0 and ax_clr_q < ax_min_q:
            return {
                "lean_kernel_verified": False,
                "execution_status": "execution_failed",
                "status_reason": "se3_helix_axis_radial_clearance_violated",
            }
        ax_lhs, ax_rhs = _coprime_cross_le(ax_min_q, ax_clr_q)
        clauses.append(
            f"({_lean_int_literal(ax_rhs)} ≥ {_lean_int_literal(ax_lhs)})"
        )
    if wlc_dg_kcal_mol is not None and max_wlc_dg_kcal_mol is not None:
        dg_q = _to_exact_fraction(wlc_dg_kcal_mol, field_name="wlc_dg_kcal_mol")
        cap_q = _to_exact_fraction(max_wlc_dg_kcal_mol, field_name="max_wlc_dg_kcal_mol")
        if dg_q < 0 or dg_q > cap_q:
            return {
                "lean_kernel_verified": False,
                "execution_status": "execution_failed",
                "status_reason": "wlc_free_energy_exceeds_budget",
            }
        dg_lhs, cap_rhs = _coprime_cross_le(dg_q, cap_q)
        clauses.append(
            f"({_lean_int_literal(dg_lhs)} ≤ {_lean_int_literal(cap_rhs)})"
        )

    src = (
        "namespace SE3LinkerObligation\n"
        "theorem se3_wlc_bounds_valid :\n"
        f"    {' ∧ '.join(clauses)} := by\n"
        "  omega\n"
        "end SE3LinkerObligation\n"
    )
    return verify_lean4_obligation(
        src,
        ["SE3LinkerObligation.se3_wlc_bounds_valid"],
        include_formal_bio_prelude=False,
        timeout_sec=timeout_sec,
    )


def verify_formal_bio_lean_kernel(*, timeout_sec: float = 30.0) -> Dict[str, Any]:
    """
    Zero-argument self-check compiling `FORMAL_BIO_LEAN_PATH` directly in the real
    Lean 4.12.0 kernel (`include_formal_bio_prelude=False`) and auditing core BER
    5'/3' end-chemistry, illegal-skip refutation, and Split-Conformal cascade theorems.
    """
    if not FORMAL_BIO_LEAN_PATH.is_file():
        return {
            "ok": False,
            "lean_kernel_verified": False,
            "sorry_free": False,
            "static_sanitized": False,
            "execution_status": "execution_failed",
            "status_reason": f"formal_bio_prelude_missing:{FORMAL_BIO_LEAN_PATH}",
            "theorem_axioms": {},
            "axioms_union": [],
            "lean_proof_digest": None,
        }
    prelude_src = FORMAL_BIO_LEAN_PATH.read_text(encoding="utf-8")
    return verify_lean4_obligation(
        prelude_src,
        CORE_FORMAL_BIO_THEOREMS,
        include_formal_bio_prelude=False,
        timeout_sec=timeout_sec,
    )


__all__ = [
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
]
