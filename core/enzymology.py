"""
  1. Strict duplicate-key-rejecting UTF-8 JSON parser (`strict_json_loads`) and
     authoritative non-boolean finite float parser (`parse_finite_float`).
"""

from __future__ import annotations

from decimal import Decimal, InvalidOperation
from fractions import Fraction
from itertools import chain
import json
import math
from numbers import Integral
import re
from sys import float_info
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple, Union


_MAX_FLOAT_EXACT = Fraction(float_info.max)
# Explicit and exact: importing this module must not signal FloatOperation.
_MAX_FLOAT_DECIMAL = Decimal.from_float(float_info.max)
_JSON_SURROGATES = re.compile(r"[\uD800-\uDFFF]")
_MAX_EXACT_REPORT_COMPONENT_BITS = 32768


def _unique_json_object_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    obj: Dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key: {key!r}")
        obj[key] = value
    return obj

def _reject_nonstandard_json_constant(constant: str) -> Any:
    raise ValueError(f"Non-standard JSON constant: {constant}")


def _parse_json_float(token: str) -> float:
    result = parse_finite_float(token)
    if result is None:
        raise ValueError("JSON decimal number is outside the finite nonzero float range.")
    return float(token) if result == 0.0 else result


def _validate_decoded_json_text(value: Any) -> None:
    """Reject unresolved surrogates in string values and decoded object keys."""
    exhausted = object()
    stack = [iter((value,))]
    while stack:
        item = next(stack[-1], exhausted)
        if item is exhausted:
            stack.pop()
        elif isinstance(item, str):
            if _JSON_SURROGATES.search(item):
                raise ValueError("Decoded JSON text contains an unpaired Unicode surrogate.")
        elif isinstance(item, list):
            stack.append(iter(item))
        elif isinstance(item, dict):
            stack.append(chain.from_iterable(item.items()))


def strict_json_loads(raw: Union[str, bytes, bytearray, memoryview]) -> Any:
    """Decode JSON with Unicode scalar strings, unique keys and finite numbers.

    Byte buffers use strict UTF-8; native text may not contain literal surrogate
    code points. Valid JSON surrogate escape pairs are accepted as their single
    Unicode scalar; unpaired escapes in keys or values are rejected.

    Integers are exact. Reject non-standard constants, decimal literals outside
    binary64's finite range, and nonzero decimal literals that round to zero.
    """
    if isinstance(raw, (bytes, bytearray, memoryview)):
        text = bytes(raw).decode("utf-8", errors="strict")
    elif isinstance(raw, str):
        text = raw
        if _JSON_SURROGATES.search(text):
            raise ValueError("JSON source text contains a literal Unicode surrogate.")
    else:
        raise TypeError(f"Unsupported JSON buffer type: {type(raw).__name__}")
    decoded = json.loads(
        text,
        object_pairs_hook=_unique_json_object_pairs,
        parse_constant=_reject_nonstandard_json_constant,
        parse_float=_parse_json_float,
    )
    _validate_decoded_json_text(decoded)
    return decoded


_NUMERIC_MISSING_OR_NONFINITE_TOKENS: frozenset[str] = frozenset(
    {
        "",
        "-",
        "na",
        "n/a",
        "nan",
        "+nan",
        "-nan",
        "none",
        "null",
        "nd",
        "inf",
        "+inf",
        "-inf",
        "infinity",
        "+infinity",
        "-infinity",
    }
)

_DIGITS = r"\d(?:_?\d)*"
_INTEGER = rf"(?:\d{{1,3}}(?:,\d{{3}})+|{_DIGITS})"
_LEADING_UNIT_FLOAT_RE = re.compile(
    rf"^(?:[<>]=?|[~=≤≥≈])?\s*"
    rf"(?P<number>[+-]?(?:{_INTEGER}(?:\.(?:{_DIGITS})?)?|\.{_DIGITS})(?:[eE][+-]?{_DIGITS})?)"
    r"(?P<suffix>.*)$",
    re.DOTALL,
)

def _is_boolean_scalar(val: Any) -> bool:
    if isinstance(val, bool):
        return True
    dtype = getattr(val, "dtype", None)
    if dtype is not None and getattr(dtype, "kind", None) == "b":
        return True
    return type(val).__name__ == "bool_"


def _fraction_from_plain_ratio(numerator: Any, denominator: Any) -> Fraction:
    """Construct a canonical fraction only after validating both actual components."""
    if type(numerator) is not int or type(denominator) is not int:
        raise ValueError("Rational components must be plain integers.")
    if denominator <= 0:
        raise ValueError("A rational denominator must be positive.")
    return Fraction(numerator, denominator)


def _snapshot_plain_fraction(value: Any) -> Fraction:
    """Reject nominal subclasses and snapshot a base Fraction's plain components."""
    if type(value) is not Fraction:
        raise ValueError("A plain Fraction is required.")
    return _fraction_from_plain_ratio(value.numerator, value.denominator)


class _ExactReportLimit(ValueError):
    """An exact value exceeds the bounded textual evidence representation."""


def _fraction_report_text(value: Union[Fraction, int]) -> str:
    """Render nonlossy rational evidence without changing interpreter limits.

    Ordinary values keep their decimal representation. If the interpreter
    rejects decimal rendering, return signed hexadecimal numerator and positive
    hexadecimal denominator separated by a slash. The width of each component
    is bounded separately; this is an output boundary, not an input coercion.
    """
    if type(value) is int:
        numerator, denominator = value, 1
    elif type(value) is Fraction:
        numerator, denominator = value.numerator, value.denominator
    else:
        raise ValueError("Exact report values must be plain integers or fractions.")
    if type(numerator) is not int or type(denominator) is not int or denominator <= 0:
        raise ValueError("Invalid exact rational evidence components.")
    if max(numerator.bit_length(), denominator.bit_length()) > _MAX_EXACT_REPORT_COMPONENT_BITS:
        raise _ExactReportLimit("Exact evidence exceeds 32768 bits per rational component.")
    try:
        return str(value)
    except ValueError:
        return f"{hex(numerator)}/{hex(denominator)}"


def _round_plain_fraction(value: Fraction) -> Optional[float]:
    """Round a trusted canonical fraction once, rejecting overflow and underflow."""
    if abs(value) > _MAX_FLOAT_EXACT:
        return None
    result = float(value)
    if not math.isfinite(result) or (result == 0.0 and value):
        return None
    return result


def _finite_float_from_fraction(value: Fraction) -> Optional[float]:
    """Round once to nearest binary64 after validating the actual rational input."""
    try:
        trusted = _snapshot_plain_fraction(value)
    except ValueError:
        return None
    return _round_plain_fraction(trusted)


def _finite_scalar_fraction(value: Any) -> Optional[Fraction]:
    """Return a canonical exact ratio under the finite measurement contract."""
    kind = type(value)
    if kind is not Decimal and kind is not Fraction and kind is not int and issubclass(kind, (Decimal, Fraction, int)):
        return None
    if kind is not Fraction:
        if value is None or _is_boolean_scalar(value) or isinstance(value, (bytes, bytearray, memoryview, complex)):
            return None
        if getattr(value, "ndim", 0) != 0 or getattr(getattr(value, "dtype", None), "kind", None) == "c":
            return None
    try:
        if kind is Fraction:
            exact = _snapshot_plain_fraction(value)
        elif isinstance(value, str):
            # Validate the entire scalar with Python's float grammar before Decimal.
            token = str.strip(value)
            if not token or token.lower() in _NUMERIC_MISSING_OR_NONFINITE_TOKENS:
                return None
            rounded = float(token)
            if not math.isfinite(rounded):
                return None
            if rounded == 0.0:
                # A zero significand is exact regardless of the written exponent.
                mantissa = re.split("[eE]", token, maxsplit=1)[0]
                return None if any(ch.isdecimal() and int(ch) for ch in mantissa) else Fraction(0)
            dec = Decimal(token)
            if dec.copy_abs() > _MAX_FLOAT_DECIMAL:
                return None
            exact = Fraction(dec)
        elif kind is Decimal:
            if not value.is_finite() or value.copy_abs() > _MAX_FLOAT_DECIMAL:
                return None
            if value.is_zero():
                return Fraction(0)
            if float(value) == 0.0:
                return None
            exact = Fraction(value)
        elif isinstance(value, Integral):
            exact = _fraction_from_plain_ratio(int(value), 1)
        elif isinstance(value, float):
            rounded = float(value)
            return Fraction(rounded) if math.isfinite(rounded) else None
        else:
            rounded = float(value)
            if not math.isfinite(rounded):
                return None
            ratio = getattr(value, "as_integer_ratio", None)
            if callable(ratio):
                components = ratio()
                if type(components) is not tuple or len(components) != 2:
                    return None
                exact = _fraction_from_plain_ratio(*components)
            elif getattr(value, "ndim", None) == 0 and callable(getattr(value, "item", None)):
                item = value.item()
                if type(item) is not type(value):
                    return _finite_scalar_fraction(item)
                return None
            else:
                # For a generic float-like scalar, the float protocol supplies its representation.
                if rounded == 0.0 and value != 0:
                    return None
                return Fraction(rounded)
    except (InvalidOperation, OverflowError, TypeError, ValueError, ZeroDivisionError):
        return None
    return exact if _round_plain_fraction(exact) is not None else None


def _valid_unit_suffix(suffix: str) -> bool:
    # A failed exponent match must not reinterpret its remainder as a unit.
    if not suffix:
        return True
    unit = suffix.strip()
    if not unit:
        return True
    if unit[0] in "eE" and (len(unit) == 1 or not unit[1].isalpha()):
        return False
    if unit[0] in "/·(":
        remainder = unit[1:].lstrip()
        return bool(remainder and remainder[0].isalpha())
    return unit[0].isalpha() or unit[0] in "°%‰"


def pick_first_present_field(row: Mapping[str, Any], keys: Sequence[str]) -> Tuple[bool, Any]:
    """Return `(True, value)` for the first key in `keys` present in `row` with a non-None,
    non-blank value, preserving exact `0`, `0.0`, `'0.0'`, and `False` without boolean short-circuiting.
    """
    for key in keys:
        if key not in row:
            continue
        val = row[key]
        if val is None:
            continue
        if isinstance(val, str) and not val.strip():
            continue
        return True, val
    return False, None

def parse_finite_float(val: Any, *, allow_unit_suffix: bool = False) -> Optional[float]:
    """Parse one finite scalar; reject booleans, overflow and nonzero-to-zero.

    Fractions must be base Fractions with plain integer components and a positive
    denominator. Integer and Fraction subclasses are not accepted as exact scalars.
    An explicit ratio protocol must return a pair of plain integers.

    With `allow_unit_suffix=True`, an optional comparator and valid thousands grouping
    are accepted (e.g. `'< 1,234.5 mV'`). The numeric token must be complete.
    Units and comparators are not interpreted or converted.
    """
    exact = _finite_scalar_fraction(val)
    if exact is None and allow_unit_suffix and isinstance(val, str):
        match = _LEADING_UNIT_FLOAT_RE.fullmatch(str.strip(val))
        if match is not None and _valid_unit_suffix(match["suffix"]):
            exact = _finite_scalar_fraction(match["number"].replace(",", ""))
    return _finite_float_from_fraction(exact) if exact is not None else None
