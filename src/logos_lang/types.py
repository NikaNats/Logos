import weakref
from typing import Any, Dict, Optional, Set, Tuple

from .exceptions import LogosError

# Builtins registered by any interpreter, with their Logos names (module interpreters have their own StdLib, so their
# builtins are distinct objects). Weak, so finished interpreters' builtins can be collected.
HOST_BUILTINS: "weakref.WeakKeyDictionary[Any, str]" = weakref.WeakKeyDictionary()


def is_host_builtin(value: Any) -> bool:
    """True only for registered stdlib builtins, never for host methods read off values."""
    if not callable(value):
        return False
    try:
        return value in HOST_BUILTINS
    except TypeError:  # unhashable or not weak-referenceable, e.g. `xs.append`
        return False


# The longest Text or Procession one operation may build. Without a bound, a loop that
# doubles a Text takes the whole machine's memory in a few dozen rounds.
MAX_LENGTH = 50_000_000


def guard_length(length: int) -> None:
    if length > MAX_LENGTH:
        raise LogosError(
            f"Anathema: a Text or Procession is limited to {MAX_LENGTH:,} items; "
            f"this would have {length:,}."
        )


def unescape_string(raw_val: str) -> str:
    """Robustly unescape string literals while preserving Unicode characters."""
    escapes = {
        'n': '\n',
        'r': '\r',
        't': '\t',
        '\\': '\\',
        '"': '"',
        "'": "'",
        'b': '\b',
        'f': '\f',
    }
    result = []
    i = 0
    n = len(raw_val)
    while i < n:
        char = raw_val[i]
        if char == '\\' and i + 1 < n:
            next_char = raw_val[i+1]
            if next_char in escapes:
                result.append(escapes[next_char])
                i += 2
                continue
            elif next_char == 'u' and i + 5 < n:
                # Handle \uXXXX hex escapes
                hex_val = raw_val[i+2:i+6]
                try:
                    result.append(chr(int(hex_val, 16)))
                    i += 6
                    continue
                except ValueError:
                    pass
        result.append(char)
        i += 1
    return "".join(result)


def logos_repr(value: Any, _active: Optional[Set[int]] = None) -> str:
    """Render a value the way Logos source would write it (Text quoted), so nothing of
    the host language shows: ``Monk { name = "Paisios" }``, ``Verily``, ``Void``.

    Self-referencing aggregates (``amend d["self"] = d;``) render the repeated reference
    as ``[...]`` / ``diptych {...}`` instead of recursing forever.
    """
    if value is True:
        return "Verily"
    if value is False:
        return "Nay"
    if isinstance(value, str):
        return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'
    if value is None:
        return "Void"
    if isinstance(value, dict) and value.get("__icon__") == "Module":
        return "<tradition>"
    if isinstance(value, (list, dict)):
        active = _active if _active is not None else set()
        if id(value) in active:
            if isinstance(value, list):
                return "[...]"
            return f"{'diptych' if isinstance(value, Diptych) else value['__icon__']} {{...}}"
        active.add(id(value))
        try:
            if isinstance(value, list):
                return "[" + ", ".join(logos_repr(v, active) for v in value) + "]"
            if not isinstance(value, Diptych):
                fields = [
                    f"{k} = {logos_repr(v, active)}" for k, v in value.items() if k != "__icon__"
                ]
                body = f"{{ {', '.join(fields)} }}" if fields else "{}"
                return f"{value['__icon__']} {body}"
            entries = ", ".join(
                f"{logos_repr(k, active)}: {logos_repr(v, active)}" for k, v in value.items()
            )
            return f"diptych {{{entries}}}"
        finally:
            active.discard(id(value))
    if is_host_builtin(value):
        return f"<mystery {HOST_BUILTINS[value].lstrip('_')}>"
    return repr(value)


def display_text(value: Any) -> str:
    """What ``proclaim`` prints: Text raw, anything else as Logos source would write it."""
    return value if isinstance(value, str) else logos_repr(value)


def brief_text(value: Any, limit: int = 60) -> str:
    """``display_text`` shortened to fit in an error message."""
    try:
        text = display_text(value)
    except ValueError:  # an int beyond Python's digit limit
        return "a very large number"
    return text if len(text) <= limit else text[: limit - 1] + "…"


class Diptych(dict):  # type: ignore[type-arg]
    """The Logos map type: Text or HolyInt keys, in insertion order.

    A distinct class so a Diptych is never mistaken for an icon or a module namespace
    (both plain dicts), and so its keys never act as attributes.
    """

    KEY_TYPES = ("Text", "HolyInt")

    def __repr__(self) -> str:
        return logos_repr(self)

    __str__ = __repr__


class TypeCanon:
    NUMERIC = {"HolyInt", "Int", "HolyFloat", "Float", "Double"}
    TEXT = {"Text", "String"}
    BOOL = {"Bool", "Verily", "Nay"}
    LIST = {"Procession"}
    MAP = {"Diptych"}
    VOID = {"Void", "None"}
    KNOWN_DECL = NUMERIC | TEXT | BOOL | LIST | MAP | VOID | {"Mystery", "Module"}

    @classmethod
    def get_type_of_value(cls, value: Any) -> str:
        if isinstance(value, bool):
            return "Bool"
        if isinstance(value, int):
            return "HolyInt"
        if isinstance(value, float):
            return "HolyFloat"
        if isinstance(value, str):
            return "Text"
        if isinstance(value, list):
            return "Procession"
        if isinstance(value, Diptych):
            return "Diptych"
        if value is None:
            return "Void"
        if isinstance(value, dict) and "__icon__" in value:
            return str(value["__icon__"])
        return "Mystery"

    @classmethod
    def are_compatible(cls, declared: str, actual: str) -> bool:
        if declared == "Mystery":
            return True
        if actual == "Mystery":
            return False
        if declared == actual:
            return True
        if declared in ("HolyFloat", "Float", "Double") and actual in (
            "HolyInt",
            "Int",
        ):
            return True
        if declared in cls.TEXT and actual in cls.TEXT:
            return True
        if declared in cls.BOOL and actual in cls.BOOL:
            return True
        if declared in cls.NUMERIC and actual in cls.NUMERIC:
            if declared in ("HolyInt", "Int") and actual in (
                "HolyFloat",
                "Float",
                "Double",
            ):
                return False
            return True
        return False

    @classmethod
    def values_equal(
        cls, left: Any, right: Any, _assumed: Optional[Set[Tuple[int, int]]] = None
    ) -> bool:
        """Language-level ``is``: defined for all operands, but never equates Bool with numbers.

        Python's ``bool`` subclasses ``int`` (``True == 1``), so plain ``==`` would make
        ``1 is Verily`` true. Aggregates compare element-wise with the same rule. Cyclic
        aggregates terminate: a pair of containers already being compared is assumed equal
        (any real difference is still found elsewhere in the walk).
        """
        left_is_bool = isinstance(left, bool)
        right_is_bool = isinstance(right, bool)
        if left_is_bool or right_is_bool:
            return left_is_bool and right_is_bool and left is right
        if isinstance(left, Diptych) != isinstance(right, Diptych):
            return False
        both_lists = isinstance(left, list) and isinstance(right, list)
        both_dicts = isinstance(left, dict) and isinstance(right, dict)
        if not (both_lists or both_dicts):
            if isinstance(left, (list, dict)) or isinstance(right, (list, dict)):
                return False
            return bool(left == right)
        if left is right:
            return True
        assumed = _assumed if _assumed is not None else set()
        pair = (id(left), id(right))
        if pair in assumed:
            return True
        assumed.add(pair)
        if both_lists:
            return len(left) == len(right) and all(
                cls.values_equal(a, b, assumed) for a, b in zip(left, right)
            )
        return left.keys() == right.keys() and all(
            cls.values_equal(left[k], right[k], assumed) for k in left
        )

    @classmethod
    def resolve_binary_op(cls, op: str, left_t: str, right_t: str) -> Optional[str]:
        if op in ("add", "sub", "mul", "div", "mod", "+", "-", "*", "/", "%"):
            if left_t in cls.TEXT and right_t in cls.TEXT and op in ("add", "+"):
                return "Text"
            if left_t in cls.LIST and right_t in cls.LIST and op in ("add", "+"):
                return "Procession"
            if left_t in cls.NUMERIC and right_t in cls.NUMERIC:
                if op in ("div", "/"):
                    return "HolyFloat"
                if op in ("mod", "%"):
                    if left_t in ("HolyInt", "Int") and right_t in ("HolyInt", "Int"):
                        return "HolyInt"
                    return None
                if "HolyFloat" in (left_t, right_t) or "Float" in (left_t, right_t) or "Double" in (left_t, right_t):
                    return "HolyFloat"
                return "HolyInt"
            return None

        if op in ("lt", "gt", "le", "ge", "eq", "ne", "<", ">", "<=", ">=", "is", "is not"):
            if op in ("lt", "gt", "le", "ge", "<", ">", "<=", ">="):
                if left_t in cls.NUMERIC and right_t in cls.NUMERIC:
                    return "Bool"
                return None
            return "Bool"

        return None


# Declared types whose values always have exactly this host type, so `type(value) is …`
# settles the common case of a type check. A miss proves nothing (a HolyFloat may hold an
# int): the full check in TypeCanon decides.
EXACT_HOST_TYPES: Dict[str, type] = {
    "HolyInt": int,
    "Int": int,
    "HolyFloat": float,
    "Float": float,
    "Double": float,
    "Text": str,
    "String": str,
    "Bool": bool,
    "Procession": list,
    "Diptych": Diptych,
}
