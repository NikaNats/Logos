from typing import Any, Optional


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


def logos_repr(value: Any) -> str:
    """Render a value nested inside a Diptych the way Logos source would write it."""
    if value is True:
        return "Verily"
    if value is False:
        return "Nay"
    if isinstance(value, str):
        return '"' + value.replace("\\", "\\\\").replace('"', '\\"') + '"'
    if isinstance(value, list):
        return "[" + ", ".join(logos_repr(v) for v in value) + "]"
    return repr(value)


class Diptych(dict):  # type: ignore[type-arg]
    """The Logos map type: Text or HolyInt keys, in insertion order.

    A distinct class so a Diptych is never mistaken for an icon or a module namespace
    (both plain dicts), and so its keys never act as attributes.
    """

    KEY_TYPES = ("Text", "HolyInt")

    def __repr__(self) -> str:
        entries = ", ".join(f"{logos_repr(k)}: {logos_repr(v)}" for k, v in self.items())
        return f"diptych {{{entries}}}"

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
    def values_equal(cls, left: Any, right: Any) -> bool:
        """Language-level ``is``: defined for all operands, but never equates Bool with numbers.

        Python's ``bool`` subclasses ``int`` (``True == 1``), so plain ``==`` would make
        ``1 is Verily`` true. Aggregates compare element-wise with the same rule.
        """
        left_is_bool = isinstance(left, bool)
        right_is_bool = isinstance(right, bool)
        if left_is_bool or right_is_bool:
            return left_is_bool and right_is_bool and left is right
        if isinstance(left, list) and isinstance(right, list):
            return len(left) == len(right) and all(
                cls.values_equal(a, b) for a, b in zip(left, right)
            )
        if isinstance(left, Diptych) != isinstance(right, Diptych):
            return False
        if isinstance(left, dict) and isinstance(right, dict):
            return left.keys() == right.keys() and all(
                cls.values_equal(left[k], right[k]) for k in left
            )
        return bool(left == right)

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