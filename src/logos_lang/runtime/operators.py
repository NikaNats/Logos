"""Literals, arithmetic, comparison, logic, casts and intoned text."""

from typing import Any

from ..exceptions import LogosError
from ..grammar import expand_intonations
from ..intonation import render
from ..lexicon import OPERATOR_SYMBOLS, counsel_for_operation
from ..types import TypeCanon, brief_text, display_text, guard_length, unescape_string
from .state import RuntimeState


class Operators(RuntimeState):
    @staticmethod
    def _format_value(val: Any) -> str:
        """The one rendering behind ``proclaim``, ``intone`` and casts to Text."""
        return display_text(val)

    def number(self, tree: Any) -> int | float:
        s = str(tree.children[0])
        return float(s) if "." in s else int(s)

    def string(self, tree: Any) -> str:
        raw_val = str(tree.children[0])[1:-1]
        return unescape_string(raw_val)

    def intone(self, tree: Any) -> str:
        """A raw node, met only when a subtree from ``create_parser()`` is visited alone."""
        expand_intonations(tree, self._current_file)
        return self.intonation(tree)

    def intonation(self, tree: Any) -> str:
        return self._join_intoned([self.visit(part) for part in tree.children])

    @staticmethod
    def _join_intoned(parts: list[str]) -> str:
        guard_length(sum(map(len, parts)))
        return "".join(parts)

    def intoned(self, tree: Any) -> str:
        return self._intone_value(self.visit(tree.children[0]), str(tree.children[1]))

    def _intone_value(self, value: Any, spec: str) -> str:
        """One ``{value:spec}`` of an ``intone`` text (shared by both engines)."""
        try:
            return render(value, self._format_value(value), spec)
        except ValueError as exc:  # e.g. an int beyond Python's digit limit
            raise LogosError(f"Canon Error: Cannot intone this value: {exc}") from exc

    def verily(self, _: Any) -> bool:
        return True

    def nay(self, _: Any) -> bool:
        return False

    def _eval_binary_op(self, op: str, left_val: Any, right_val: Any) -> Any:
        left_t = TypeCanon.get_type_of_value(left_val)
        right_t = TypeCanon.get_type_of_value(right_val)
        res_type = TypeCanon.resolve_binary_op(op, left_t, right_t)
        if res_type is None:
            raise LogosError(
                f"Canon Error: Invalid operation '{OPERATOR_SYMBOLS.get(op, op)}' "
                f"between types {left_t} and {right_t}.",
                hint=counsel_for_operation(op, left_t, right_t),
            )
        try:
            return self._apply_binary_op(op, left_val, right_val)
        except OverflowError as exc:  # e.g. a huge HolyInt mixed with a HolyFloat
            raise LogosError(f"Anathema: Numeric overflow in '{op}': {exc}.") from exc

    @staticmethod
    def _apply_binary_op(op: str, left_val: Any, right_val: Any) -> Any:
        if op in ("add", "+"):
            if isinstance(left_val, (str, list)):
                guard_length(len(left_val) + len(right_val))
            return left_val + right_val
        if op in ("sub", "-"):
            return left_val - right_val
        if op in ("mul", "*"):
            return left_val * right_val
        if op in ("div", "/"):
            if right_val == 0:
                raise LogosError("Anathema: Division by zero.")
            return left_val / right_val
        if op in ("mod", "%"):
            if right_val == 0:
                raise LogosError("Anathema: Division by zero in modulo.")
            return left_val % right_val
        if op in ("lt", "<"):
            return bool(left_val < right_val)
        if op in ("gt", ">"):
            return bool(left_val > right_val)
        if op in ("le", "<="):
            return bool(left_val <= right_val)
        if op in ("ge", ">="):
            return bool(left_val >= right_val)
        raise LogosError(f"Schism: Unknown binary operator '{op}'.")

    def add(self, t: Any) -> Any:
        return self._eval_binary_op("add", self.visit(t.children[0]), self.visit(t.children[1]))

    def sub(self, t: Any) -> Any:
        return self._eval_binary_op("sub", self.visit(t.children[0]), self.visit(t.children[1]))

    def mul(self, t: Any) -> Any:
        return self._eval_binary_op("mul", self.visit(t.children[0]), self.visit(t.children[1]))

    def div(self, t: Any) -> Any:
        return self._eval_binary_op("div", self.visit(t.children[0]), self.visit(t.children[1]))

    def mod(self, t: Any) -> Any:
        return self._eval_binary_op("mod", self.visit(t.children[0]), self.visit(t.children[1]))

    def lt(self, t: Any) -> Any:
        return self._eval_binary_op("lt", self.visit(t.children[0]), self.visit(t.children[1]))

    def gt(self, t: Any) -> Any:
        return self._eval_binary_op("gt", self.visit(t.children[0]), self.visit(t.children[1]))

    def le(self, t: Any) -> Any:
        return self._eval_binary_op("le", self.visit(t.children[0]), self.visit(t.children[1]))

    def ge(self, t: Any) -> Any:
        return self._eval_binary_op("ge", self.visit(t.children[0]), self.visit(t.children[1]))

    def neg(self, t: Any) -> Any:
        return self._negate(self.visit(t.children[0]))

    @staticmethod
    def _negate(val: Any) -> Any:
        val_t = TypeCanon.get_type_of_value(val)
        if val_t not in TypeCanon.NUMERIC:
            raise LogosError(f"Canon Error: Unary '-' expects numeric type, got {val_t}.")
        return -val

    def _require_bool(self, value: Any, operator: str) -> bool:
        if not isinstance(value, bool):
            actual = TypeCanon.get_type_of_value(value)
            raise LogosError(
                f"Canon Error: '{operator}' expects Bool operands, got {actual} ({brief_text(value)})."
            )
        return value

    def and_op(self, t: Any) -> bool:
        if not self._require_bool(self.visit(t.children[0]), "and"):
            return False
        return self._require_bool(self.visit(t.children[1]), "and")

    def or_op(self, t: Any) -> bool:
        if self._require_bool(self.visit(t.children[0]), "or"):
            return True
        return self._require_bool(self.visit(t.children[1]), "or")

    def not_op(self, t: Any) -> bool:
        return not self._require_bool(self.visit(t.children[0]), "not")

    def eq(self, t: Any) -> bool:
        return TypeCanon.values_equal(self.visit(t.children[0]), self.visit(t.children[1]))

    def ne(self, t: Any) -> bool:
        return not TypeCanon.values_equal(self.visit(t.children[0]), self.visit(t.children[1]))

    def transfigure(self, tree: Any) -> Any:
        val = self.visit(tree.children[0])
        target = str(tree.children[1])
        return self._cast_value(val, target)

    def _cast_value(self, val: Any, target: str) -> Any:
        if target in ("HolyInt", "Int"):
            try:
                return int(val)
            except (ValueError, TypeError, OverflowError) as exc:
                raise LogosError(
                    f"Canon Error: Cannot transfigure {brief_text(val)} into {target}."
                ) from exc
        if target in ("HolyFloat", "Float", "Double"):
            try:
                return float(val)
            except (ValueError, TypeError, OverflowError) as exc:
                raise LogosError(
                    f"Canon Error: Cannot transfigure {brief_text(val)} into {target}."
                ) from exc
        if target in ("Text", "String"):
            try:
                return display_text(val)
            except ValueError as exc:  # e.g. an int beyond Python's digit limit
                raise LogosError(f"Canon Error: Cannot transfigure value into {target}: {exc}") from exc
        if target in ("Bool", "Verily", "Nay"):
            return bool(val)
        raise LogosError(f"Canon Error: Unknown transfigure target type '{target}'.")
