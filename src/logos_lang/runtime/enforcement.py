"""Declared types: where they are kept, and the checks that keep them."""

from typing import Any, Dict, Optional

from ..exceptions import LogosError
from ..lexicon import counsel_for_mismatch, counsel_for_type, did_you_mean
from ..types import EXACT_HOST_TYPES, TypeCanon, brief_text
from .state import RuntimeState


class TypeEnforcement(RuntimeState):
    def _declare_type(self, name: str, type_name: str) -> None:
        target = self._type_stack[-1] if self._type_stack else self._global_types
        existing = target.get(name)
        if existing and existing != type_name:
            raise LogosError(
                f"Canon Error: '{name}' was already declared as {existing}, cannot redeclare as {type_name}."
            )
        target[name] = type_name

    def _lookup_declared_type(self, name: str) -> Optional[str]:
        for frame in reversed(self._type_stack):
            if name in frame:
                return frame[name] or None  # _UNTYPED marks an untyped shadow
        return self._global_types.get(name)

    def _enforce_declared_type(self, name: str, value: Any) -> None:
        declared = self._lookup_declared_type(name)
        if declared:
            if not self._type_stack and self._elided_declared_types.get(name) == declared:
                return
            self._enforce_value_type(value, declared, context=name)

    def _enforce_binding_type(self, name: str, value: Any) -> None:
        """Type check for bindings the static analyzer does not model (imports, mystery
        definitions): never elided, so elision facts about ``name`` stay sound."""
        declared = self._lookup_declared_type(name)
        if declared:
            self._enforce_value_type(value, declared, context=name)

    def _enforce_icon_field_type(
        self, container: Dict[str, Any], field_name: str, value: Any
    ) -> None:
        icon_name = container.get("__icon__")
        if not icon_name:
            return
        schema = self._icons.get(str(icon_name)) or self._foreign_icons.get(str(icon_name))
        if schema is None:
            return
        field_type = schema.get(field_name)
        if field_type is None:
            raise LogosError(
                f"Canon Error: Icon '{icon_name}' has no field '{field_name}' (closed record).",
                hint=did_you_mean(field_name, schema),
            )
        self._enforce_value_type(value, field_type, context=f"{icon_name}.{field_name}")

    def _enforce_value_type(self, value: Any, type_name: str, context: str) -> None:
        if EXACT_HOST_TYPES.get(type_name) is type(value):
            return
        if (
            type_name not in TypeCanon.KNOWN_DECL
            and type_name not in self._icons
            and type_name not in self._foreign_icons
        ):
            raise LogosError(
                f"Canon Error: Unknown type '{type_name}' for '{context}'.",
                hint=counsel_for_type(type_name, [*self._icons, *self._foreign_icons]),
            )

        actual_type = TypeCanon.get_type_of_value(value)
        if not TypeCanon.are_compatible(type_name, actual_type):
            raise LogosError(
                f"Canon Error: Type mismatch for '{context}': expected {type_name}, got {actual_type} ({brief_text(value)}).",
                hint=counsel_for_mismatch(type_name, actual_type),
            )
