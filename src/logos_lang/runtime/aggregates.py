"""Processions, Diptychs, icons and module namespaces: building, reading, amending."""

from typing import Any, Dict, List, Optional

from ..exceptions import LogosError
from ..lexicon import counsel_for_type, did_you_mean, is_icon_name
from ..models import ForeignFunction, ModuleFunction, UserFunction
from ..modules import Module
from ..scope import ScopeManager
from ..types import Diptych, TypeCanon, logos_repr
from .enforcement import TypeEnforcement
from .state import RuntimeState


class Aggregates(TypeEnforcement):
    @staticmethod
    def _litany_items(value: Any) -> List[Any]:
        """Items a litany walks (shared by both engines): a Procession's elements, a
        Text's characters, or a Diptych's keys, as a snapshot."""
        if isinstance(value, (list, str)):
            return list(value)
        if isinstance(value, Diptych):
            return list(value.keys())
        actual = TypeCanon.get_type_of_value(value)
        raise LogosError(
            f"Canon Error: litany walks a Procession, Text or Diptych, got {actual}."
        )

    def diptych(self, tree: Any) -> Diptych:
        result = Diptych()
        for pair in tree.children:
            key = self._new_diptych_key(result, self.visit(pair.children[0]))
            result[key] = self.visit(pair.children[1])
        return result

    def _build_diptych(self, flat: List[Any]) -> Diptych:
        """VM helper: ``[k1, v1, k2, v2, …]`` → Diptych with the same checks."""
        result = Diptych()
        for i in range(0, len(flat), 2):
            key = self._new_diptych_key(result, flat[i])
            result[key] = flat[i + 1]
        return result

    def _new_diptych_key(self, entries: Diptych, key: Any) -> Any:
        """Validate a key of a ``diptych`` literal, which may not repeat an earlier one."""
        key = self._diptych_key(key)
        if key in entries:
            raise LogosError(f"Canon Error: Duplicate Diptych key {logos_repr(key)}.")
        return key

    @staticmethod
    def _diptych_key(key: Any) -> Any:
        if isinstance(key, bool) or not isinstance(key, (str, int)):
            actual = TypeCanon.get_type_of_value(key)
            raise LogosError(f"Canon Error: Diptych keys are Text or HolyInt, got {actual}.")
        return key

    def icon_def(self, tree: Any) -> None:
        name = str(tree.children[0])
        if not is_icon_name(name):
            raise LogosError(f"Canon Error: Icon name '{name}' must be Capitalized.")
        if name in TypeCanon.KNOWN_DECL:
            # `icon Module {}` / `icon HolyInt {}` would let `write` forge built-in values.
            raise LogosError(
                f"Canon Error: '{name}' is a built-in type and cannot be declared as an icon."
            )
        fields: Dict[str, str] = {}
        for decl in tree.children[1:]:
            if getattr(decl, "data", None) == "field_decl":
                field_name = str(decl.children[0])
                if field_name.startswith("_"):
                    # Underscore names are runtime-reserved (the `__icon__` nominal tag).
                    raise LogosError(
                        f"Canon Error: Icon field '{field_name}' in '{name}' is reserved; "
                        "field names may not start with '_'."
                    )
                fields[field_name] = str(decl.children[1])
        self._icons[name] = fields

    def write_icon(self, tree: Any) -> Dict[str, Any]:
        name = str(tree.children[0])
        schema = self._icon_schema(name)
        assigns = self.visit(tree.children[1]) if len(tree.children) > 1 else []
        return self._construct_icon(name, schema, dict(assigns))

    def _icon_schema(self, name: str) -> Dict[str, str]:
        # Only declared icons can be written. Built-in type names (`write HolyInt {…}`,
        # `write Module {}`) used to pass here unchecked and forge values of those types.
        if name not in self._icons:
            if name in TypeCanon.KNOWN_DECL:
                raise LogosError(
                    f"Canon Error: '{name}' is a built-in type, not an icon; it cannot be written."
                )
            raise LogosError(
                f"Canon Error: Unknown icon type '{name}'.",
                hint=counsel_for_type(name, self._icons),
            )
        return self._icons[name]

    def _construct_icon(
        self, name: str, schema: Dict[str, str], values: Dict[str, Any]
    ) -> Dict[str, Any]:
        obj = {"__icon__": name}
        # An empty schema (`icon Empty {} amen`) is still a closed record.
        for field_name, field_type in schema.items():
            if field_name not in values:
                raise LogosError(
                    f"Canon Error: Missing field '{field_name}' when constructing icon '{name}'."
                )
            self._enforce_value_type(
                values[field_name], field_type, context=f"{name}.{field_name}"
            )
        for provided_field in values:
            if provided_field not in schema:
                raise LogosError(
                    f"Canon Error: Undeclared field '{provided_field}' in write {name}.",
                    hint=did_you_mean(provided_field, schema),
                )
        obj.update(values)
        return obj

    def assign_list(self, tree: Any) -> List[tuple[str, Any]]:
        return [self.visit(c) for c in tree.children]

    def assign(self, tree: Any) -> tuple[str, Any]:
        return (str(tree.children[0]), self.visit(tree.children[1]))

    def _perform_mutation(self, node: Any, value: Any) -> None:
        rule = getattr(node, "data", None)
        if rule == "mut_var":
            name = str(node.children[0])
            self._enforce_declared_type(name, value)
            self.scope.mutate(name, value)
        elif rule == "mut_attr":
            container = self._evaluate_mutable_target(node.children[0])
            self._mutate_attr(container, str(node.children[1]), value)
        elif rule == "mut_item":
            container = self._evaluate_mutable_target(node.children[0])
            self._mutate_item(container, self.visit(node.children[1]), value)
        else:
            raise LogosError("Schism: Invalid mutation target.")

    def _mutate_attr(self, container: Any, name: str, value: Any) -> None:
        # Only Logos aggregates (icons, module aliases) are mutable; host objects never
        # are, and underscore names (e.g. the `__icon__` nominal tag) are reserved.
        if not isinstance(container, dict) or name.startswith("_"):
            raise LogosError("Anathema: Attribute mutation forbidden on this spirit.")
        if isinstance(container, Diptych):
            raise LogosError(
                f"Anathema: Diptych entries are set with [\"{name}\"], not .{name}."
            )
        if container.get("__icon__") == "Module" and name not in container:
            # A tradition's namespace is closed: adding a name (e.g. `measure`) would be
            # synced into the module's globals and shadow its builtins for every user.
            raise LogosError(
                f"Canon Error: Tradition has no export '{name}'; its namespace is closed.",
                hint=did_you_mean(name, container),
            )
        self._enforce_icon_field_type(container, name, value)
        module = self._module_of(container)
        if module is None:
            container[name] = value
            return
        declared = module.types.get(name)
        if declared and module.interpreter is not None:
            # The write reaches the module's global, so it must honour that global's type.
            module.interpreter._enforce_value_type(value, declared, context=name)
        module.assign(name, value)

    def _mutate_item(self, container: Any, idx: Any, value: Any) -> None:
        if isinstance(container, Diptych):
            container[self._diptych_key(idx)] = value
            return
        if isinstance(container, list):
            position = self._sequence_index(container, idx)
            try:
                container[position] = value
            except IndexError as e:
                raise LogosError(f"Anathema: Invalid mutation access: {e}")
            return
        if isinstance(container, str):
            raise LogosError(
                "Anathema: Text is immutable; build a new Text instead of amending an index."
            )
        # Icons and module namespaces are plain dicts too, but `[]` would bypass the
        # `_` guard, field types, closed records and module global types of `.name`.
        raise LogosError(self._not_indexable_message(container, "amended"))

    def _module_of(self, container: Dict[str, Any]) -> Optional[Module]:
        """The loaded tradition whose namespace ``container`` is, if it is one."""
        if container.get("__icon__") != "Module":
            return None
        for module in self.module_manager._modules.values():
            if module.exports is container:
                return module
        return None

    def _evaluate_mutable_target(self, node: Any) -> Any:
        rule = getattr(node, "data", None)
        if rule == "mut_var":
            return self.scope.get(str(node.children[0]))
        if rule == "mut_attr":
            obj = self._evaluate_mutable_target(node.children[0])
            return self._read_attr(obj, str(node.children[1]))
        if rule == "mut_item":
            obj = self._evaluate_mutable_target(node.children[0])
            return self._read_item(obj, self.visit(node.children[1]))
        return self.visit(node)

    def get_attr(self, tree: Any) -> Any:
        return self._read_attr(self.visit(tree.children[0]), str(tree.children[1]))

    @staticmethod
    def _read_attr(obj: Any, name: str) -> Any:
        """Guarded attribute read shared by expression access and mutation targets."""
        # Function values are opaque: their captured frames, owner and body are runtime
        # internals that Logos code must not read or (through the result) mutate.
        if isinstance(
            obj, (UserFunction, ModuleFunction, ForeignFunction, ScopeManager, RuntimeState)
        ) or name.startswith("_"):
            raise LogosError("Anathema: Attribute access forbidden on this spirit.")
        if isinstance(obj, Diptych):
            raise LogosError(
                f"Anathema: Diptych entries are read with [\"{name}\"], not .{name}."
            )
        if isinstance(obj, dict):
            if "__icon__" in obj and name not in obj:
                raise LogosError(
                    f"Canon Error: Icon '{obj['__icon__']}' has no attribute '{name}'.",
                    hint=did_you_mean(name, obj),
                )
            return obj.get(name)
        # Host values (Text, Procession, numbers, builtins) have no Logos attributes; reading
        # Python attributes off them leaked host internals such as bound methods.
        actual = TypeCanon.get_type_of_value(obj)
        raise LogosError(f"Anathema: {actual} has no attribute '{name}'.")

    def get_item(self, tree: Any) -> Any:
        return self._read_item(self.visit(tree.children[0]), self.visit(tree.children[1]))

    def _read_item(self, obj: Any, idx: Any) -> Any:
        """``obj[idx]`` for reads and for the containers of nested mutation targets."""
        if isinstance(obj, Diptych):
            key = self._diptych_key(idx)
            if key not in obj:
                raise LogosError(f"Anathema: Diptych has no key {logos_repr(key)}.")
            return obj[key]
        if isinstance(obj, (list, str)):
            position = self._sequence_index(obj, idx)
            try:
                return obj[position]
            except IndexError:
                raise LogosError(f"Anathema: Index {position} out of bounds.")
        raise LogosError(self._not_indexable_message(obj, "indexed"))

    @staticmethod
    def _sequence_index(container: Any, idx: Any) -> int:
        """A Procession/Text index must be a HolyInt: ``xs[Verily]`` (``int(True) == 1``)
        and ``xs[1.9]`` used to coerce silently, and ``xs["a"]`` raised a host error."""
        if isinstance(idx, bool) or not isinstance(idx, int):
            container_type = TypeCanon.get_type_of_value(container)
            actual = TypeCanon.get_type_of_value(idx)
            raise LogosError(
                f"Canon Error: {container_type} index must be HolyInt, got {actual}."
            )
        return idx

    @staticmethod
    def _not_indexable_message(obj: Any, verb: str) -> str:
        actual = TypeCanon.get_type_of_value(obj)
        hint = " (use .name for icon fields and tradition exports)" if isinstance(obj, dict) else ""
        return (
            f"Anathema: {actual} cannot be {verb} with []; only a Procession, Text "
            f"or Diptych can{hint}."
        )

    def procession(self, tree: Any) -> List[Any]:
        return [self.visit(c) for c in tree.children]
