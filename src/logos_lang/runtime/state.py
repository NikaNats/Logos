"""What a running program holds, shared by every layer of the runtime."""

from __future__ import annotations

from typing import TYPE_CHECKING, Any, Dict, List

from lark.visitors import Interpreter

from ..ffi import FFIManager
from ..interfaces import IOHandler
from ..models import SecurityContext
from ..modules import ModuleManager
from ..scope import ScopeManager
from ..stdlib import StdLib

if TYPE_CHECKING:
    from ..closures import ClosureCompiler

# Type-frame marker for a local that shadows an outer binding without declaring a type.
UNTYPED = ""


class RuntimeState(Interpreter[Any, Any]):
    base_path: str
    security: SecurityContext
    scope: ScopeManager
    ffi: FFIManager
    module_manager: ModuleManager
    stdlib: StdLib
    io: IOHandler
    execution_engine: str

    _current_file: str
    _closure_compiler: ClosureCompiler
    _builtin_snapshot: Dict[str, Any]

    _global_types: Dict[str, str]
    # One frame per scope frame, mapping a name to its declared type or UNTYPED.
    _type_stack: List[Dict[str, str]]
    _icons: Dict[str, Dict[str, str]]
    # Icon schemas of aliased traditions: used only to check icon values those modules
    # hand out (closed records), never for `write` or to shadow this program's icons.
    _foreign_icons: Dict[str, Dict[str, str]]
    _elided_declared_types: Dict[str, str]

    _recursion_depth: int
    _max_recursion: int
    _max_tail_hops: int

    def _push_block_scope(self) -> None:
        self.scope.push_frame({})
        self._type_stack.append({})

    def _pop_block_scope(self) -> None:
        self._type_stack.pop()
        self.scope.pop_frame()
