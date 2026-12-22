"""Dogmas for lexical scoping, closures, anonymous mysteries and function values."""

from __future__ import annotations

import io
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import logos_lang

PARSER = logos_lang.create_parser()

# Functions are not lowered to bytecode, so vm-hybrid runs these programs on the visitor;
# programs mixing lowered top-level code with calls still exercise the VM's CALL path.
ENGINES = ("compiled", "visitor", "vm-hybrid")


def _run(source: str, engine: str, base_path: str | None = None) -> list[str]:
    interp = logos_lang.LogosInterpreter(execution_engine=engine)
    if base_path is not None:
        interp.base_path = base_path
        interp.stdlib.base_path = base_path
        interp._current_file = str(Path(base_path) / "main.lg")
    buf = io.StringIO()
    with redirect_stdout(buf):
        interp.visit(PARSER.parse(source))
    assert interp.scope.stack == [] and interp._type_stack == [], "frames leaked"
    return [line.strip() for line in buf.getvalue().splitlines() if line.strip()]


class LexicalScopeDogmaTests(unittest.TestCase):
    def _expect(self, source: str, expected: list[str]) -> None:
        for engine in ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), expected)

    def _expect_error(self, source: str, fragment: str) -> None:
        for engine in ENGINES:
            with self.subTest(engine=engine):
                with self.assertRaises(logos_lang.LogosError) as ctx:
                    _run(source, engine)
                self.assertIn(fragment, str(ctx.exception))

    def test_callee_cannot_see_caller_locals(self) -> None:
        # Under the old dynamic scoping this printed "leaked".
        self._expect_error(
            "mystery peek() { proclaim secret; } amen\n"
            'mystery outer() { inscribe secret = "leaked"; peek(); } amen\n'
            "outer();\n",
            "Unknown spirit 'secret'",
        )

    def test_callee_cannot_amend_caller_locals(self) -> None:
        self._expect_error(
            "mystery bump() { amend n = n + 1; } amen\n"
            "mystery outer() { inscribe n = 1; bump(); offer n; } amen\n"
            "outer();\n",
            "Unknown spirit 'n'",
        )

    def test_globals_stay_visible_and_mutable(self) -> None:
        self._expect(
            "inscribe total = 0;\n"
            "mystery add(n) { amend total = total + n; } amen\n"
            "add(2); add(3);\n"
            "proclaim total;\n",
            ["☩ 5"],
        )

    def test_global_defined_after_function_is_visible(self) -> None:
        self._expect(
            "mystery greet() { offer greeting; } amen\n"
            'inscribe greeting = "peace";\n'
            "proclaim greet();\n",
            ["☩ peace"],
        )

    def test_nested_function_sees_enclosing_locals(self) -> None:
        self._expect(
            "mystery outer(x) {\n"
            "    inscribe y = 10;\n"
            "    mystery inner() { offer x + y; } amen\n"
            "    offer inner();\n"
            "} amen\n"
            "proclaim outer(5);\n",
            ["☩ 15"],
        )

    def test_nested_recursion_and_mutual_recursion(self) -> None:
        self._expect(
            "mystery parity(n) {\n"
            "    mystery is_even(k) {\n"
            "        discern (k is 0) { offer Verily; } amen\n"
            "        offer is_odd(k - 1);\n"
            "    } amen\n"
            "    mystery is_odd(k) {\n"
            "        discern (k is 0) { offer Nay; } amen\n"
            "        offer is_even(k - 1);\n"
            "    } amen\n"
            "    offer is_even(n);\n"
            "} amen\n"
            "proclaim parity(10); proclaim parity(7);\n",
            ["☩ Verily", "☩ Nay"],
        )

    def test_untyped_local_shadows_typed_outer_binding(self) -> None:
        self._expect(
            "inscribe x: HolyInt = 1;\n"
            'discern (Verily) { inscribe x = "shadow"; proclaim x; } amen\n'
            "proclaim x;\n"
            'mystery f() { inscribe x = "local"; offer x; } amen\n'
            "proclaim f();\n",
            ["☩ shadow", "☩ 1", "☩ local"],
        )

    def test_reinscribe_in_same_scope_keeps_declared_type(self) -> None:
        self._expect_error(
            'inscribe x: HolyInt = 1;\ninscribe x = "two";\n',
            "Type mismatch for 'x': expected HolyInt, got Text",
        )

    def test_parameters_shadow_outer_declared_types(self) -> None:
        self._expect(
            "inscribe x: HolyInt = 1;\n"
            "mystery outer() {\n"
            "    inscribe y: HolyInt = 2;\n"
            '    inscribe g = mystery (x, y) { amend x = "s"; amend y = "t"; offer x + y; } amen;\n'
            '    offer g("a", "b");\n'
            "} amen\n"
            "proclaim outer();\n",
            ["☩ st"],
        )

    def test_typed_parameter_is_enforced_on_amend(self) -> None:
        self._expect_error(
            'mystery f(n: HolyInt) { amend n = "text"; } amen\nf(1);\n',
            "Type mismatch for 'n': expected HolyInt, got Text",
        )

    def test_frames_restored_after_error_inside_call(self) -> None:
        self._expect(
            "inscribe x = 1;\n"
            "mystery boom() { inscribe x = 99; offer 1 / 0; } amen\n"
            "vigil { boom(); } confess e { proclaim e; } amen\n"
            "proclaim x;\n",
            ["☩ Anathema: Division by zero.", "☩ 1"],
        )


class ClosureDogmaTests(unittest.TestCase):
    def _expect(self, source: str, expected: list[str]) -> None:
        for engine in ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), expected)

    def test_counter_closures_keep_independent_state(self) -> None:
        self._expect(
            "mystery make_counter() {\n"
            "    inscribe count = 0;\n"
            "    offer mystery () -> HolyInt {\n"
            "        amend count = count + 1;\n"
            "        offer count;\n"
            "    } amen;\n"
            "} amen\n"
            "inscribe tick = make_counter();\n"
            "inscribe tock = make_counter();\n"
            "tick(); tick();\n"
            "proclaim tick(); proclaim tock();\n",
            ["☩ 3", "☩ 1"],
        )

    def test_returned_function_called_directly(self) -> None:
        self._expect(
            "mystery adder(n) { offer mystery (x) { offer x + n; } amen; } amen\n"
            "proclaim adder(10)(5);\n"
            "proclaim (mystery (a, b) { offer a * b; } amen)(6, 7);\n",
            ["☩ 15", "☩ 42"],
        )

    def test_functions_as_arguments(self) -> None:
        self._expect(
            "mystery apply_twice(f, x) { offer f(f(x)); } amen\n"
            "mystery triple(v) { offer v * 3; } amen\n"
            "proclaim apply_twice(triple, 2);\n"
            "proclaim apply_twice(mystery (v) { offer v + 1; } amen, 2);\n",
            ["☩ 18", "☩ 4"],
        )

    def test_loop_iterations_capture_their_own_block_variables(self) -> None:
        self._expect(
            "inscribe fns = [];\n"
            "inscribe i = 0;\n"
            "chant i < 3 {\n"
            "    inscribe j = i;\n"
            "    append(fns, mystery () { offer j; } amen);\n"
            "    amend i = i + 1;\n"
            "} amen\n"
            "proclaim fns[0](); proclaim fns[2]();\n",
            ["☩ 0", "☩ 2"],
        )

    def test_closure_sees_later_writes_to_captured_variable(self) -> None:
        self._expect(
            "mystery outer() {\n"
            "    inscribe word = \"first\";\n"
            "    inscribe get = mystery () { offer word; } amen;\n"
            "    amend word = \"second\";\n"
            "    offer get();\n"
            "} amen\n"
            "proclaim outer();\n",
            ["☩ second"],
        )

    def test_anonymous_mystery_types_are_enforced(self) -> None:
        source = (
            "inscribe half = mystery (n: HolyInt) -> HolyFloat { offer n / 2; } amen;\n"
            "proclaim half(3);\n"
            "half(\"x\");\n"
        )
        for engine in ENGINES:
            with self.subTest(engine=engine):
                with self.assertRaises(logos_lang.LogosError) as ctx:
                    _run(source, engine)
                self.assertIn("anonymous param 'n'", str(ctx.exception))

    def test_tail_calls_through_closures_do_not_grow_the_stack(self) -> None:
        self._expect(
            "mystery make_loop(limit) {\n"
            "    mystery loop(n) {\n"
            "        discern (n is limit) { offer \"done\"; } amen\n"
            "        offer loop(n + 1);\n"
            "    } amen\n"
            "    offer loop;\n"
            "} amen\n"
            "inscribe run = make_loop(20000);\n"
            "proclaim run(0);\n",
            ["☩ done"],
        )

    def test_function_values_print_readably(self) -> None:
        self._expect(
            "mystery adder(n) { offer mystery (x) { offer x + n; } amen; } amen\n"
            "proclaim adder; proclaim [adder(1)];\n",
            ["☩ <mystery adder>", "☩ [<mystery anonymous>]"],
        )

    def test_function_equality_is_identity(self) -> None:
        self._expect(
            "mystery make(n) { offer mystery () { offer n; } amen; } amen\n"
            "inscribe one = make(1);\n"
            "proclaim make(1) is make(2); proclaim one is one; proclaim make is make;\n",
            ["☩ Nay", "☩ Verily", "☩ Verily"],
        )

    def test_calling_a_non_function_value_fails_clearly(self) -> None:
        for engine in ENGINES:
            with self.subTest(engine=engine):
                with self.assertRaises(logos_lang.LogosError) as ctx:
                    _run("inscribe xs = [1];\nxs[0](2);\n", engine)
                self.assertIn("a HolyInt value is not callable", str(ctx.exception))

    def test_module_closure_keeps_module_globals(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "seal.lg").write_text(
                'inscribe motto = "Glory";\n'
                "mystery herald(suffix) {\n"
                "    offer mystery () { offer motto + suffix; } amen;\n"
                "} amen\n",
                encoding="utf-8",
            )
            source = (
                'tradition "seal.lg" as Seal;\n'
                'inscribe motto = "local motto";\n'
                'inscribe h = Seal.herald(" to God");\n'
                "proclaim h();\n"
            )
            for engine in ENGINES:
                with self.subTest(engine=engine):
                    self.assertEqual(_run(source, engine, base_path=tmp), ["☩ Glory to God"])

    def test_main_program_function_passed_into_module_keeps_main_globals(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "rites.lg").write_text(
                "inscribe base = -1;\n"
                "mystery apply(f, x) { offer f(x); } amen\n",
                encoding="utf-8",
            )
            source = (
                'tradition "rites.lg" as Rites;\n'
                "inscribe base = 100;\n"
                "mystery add_base(x) { offer x + base; } amen\n"
                "proclaim Rites.apply(add_base, 1);\n"
                "proclaim Rites.apply(mystery (x) { offer x * base; } amen, 2);\n"
            )
            for engine in ENGINES:
                with self.subTest(engine=engine):
                    self.assertEqual(
                        _run(source, engine, base_path=tmp), ["☩ 101", "☩ 200"]
                    )

    def test_builtins_cross_module_boundaries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "util.lg").write_text(
                "mystery apply(f, x) { offer f(x); } amen\n"
                "inscribe size = measure;\n",
                encoding="utf-8",
            )
            source = (
                'tradition "util.lg" as U;\n'
                "proclaim U.apply(measure, [1, 2]);\n"
                "inscribe s = U.size;\n"
                "proclaim s([1, 2, 3]);\n"
            )
            for engine in ENGINES:
                with self.subTest(engine=engine):
                    self.assertEqual(_run(source, engine, base_path=tmp), ["☩ 2", "☩ 3"])

    def test_callback_stored_by_module_keeps_main_globals(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "bell.lg").write_text(
                "inscribe handler = 0;\n"
                "mystery register(f) { amend handler = f; } amen\n"
                "mystery ring() { offer handler(); } amen\n",
                encoding="utf-8",
            )
            source = (
                'tradition "bell.lg" as Bell;\n'
                'inscribe greeting = "hi";\n'
                "mystery cb() { offer greeting; } amen\n"
                "Bell.register(cb);\n"
                "proclaim Bell.handler();\n"
                "proclaim Bell.ring();\n"
            )
            for engine in ENGINES:
                with self.subTest(engine=engine):
                    self.assertEqual(_run(source, engine, base_path=tmp), ["☩ hi", "☩ hi"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
