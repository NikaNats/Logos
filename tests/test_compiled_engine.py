"""The `compiled` engine must be indistinguishable from the AST visitor, except in speed."""

from __future__ import annotations

import io
import os
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import logos_lang
from logos_lang.closures import ClosureCompiler
from tests.canon_runner import FIXTURES, ROOT

PARSER = logos_lang.create_parser()

# Excluded from the corpus: reads the clock, writes files, loads host libraries, or runs
# for seconds. `programs/main.lg` and the smoke test print timings.
SKIPPED = (
    "programs/main.lg", "smoke_test",
    "ffi", "foreign", "stress", "kairos", "genesis", "sys_read_write", "scriptorium",
)


def observe(source: str, engine: str, path: Path | None = None) -> tuple[object, ...]:
    """Everything a program shows the outside world: output, error text and error location."""
    interp = logos_lang.LogosInterpreter(
        base_path=str(ROOT),
        execution_engine=engine,
        security=logos_lang.SecurityContext.strict(),
    )
    interp.io = logos_lang.ConsoleIO()
    if path is not None:
        interp._current_file = str(path)
    out = io.StringIO()
    failure: tuple[object, ...] = ()
    with interp, redirect_stdout(out), redirect_stderr(io.StringIO()):
        try:
            interp.visit(PARSER.parse(source))
            main = interp.scope.globals.get("main")
            if isinstance(main, logos_lang.UserFunction):
                interp._invoke_user_function(main, [])
        except logos_lang.LogosError as exc:
            failure = (type(exc), str(exc), exc.line, exc.column, exc.source_file)
        except logos_lang.LogosExit as exc:
            failure = (type(exc), exc.code)
    assert interp.scope.stack == [] and interp._type_stack == [], "frames leaked"
    assert interp._last_execution_backend == engine
    return (out.getvalue(), *failure)


class EngineParityTests(unittest.TestCase):
    def assert_parity(self, source: str, path: Path | None = None) -> tuple[object, ...]:
        expected = observe(source, "visitor", path)
        self.assertEqual(observe(source, "compiled", path), expected, source)
        return expected

    def test_compiled_is_the_default_engine(self) -> None:
        with mock.patch.dict("os.environ"):
            os.environ.pop("LOGOS_EXECUTION_ENGINE", None)
            self.assertEqual(logos_lang.LogosInterpreter().execution_engine, "compiled")

    def test_every_fixture_and_example_behaves_the_same(self) -> None:
        ran = 0
        for folder in (FIXTURES, ROOT / "examples", ROOT / "programs"):
            for path in sorted(folder.rglob("*.lg")):
                if any(word in path.relative_to(ROOT).as_posix() for word in SKIPPED):
                    continue
                source = path.read_text(encoding="utf-8")
                try:
                    PARSER.parse(source)
                except Exception:
                    continue  # syntax-error fixtures never reach an engine
                with self.subTest(path=path.name), mock.patch.dict(
                    "os.environ", {"LOGOS_MAX_RECURSION": "50"}
                ), mock.patch("builtins.input", return_value="7"):
                    self.assert_parity(source, path)
                ran += 1
        self.assertGreater(ran, 30)

    def test_errors_have_the_same_text_and_location(self) -> None:
        prelude = (
            "icon Monk { name: Text; age: HolyInt; } amen\n"
            "mystery typed(n: HolyInt) -> Text { offer n; } amen\n"
            'inscribe m = write Monk { name = "A", age = 1 };\n'
            "inscribe xs = [1, 2];\ninscribe d = diptych {};\ninscribe g: HolyInt = 1;\n"
        )
        failing = (
            "proclaim missing;",
            "amend missing = 1;",
            'proclaim 1 +\n "a";',
            "proclaim 1 / 0;",
            "proclaim 5 % 0;",
            "proclaim 5.0 % 2.0;",
            "proclaim Verily + 1;",
            "proclaim Verily < Nay;",
            '"a" < "b";',
            "proclaim -Verily;",
            "proclaim not 1;",
            "proclaim Verily and 1;",
            "proclaim 0 or Verily;",
            "discern (1) { silence; } amen",
            "chant g { silence; } amen",
            "litany x in 5 { silence; } amen",
            "xs[9];",
            "xs[Verily];",
            "xs[1.0];",
            "g[0];",
            'd["k"];',
            "amend xs[9] = 1;",
            "amend xs[Verily] = 1;",
            "amend d[1.5] = 1;",
            "amend m.age = Nay;",
            "amend m.nope = 1;",
            "amend m.__icon__ = 1;",
            "m.nope;",
            "m.__icon__;",
            "xs.append;",
            "xs.append(1);",
            "m.name();",
            "m.name;\n g();",
            "g(1)(2);",
            '"a"(1);',
            "typed(1);",
            'typed("x");',
            "typed();",
            "mystery t() { offer typed(1); } amen t();",
            'write Monk { name = "A" };',
            'write Monk { name = "A", age = 1, x = 2 };',
            "write HolyInt { a = 1 };",
            "diptych { 1: 2, 1: 3 };",
            "transfigure xs into HolyInt;",
            "transfigure 1 into Nothing;",
            "amend g = 1.5;",
            "discern (Verily) { amend g = Nay; } amen",
            "inscribe g: Text = 1;",
            "inscribe z: Nothing = 1;",
            "mystery Bad() { silence; } amen",
            "mystery g() { silence; } amen",
            "proclaim " + "9" * 400 + " / 3 * 1.0;",
            'tradition "nowhere.lg";',
            'contemplate (1) { aspect missing: silence; } amen',
        )
        for statement in failing:
            with self.subTest(statement=statement[:60]):
                result = self.assert_parity(prelude + statement)
                # Every one of these fails, and is located inside the statement.
                self.assertEqual(len(result), 6, result)
                self.assertGreaterEqual(result[3], 7)  # type: ignore[operator]

    def test_operands_written_in_place(self) -> None:
        operators = ["+", "-", "*", "/", "%", "<", ">", "<=", ">=", "is", "is not"]
        for operator in operators:
            for constant in ("2", "0", "1.5", '"a"', "Verily", "(3)"):
                for left in ("7", "2", "2.0", '"a"', "Verily", "[1]"):
                    source = f"inscribe x = {left}; proclaim x {operator} {constant};"
                    with self.subTest(source=source):
                        self.assert_parity(source)

    def test_scoping_survives_blocks_without_a_frame(self) -> None:
        programs = {
            # A bare-statement case body declares in the block around `contemplate`.
            'mystery f() { inscribe y = 0; discern (Verily) { contemplate (1) '
            "{ aspect 1: inscribe y = 5; } amen proclaim y; } amen offer y; } amen proclaim f();":
                "☩ 5\n☩ 0\n",
            "mystery f(n: HolyInt) { chant n < 3 { amend n = n + 1; } amen offer n; } amen\n"
            "proclaim f(0);": "☩ 3\n",
            # Each litany round has its own variable, which closures keep.
            "inscribe fs = [];\nlitany i in [1, 2] { append(fs, mystery () { offer i; } amen); }"
            " amen\nproclaim fs[0]() + fs[1]() * 10;": "☩ 21\n",
            # The last statement's value is the result of a mystery without `offer`.
            "mystery f() { discern (Verily) { 7; } amen } amen proclaim f();": "☩ 7\n",
            "mystery f() { chant Verily { vigil { offer 1 / 0; } confess e { offer e; } amen } amen"
            " } amen proclaim f();": "☩ Anathema: Division by zero.\n",
        }
        for source, expected in programs.items():
            with self.subTest(source=source):
                self.assertEqual(self.assert_parity(source), (expected,))

    def test_trusted_types_elide_nothing_inside_a_block(self) -> None:
        # LSP facts elide checks only where the visitor does: outside every block.
        source = "inscribe g: HolyInt = 1; discern (Verily) { amend g = Nay; } amen"
        for engine in ("visitor", "compiled"):
            interp = logos_lang.LogosInterpreter(
                execution_engine=engine, trusted_lsp_types={"g": "HolyInt"}
            )
            with self.assertRaisesRegex(logos_lang.LogosError, "Type mismatch"):
                interp.visit(PARSER.parse(source))

    def test_rules_the_compiler_does_not_know_run_on_the_visitor(self) -> None:
        source = "mystery f(n) { discern (n > 1) { offer n * 2; } amen offer 0; } amen proclaim f(4);"
        with (
            mock.patch.object(ClosureCompiler, "_c_discernment", None),
            mock.patch.object(ClosureCompiler, "_c_mul", None),
        ):
            self.assertEqual(self.assert_parity(source), ("☩ 8\n",))

    def test_a_mystery_defined_in_the_repl_is_compiled(self) -> None:
        interp = logos_lang.LogosInterpreter()
        interp.visit(logos_lang.create_parser("statement").parse("mystery f() { offer 1; } amen"))
        self.assertIsNotNone(interp.scope.get("f").code)


class ModuleGlobalsTests(unittest.TestCase):
    MODULE = (
        "inscribe x: HolyInt = 0;\n"
        "mystery bump() { amend x = x + 1; offer x; } amen\n"
        "mystery around(callback) { amend x = 10; callback(); offer x; } amen\n"
    )

    def run_with_module(self, source: str) -> list[str]:
        outputs = []
        for engine in ("compiled", "visitor"):
            with tempfile.TemporaryDirectory() as td:
                (Path(td) / "counter.lg").write_text(self.MODULE, encoding="utf-8")
                interp = logos_lang.LogosInterpreter(base_path=td, execution_engine=engine)
                out = io.StringIO()
                with redirect_stdout(out):
                    interp.visit(PARSER.parse('tradition "counter.lg" as C;\n' + source))
                outputs.append(out.getvalue().replace("☩ ", "").split())
        self.assertEqual(outputs[0], outputs[1])
        return outputs[0]

    def test_module_state_is_visible_through_the_alias_both_ways(self) -> None:
        source = "C.bump(); proclaim C.x; amend C.x = 5; proclaim C.bump(); proclaim C.x;"
        self.assertEqual(self.run_with_module(source), ["1", "6", "6"])

    def test_a_reentrant_call_does_not_undo_module_writes(self) -> None:
        # The nested call used to reload the module's globals from exports published
        # before `x = 10`, so `bump` counted from 0.
        source = "proclaim C.around(mystery () { C.bump(); } amen); proclaim C.x;"
        self.assertEqual(self.run_with_module(source), ["11", "11"])

    def test_an_alias_write_during_a_module_call_is_kept(self) -> None:
        source = "proclaim C.around(mystery () { amend C.x = 50; } amen); proclaim C.x;"
        self.assertEqual(self.run_with_module(source), ["50", "50"])


if __name__ == "__main__":  # pragma: no cover
    unittest.main(verbosity=2)
