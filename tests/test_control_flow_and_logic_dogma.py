"""Dogmas for logical operators, `otherwise discern` chains, alias calls and syntax errors."""

from __future__ import annotations

import io
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import logos_lang
from logos_lang.bytecode import OpCode

PARSER = logos_lang.create_parser()

# Programs here are fully lowered, so vm-strict proves the VM runs them without fallback.
LOWERED_ENGINES = ("compiled", "visitor", "vm-strict")
# Alias calls go through attribute access, which only the visitor executes.
ALL_ENGINES = ("compiled", "visitor", "vm-hybrid")


def _run(source: str, engine: str, base_path: str | None = None) -> list[str]:
    interp = logos_lang.LogosInterpreter(execution_engine=engine)
    if base_path is not None:
        interp.base_path = base_path
        interp.stdlib.base_path = base_path
        interp._current_file = str(Path(base_path) / "main.lg")
    buf = io.StringIO()
    with redirect_stdout(buf):
        interp.visit(PARSER.parse(source))
    return [line.strip() for line in buf.getvalue().splitlines() if line.strip()]


class LogicalOperatorDogmaTests(unittest.TestCase):
    def test_truth_tables(self) -> None:
        source = (
            "proclaim Verily and Verily; proclaim Verily and Nay;\n"
            "proclaim Nay or Verily; proclaim Nay or Nay;\n"
            "proclaim not Nay; proclaim not Verily;\n"
        )
        expected = ["☩ Verily", "☩ Nay", "☩ Verily", "☩ Nay", "☩ Verily", "☩ Nay"]
        for engine in LOWERED_ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), expected)

    def test_precedence_not_over_equality_and_over_or(self) -> None:
        # not (1 is 2) and Nay or Verily  ==  ((not (1 is 2)) and Nay) or Verily
        source = (
            "proclaim not 1 is 2;\n"
            "proclaim Nay and Nay or Verily;\n"
            "proclaim Verily or Nay and Nay;\n"
            "proclaim 1 < 2 and 3 is 3;\n"
        )
        for engine in LOWERED_ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(
                    _run(source, engine), ["☩ Verily", "☩ Verily", "☩ Verily", "☩ Verily"]
                )

    def test_short_circuit_skips_right_operand(self) -> None:
        # The right operands would fail (division by zero / unknown name) if evaluated.
        source = (
            "proclaim Nay and (1 / 0 is 1);\n"
            "proclaim Verily or never_declared;\n"
        )
        for engine in LOWERED_ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), ["☩ Nay", "☩ Verily"])

    def test_non_bool_operands_are_rejected(self) -> None:
        cases = {
            "proclaim 1 and Verily;": "'and' expects Bool operands, got HolyInt",
            "proclaim Nay or \"x\";": "'or' expects Bool operands, got Text",
            "proclaim not 0;": "'not' expects Bool operands, got HolyInt",
        }
        for source, fragment in cases.items():
            for engine in LOWERED_ENGINES:
                with self.subTest(source=source, engine=engine):
                    with self.assertRaises(logos_lang.LogosError) as ctx:
                        _run(source, engine)
                    self.assertIn(fragment, str(ctx.exception))

    def test_logic_is_lowered_to_bytecode(self) -> None:
        program = logos_lang.LogosInterpreter().compile_bytecode(
            PARSER.parse("proclaim not (Verily and Nay);")
        )
        opcodes = {instruction.opcode for instruction in program.instructions}
        self.assertTrue({OpCode.NOT, OpCode.ASSERT_BOOL} <= opcodes)

    def test_static_analysis_types_logic_as_bool(self) -> None:
        plan = logos_lang.StaticTypeAnalyzer().analyze(
            PARSER.parse("inscribe ok: Bool = Verily and not Nay;")
        )
        self.assertEqual(plan.bindings, {"ok": "Bool"})


class DiscernChainDogmaTests(unittest.TestCase):
    FIZZ = (
        "mystery label(n) {{\n"
        "    discern (n % 15 is 0) {{ offer \"FizzBuzz\"; }}\n"
        "    otherwise discern (n % 3 is 0) {{ offer \"Fizz\"; }}\n"
        "    otherwise discern (n % 5 is 0) {{ offer \"Buzz\"; }}\n"
        "    otherwise {{ offer n; }} amen\n"
        "}} amen\n"
        "{calls}"
    )

    def test_else_if_chain_picks_first_true_branch(self) -> None:
        calls = "".join(f"proclaim label({n});\n" for n in (15, 9, 10, 7))
        for engine in ALL_ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(
                    _run(self.FIZZ.format(calls=calls), engine),
                    ["☩ FizzBuzz", "☩ Fizz", "☩ Buzz", "☩ 7"],
                )

    def test_chain_without_final_otherwise(self) -> None:
        source = (
            "inscribe x = 2;\n"
            "discern (x is 1) { proclaim \"one\"; }\n"
            "otherwise discern (x is 2) { proclaim \"two\"; } amen\n"
            "discern (x is 3) { proclaim \"three\"; } otherwise discern (x is 4) {\n"
            "    proclaim \"four\"; } amen\n"
            "proclaim \"end\";\n"
        )
        for engine in LOWERED_ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), ["☩ two", "☩ end"])

    def test_otherwise_is_optional(self) -> None:
        source = (
            "discern (Verily) { proclaim \"yes\"; } amen\n"
            "discern (Nay) { proclaim \"never\"; } amen\n"
        )
        for engine in LOWERED_ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), ["☩ yes"])

    def test_chained_conditions_must_be_bool(self) -> None:
        source = "discern (Nay) { silence; } otherwise discern (1) { silence; } amen"
        for engine in LOWERED_ENGINES:
            with self.subTest(engine=engine):
                with self.assertRaises(logos_lang.LogosError) as ctx:
                    _run(source, engine)
                self.assertIn("expected Bool, got HolyInt", str(ctx.exception))

    def test_classic_nested_form_still_works(self) -> None:
        source = (
            "discern (Nay) { proclaim 1; } otherwise {\n"
            "    discern (Verily) { proclaim 2; } otherwise { proclaim 3; } amen\n"
            "} amen\n"
        )
        for engine in LOWERED_ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), ["☩ 2"])


class AliasCallDogmaTests(unittest.TestCase):
    def test_bundled_book_called_through_alias(self) -> None:
        source = (
            'tradition "std:numeri" as Numeri;\n'
            "proclaim Numeri.max(3, 9);\n"
            "proclaim Numeri.power(2, 10) is 1024 and not Numeri.is_even(3);\n"
        )
        for engine in ALL_ENGINES:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), ["☩ 9", "☩ Verily"])

    def test_user_module_alias_call_and_chaining(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "monks.lg").write_text(
                "icon Monk { name: Text; } amen\n"
                "mystery make(name: Text) -> Monk { offer write Monk { name = name }; } amen\n"
                "mystery names() { offer [\"Paisios\", \"Porphyrios\"]; } amen\n",
                encoding="utf-8",
            )
            source = (
                'tradition "monks.lg" as Monks;\n'
                "proclaim Monks.make(\"Seraphim\").name;\n"
                "proclaim Monks.names()[1];\n"
            )
            for engine in ALL_ENGINES:
                with self.subTest(engine=engine):
                    self.assertEqual(
                        _run(source, engine, base_path=tmp), ["☩ Seraphim", "☩ Porphyrios"]
                    )

    def test_calling_a_non_function_member_fails_clearly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "vals.lg").write_text("inscribe answer = 42;\n", encoding="utf-8")
            source = 'tradition "vals.lg" as Vals;\nVals.answer();\n'
            with self.assertRaises(logos_lang.LogosError) as ctx:
                _run(source, "visitor", base_path=tmp)
            self.assertIn("'answer' is not callable", str(ctx.exception))

    def test_host_methods_are_never_callable(self) -> None:
        cases = {
            "inscribe xs = [1];\nxs.append(2);\n": "Procession has no callable member 'append'",
            'proclaim "{0}".format(1);\n': "Text has no callable member 'format'",
            "mystery f() { offer 1; } amen\ninscribe g = f;\ng.body.children.clear();\n": (
                "Attribute access forbidden"
            ),
        }
        for source, fragment in cases.items():
            with self.subTest(source=source):
                with self.assertRaises(logos_lang.LogosError) as ctx:
                    _run(source, "visitor")
                self.assertIn(fragment, str(ctx.exception))

    def test_icon_field_holding_a_function_is_callable(self) -> None:
        source = (
            "icon Rite { act: Mystery; } amen\n"
            "mystery bless(n) { offer n + 1; } amen\n"
            "inscribe r = write Rite { act = bless };\n"
            "proclaim r.act(41);\n"
        )
        self.assertEqual(_run(source, "visitor"), ["☩ 42"])

    def test_private_members_stay_blocked(self) -> None:
        with self.assertRaises(logos_lang.LogosError) as ctx:
            _run('tradition "std:numeri" as N;\nN.__class__();\n', "visitor")
        self.assertIn("Attribute access forbidden", str(ctx.exception))


class SyntaxErrorDogmaTests(unittest.TestCase):
    def _error(self, source: str) -> logos_lang.LogosSyntaxError:
        with self.assertRaises(logos_lang.LogosSyntaxError) as ctx:
            logos_lang.parse_source(source, source_file="prog.lg")
        return ctx.exception

    def test_missing_semicolon_names_the_line(self) -> None:
        err = self._error("inscribe a = 1\nproclaim a;\n")
        self.assertEqual((err.line, err.column), (2, 1))
        self.assertIn("missing ';' at the end of line 1", err.message)
        self.assertEqual(
            err.describe(),
            "prog.lg:2:1: Syntax Heresy: missing ';' at the end of line 1 "
            "(found 'proclaim' on line 2)",
        )

    def test_unexpected_token_lists_readable_expectations(self) -> None:
        err = self._error("proclaim (1 + ;\n")
        self.assertEqual((err.line, err.column), (1, 15))
        self.assertIn("unexpected ';'", err.message)
        self.assertIn("expected an expression", err.message)
        self.assertNotIn("Token(", err.message)

    def test_unclosed_block_reports_end_of_file(self) -> None:
        err = self._error("discern (Verily) { proclaim 1;\n")
        self.assertIn("unexpected end of file", err.message)
        self.assertIn("expected '}'", err.message)

    def test_unknown_character(self) -> None:
        err = self._error("proclaim 1 @ 2;\n")
        self.assertIn("unexpected character '@'", err.message)
        self.assertEqual((err.line, err.column), (1, 12))

    def test_syntax_error_is_a_logos_error(self) -> None:
        self.assertIsInstance(self._error("amen"), logos_lang.LogosError)

    def test_module_syntax_error_points_at_the_module(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "broken.lg").write_text("proclaim 1\n", encoding="utf-8")
            with self.assertRaises(logos_lang.LogosSyntaxError) as ctx:
                _run('tradition "broken.lg";\n', "visitor", base_path=tmp)
            self.assertTrue(str(ctx.exception.source_file).endswith("broken.lg"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
