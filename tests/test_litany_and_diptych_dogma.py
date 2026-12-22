"""Dogmas for litany loops, dismiss/again, Diptych maps, Procession concatenation and
the collection/text books (std:processions, std:diptychs, std:psalms)."""

from __future__ import annotations

import io
import unittest
from contextlib import redirect_stdout

import logos_lang
from logos_lang.bytecode import OpCode

PARSER = logos_lang.create_parser()
# Fully lowered programs: vm-strict proves the VM runs them without falling back.
LOWERED_ENGINES = ("compiled", "visitor", "vm-strict")
# Programs that call mysteries or mutate items run on the visitor under vm-hybrid.
ALL_ENGINES = ("compiled", "visitor", "vm-hybrid")


def _run(source: str, engine: str) -> list[str]:
    interp = logos_lang.LogosInterpreter(execution_engine=engine)
    buf = io.StringIO()
    with redirect_stdout(buf):
        interp.visit(PARSER.parse(source))
    assert interp.scope.stack == [] and interp._type_stack == [], "frames leaked"
    return [line.strip() for line in buf.getvalue().splitlines() if line.strip()]


class _Dogma(unittest.TestCase):
    def expect(self, source: str, expected: list[str], engines=LOWERED_ENGINES) -> None:
        for engine in engines:
            with self.subTest(engine=engine):
                self.assertEqual(_run(source, engine), expected)

    def expect_error(self, source: str, fragment: str, engines=LOWERED_ENGINES) -> None:
        for engine in engines:
            with self.subTest(engine=engine):
                with self.assertRaises(logos_lang.LogosError) as ctx:
                    _run(source, engine)
                self.assertIn(fragment, str(ctx.exception))


class LitanyDogmaTests(_Dogma):
    def test_walks_processions_text_and_diptych_keys(self) -> None:
        self.expect(
            "litany n in [1, 2] { proclaim n; } amen\n"
            'litany ch in "ab" { proclaim ch; } amen\n'
            'litany k in diptych { "x": 1, "y": 2 } { proclaim k; } amen\n'
            "litany never in [] { proclaim never; } amen\n",
            ["☩ 1", "☩ 2", "☩ a", "☩ b", "☩ x", "☩ y"],
        )

    def test_loop_variable_is_scoped_to_each_iteration(self) -> None:
        self.expect_error(
            "litany n in [1] { silence; } amen\nproclaim n;\n", "Unknown spirit 'n'"
        )

    def test_loop_variable_shadows_typed_outer_binding(self) -> None:
        self.expect(
            "inscribe n: Text = \"outer\";\n"
            "litany n in [1, 2] { proclaim n + 1; } amen\n"
            "proclaim n;\n",
            ["☩ 2", "☩ 3", "☩ outer"],
        )

    def test_iterates_a_snapshot(self) -> None:
        self.expect(
            "inscribe xs = [1, 2];\n"
            "litany x in xs { append(xs, x); } amen\n"
            "proclaim xs;\n",
            ["☩ [1, 2, 1, 2]"],
            engines=ALL_ENGINES,
        )

    def test_non_iterable_is_rejected(self) -> None:
        self.expect_error(
            "litany x in 5 { silence; } amen",
            "litany walks a Procession, Text or Diptych, got HolyInt",
        )

    def test_offer_from_inside_a_litany(self) -> None:
        self.expect(
            "mystery first_even(xs) {\n"
            "    litany x in xs { discern (x % 2 is 0) { offer x; } amen } amen\n"
            "    offer -1;\n"
            "} amen\n"
            "proclaim first_even([3, 5, 8, 10]); proclaim first_even([1]);\n",
            ["☩ 8", "☩ -1"],
            engines=ALL_ENGINES,
        )


class LoopControlDogmaTests(_Dogma):
    def test_dismiss_and_again_in_litany(self) -> None:
        self.expect(
            "inscribe total = 0;\n"
            "litany n in [1, 2, 3, 4, 5, 6] {\n"
            "    discern (n is 5) { dismiss; } amen\n"
            "    discern (n % 2 is 1) { again; } amen\n"
            "    amend total = total + n;\n"
            "} amen\n"
            "proclaim total;\n",
            ["☩ 6"],
        )

    def test_dismiss_and_again_in_chant(self) -> None:
        self.expect(
            "inscribe i = 0;\n"
            "chant Verily {\n"
            "    amend i = i + 1;\n"
            "    discern (i < 3) { again; } amen\n"
            "    discern (i >= 5) { dismiss; } amen\n"
            "    proclaim i;\n"
            "} amen\n"
            "proclaim \"after\";\n",
            ["☩ 3", "☩ 4", "☩ after"],
        )

    def test_dismiss_only_leaves_the_innermost_loop(self) -> None:
        self.expect(
            "litany a in [1, 2] {\n"
            "    litany b in [10, 20, 30] {\n"
            "        discern (b is 20) { dismiss; } amen\n"
            "        proclaim a + b;\n"
            "    } amen\n"
            "} amen\n",
            ["☩ 11", "☩ 12"],
        )

    def test_dismiss_from_nested_blocks_closes_their_scopes(self) -> None:
        # The VM must pop the block scopes it jumps out of.
        self.expect(
            "inscribe x = \"global\";\n"
            "litany n in [1, 2] {\n"
            "    inscribe x = n;\n"
            "    discern (Verily) { discern (Verily) { inscribe y = 1; dismiss; } amen } amen\n"
            "} amen\n"
            "proclaim x;\n",
            ["☩ global"],
        )

    def test_dismiss_inside_vigil_is_not_a_fault(self) -> None:
        self.expect(
            "litany n in [1, 2, 3] {\n"
            "    vigil { discern (n is 2) { dismiss; } amen proclaim n; }\n"
            "    confess e { proclaim \"caught\"; } amen\n"
            "} amen\n",
            ["☩ 1"],
            engines=ALL_ENGINES,
        )

    def test_loop_control_outside_a_loop_is_a_syntax_error(self) -> None:
        cases = {
            "dismiss;": (1, 1),
            "discern (Verily) {\n    again;\n} amen": (2, 5),
            # A loop does not reach into mysteries defined inside it.
            "chant Nay { mystery f() { dismiss; } amen } amen": (1, 27),
            # Nor into the loop's own condition.
            "litany x in [1] { silence; } amen mystery g() { again; } amen": (1, 49),
        }
        for source, (line, column) in cases.items():
            with self.subTest(source=source):
                with self.assertRaises(logos_lang.LogosSyntaxError) as ctx:
                    logos_lang.parse_source(source)
                self.assertIn("outside of a chant or litany", ctx.exception.message)
                self.assertEqual((ctx.exception.line, ctx.exception.column), (line, column))
                # Trees parsed without parse_source are checked before they run.
                with self.assertRaises(logos_lang.LogosSyntaxError):
                    _run(source, "visitor")

    def test_loops_are_lowered_to_bytecode(self) -> None:
        program = logos_lang.LogosInterpreter().compile_bytecode(
            PARSER.parse(
                "litany x in [1] { discern (x is 1) { again; } amen dismiss; } amen\n"
                'proclaim diptych {"a": 1}["a"];\n'
            )
        )
        opcodes = {instruction.opcode for instruction in program.instructions}
        self.assertTrue(
            {OpCode.ITER_INIT, OpCode.ITER_NEXT, OpCode.BUILD_DIPTYCH, OpCode.GET_ITEM} <= opcodes
        )


class DiptychDogmaTests(_Dogma):
    def test_literal_read_and_print(self) -> None:
        self.expect(
            'inscribe d: Diptych = diptych { "Paisios": 1994, 7: [Verily, "x"], };\n'
            'proclaim d["Paisios"]; proclaim d[7]; proclaim d; proclaim measure(d);\n'
            "proclaim diptych { };\n",
            [
                "☩ 1994",
                '☩ [Verily, "x"]',
                '☩ diptych {"Paisios": 1994, 7: [Verily, "x"]}',
                "☩ 2",
                "☩ diptych {}",
            ],
        )

    def test_item_mutation_adds_and_replaces(self) -> None:
        self.expect(
            'inscribe d = diptych { "a": 1 };\n'
            'amend d["a"] = 2; amend d["b"] = [1];\n'
            'amend d["b"][0] = 9;\n'
            "proclaim d;\n",
            ['☩ diptych {"a": 2, "b": [9]}'],
            engines=ALL_ENGINES,
        )

    def test_errors_are_actionable(self) -> None:
        cases = {
            'inscribe d = diptych {"a": 1};\nproclaim d["b"];': 'Diptych has no key "b"',
            "inscribe d = diptych {Verily: 1};": "Diptych keys are Text or HolyInt, got Bool",
            "inscribe d = diptych {1.5: 1};": "Diptych keys are Text or HolyInt, got HolyFloat",
            'inscribe d = diptych {"a": 1, "a": 2};': 'Duplicate Diptych key "a"',
        }
        for source, fragment in cases.items():
            with self.subTest(source=source):
                self.expect_error(source, fragment)
        # Attribute access is not lowered, so this one runs on the visitor.
        self.expect_error(
            'inscribe d = diptych {"a": 1};\nproclaim d.a;',
            'read with ["a"], not .a',
            engines=ALL_ENGINES,
        )

    def test_attribute_style_access_is_never_a_backdoor(self) -> None:
        cases = {
            'inscribe d = diptych {"a": 1};\namend d.a = 2;': 'set with ["a"], not .a',
            'inscribe d = diptych {"a": 1};\nd.keys();': 'read with ["keys"], not .keys',
            'inscribe d = diptych {"__icon__": "Monk"};\nproclaim d["__icon__"];': "Monk",
        }
        for source, fragment in cases.items():
            with self.subTest(source=source):
                if fragment == "Monk":
                    # Underscore keys are ordinary data, never an icon tag.
                    self.expect(source, ["☩ Monk"], engines=ALL_ENGINES)
                else:
                    self.expect_error(source, fragment, engines=ALL_ENGINES)

    def test_diptych_is_its_own_type(self) -> None:
        self.expect(
            "icon Monk { name: Text; } amen\n"
            'inscribe m = write Monk { name = "A" };\n'
            'proclaim diptych {"name": "A"} is m;\n'
            'proclaim diptych {"a": 1} is diptych {"a": 1};\n'
            'proclaim transfigure diptych {"a": 1} into Text;\n',
            ["☩ Nay", "☩ Verily", '☩ diptych {"a": 1}'],
            engines=ALL_ENGINES,
        )
        self.expect_error(
            'inscribe d: Diptych = [1];', "expected Diptych, got Procession"
        )

    def test_static_analysis_knows_diptych_literals(self) -> None:
        plan = logos_lang.StaticTypeAnalyzer().analyze(
            PARSER.parse('inscribe d: Diptych = diptych {"a": 1};')
        )
        self.assertEqual(plan.bindings, {"d": "Diptych"})


class ProcessionConcatDogmaTests(_Dogma):
    def test_plus_builds_a_new_procession(self) -> None:
        self.expect(
            "inscribe a = [1]; inscribe b = a + [2, 3];\n"
            "proclaim b; proclaim a;\n",
            ["☩ [1, 2, 3]", "☩ [1]"],
        )
        self.expect_error("proclaim [1] + 2;", "Invalid operation 'add' between types Procession and HolyInt")


class CollectionBooksDogmaTests(_Dogma):
    PRELUDE = (
        'tradition "std:processions" as P;\n'
        'tradition "std:diptychs" as D;\n'
        'tradition "std:psalms" as Psalms;\n'
    )

    def run_books(self, body: str, expected: list[str]) -> None:
        self.expect(self.PRELUDE + body, expected, engines=ALL_ENGINES)

    def test_processions(self) -> None:
        self.run_books(
            "inscribe xs = P.span(1, 6);\n"
            "proclaim xs;\n"
            "proclaim P.map(xs, mystery (n) { offer n * n; } amen);\n"
            "proclaim P.filter(xs, mystery (n) { offer n % 2 is 1; } amen);\n"
            "proclaim P.fold(xs, 1, mystery (a, b) { offer a * b; } amen);\n"
            "proclaim P.sum(xs); proclaim P.reverse(xs); proclaim xs;\n"
            'proclaim P.sort(["Seraphim", "Ephraim"]); proclaim P.sort([3, 1.5, 2]);\n'
            "proclaim P.holds(xs, 4); proclaim P.holds(xs, 9);\n",
            [
                "☩ [1, 2, 3, 4, 5]",
                "☩ [1, 4, 9, 16, 25]",
                "☩ [1, 3, 5]",
                "☩ 120",
                "☩ 15",
                "☩ [5, 4, 3, 2, 1]",
                "☩ [1, 2, 3, 4, 5]",
                '☩ ["Ephraim", "Seraphim"]',
                "☩ [1.5, 2, 3]",
                "☩ Verily",
                "☩ Nay",
            ],
        )

    def test_diptychs(self) -> None:
        self.run_books(
            'inscribe d = diptych { "a": 1, "b": 2 };\n'
            "proclaim D.keys(d); proclaim D.values(d);\n"
            'proclaim D.has_key(d, "a"); proclaim D.get_or(d, "z", 0);\n'
            'proclaim D.remove_key(d, "a"); proclaim d;\n',
            ['☩ ["a", "b"]', "☩ [1, 2]", "☩ Verily", "☩ 0", "☩ 1", '☩ diptych {"b": 2}'],
        )

    def test_psalms_text(self) -> None:
        self.run_books(
            'inscribe words = Psalms.split("Lord have mercy", " ");\n'
            "proclaim words; proclaim Psalms.join(words, \"-\");\n"
            'proclaim Psalms.upper("kyrie"); proclaim Psalms.lower("ELEISON");\n'
            'proclaim Psalms.trim("  amen  "); proclaim Psalms.replace("a-b-c", "-", "+");\n',
            [
                '☩ ["Lord", "have", "mercy"]',
                "☩ Lord-have-mercy",
                "☩ KYRIE",
                "☩ eleison",
                "☩ amen",
                "☩ a+b+c",
            ],
        )

    def test_book_errors_name_the_mystery(self) -> None:
        cases = {
            'proclaim P.sort([1, "a"]);': "sort needs a Procession of only numbers or only Text",
            "proclaim P.span(0, 2000000);": "span is limited to 1000000 numbers",
            'proclaim P.span("a", 2);': "span expects HolyInt, got Text",
            "proclaim P.reverse(5);": "reverse expects a Procession, got HolyInt",
            'proclaim Psalms.join([1], ",");': "join expects Text, got HolyInt",
            'proclaim Psalms.split("abc", "");': "split needs a non-empty separator",
            "proclaim D.keys([1]);": "keys expects a Diptych, got Procession",
            'proclaim D.remove_key(diptych {}, "x");': 'Diptych has no key "x"',
            "proclaim D.has_key(diptych {1: 2}, [1]);": "has_key expects a Text or HolyInt key, got Procession",
            "proclaim D.has_key(diptych {1: 2}, Verily);": "has_key expects a Text or HolyInt key, got Bool",
            "proclaim D.remove_key(diptych {1: 2}, 1.0);": "remove_key expects a Text or HolyInt key, got HolyFloat",
            "proclaim D.get_or(diptych {1: 2}, Verily, 0);": "has_key expects a Text or HolyInt key, got Bool",
        }
        for source, fragment in cases.items():
            with self.subTest(source=source):
                self.expect_error(self.PRELUDE + source, fragment, engines=ALL_ENGINES)


if __name__ == "__main__":
    unittest.main(verbosity=2)
