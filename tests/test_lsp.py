"""The language server's analysis (``logos_lang.lsp.analysis``), without the protocol."""

from __future__ import annotations

import contextlib
import io
import tempfile
import unittest
from pathlib import Path

import hypothesis

import logos_lang
from logos_lang.lsp import analysis as an
from tests.fuzz.test_fuzz_parser import PRELUDE, _program_strategy

ROOT = Path(__file__).resolve().parents[1]
ICON = "icon Monk { name: Text; age: HolyInt; } amen\n"
MONK = ICON + 'inscribe m: Monk = write Monk { name = "P", age = 80 };\n'


def _messages(source: str, severity: str | None = None) -> list[str]:
    return [
        p.message for p in an.analyze(source).problems if severity in (None, p.severity)
    ]


class ProblemTests(unittest.TestCase):
    def _expect(self, cases: dict[str, str]) -> None:
        for source, message in cases.items():
            with self.subTest(source=source):
                found = _messages(source)
                self.assertEqual(len(found), 1, found)
                self.assertIn(message, found[0])

    def test_types(self) -> None:
        self._expect(
            {
                'inscribe x: HolyInt = "no";': "'x': expected HolyInt, got Text",
                'inscribe x: HolyInt = 1; amend x = "no";': "'x': expected HolyInt, got Text",
                "inscribe x: HolyInt = 1; inscribe x: Text = \"a\";": "already declared as HolyInt",
                'proclaim 1 + ("a" - 1);': "Invalid operation '-' between types Text and HolyInt",
                "inscribe ok = 1 and Verily;": "'and' expects Bool operands, got HolyInt",
                'proclaim -"a";': "Unary '-'",
                "discern (1) { silence; } amen": "discern condition",
                "chant 1 { silence; } amen": "chant condition",
                "litany x in 5 { silence; } amen": "litany walks a Procession",
                'proclaim [1]["a"];': "Procession index must be HolyInt",
                'inscribe s: Text = "a"; amend s[0] = "b";': "Text is immutable",
                "inscribe d = diptych { Verily: 1 };": "Diptych keys",
                "inscribe x: Unknown = 1;": "Unknown type 'Unknown'",
                "proclaim transfigure 1 into Procession;": "Unknown transfigure target",
                'mystery f() -> HolyInt { offer "a"; } amen': "'f return': expected HolyInt",
                'mystery f(a: HolyInt) { offer a; } amen f("x");': "f param 'a'",
                "mystery f() -> Text { offer \"a\"; } amen inscribe x: HolyInt = f();": "'x'",
            }
        )

    def test_names_calls_and_members(self) -> None:
        self._expect(
            {
                "proclaim x;": "Unknown spirit 'x'",
                "amend x = 1;": "Unknown spirit 'x' for amendment",
                "discern (Verily) { inscribe x = 1; } amen proclaim x;": "Unknown spirit 'x'",
                "mystery f(a) { offer a; } amen f();": "f expects 1 args, got 0",
                "measure();": "measure expects 1 args, got 0",
                "inscribe x: HolyInt = 1; x();": "'x' is not callable",
                MONK + "proclaim m.nme;": "Icon 'Monk' has no attribute 'nme'",
                MONK + 'amend m.age = "old";': "'age': expected HolyInt, got Text",
                ICON + 'proclaim write Monk { name = "P" };': "Missing field 'age'",
                'inscribe t: Text = "a"; proclaim t.upper;': "Text has no attribute 'upper'",
                "mystery Pray() { silence; } amen": "must be snake_case",
                "icon monk { } amen": "must be Capitalized",
                'tradition "std:numeri" as N; N.mux(1, 2);': "Tradition 'N' has no attribute 'mux'",
                'tradition "std:numeri" as N; N.max(1);': "max expects 2 args, got 1",
                'tradition "std:number";': "Tradition not found",
            }
        )

    def test_a_name_used_too_early_says_where_it_is_declared(self) -> None:
        (problem,) = an.analyze("proclaim x;\ninscribe x = 1;").problems
        self.assertIn("only later, on line 2", problem.hint or "")

    def test_what_is_not_certain_is_not_reported(self) -> None:
        for source in (
            # A mystery runs when called, so it sees names declared after it.
            "mystery f() { proclaim later; } amen\ninscribe later = 1;\nf();",
            # A HolyFloat variable may hold a HolyInt.
            "inscribe f: HolyFloat = 3;\ninscribe n: HolyInt = f;\nproclaim f % 2;",
            # An untyped variable may be amended to anything.
            'inscribe x = 1;\namend x = "a";\nproclaim x + "b";',
            # The litany's variable shadows a typed one.
            'inscribe n: Text = "a";\nlitany n in [1, 2] { amend n = 5; } amen',
            # An amended mystery no longer has the signature it was defined with.
            "mystery f(a) { offer a; } amen\namend f = mystery () { offer 1; } amen;\nf();",
            'tradition "std:psalms";\nproclaim upper("a") + "b";',
            "mystery main() { proclaim argv; } amen",
            'proclaim "ა" + "b";\r\nproclaim 1;\r\n',
        ):
            with self.subTest(source=source):
                self.assertEqual(_messages(source), [])

    def test_an_unreadable_import_silences_unknown_names(self) -> None:
        self.assertEqual(
            _messages('tradition "absent.lg";\nproclaim from_there;'), []
        )  # an unsaved document has no folder, so nothing can be said of the file

    def test_errors_awaited_by_a_vigil_are_warnings(self) -> None:
        source = 'vigil { proclaim "a" - 1; } confess sin { proclaim sin; } amen'
        self.assertEqual(len(_messages(source, "warning")), 1)
        self.assertEqual(_messages(source, "error"), [])

    def test_unreachable_code_is_marked_once(self) -> None:
        for source in (
            "mystery f() { offer 1; proclaim 2; proclaim 3; } amen",
            "litany n in [1] { dismiss; proclaim n; } amen",
        ):
            with self.subTest(source=source):
                (problem,) = an.analyze(source).problems
                self.assertTrue(problem.unreachable)
                self.assertEqual(problem.severity, "warning")

    def test_syntax_error_has_the_runtime_message_and_a_fix(self) -> None:
        (problem,) = an.analyze("inscribe a = 1\nproclaim a;\n").problems
        self.assertIn("missing ';' at the end of line 1", problem.message)
        self.assertEqual(problem.span, an.Span(1, 0, 1, 8))
        self.assertEqual(problem.fixes, [an.Fix("Add ';'", an.Span(0, 14, 0, 14), ";")])

    def test_fixes_for_names(self) -> None:
        (problem,) = an.analyze("inscribe prayers = 1;\nproclaim prayrs;").problems
        self.assertEqual(problem.fixes[0].text, "prayers")
        self.assertEqual(problem.fixes[0].span, an.Span(1, 9, 1, 15))
        (problem,) = an.analyze('proclaim upper("a");').problems
        self.assertEqual(problem.fixes[0].text, 'tradition "std:psalms";\n')


class FixtureTests(unittest.TestCase):
    def _lines(self, name: str) -> list[tuple[int, str]]:
        path = ROOT / "tests" / "fixtures" / name
        problems = an.analyze(path.read_text(encoding="utf-8"), str(path)).problems
        return [(p.span.line + 1, p.message) for p in problems]

    def test_faulty_fixtures(self) -> None:
        for name, line, message in (
            ("lsp_fail_amend_expr_type.lg", 3, "Invalid operation '+'"),
            ("lsp_fail_call_arg_type.lg", 7, "id param 'a'"),
            ("lsp_fail_non_numeric_op.lg", 2, "Invalid operation '-'"),
            ("lsp_fail_return_type_assignment.lg", 6, "expected Text, got HolyInt"),
            ("lsp_scope_shadowing.lg", 8, "Invalid operation '+'"),
            ("lsp_unreachable_after_offer.lg", 3, "Unreachable code after 'offer'"),
        ):
            with self.subTest(name=name):
                ((found_line, found),) = self._lines(name)
                self.assertEqual(found_line, line)
                self.assertIn(message, found)

    def test_working_programs_have_no_problems(self) -> None:
        folders = ("examples", "programs", "src/logos_lang/lib")
        for path in (p for folder in folders for p in sorted((ROOT / folder).glob("*.lg"))):
            if path.name == "type_enforcement_test.lg":  # fails on purpose
                continue
            with self.subTest(path=path.name):
                problems = an.analyze(path.read_text(encoding="utf-8"), str(path)).problems
                self.assertEqual([p.message for p in problems], [])


class SoundnessTests(unittest.TestCase):
    @hypothesis.settings(
        max_examples=150, deadline=None, suppress_health_check=[hypothesis.HealthCheck.too_slow]
    )
    @hypothesis.given(_program_strategy())
    def test_a_reported_error_always_fails_when_run(self, body: str) -> None:
        # Straight-line programs only: `and`/`or` may skip the operand that is wrong.
        hypothesis.assume(" and " not in body and " or " not in body)
        source = PRELUDE + body
        errors = _messages(source, "error")
        if not errors:
            return
        with contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaises(logos_lang.LogosError, msg=f"{errors}\n{source}"):
                logos_lang.LogosInterpreter(execution_engine="visitor").visit(
                    logos_lang.parse_source(source)
                )


class ImportTests(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        self.main = str(self.folder / "main.lg")

    def test_names_come_from_imported_files(self) -> None:
        (self.folder / "choir.lg").write_text(
            "// Sings a line.\nmystery sing(line: Text) { proclaim line; } amen\n"
            "icon Voice { part: Text; } amen\ninscribe size = 4;\n",
            encoding="utf-8",
        )
        source = 'tradition "choir.lg" as Choir;\nChoir.sing(1);\nproclaim Choir.siz;\n'
        result = an.analyze(source, self.main)
        self.assertEqual(
            [p.message for p in result.problems],
            [
                "Canon Error: Type mismatch for 'sing param 'line'': expected Text, got HolyInt.",
                "Canon Error: Tradition 'Choir' has no attribute 'siz'.",
            ],
        )
        reference = result.reference_at(1, 7)
        assert reference is not None
        self.assertEqual(reference.symbol.path, str(self.folder / "choir.lg"))
        self.assertEqual(reference.symbol.doc, "Sings a line.")

    def test_broken_import_is_reported_where_it_is_imported(self) -> None:
        (self.folder / "broken.lg").write_text("proclaim 1\n", encoding="utf-8")
        (problem,) = an.analyze('tradition "broken.lg";\nproclaim x;', self.main).problems
        self.assertIn("'broken.lg' has an error", problem.message)

    def test_cycles_end(self) -> None:
        (self.folder / "main.lg").write_text('tradition "b.lg";', encoding="utf-8")
        (self.folder / "b.lg").write_text(
            'tradition "main.lg";\nproclaim from_main;', encoding="utf-8"
        )
        self.assertEqual(an.analyze('tradition "b.lg";', self.main).problems, [])

    def test_open_copies_are_read_instead_of_the_disk(self) -> None:
        (self.folder / "a.lg").write_text("inscribe old = 1;", encoding="utf-8")
        source = 'tradition "a.lg";\nproclaim fresh;'
        result = an.analyze(source, self.main, read=lambda _path: "inscribe fresh = 1;")
        self.assertEqual(result.problems, [])


class EditorFeatureTests(unittest.TestCase):
    def _kinds(self, source: str) -> list[tuple[str, str]]:
        rows = source.split("\n")
        return [
            (rows[t.span.line][t.span.start : t.span.end], t.kind)
            for t in an.semantic_tokens(an.analyze(source))
        ]

    def test_semantic_tokens(self) -> None:
        kinds = self._kinds('tradition "std:canon" as C;\nC.chant("a", 2); # sing\nchant Nay { } amen')
        # The same word is a member's name on one line and a keyword on the next.
        self.assertEqual([k for word, k in kinds if word == "chant"], ["function", "keyword"])
        self.assertIn(("# sing", "comment"), kinds)
        self.assertIn(("C", "namespace"), kinds)
        self.assertIn(("Nay", "keyword"), kinds)

    def test_names_inside_intoned_text(self) -> None:
        source = 'inscribe n = 1;\nproclaim intone "a {n:>3} b";'
        self.assertEqual(
            self._kinds(source)[3:],
            [
                ("proclaim", "keyword"),
                ("intone", "keyword"),
                ('"a {', "string"),
                ("n", "variable"),
                (':>3} b"', "string"),
            ],
        )
        self.assertIn("prayers", self._labels("inscribe prayers = 1;\n", 'proclaim intone "x {pr'))
        self.assertEqual(self._labels("", 'proclaim intone "x {{pr'), [])
        self.assertEqual(_messages('inscribe x: HolyInt = intone "{1}";'), [
            "Canon Error: Type mismatch for 'x': expected HolyInt, got Text."
        ])

    def test_broken_source_is_still_coloured(self) -> None:
        kinds = self._kinds('proclaim ;\ninscribe x: Text = "a";')
        self.assertIn(("inscribe", "keyword"), kinds)
        self.assertIn(("Text", "type"), kinds)
        self.assertIn(('"a"', "string"), kinds)

    def test_type_hints_for_untyped_declarations(self) -> None:
        hints = an.analyze('inscribe a = 1 / 2;\ninscribe b: Text = "x";\ninscribe c = b;').hints
        self.assertEqual([(s.line, kind) for s, kind in hints], [(0, "HolyFloat"), (2, "Text")])

    def test_hover(self) -> None:
        source = "// Prays without ceasing.\nmystery pray(n: HolyInt) -> Text { offer \"a\"; } amen\npray(1);"
        found = an.hover(an.analyze(source), 2, 1)
        assert found is not None
        self.assertIn("mystery pray(n: HolyInt) -> Text", found[1])
        self.assertIn("Prays without ceasing.", found[1])
        keyword = an.hover(an.analyze(source), 1, 2)
        assert keyword is not None
        self.assertIn("sacraments", keyword[1])
        self.assertIsNone(an.hover(an.analyze(source), 0, 5))

    def _labels(self, source: str, typed: str) -> list[str]:
        line = source.count("\n")
        return [c.label for c in an.completions(an.analyze(source), typed, line, len(typed))]

    def test_completions(self) -> None:
        self.assertEqual(self._labels(MONK, "proclaim m.na"), ["name", "age"])
        self.assertIn("max", self._labels('tradition "std:numeri" as N;\n', "N."))
        self.assertIn("std:psalms", self._labels("", 'tradition "std:'))
        self.assertEqual(self._labels(ICON, "inscribe m = write "), ["Monk"])
        types = self._labels(ICON, "inscribe m: ")
        self.assertIn("Monk", types)
        self.assertIn("HolyInt", types)
        self.assertNotIn("proclaim", types)
        everything = self._labels("inscribe prayers = 1;\n", "pr")
        for name in ("prayers", "proclaim", "measure"):
            self.assertIn(name, everything)
        self.assertNotIn("__sys_open", everything)
        self.assertEqual(self._labels("", 'proclaim "a'), [])
        self.assertEqual(self._labels("", "// pro"), [])

    def test_call_at(self) -> None:
        self.assertEqual(an.call_at("f(1, g(2), ", 0, 11), ("f", None, 2))
        self.assertEqual(an.call_at("x = N.max(1", 0, 11), ("max", "N", 0))
        self.assertIsNone(an.call_at("proclaim 1", 0, 10))


if __name__ == "__main__":
    unittest.main(verbosity=2)
