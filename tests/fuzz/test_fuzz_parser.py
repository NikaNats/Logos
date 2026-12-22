import io
import unittest
from contextlib import redirect_stdout

import pytest
from lark import Lark
from lark.exceptions import UnexpectedInput

# IMPORT FROM NEW PACKAGE
import logos_lang

hypothesis = pytest.importorskip("hypothesis")
strategies = hypothesis.strategies
settings = hypothesis.settings
HealthCheck = hypothesis.HealthCheck

IDENTIFIERS = strategies.sampled_from(["a", "b", "c", "age", "n", "tmp"])


def _number_literals():
    ints = strategies.integers(min_value=0, max_value=999).map(str)
    floats = strategies.tuples(
        strategies.integers(min_value=0, max_value=99),
        strategies.integers(min_value=0, max_value=99),
    ).map(lambda t: f"{t[0]}.{t[1]}")
    return strategies.one_of(ints, floats)


def _intone(expr: str, spec: str) -> str:
    """``expr`` woven into a text; its quotes and backslashes are escaped once more."""
    escaped = expr.replace("\\", "\\\\").replace('"', '\\"')
    return f'intone "<{{{escaped}{spec}}}>"'


def _expr_strategy():
    base = strategies.one_of(
        _number_literals(),
        strategies.sampled_from(['"pilgrim"', '"beacon"', '"amen"']),
        strategies.sampled_from(["Verily", "Nay"]),
        IDENTIFIERS,
    )

    return strategies.recursive(
        base,
        lambda child: strategies.one_of(
            strategies.tuples(
                child,
                strategies.sampled_from(
                    ["+", "-", "*", "/", "is", "<", ">", "<=", ">=", "and", "or"]
                ),
                child,
            ).map(lambda t: f"({t[0]} {t[1]} {t[2]})"),
            child.map(lambda e: f"transfigure {e} into HolyFloat"),
            child.map(lambda e: f"-({e})"),
            child.map(lambda e: f"not ({e})"),
            strategies.tuples(child, child).map(lambda t: f"[{t[0]}, {t[1]}][{t[1]}]"),
            strategies.tuples(child, child).map(lambda t: f'diptych {{"k": {t[0]}}}["k"]'),
            child.map(lambda e: f"[{e}]"),
            strategies.tuples(child, strategies.sampled_from(["", ":>6", ":.1", ":04"])).map(
                lambda t: _intone(*t)
            ),
        ),
        max_leaves=20,
    )


def _statement_strategy():
    exprs = _expr_strategy()
    return strategies.one_of(
        strategies.tuples(IDENTIFIERS, exprs).map(lambda t: f"inscribe {t[0]} = {t[1]};"),
        strategies.tuples(IDENTIFIERS, exprs).map(lambda t: f"amend {t[0]} = {t[1]};"),
        exprs.map(lambda e: f"proclaim {e};"),
        exprs.map(lambda e: f"{e};"),
        strategies.just("silence;"),
    )


def _program_strategy():
    return strategies.lists(_statement_strategy(), min_size=1, max_size=24).map("\n".join)


PARSER = logos_lang.create_parser()  # building the LALR tables is the expensive part
TYPES = strategies.sampled_from(["HolyInt", "HolyFloat", "Text", "Bool"])
PRELUDE = (
    'inscribe a = 1; inscribe b = 2.5; inscribe c = "c"; '
    "inscribe age = 3; inscribe n = 0; inscribe tmp = Verily;\n"
)


def _typed_literal(type_name: str):
    return {
        "HolyInt": strategies.integers(min_value=0, max_value=99).map(str),
        "HolyFloat": strategies.integers(min_value=0, max_value=99).map(lambda i: f"{i}.5"),
        "Text": strategies.sampled_from(['"pilgrim"', '"amen"']),
        "Bool": strategies.sampled_from(["Verily", "Nay"]),
    }[type_name]


def _scoped_program_strategy():
    """Programs mixing typed declarations, re-typed shadows, amends and nested `discern`
    blocks, i.e. the lexical scoping, type-stack and static-elision paths. Values are
    mostly well-typed so execution reaches that logic instead of failing immediately.
    Only VM-lowerable constructs are used."""
    exprs = _expr_strategy()
    typed_inscribe = TYPES.flatmap(
        lambda t: strategies.tuples(
            IDENTIFIERS, strategies.just(t), strategies.one_of(_typed_literal(t), exprs)
        )
    ).map(lambda t: f"inscribe {t[0]}: {t[1]} = {t[2]};")
    typed_amend = TYPES.flatmap(
        lambda t: strategies.tuples(IDENTIFIERS, _typed_literal(t))
    ).map(lambda t: f"amend {t[0]} = {t[1]};")
    flat = strategies.one_of(_statement_strategy(), typed_inscribe, typed_amend)

    def nest(children):
        body = strategies.lists(children, min_size=1, max_size=4).map(" ".join)
        condition = strategies.one_of(
            strategies.sampled_from(["Verily", "Nay"]),
            strategies.tuples(exprs, exprs).map(lambda t: f"{t[0]} < {t[1]}"),
        )
        full = strategies.tuples(condition, body, body).map(
            lambda t: f"discern ({t[0]}) {{ {t[1]} }} otherwise {{ {t[2]} }} amen"
        )
        bare = strategies.tuples(condition, body).map(
            lambda t: f"discern ({t[0]}) {{ {t[1]} }} amen"
        )
        chained = strategies.tuples(condition, body, condition, body, body).map(
            lambda t: f"discern ({t[0]}) {{ {t[1]} }} otherwise discern ({t[2]}) {{ {t[3]} }}"
            f" otherwise {{ {t[4]} }} amen"
        )
        guard = strategies.sampled_from(["", "dismiss;", "again;"])
        looped = strategies.tuples(IDENTIFIERS, exprs, body, guard, condition).map(
            lambda t: f"litany {t[0]} in [{t[1]}, {t[1]}] {{ "
            f"discern ({t[4]}) {{ {t[3]} }} amen {t[2]} }} amen"
        )
        return strategies.one_of(full, bare, chained, looped)

    statements = strategies.recursive(flat, nest, max_leaves=12)
    # Declare every identifier first so programs get past name lookup into the
    # scoping/typing logic instead of failing on the first statement.
    return strategies.lists(statements, min_size=1, max_size=12).map(
        lambda body: PRELUDE + "\n".join(body)
    )


STRUCT_PRELUDE = (
    "icon Monk { name: Text; age: HolyInt; } amen\n"
    'inscribe m = write Monk { name = "Paisios", age = 80 };\n'
    'tradition "std:numeri" as N;\n'
    "inscribe xs = [1, 2, 3];\n"
    'inscribe d = diptych { "k": 1 };\n'
    'inscribe s = "abc";\n'
    "inscribe hits = 0;\n"
    "mystery bump() { amend hits = hits + 1; offer hits; } amen\n"
    'mystery as_text() -> Text { offer "t"; } amen\n'
    "mystery as_int() -> HolyInt { offer 1; } amen\n"
)


def _structured_program_strategy():
    """Programs over the constructs the expression fuzzer never generated: icons and
    `write`, `amend` of attributes and items (on icons, module aliases, Text, numbers and
    collections, with ill-typed indices), mysteries with typed returns and `offer` tail
    calls into builtins/other mysteries, closures, `vigil`, `contemplate` and amends of
    builtins. These are where the `[]`, `write`, TCO and `offer` holes lived."""
    exprs = _expr_strategy()
    containers = strategies.sampled_from(["m", "N", "xs", "d", "s", "hits", "bump"])
    indices = strategies.sampled_from(
        ['"__icon__"', '"name"', '"age"', '"extra"', '"k"', "0", "1", "-1", "9",
         "Verily", "1.5", '"count"']
    )
    attrs = strategies.sampled_from(["name", "age", "extra", "__icon__", "count", "measure"])
    type_names = strategies.sampled_from(
        ["HolyInt", "Text", "Bool", "Monk", "Module", "Procession", "Diptych", "Mystery"]
    )
    callee = strategies.sampled_from(
        ["as_text()", "as_int()", "bump()", "measure([bump()])", "N.count", "measure(s)"]
    )
    statements = strategies.one_of(
        strategies.tuples(containers, indices, exprs).map(
            lambda t: f"amend {t[0]}[{t[1]}] = {t[2]};"
        ),
        strategies.tuples(containers, indices).map(lambda t: f"proclaim {t[0]}[{t[1]}];"),
        strategies.tuples(containers, attrs, exprs).map(
            lambda t: f"amend {t[0]}.{t[1]} = {t[2]};"
        ),
        strategies.tuples(containers, attrs).map(lambda t: f"proclaim {t[0]}.{t[1]};"),
        strategies.tuples(type_names, exprs).map(
            lambda t: f"inscribe w = write {t[0]} {{ name = {t[1]} }};"
        ),
        strategies.tuples(type_names, callee).map(
            lambda t: f"mystery f() -> {t[0]} {{ offer {t[1]}; }} amen\nproclaim f();"
        ),
        strategies.tuples(type_names, callee).map(
            lambda t: f"inscribe g = mystery () -> {t[0]} {{ offer {t[1]}; }} amen;\n"
            "proclaim g();"
        ),
        strategies.sampled_from(
            [
                "amend measure = mystery (x) { offer \"x\"; } amen;",
                "inscribe n: HolyInt = measure(xs);",
                "icon Module { x: HolyInt; } amen",
                "icon Bad { _x: Text; } amen",
                'amend d["self"] = d; proclaim d; proclaim d is d;',
                "append(xs, xs); proclaim xs; proclaim xs is xs;",
                "proclaim hits;",
            ]
        ),
        exprs.map(lambda e: f"contemplate ({e}) {{ aspect 1: proclaim 1; aspect _: silence; }} amen"),
    )
    guarded = statements.map(lambda st: f"vigil {{ {st} }} confess e {{ proclaim e; }} amen")
    return strategies.lists(
        strategies.one_of(statements, guarded), min_size=1, max_size=10
    ).map(lambda body: STRUCT_PRELUDE + "\n".join(body))


def _observe(source: str, engine: str, elision: bool) -> tuple[str, str | None]:
    """Run a program and return (stdout, error message): the comparison key across engines.

    Messages (not just types) must match: both engines share one implementation of the
    language semantics, so a differing message means they took different paths."""
    interp = logos_lang.LogosInterpreter(
        execution_engine=engine, enable_static_type_elision=elision
    )
    buf = io.StringIO()
    try:
        with redirect_stdout(buf):
            interp.visit(PARSER.parse(source))
    except logos_lang.LogosError as exc:
        return buf.getvalue(), f"{type(exc).__name__}: {exc}"
    return buf.getvalue(), None


class FuzzTests(unittest.TestCase):
    @settings(
        max_examples=120,
        deadline=None,
        suppress_health_check=[
            HealthCheck.too_slow,
        ],
    )
    @hypothesis.given(_program_strategy())
    def test_grammar_aware_fuzz_interpreter_stability(self, source: str) -> None:
        parser = Lark(logos_lang.LOGOS_GRAMMAR, parser="lalr")
        interp = logos_lang.LogosInterpreter(execution_engine="vm-hybrid")

        try:
            tree = parser.parse(source)
            interp.visit(tree)
        except (logos_lang.LogosError, logos_lang.SecurityError):
            return
        except Exception as e:
            self.fail(f"Unhandled native exception leaked from interpreter: {type(e).__name__}: {e}")

    @settings(max_examples=200, deadline=None, suppress_health_check=[HealthCheck.too_slow])
    @hypothesis.given(strategies.one_of(_program_strategy(), _scoped_program_strategy()))
    # Known historical divergences, always replayed:
    # VM leaked a block-local typed declaration into the global type table.
    @hypothesis.example(
        'discern (Verily) { inscribe y: Text = "i"; } otherwise { silence; } amen\n'
        "inscribe y: HolyInt = 2;\nproclaim y;"
    )
    # A block-local shadow re-enabled global type-check elision (unsound).
    @hypothesis.example(
        'mystery give() { offer "t"; } amen\ninscribe x: HolyInt = 1;\namend x = give();\n'
        "discern (Verily) { inscribe x: HolyInt = 2; } otherwise { silence; } amen\nproclaim x;"
    )
    def test_engines_and_elision_are_unobservable(self, source: str) -> None:
        # Differential oracle: static type elision must never change behavior, and for any
        # program the compiler can lower, the bytecode VM must behave exactly like the
        # visitor (same output, same error message).
        try:
            tree = PARSER.parse(source)
        except UnexpectedInput:
            hypothesis.assume(False)
            return

        reference = _observe(source, "visitor", elision=True)
        self.assertEqual(_observe(source, "visitor", elision=False), reference, source)
        for elision in (True, False):
            self.assertEqual(_observe(source, "compiled", elision=elision), reference, source)

        try:
            logos_lang.BytecodeCompiler().compile(tree)
        except logos_lang.BytecodeUnsupported:
            return
        self.assertEqual(_observe(source, "vm-strict", elision=True), reference, source)

    @settings(max_examples=150, deadline=None, suppress_health_check=[HealthCheck.too_slow])
    @hypothesis.given(_structured_program_strategy())
    def test_structured_programs_are_stable_and_elision_unobservable(self, source: str) -> None:
        # No host exception may escape (they surface as "Unhandled host exception"), and
        # static elision must not change what a program does.
        try:
            PARSER.parse(source)
        except UnexpectedInput:
            hypothesis.assume(False)
            return
        reference = _observe(source, "vm-hybrid", elision=True)
        self.assertNotIn("Unhandled host exception", reference[1] or "", source)
        self.assertEqual(_observe(source, "vm-hybrid", elision=False), reference, source)
        self.assertEqual(_observe(source, "compiled", elision=True), reference, source)

    # Each example builds a parser, which alone can take longer than the default deadline.
    @settings(deadline=None)
    @hypothesis.given(strategies.text())
    def test_fuzz_interpreter_stability(self, trash_text: str) -> None:
        try:
            # Use Library Interpreter
            interp = logos_lang.LogosInterpreter()
            # Use Library Grammar
            parser = Lark(logos_lang.LOGOS_GRAMMAR, parser="lalr")
            tree = parser.parse(trash_text)
            interp.visit(tree)
        except logos_lang.LogosError:
            # Expected failure path for invalid programs.
            return
        except UnexpectedInput:
            # Parser-level rejection is expected for random text.
            return
        except Exception as e:
            self.fail(f"Interpreter crashed on input: {e}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
