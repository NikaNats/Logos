# Contributing

Bug reports, examples, documentation and new words are all welcome. For a change to the
language itself, open an issue first, so that the word and its meaning can be agreed on.

## Set up

Install [uv](https://docs.astral.sh/uv/), then:

```sh
git clone https://github.com/NikaNats/Logos.git
cd Logos
uv sync --group dev
uv run logos examples/smoke_test.lg
```

## Check your change

```sh
uv run pytest -q -n auto
uv run ruff check .
uv run mypy
```

For the VS Code extension, also run `npm ci && npm run test:unit` in `packages/logos-vscode`.

## Where things are

| To change | Look in |
| --- | --- |
| The grammar | `src/logos_lang/grammar.py`, then run `uv run python scripts/build_parser_tables.py` |
| What a statement does | `src/logos_lang/interpreter.py` and `closures.py`, which must agree |
| Operators, calls, icons, types | `src/logos_lang/runtime/` |
| A keyword's explanation and spelling advice | `src/logos_lang/lexicon.py` |
| The standard library | `src/logos_lang/lib/*.lg` and `stdlib.py` |
| Editor support | `src/logos_lang/lsp/` and `packages/logos-vscode/` |
| The playground | `playground/`, built by `scripts/build_playground.py` |

## What is expected

- A bug fix comes with a test that failed before it.
- The default engine and the visitor give the same output, errors and error locations.
  `tests/test_compiled_engine.py` compares them.
- An error says what is wrong in the author's own program and, where possible, how to mend it.
- A new word has a real use in the services or in Church life, treated with respect.
- `docs/CANON_API_REFERENCE.md` and `docs/FORMAL_LANGUAGE_SPEC.md` follow the code.
