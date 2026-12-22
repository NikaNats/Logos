# ☩ Logos

[![CI](https://github.com/NikaNats/Logos/actions/workflows/ci.yml/badge.svg)](https://github.com/NikaNats/Logos/actions/workflows/ci.yml)

An esoteric, imperative programming language with Orthodox liturgical syntax: gradual typing enforced at runtime, tail-call optimization, a sandboxed runtime, and VS Code support.

```logos
tradition "std:numeri";

icon Monk { name: Text; prayers: HolyInt; } amen

mystery pray(monk: Monk, times: HolyInt) -> HolyInt {
    inscribe i: HolyInt = 0;
    chant i < times {
        amend monk.prayers = monk.prayers + 1;
        amend i = i + 1;
    } amen
    offer monk.prayers;
} amen

inscribe paisios = write Monk { name = "Paisios", prayers = 0 };
inscribe total: HolyInt = pray(paisios, 3);
proclaim intone "{paisios.name} prayed {total} times.";

discern (is_even(total)) {
    proclaim "An even rule.";
} otherwise discern (total > 1 and not (total is 9)) {
    proclaim "An odd rule.";
} otherwise {
    proclaim "A single prayer.";
} amen

vigil {
    proclaim 1 / 0;
} confess sin {
    proclaim "Recovered: " + sin;
} amen
```

```console
$ logos tour.lg
☩ Paisios prayed 3 times.
☩ An odd rule.
☩ Recovered: Anathema: Division by zero.
```

## Install

Requires Python 3.12+ and [uv](https://docs.astral.sh/uv/).

```bash
uv tool install git+https://github.com/NikaNats/Logos
logos program.lg      # run a program
logos                 # interactive REPL (type `exit` to leave)
```

## The language

| Logos | Meaning |
|---|---|
| `inscribe x: HolyInt = 1;` / `amend x = 2;` | declare / reassign |
| `proclaim expr;` / `supplicate "prompt"` | print / read input |
| `discern (c) { } otherwise discern (d) { } otherwise { } amen` | if / else if / else (`otherwise` optional) |
| `a and b`, `a or b`, `not a` | logic (Bool only, short-circuit) |
| `chant c { } amen` | while |
| `litany x in xs { } amen`, `dismiss;`, `again;` | for-each (Procession, Text, Diptych keys), break, continue |
| `contemplate (x) { aspect 1: …; aspect _: …; } amen` | match |
| `mystery f(a: Text) -> Bool { offer …; } amen` | function / return |
| `mystery (x) { offer x * 2; } amen`, `make_adder(1)(2)` | anonymous function, closures (lexical scope) |
| `icon Name { field: Type; } amen`, `write Name { field = … }` | struct type / instance |
| `vigil { } confess err { } amen` | try / catch |
| `transfigure x into Text` | cast |
| `tradition "file.lg";` / `tradition "std:numeri" as Numeri;` then `Numeri.max(1, 2)` | import |
| `intone "Peace, {name}: {total:.2}"` | text with values woven in (`{x:>8}`, `{x:03}`, `{x:,}`) |
| `is`, `is not`, `Verily`, `Nay` | equality, booleans |

Types: `HolyInt`, `HolyFloat`, `Text`, `Bool`, `Procession` (list, `[1] + [2]`), `Diptych` (map, `diptych { "a": 1 }`, `d["a"]`), and your icons. Annotations are optional and enforced at runtime. Tail calls (`offer f(…);`) don't grow the stack.

Standard library, imported with `std:`: `genesis` (time, environment, files), `numeri` (math), `psalms` (text: split, join, upper, trim…), `processions` (span, sort, map, filter, fold), `diptychs` (keys, values, get_or…), `scriptorium` (read, write, list and delete whole files), `canon` (legacy typed helpers). See the [API reference](docs/CANON_API_REFERENCE.md).

## Errors

An error shows where it happened and, when Logos can tell what was meant, how to mend it:

```console
$ logos rule.lg
☨ FATAL ERROR ☨
rule.lg:2:10: Heresy: Unknown spirit 'prayrs'
  2 | proclaim prayrs;
    |          ^^^^^^
  Counsel: did you mean 'prayers'?
```

Words from other languages are recognised too: `while` gets the counsel "in Logos, 'while' is written: chant condition { … } amen".

## Security defaults

Programs are sandboxed by default:
- **File access** stays inside the script's directory, and scripts can't write code files (`.py`, `.lg`, `.dll`, …).
- **Imports** resolve only inside that directory and `std:`; grant more with `--import-root DIR`.
- **Environment variables** are hidden: `env()` reads a variable only when granted with `--allow-env NAME` (`*` for all); others read as unset.
- **Sandbox violations** can't be caught by `vigil`.
- **Native code** (`apocrypha`, via ctypes) is disabled unless you opt in:

```bash
logos program.lg --unsafe-ffi                                # allow whitelisted libc/libm math functions
logos program.lg --unsafe-ffi --require-os-sandbox-for-ffi   # ...only inside an attested OS sandbox
logos program.lg --allow-func m:cos                          # allow one function of one library
```

`--require-os-sandbox-for-ffi` checks an attestation environment variable set by whoever launches Logos; it does not detect the sandbox itself. Arguments after the script reach it as `argv` (`logos program.lg a b`; use `--` before arguments that start with `-`).

`logos --help` lists every option, including the execution engine (compiled by default, or `--execution-engine visitor`), the bytecode VM (`--execution-engine vm-strict`) and bytecode/WASI output (`--emit-bytecode`, `--execution-target wasi`).

## Editor support

`packages/logos-vscode` is a VS Code extension: errors as you type, quick fixes, completion, hover, go to definition and a Run button. Build it with `npm ci && npm run package` there (needs Node and uv), then use **Install from VSIX…** in VS Code.

Other editors can start the same language server over stdio: `pip install "logos-lang[lsp] @ git+https://github.com/NikaNats/Logos"`, then `python -m logos_lang.lsp`.

## Development

```bash
git clone https://github.com/NikaNats/Logos && cd Logos
uv sync --group dev
uv run pytest              # tests
uv run ruff check .        # lint
uv run mypy                # strict type check
uv run logos examples/smoke_test.lg
```

The extension's unit tests run from `packages/logos-vscode` with `npm run test:unit`. CI runs all of the above on Linux and Windows.

Reference: [language specification](docs/FORMAL_LANGUAGE_SPEC.md) · [API reference](docs/CANON_API_REFERENCE.md) · [idioms guide](docs/PILGRIMS_PATH.md) · [testing architecture](docs/TESTING_ARCHITECTURE.md). More programs live in [`examples/`](examples) and [`programs/`](programs).

## License

[MIT](LICENSE) © 2025 NikaNats
