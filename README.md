<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/brand/logos-dark.svg">
    <img src="docs/brand/logos.svg" width="320" alt="Logos">
  </picture>
</h1>

<p align="center">An esoteric programming language with Orthodox liturgical syntax.</p>

<p align="center">
  <a href="https://github.com/NikaNats/Logos/actions/workflows/ci.yml"><img src="https://github.com/NikaNats/Logos/actions/workflows/ci.yml/badge.svg" alt="CI status"></a>
</p>

<p align="center">
  <a href="https://nikanats.github.io/Logos/"><b>Try it in your browser</b></a> ·
  <a href="docs/FIRST_STEPS.md">First steps</a> ·
  <a href="examples/">Examples</a> ·
  <a href="docs/CANON_API_REFERENCE.md">Standard library</a> ·
  <a href="#editor-support">VS Code</a>
</p>

<p align="center">
  <img src="docs/brand/demo.svg" width="820" alt="A Logos program that works out the date of Orthodox Pascha, and the four dates it prints">
</p>

In Logos, a function is a `mystery`, a return statement is an `offer`, and a block ends with `amen`. The words are borrowed from the services with care: each has a meaning that fits what it does, and the editor and the REPL tell you what it is.

Behind the words is a small, complete language with optional types that are checked, closures, tail calls, modules, a standard library, and errors that say how to mend them.

## Quick start

Install the command-line tool with [uv](https://docs.astral.sh/uv/), Git and Python 3.12 or newer.

```sh
uv tool install git+https://github.com/NikaNats/Logos
```

Save this as [`hello.lg`](examples/hello.lg).

```logos
mystery greet(name: Text) -> Text {
    offer intone "Peace be with you, {name}!";
} amen

proclaim greet("world");
```

```console
$ logos hello.lg
☩ Peace be with you, world!
```

Run `logos` without a filename to open the REPL. There, `help litany` explains a word and `exit` leaves. If you already cloned the repository, run `uv run logos examples/hello.lg` from its root to use the local interpreter.

## Language guide

If you are new to programming or to Logos, begin with [First steps](docs/FIRST_STEPS.md). If you know another language, this is the correspondence:

<table>
<tr><th>Logos</th><th>Python</th></tr>
<tr><td>

```logos
mystery blessing(names) {
    litany name in names {
        discern (name is "Thomas") {
            proclaim "Believe.";
        } otherwise {
            proclaim intone "Peace, {name}.";
        } amen
    } amen
} amen

blessing(["Mary", "Thomas"]);
```

</td><td>

```python
def blessing(names):
    for name in names:
        if name == "Thomas":
            print("Believe.")
        else:
            print(f"Peace, {name}.")




blessing(["Mary", "Thomas"])
```

</td></tr>
</table>

Then read the [guided tour](examples/tour.lg). It defines a `Monk` record, updates its prayer count in a loop, imports a math helper and recovers from a division error.

```console
$ uv run logos examples/tour.lg
☩ Paisios prayed 3 times.
☩ An odd rule.
☩ Recovered: Anathema: Division by zero.
```

For more examples, try [collections and loops](examples/litany.lg), [records](examples/iconography.lg) or [module imports](examples/module_main.lg). The [idioms guide](docs/PILGRIMS_PATH.md) explains common patterns. The [language specification](docs/FORMAL_LANGUAGE_SPEC.md) covers the grammar and semantics.

### Syntax at a glance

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

### Types and standard library

Annotations are optional. Logos checks declared types at runtime. Values include `HolyInt`, `HolyFloat`, `Text`, `Bool`, `Procession` (list), `Diptych` (map) and user-defined icons. Tail calls such as `offer f(…);` reuse the current stack frame.

Import a standard module with `tradition "std:numeri" as Numeri;` and call a function with `Numeri.max(1, 2)`.

| Module | Use |
| --- | --- |
| `numeri`, `psalms` | Math and text processing |
| `processions`, `diptychs` | Lists, maps, sorting and higher-order functions |
| `genesis`, `scriptorium` | Time, environment variables and files |
| `canon` | Legacy typed helpers |

See the [API reference](docs/CANON_API_REFERENCE.md) for function signatures.

### Diagnostics

An error shows where it happened and, when Logos can tell what was meant, how to mend it:

```console
$ logos rule.lg
☨ FATAL ERROR ☨
rule.lg:2:10: Heresy: Unknown spirit 'prayrs'
  2 | proclaim prayrs;
    |          ^^^^^^
  Counsel: did you mean 'prayers'?
```

If the error arose inside another mystery, the report also lists the calls that led there.

Words from other languages are recognised too: `while` gets the counsel "in Logos, 'while' is written: chant condition { … } amen".

## Running programs

Pass arguments after the script name. For example, `logos program.lg -- --verbose` passes `--verbose` to the program through `argv`. Use `logos --help` to see all options.

| Option | Purpose |
| --- | --- |
| `--execution-engine compiled` | Run with the default compiler |
| `--execution-engine visitor` | Interpret the syntax tree |
| `--time-limit SECONDS` | Stop a program that runs too long |
| `--max-memory MB` | Stop a program that needs too much memory (Linux) |
| `--version` | Show the version |

Two parts are experiments, and only a subset of the language runs on them: the bytecode VM (`--execution-engine vm-strict`, `--emit-bytecode PATH`) and the WASI target (`--execution-target wasi`), which needs a runtime module that Logos does not include.

### Runtime permissions

The interpreter restricts file access, imports, environment variables and native calls by default. A program can still modify data in its script directory. Use an isolated environment for untrusted programs.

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

`--require-os-sandbox-for-ffi` checks an attestation environment variable set by whoever launches Logos; it does not detect the sandbox itself.

## Editor support

The [VS Code extension](packages/logos-vscode/) includes inline diagnostics, quick fixes, completion, hover documentation, go to definition and a Run button. It bundles the runtime and requires Python 3.12 or newer.

To build the extension from the repository root, install Node.js 22 and uv, then run these commands.

```sh
cd packages/logos-vscode
npm ci
npm run package
```

In VS Code, choose **Extensions: Install from VSIX…** and select the generated file.

For other editors, install the language server in a Python environment and configure the editor to launch it over standard input and output.

```sh
python -m pip install "logos-lang[lsp] @ git+https://github.com/NikaNats/Logos"
python -m logos_lang.lsp
```

## Development

```sh
git clone https://github.com/NikaNats/Logos.git
cd Logos
uv sync --group dev --locked
uv run logos examples/smoke_test.lg
uv run pytest -q -n auto
uv run ruff check .
uv run mypy
```

[CI](.github/workflows/ci.yml) checks Python 3.12 to 3.14 on Linux, and the runtime on Windows and macOS. [CONTRIBUTING.md](CONTRIBUTING.md) says where things are. Read the [testing guide](docs/TESTING_ARCHITECTURE.md) for suite organization. For extension changes, run `npm run test:unit` from `packages/logos-vscode` after `npm ci`.

Project artwork and usage guidance are in [docs/brand](docs/brand/).

## License

[MIT](LICENSE) © 2025 NikaNats
