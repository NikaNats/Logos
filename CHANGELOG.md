# Changelog

## 0.2.0 (unreleased)

### Added

- A playground that runs Logos in the browser.
- [First steps](docs/FIRST_STEPS.md), a guide for beginners.
- The REPL accepts blocks over several lines, statements without `;`, `help`, `help word` and
  `words`.
- An error lists the calls that led to it. One that arises inside a `std:` book also quotes the
  line of your program that called it.
- `quotient(a, b)` in `std:numeri`: exact whole division.
- Names in any script, such as `ჯამი` or `λόγος`.
- `--version`, `--time-limit SECONDS` and `--max-memory MB`.

### Changed

- Icons print as they are written, `Monk { name = "Paisios" }`; the absence of a value prints as
  `Void`, and a mystery as `<mystery name>`.
- `transfigure Verily into Text` gives `"Verily"`, not `"True"`.
- Fatal errors go to standard error, not standard output.
- A Text or Procession holds at most 50 million items, and running out of memory can no longer
  be caught by `vigil`.
- Programs start in about half the time. Loops run up to 40% and calls about 20% faster.
- The bytecode VM and the WASI target are marked as experimental.

### Removed

- `--ffi-backend`. Its values `rust` and `wasm` never had an implementation.

## 0.1.0

The first version: the language, its canon, the language server and the VS Code extension.
