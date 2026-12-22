# Logos (Orthodox)

VS Code support for [Logos](https://github.com/NikaNats/Logos), a programming language with Orthodox liturgical vocabulary (`.lg` files).

- **Errors as you type**, with the same wording as the interpreter: unknown names, wrong types, missing arguments and fields, broken imports, unreachable code.
- **Quick fixes** (`Ctrl+.`): misspelt names and keywords, a missing `;` or `amen`, a missing `tradition` import.
- **Hover** over any word: what `litany` does and where the word comes from, a mystery's signature and the comment above it.
- **Completion** of keywords, names, icon fields, members of a tradition and `std:` books, with help for a call's parameters.
- **Go to definition** (also into imported files), find references, outline, type hints, snippets.
- **Run File** (▷ in the editor's corner) and **Logos: Open Confessional (REPL)**.

## Requirements

Python 3.12 or newer. Nothing else needs installing: Logos itself comes with the extension. The workspace's `.venv` is tried first, then the installed Python; set `logos.pythonPath` to choose another.

## Settings

| Setting | Meaning |
|---|---|
| `logos.pythonPath` | The Python to use. |
| `logos.runArguments` | Flags for **Run File**, e.g. `["--allow-env", "HOME"]`. |
| `logos.trace.server` | Log the messages exchanged with the language server. |

In Restricted Mode, the workspace's `.venv` and the first two settings are ignored.

## Building

Needs Node and [uv](https://docs.astral.sh/uv/).

```bash
cd packages/logos-vscode
npm ci
npm run package     # compiles, bundles Logos into server/libs, writes logos-lang-<version>.vsix
```

Install the result with **Extensions → … → Install from VSIX…**.

To work on the extension, run `npm run bundle:server` once, open this folder in VS Code and press F5. The language server then runs from the repository's `src/`, so changes to the language show after **Logos: Restart Language Server**.

`npm run test:unit` needs only Node; `npm run test:extension-host` downloads and starts VS Code.
