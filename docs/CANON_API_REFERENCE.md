# Canon API Reference

Version: 1.0-draft
Status: Normative reference for bundled Logos modules and injected mysteries

This manual documents the bundled standard modules (`src/logos_lang/lib/`, imported as `tradition "std:<book>";`) and the built-ins injected by the runtime.
It is intended as an implementation-level contract for users, tooling, and alternate runtimes.

## 1. Module Index

- Book of Genesis: `std:genesis` (time, environment, file I/O wrappers)
- Book of Numbers: `std:numeri` (numeric helpers)
- Book of Psalms: `std:psalms` (text and sequence helpers)
- Book of Processions: `std:processions` (list helpers, map/filter/fold)
- Book of Diptychs: `std:diptychs` (map helpers)
- Book of the Scriptorium: `std:scriptorium` (whole files by name)
- Legacy Canon bundle: `std:canon` (typed helper set)

Import behavior:

- `tradition "...";` imports exported mysteries into current scope.
- `tradition "std:<book>";` imports a book of the bundled canon (e.g. `std:genesis`) from
  wherever the runtime is installed; other paths are relative to the importing file.
- `tradition "..." as alias;` binds exports under namespace map `alias`.

## 2. Book of Genesis (`std:genesis`)

## 2.1 now

Signature:

- `now() -> HolyInt`

Contract:

- Returns Unix epoch time in milliseconds as an integer.
- Value format is numeric, not string.

Complexity:

- Time: O(1)
- Space: O(1)

Failure behavior:

- Normal operation is non-throwing.

## 2.2 rest

Signature:

- `rest(ms) -> Void`

Contract:

- Sleeps for `ms / 1000` seconds.
- A non-numeric or negative `ms` raises `Canon Error: rest expects ...`.

Complexity:

- Time: O(1) setup + wall-clock sleep duration
- Space: O(1)

Failure behavior:

- If `ms` is not convertible to numeric, host conversion error may occur.

## 2.3 since

Signature:

- `since(start_time) -> HolyInt | HolyFloat`

Contract:

- Returns elapsed milliseconds: `__sys_time() - start_time`.

Complexity:

- Time: O(1)
- Space: O(1)

Failure behavior:

- Type mismatch in subtraction raises runtime error.

## 2.4 depart

Signature:

- `depart(code) -> Never`

Contract:

- Halts the running program with status code `int(code)` via `__sys_exit`.

Failure behavior:

- Raises `LogosExit` (a `BaseException`, like `SystemExit`). It halts the interpreter, not
  the embedding host: the CLI maps it to the process exit code; embedders catch it.
- `vigil` never intercepts it.

## 2.5 get_env

Signature:

- `get_env(key, default) -> Text`

Contract:

- Reads environment key via `__sys_env(key)`.
- If resulting text length is zero, returns `default`; otherwise returns environment value.
- Environment access is default-deny: a key not granted with `--allow-env KEY`
  (`SecurityContext.allowed_env`) reads as unset, so `default` is returned.

Complexity:

- Time: O(|value|) due to `measure(val)`
- Space: O(1) excluding returned text

Semantics note:

- Missing key and empty-string key value are treated identically (both return `default`).

## 2.6 open_scroll

Signature:

- `open_scroll(path, mode) -> HolyInt`

Contract:

- Forwards to `__sys_open(path, mode)`.
- Mode mapping in runtime:
  - `0` => read (`r`)
  - `1` => write (`w`)
  - `2` => append (`a`)
  - any other value, including `Verily`/`Nay` and `1.9`, => `LogosError` ("Invalid scroll mode")

Failure behavior:

- On path traversal violation, or when writing/appending to an executable or source file
  (`.lg`, `.py`, `.dll`, `.so`, `.exe`, `.ps1`, `.sh`, ...), raises a `SecurityError`.
- More than 64 simultaneously open scrolls raises a `LogosError`. The limit is per program:
  scrolls opened by imported traditions count against the same budget.
- On routine I/O failure (e.g. file not found), returns `0`.

## 2.7 close_scroll

Signature:

- `close_scroll(fd) -> Void`

Contract:

- Closes descriptor if valid; otherwise no-op.

Complexity:

- Time: O(1)
- Space: O(1)

## 2.8 write_line

Signature:

- `write_line(fd, text) -> Bool`

Contract:

- Writes `text`, then newline `"\n"`.
- Returns `Verily` only if both write operations succeed, otherwise returns `Nay`.

Complexity:

- Time: O(|text|)
- Space: O(1)

Failure behavior:

- Invalid descriptor yields `Nay`.

## 2.9 read_passage

Signature:

- `read_passage(fd, length) -> Text`

Contract:

- Returns up to `length` characters from descriptor.

Complexity:

- Time: O(min(length, remaining_file_chars))
- Space: O(returned_text)

Failure behavior:

- Invalid descriptor returns empty string `""`.

## 2.10 read_all

Signature:

- `read_all(fd) -> Text`

Contract:

- Equivalent to `__sys_read(fd, -1)`; returns all remaining text.

Complexity:

- Time: O(remaining_file_chars)
- Space: O(returned_text)

Failure behavior:

- Invalid descriptor returns empty string `""`.

## 3. Book of Numbers (`std:numeri`)

## 3.1 abs

Signature:

- `abs(n) -> same as n domain`

Contract:

- Returns magnitude using branch `n < 0 ? 0 - n : n`.

Complexity:

- Time: O(1)
- Space: O(1)

## 3.2 max

Signature:

- `max(a, b) -> one of {a, b}`

Contract:

- Returns greater operand by `>` comparison.

Complexity:

- Time: O(1)
- Space: O(1)

## 3.3 min

Signature:

- `min(a, b) -> one of {a, b}`

Contract:

- Returns smaller operand by `<` comparison.

Complexity:

- Time: O(1)
- Space: O(1)

## 3.4 is_even

Signature:

- `is_even(n) -> Bool`

Contract:

- Computes if `n` is divisible by 2 using modulo `(n % 2) is 0` operation.
- Intended for integer-style parity checks.

Complexity:

- Time: O(1)
- Space: O(1)

## 3.5 power

Signature:

- `power(base, exp) -> numeric`

Contract:

- Iterative repeated multiplication from `i = 0` while `i < exp`.

Complexity:

- Time: O(exp)
- Space: O(1)

Domain note:

- Designed for non-negative integer `exp`.
- Negative or non-integer exponents are not mathematically normalized by this implementation.

## 3.6 factorial

Signature:

- `factorial(n) -> HolyInt`

Contract:

- Returns `1` for `n <= 1`.
- Otherwise iteratively multiplies from `2..n`.
- Implementation intentionally avoids recursive formulation.

Complexity:

- Time: O(n)
- Space: O(1)

Domain note:

- Designed for non-negative integer `n`.

## 3.7 quotient

Signature:

- `quotient(a: HolyInt, b: HolyInt) -> HolyInt`

Contract:

- Whole division, rounded down: `quotient(-7, 2)` is `-4`. It agrees with `%`:
  `quotient(a, b) * b + a % b is a`.
- Exact for whole numbers of any size, unlike `/`, whose result is a HolyFloat.
- `b` of zero raises `Anathema: Division by zero.`

## 4. Book of Psalms (`std:psalms`)

## 4.1 is_empty

Signature:

- `is_empty(text) -> Bool`

Contract:

- Returns `Verily` when `measure(text) is 0`, else `Nay`.

Complexity:

- Time: O(1) for typical host string/list length metadata
- Space: O(1)

## 4.2 first_char

Signature:

- `first_char(text) -> Text`

Contract:

- Returns first character (`passage(text, 0, 1)`) if non-empty.
- Returns empty string `""` if empty.

Complexity:

- Time: O(1)
- Space: O(1)

## 4.3 concat_procession

Signature:

- `concat_procession(list) -> Text`

Contract:

- Concatenates procession items from index `0..len-1`.

Complexity:

- Time: O(total_chars^2) worst-case on immutable-string hosts due to repeated concatenation
- Space: O(total_chars)

Practical note:

- Not ideal for massive concatenation workloads.

## 4.4 contains

Signature:

- `contains(haystack, needle) -> Bool`

Contract:

- Performs naive sliding-window substring search using `passage` + equality.
- Early exits on first match.

Complexity:

- Worst case: O(N x M), where N = `measure(haystack)`, M = `measure(needle)`
- Best case: O(M) for immediate prefix match

Practical note:

- Not suitable for large-scale text search where asymptotic performance is critical.

## 4.5 split, join, upper, lower, trim, replace

Signatures:

- `split(text: Text, separator: Text) -> Procession[Text]` — separator must not be empty.
- `join(items: Procession[Text], separator: Text) -> Text` — every item must be Text.
- `upper(text: Text) -> Text`, `lower(text: Text) -> Text`, `trim(text: Text) -> Text`
  (trim removes leading and trailing whitespace).
- `replace(text: Text, old: Text, new: Text) -> Text` — replaces every occurrence; `old`
  must not be empty.

Contract: thin wrappers over `__split`, `__join`, `__upper`, `__lower`, `__trim`,
`__replace`. A wrong argument type raises `Canon Error: <mystery> expects Text, got <Type>.`

## 4A. Book of Processions (`std:processions`)

| Mystery | Result | Notes |
|---|---|---|
| `span(start, end)` | `Procession[HolyInt]` | `start` up to but excluding `end`; at most 1,000,000 numbers (`__span`). |
| `sort(items)` | new `Procession` | Only numbers or only Text, else `Canon Error` (`__sort`). |
| `reverse(items)` | new `Procession` | `__reverse`. |
| `map(items, f)` | new `Procession` | `f(item)` for each item. |
| `filter(items, keep)` | new `Procession` | Items where `keep(item)` is `Verily`; `keep` must return Bool. |
| `fold(items, start, combine)` | any | `combine(acc, item)` left to right, starting from `start`. |
| `sum(items)` | number | `fold(items, 0, +)`. |
| `holds(items, wanted)` | `Bool` | Membership using `is` equality. |

`map`, `filter`, `fold`, `sum` and `holds` are written in Logos (litany + closures) and
accept any mystery value, named or anonymous.

## 4B. Book of Diptychs (`std:diptychs`)

| Mystery | Result | Notes |
|---|---|---|
| `keys(d)` | `Procession` | Insertion order (`__keys`). |
| `values(d)` | `Procession` | Insertion order (`__values`). |
| `has_key(d, key)` | `Bool` | Key must be Text or HolyInt (`__has_key`). |
| `remove_key(d, key)` | removed value | `Anathema: Diptych has no key …` if absent (`__remove_key`). |
| `get_or(d, key, fallback)` | value | `d[key]` if present, else `fallback`. |

Every mystery checks that `d` is a Diptych: `Canon Error: keys expects a Diptych, got …`.

## 4C. Book of the Scriptorium (`std:scriptorium`)

Works with whole UTF-8 files by name; there is no descriptor to close. Use `std:genesis`
(`open_scroll`, `read_passage`) to read or write piece by piece.

| Mystery | Result | Notes |
|---|---|---|
| `recite(path)` | `Text` | The whole file (`__recite`). |
| `verses(path)` | `Procession[Text]` | Its lines without line endings (`__verses`). |
| `transcribe(path, text)` | Void | Creates or replaces the file (`__transcribe`). |
| `transcribe_verses(path, lines)` | Void | Creates or replaces it, one line per Text. |
| `add_verse(path, line)` | Void | Appends one line, creating the file if needed (`__add_verse`). |
| `is_kept(path)` | `Bool` | Whether a file or directory exists (`__is_kept`). |
| `catalogue(path)` | `Procession[Text]` | Sorted names in a directory; subdirectories end with `/` (`__catalogue`). |
| `found_skete(path)` | Void | Creates a directory and its missing parents (`__found_skete`). |
| `bury(path)` | Void | Deletes a file for good; a directory is refused (`__bury`). |

Failure behavior:

- Unlike `open_scroll`, which returns `0`, a routine failure raises a `LogosError` that `vigil`
  can catch, e.g. `Anathema: Scroll 'psalter.txt' was not found.` It names the path as the
  program wrote it, never the host's full path.
- Paths obey the same sandbox as `__sys_open`: leaving the program's directory, directly or
  through a link, and writing or burying an executable or source file are `SecurityError`s.
- Burying a link removes the link, not what it points to.
- Text that cannot be encoded as UTF-8 is refused before the old file is touched.

## 5. Built-in Mysteries (Runtime-Injected)

These are implicitly injected by runtime startup and available without import.

## 5.1 Core Collection/Text Helpers

### measure

Signature:

- `measure(x: Procession | Text | any __len__-capable) -> HolyInt`

Contract:

- Returns length for values implementing host `len`.
- Returns `0` for values without length protocol.

Complexity:

- Time: O(1) for standard host sequence types

### adorn

Signature:

- `adorn(xs: Procession[T], item: T) -> Procession[T]`

Contract:

- Alias of `append`.
- Mutates `xs` in place by appending `item`.
- Returns same list object.

Complexity:

- Amortized O(1)

### append

Signature:

- `append(xs: Procession[T], item: T) -> Procession[T]`

Contract:

- In-place append; returns mutated list.
- `xs` that is not a Procession raises `Canon Error: append expects a Procession, ...`
  (likewise `extract` and `purge`). Whole-number arguments of `passage`, `read_passage`,
  `close_scroll` and `depart` that cannot be converted raise a `Canon Error` naming the
  mystery instead of a host exception.

Complexity:

- Amortized O(1)

### extract

Signature:

- `extract(xs: Procession[T]) -> T | Void`

Contract:

- Pops and returns last element.
- Returns Void on an empty list.

Complexity:

- O(1)

### purge

Signature:

- `purge(xs: Procession[Any]) -> Void`

Contract:

- Clears list in place.

Complexity:

- O(n) element release in typical host memory model

### passage

Signature:

- `passage(text, start, length) -> Text`

Contract:

- Converts `text` to string.
- Returns substring `[start : start + length]`.
- `length <= 0` => `""`
- Negative `start` counts from end and clamps to 0.

Complexity:

- O(length) for produced slice size

## 5.2 Time, Environment, Process

### now

Signature:

- `now() -> HolyInt`

Contract:

- Epoch milliseconds integer.

### env

Signature:

- `env(key) -> Text`

Contract:

- Returns env var text or empty string if missing.
- Default-deny: only names granted with `--allow-env NAME` (`SecurityContext.allowed_env`;
  `*` grants all) are read. Any other name returns `""` exactly like an unset variable, so a
  sandboxed script can neither read secrets such as `GITHUB_TOKEN` nor probe whether they exist.
- `key` must be Text (`Canon Error` otherwise).

### __sys_time

Alias of `now`.

### __sys_env

Alias of `env`.

### __sys_sleep

Signature:

- `__sys_sleep(ms) -> Void`

Contract:

- Sleeps `float(ms) / 1000.0`.

### __sys_exit

Signature:

- `__sys_exit(code) -> Never`

Contract:

- Raises `LogosExit(int(code))`; see `depart`.

## 5.3 File I/O Built-ins

### __sys_open

Signature:

- `__sys_open(path, mode) -> HolyInt`

Contract:

- Resolves path under interpreter base path using realpath containment.
- Blocks traversal and symlink escape outside base path, raising a `SecurityError` immediately.
- Write/append modes refuse executable and source files (`SecurityError`).
- Mode must be `0`, `1` or `2`; anything else raises a `LogosError`.
- At most 64 scrolls may be open at once across the program and its imported traditions;
  all scrolls, the modules' included, are closed when the run ends
  (`LogosInterpreter.close()`, called by the CLI).
- Opens in UTF-8 text mode.
- Returns file descriptor >= 3 on success.
- Returns `0` on routine I/O failure.

### __sys_close

Signature:

- `__sys_close(fd) -> Void`

Contract:

- Closes known descriptor; no-op otherwise.

### __sys_write

Signature:

- `__sys_write(fd, content) -> Bool`

Contract:

- Writes `str(content)` and flushes.
- Returns `Verily` on success, `Nay` on invalid descriptor.

### __sys_read

Signature:

- `__sys_read(fd, length) -> Text`

Contract:

- If `length < 0`, reads all remaining text.
- Else reads up to `int(length)` characters.
- Returns empty string on invalid descriptor.

Expected format:

- Returns plain text string exactly as decoded from file stream (UTF-8 file mode).
- Does not return bytes.

### __sys_str

Signature:

- `__sys_str(x) -> Text`

Contract:

- Host string conversion.

## 5.4 Runtime Argv

### argv

Signature:

- `argv -> Procession[Text]`

Contract:

- The arguments given after the script on the command line: `logos prog.lg a b` gives
  `["a", "b"]`, wherever interpreter flags appear. Arguments that start with `-` go after
  `--` (`logos prog.lg -- --verbose`). Embedders pass `script_args=` to `LogosInterpreter`;
  the default is `[]`. Imported modules see the same `argv`.

## 6. Legacy Canon Bundle (`std:canon`)

`std:canon` provides an older composite helper set (typed mysteries such as `pow`, `equals`, `ask_int`). It remains useful for compatibility, but for explicit domain APIs prefer:

- `std:numeri` for numeric helpers
- `std:psalms` for text/sequence helpers
- `std:genesis` for system and I/O wrappers

The former logical helpers `and`, `or` and `not` were removed: those words are now
language operators (`a and b`, `a or b`, `not a`), which also short-circuit.

## 7. Error and Vigil Interoperability Notes

- Sentinel-return APIs:
  - `__sys_open` returns `0` on routine failure.
  - `__sys_read` returns `""` on invalid descriptor.
  - `__sys_write` returns `Nay` on invalid descriptor.
- Exceptional APIs:
  - `__sys_open` raises a `SecurityError` on path traversal or protected-file writes, and a
    `LogosError` on an invalid mode or too many open scrolls.
  - `__sys_exit` halts the program (`LogosExit`).
- `vigil` never catches `SecurityError` or `LogosExit`: sandbox violations and halts are terminal.
  - Numeric/string conversion errors in helper functions can raise host exceptions.

Best practice:

- Wrap risky operations in `vigil { ... } confess err { ... } amen` when graceful handling is desired.