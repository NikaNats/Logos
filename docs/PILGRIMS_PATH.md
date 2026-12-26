# Pilgrim's Path: User Guides and Idioms

This guide is about writing Logos in an idiomatic and safe way. If Logos is new to you, begin with [First steps](FIRST_STEPS.md).

- API surface reference: see [CANON_API_REFERENCE.md](CANON_API_REFERENCE.md)
- Language semantics: see [FORMAL_LANGUAGE_SPEC.md](FORMAL_LANGUAGE_SPEC.md)

## 0. Bounding a program

`logos --time-limit 5 --max-memory 256 prog.lg` ends a program that runs longer than five
seconds (exit code 124) or needs more than 256 MB (Linux only). A Text or Procession never
holds more than 50 million items. These bound accidents; for programs that you do not trust,
use an operating-system sandbox as well.

## 1. Control Flow and Liturgical Idioms

### 1.1 Writing safe chants (`chant`)

`chant` is a while loop:

```logos
chant condition {
    # work
} amen
```

A chant can run forever if `condition` never becomes false. Leave a loop early with `dismiss;` (break) or skip to the next iteration with `again;` (continue), see §1.4; for loops whose end depends on outside state, also keep an explicit loop budget.

#### Idiom: budgeted chant

```logos
inscribe attempts: HolyInt = 0;
inscribe max_attempts: HolyInt = 1000;
inscribe done: Bool = Nay;

chant (done is Nay) {
    # work unit here

    amend attempts = attempts + 1;

    discern (attempts >= max_attempts) {
        proclaim "Loop budget reached";
        amend done = Verily;
    } otherwise {
        silence;
    } amen
} amen
```

Why this is safe:

- The loop has a deterministic shutdown path.
- The guard and budget are explicit and reviewable.
- If the inner logic regresses, the budget still prevents infinite execution.

#### Idiom: progress-based chant

Use a monotonic variable that must move toward termination each iteration.

```logos
inscribe i: HolyInt = 0;
inscribe n: HolyInt = 10;

chant (i < n) {
    proclaim i;
    amend i = i + 1;
} amen
```

### 1.2 When to use `discern` vs `contemplate`

Use `discern` for boolean decision logic.

```logos
discern (x > 0) {
    proclaim "positive";
} otherwise discern (x is 0) {
    proclaim "zero";
} otherwise {
    proclaim "negative";
} amen
```

`otherwise` is optional, and a chain of `otherwise discern` branches shares one closing
`amen`. Combine conditions with `and`, `or` and `not`; they take only `Bool` operands and
short-circuit, so a guard protects the test after it:

```logos
discern (measure(xs) > 0 and xs[0] is "first") {
    proclaim "starts right";
} amen
```

Use `contemplate` when one subject is matched against many patterns.

```logos
contemplate (command) {
    aspect "start": proclaim "starting";
    aspect "stop": proclaim "stopping";
    aspect _: proclaim "unknown command";
} amen
```

Practical rule:

- Prefer `discern` for boolean flow, including `otherwise discern` chains of conditions.
- Prefer `contemplate` when branching on a single value with many cases.
- Put `aspect _` last as a default catch-all.

### 1.3 Using `vigil` and `confess` safely

`vigil` catches runtime faults and binds the message text to the variable named after `confess`.
Sandbox violations (`SecurityError`) and `depart` are deliberately *not* catchable.

```logos
vigil {
    proclaim 1 / 0;
} confess err {
    proclaim "Recovered:";
    proclaim err;
} amen
```

Idioms for robust fault handling:

- Keep the `vigil` block narrow: wrap only fault-prone operations.
- In `confess`, convert failure into a safe fallback value/state.
- Do not silently swallow faults in core business logic; log or proclaim an explicit recovery path.

Example with explicit fallback:

```logos
inscribe result: HolyInt = 0;

vigil {
    amend result = risky_division(10, 0);
} confess err {
    proclaim "Division failed, using fallback";
    amend result = -1;
} amen

proclaim result;
```

Important note: some system APIs signal failure by value (for example file open may return `0`) instead of raising exceptions. For those APIs, combine value checks with `vigil`:

```logos
inscribe fd = open_scroll("missing.txt", 0);
discern (fd is 0) {
    proclaim "open failed";
} otherwise {
    # continue with read/write
    silence;
} amen
```

### 1.4 Litanies, `dismiss` and `again`

Walk a collection with `litany` instead of a counter-driven `chant`:

```logos
tradition "std:processions" as P;

inscribe saints = diptych { "Paisios": 1994, "Porphyrios": 1991 };
amend saints["Seraphim"] = 1833;

litany name in saints {
    discern (saints[name] < 1900) { again; } amen      // skip to the next saint
    proclaim name;
} amen

litany n in P.span(1, 100) {
    discern (n * n > 50) { dismiss; } amen             // leave the loop
    proclaim n;
} amen

proclaim P.sum(P.map([1, 2, 3], mystery (x) { offer x * x; } amen));   // ☩ 14
```

`dismiss` and `again` act on the innermost loop of the same mystery and are rejected
before the program runs if there is no such loop.

### 1.4a Intoned text and scrolls

`intone` weaves values into a text; `std:scriptorium` reads and writes whole files:

```logos
tradition "std:scriptorium" as Scriptorium;

inscribe candles = diptych { "Paisios": 12, "Porphyrios": 7 };
litany name in candles {
    Scriptorium.add_verse("ledger.txt", intone "{name:.<14}{candles[name]:>4}");
} amen
litany line in Scriptorium.verses("ledger.txt") { proclaim line; } amen
// ☩ Paisios.......  12
// ☩ Porphyrios....   7

proclaim intone "Oil: {2.5 * 3:.2}, {{braces}} stay.";   // ☩ Oil: 7.50, {braces} stay.
```

A quote inside a hole is written `\"` (`intone "{candles[\"Paisios\"]}"`); binding the value to
a name first usually reads better.

### 1.5 Closures and function values

Mysteries see the variables around their definition, never their caller's locals. A mystery
returned from another one keeps those variables alive:

```logos
mystery make_counter() {
    inscribe count = 0;
    offer mystery () -> HolyInt {
        amend count = count + 1;
        offer count;
    } amen;
} amen

inscribe tick = make_counter();
tick(); tick();
proclaim tick();                                   // ☩ 3

mystery apply_twice(f, x) { offer f(f(x)); } amen
proclaim apply_twice(mystery (v) { offer v * 3; } amen, 2);   // ☩ 18
```

Pass a mystery to share behaviour, instead of reading a caller's variables: under lexical
scoping a callee only sees its parameters, what it closed over, and globals.

## 2. The Apocrypha Guide (Safe FFI)

Apocrypha is powerful and dangerous. Treat it as a privileged boundary.

### 2.1 Security defaults and CLI controls

Default behavior is strict:

- FFI disabled unless explicitly allowed.
- Pointer-like types blocked unless explicitly allowed.
- Inferred signatures disabled unless explicitly allowed.

Relevant flags of the `logos` CLI:

- `--unsafe-ffi`: enables permissive FFI baseline policy.
- `--allow-lib LIB` / `--allow-func LIB:FUNC`: allow one library, and whitelist individual functions in it (`--allow-func m:cos` implies `--allow-lib m`). A library allowed without any `--allow-func` exposes no functions.
- `--allow-unsafe-pointers`: allows pointer-like FFI types such as `Text`/`String`.
- `--allow-inferred-ffi-signatures`: allows runtime arg-type inference when a declaration omits params, and untyped parameters or an omitted return type (which then default to `Float`). Without it such declarations are rejected.
- `--require-os-sandbox-for-ffi` with `--sandbox-attestation-env`: requires sandbox attestation before loading any foreign library. This is an *attestation*, not detection: Logos only checks that the named environment variable holds a recognised value (`seccomp`, `landlock`, `appcontainer`, …). Whoever launches Logos must actually apply that sandbox; the flag guards against forgetting to, not against a launcher that lies.

Note on naming: this guide uses the CLI spelling (`--allow-unsafe-pointers`). Some prose may refer to the internal setting as `allow_unsafe_pointers`.

### 2.2 Type mapping between Logos and C (`ctypes`)

Current runtime mappings (`FFIManager.get_ctype`):

- `HolyFloat`, `Float`, `Double` -> `ctypes.c_double`
- `HolyInt` -> `ctypes.c_longlong` (64-bit `long long`)
- `Int` -> `ctypes.c_int` (C `int`, 32-bit), so `abs(n: Int) -> Int` matches `int abs(int)`
- `Bool`, `Verily`, `Nay` -> `ctypes.c_bool`
- `Text`, `String` -> `ctypes.c_char_p` (raw pointer boundary)

Security note on types:

- Declaring an unknown or unsupported FFI type name will strictly raise a `SecurityError` immediately, preventing unsafe implicit double fallbacks.

Argument marshalling behavior:

- `Text`/`String` args are UTF-8 encoded to bytes for `c_char_p`.
- Floating parameters accept any number; integer parameters (`Int`, `HolyInt`) accept only whole numbers that fit the C type, otherwise a `LogosError` is raised instead of truncating.
- With inferred signatures, a `HolyInt` argument is passed as `long long` and a `HolyFloat` as `double`; any other value is an error. Declare the signature when the C function takes `double` (inference cannot know that `cos(1)` means `cos(1.0)`).

### 2.3 Prefer explicit signatures over inference

Good:

```logos
apocrypha "msvcrt" mystery puts(s: Text) -> HolyInt;
```

Run it with `logos prog.lg --allow-func msvcrt:puts --allow-unsafe-pointers` (Windows; on Linux the C library is `c`, e.g. `--allow-func c:puts`).

Risky/less safe (inferred arg types at call time):

```logos
apocrypha "msvcrt" mystery puts() -> HolyInt;
# calling puts("hi") now depends on inferred signatures policy
```

Inference is blocked unless `--allow-inferred-ffi-signatures` is set.

### 2.4 Why external DLL bindings are dangerous

Binding directly to external DLLs (for example `msvcrt`) can break memory safety if contracts are wrong.

Common failure modes:

- Ownership mismatch: function returns memory that must be freed by matching allocator.
- ABI mismatch: wrong parameter or return type corrupts stack/register state.
- Pointer lifetime bugs: using stale `char*` or invalid buffers.
- Variadic functions: hard to call safely without exact ABI handling.

Logos already blocks many dangerous symbols (for example process-spawn/load-library families), but this is not a complete safety proof.

### 2.5 Recommended safe FFI posture

- Use explicit Apocrypha signatures.
- Restrict to pure/stateless numeric functions when possible (`cos`, `sqrt`, `abs`).
- Avoid pointer-heavy APIs unless unavoidable.
- Enable `--allow-unsafe-pointers` only when required.
- Run untrusted scripts under OS sandboxing and require attestation for FFI.

Example hardened launch:

```bash
uv run logos programs/main.lg \
  --unsafe-ffi \
  --require-os-sandbox-for-ffi \
  --sandbox-attestation-env LOGOS_OS_SANDBOX
```

## 3. Project Structure with `tradition`

### 3.1 Import path resolution model

`tradition "..."` is resolved relative to the importing file, not global process CWD.

This means imports remain stable when launching from different directories.

Imports may only resolve inside the entry script's directory, the bundled canon (`std:` imports, `src/logos_lang/lib/`),
or directories granted with `--import-root DIR` (`SecurityContext.import_roots`).
Anything else raises a `SecurityError`. A cyclic import receives the partially loaded
module; its exports become visible once the cycle finishes loading.

### 3.2 Direct import vs alias import

Direct import:

```logos
tradition "math.lg";
```

- Exports are merged into the current scope as protected ModuleFunction bindings, meaning they always execute in their native module interpreter context.
- The module's declared global types and icon schemas come along: a global declared with another type, or an icon of the same name with a different schema, is an error.
- Inside a mystery or block, a direct import binds locals (like `inscribe`), never outer variables.

Alias import:

```logos
tradition "math.lg" as Math;
proclaim Math.value;
proclaim Math.square(4);
```

- Exports are namespaced under alias; call exported mysteries as `Alias.name(args)`.
- Only the alias is bound: the module's global types and icon schemas stay in its namespace, so two aliased modules may both declare `count` with different types. Icon values the module returns are still checked against its schema (closed records).
- The namespace is closed: `amend Alias.x = v;` must name an existing export and honour its declared type, and `Alias["x"]` indexing is rejected.
- Better for large programs and collision prevention.

Recommended default for multi-file projects: alias imports.

### 3.3 Suggested layout for larger projects

```text
programs/
  main.lg
  domain/
    billing.lg
    users.lg
  infra/
    io.lg
    ffi_math.lg
```

The bundled canon ships inside the package (`src/logos_lang/lib/`: `canon.lg`, `genesis.lg`,
`numeri.lg`, `psalms.lg`, `processions.lg`, `diptychs.lg`, `scriptorium.lg`) and is imported by name with the
`std:` scheme, wherever the program lives:

```logos
tradition "std:processions" as P;
tradition "std:diptychs" as D;
```

In `main.lg`, prefer explicit aliases:

```logos
tradition "domain/billing.lg" as Billing;
tradition "domain/users.lg" as Users;
tradition "infra/io.lg" as IO;
```

### 3.4 How ModuleManager prevents cyclic import loops

`ModuleManager` uses two internal sets keyed by absolute path:

- `_modules`: cache of fully loaded modules.
- `_loading`: modules currently being loaded.

Behavior:

1. If path is already in `_modules`, cached module is returned immediately.
2. If path is in `_loading`, a partial empty module is returned to break recursion.
3. Otherwise the module is parsed/evaluated, exports are captured, and result is cached.

Why this matters:

- Prevents infinite recursion from A -> B -> A cycles.
- Prevents repeated work by reusing cached module objects.

Cycle caveat:

- During a cycle, back-edge imports may see partial exports until the first load completes.
- Avoid top-level cross-module initialization that depends on symbols from a module that also imports you.
- Prefer computing dependent values inside `mystery main()` or dedicated init mysteries after imports settle.

### 3.5 Practical import hygiene checklist

- Keep top-level code in traditions minimal (declarations and mystery defs).
- Put side effects in explicit mysteries called from `main()`.
- Use alias imports by default.
- Avoid relying on overwrite order from direct imports.
- Keep filenames stable and paths explicit.

---

If you are new to Logos, start with:

1. `examples/smoke_test.lg`
2. `examples/ffi_typed_test.lg`
3. `programs/main.lg`

Then apply the idioms in this guide as your baseline style.