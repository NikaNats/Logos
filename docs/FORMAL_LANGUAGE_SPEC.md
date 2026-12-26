# Logos Formal Language Specification (Dogma)

Version: 1.0-draft
Status: Normative for language behavior; implementation-independent

This document defines the Logos language independently of any specific runtime, parser generator, or host language.
An implementation in Rust, C++, WASM, or Python should be able to conform to this specification without reading implementation source code.

## 1. Conformance Scope

A conforming implementation MUST provide:

- Lexical and syntactic acceptance/rejection consistent with the EBNF in this document.
- Expression precedence and associativity consistent with this document.
- Type compatibility and coercion behavior consistent with this document.
- Scope, shadowing, and mutation behavior consistent with this document.
- Tail-call trampoline behavior semantically equivalent to this document for eligible tail calls.

## 2. Lexical Conventions

### 2.1 Character Classes

- Letter = any Unicode letter (`A`, `ა`, `λ`)
- Digit = 0-9 (number literals); identifiers also admit other Unicode digits
- Underscore = _
- Mark = a combining mark in U+0300-U+036F or U+0483-U+0487 (accents, the Slavonic titlo)
- WordChar = Letter | Digit | Underscore | Mark

### 2.2 Identifiers

Identifier syntax:

- Identifier = (Letter | Underscore) , { WordChar }

This means:

- First character: letter or underscore
- Remaining characters: letters, digits, underscores, combining marks
- Identifiers are compared in Unicode normalization form C, so an accented letter is the same
  whether it was typed as one character or as a letter and a mark.
- A mystery's name has no capital letters and an icon's name starts with one. In a script
  without capitals (Georgian, Hebrew) any letter satisfies both rules.

### 2.3 Literals

- Number literal: decimal integer or decimal floating literal (for example: 12, 12.5)
- String literal: double-quoted text supporting escape sequences (e.g., `\"` for embedded quotes, `\n` for newlines, `\t` for tabs, and `\uXXXX` for unicode points)
- Boolean literals: Verily, Nay

### 2.4 Comments and Whitespace

- Whitespace is insignificant except as a token separator.
- Single-line comments are introduced by either # or // and continue to end-of-line.

### 2.5 Reserved Words

The following tokens are reserved as language keywords and MUST NOT be parsed as ordinary identifiers in keyword position:

- proclaim
- inscribe
- amend
- apocrypha
- mystery
- tradition
- as
- chant
- discern
- otherwise
- vigil
- confess
- icon
- contemplate
- aspect
- offer
- silence
- amen
- transfigure
- into
- supplicate
- write
- Verily
- Nay
- and
- or
- not
- litany
- in
- dismiss
- again
- diptych
- intone

## 3. Formal EBNF Grammar

The grammar below is normative and intentionally independent from parser implementation details.

```ebnf
Program         = { Statement } ;

Statement       = ProclaimStmt
                | InscribeStmt
                | AmendStmt
                | ApocryphaStmt
                | TraditionStmt
                | ChantStmt
                | LitanyStmt
                | DismissStmt
                | AgainStmt
                | DiscernStmt
                | VigilStmt
                | MysteryDefStmt
                | IconDefStmt
                | ContemplateStmt
                | OfferStmt
                | SilenceStmt
                | ExprStmt ;

ProclaimStmt    = "proclaim" , Expr , ";" ;
InscribeStmt    = "inscribe" , Identifier , [ ":" , TypeName ] , "=" , Expr , ";" ;
AmendStmt       = "amend" , Mutable , "=" , Expr , ";" ;
ApocryphaStmt   = "apocrypha" , StringLit , "mystery" , Identifier ,
                  "(" , [ Params ] , ")" , [ "->" , TypeName ] , ";" ;
TraditionStmt   = "tradition" , StringLit , [ "as" , Identifier ] , ";" ;
                  (* StringLit "std:" Name names a bundled canon book, Name = [a-z][a-z0-9_]* ;
                     any other StringLit is a path relative to the importing file *)
ChantStmt       = "chant" , Expr , Block , "amen" ;
LitanyStmt      = "litany" , Identifier , "in" , Expr , Block , "amen" ;
DismissStmt     = "dismiss" , ";" ;   (* only inside a chant or litany body *)
AgainStmt       = "again" , ";" ;     (* only inside a chant or litany body *)
DiscernStmt     = "discern" , "(" , Expr , ")" , Block , [ OtherwiseClause ] , "amen" ;
OtherwiseClause = "otherwise" , Block
                | "otherwise" , "discern" , "(" , Expr , ")" , Block , [ OtherwiseClause ] ;
                  (* a chained "otherwise discern" shares the single closing "amen" *)
VigilStmt       = "vigil" , Block , "confess" , Identifier , Block , "amen" ;
MysteryDefStmt  = "mystery" , Identifier , "(" , [ Params ] , ")" ,
                  [ "->" , TypeName ] , Block , "amen" ;
IconDefStmt     = "icon" , TypeName , "{" , { FieldDecl } , "}" , "amen" ;
ContemplateStmt = "contemplate" , "(" , Expr , ")" , "{" , CaseClause , { CaseClause } , "}" , "amen" ;
OfferStmt       = "offer" , Expr , ";" ;
SilenceStmt     = "silence" , ";" ;
ExprStmt        = Expr , ";" ;

Block           = "{" , { Statement } , "}" ;

FieldDecl       = Identifier , ":" , TypeName , ";" ;
Params          = Param , { "," , Param } ;
Param           = Identifier , [ ":" , TypeName ] ;

CaseClause      = "aspect" , Pattern , ":" , CaseBody ;
CaseBody        = Block | Statement ;
Pattern         = "_" | Expr ;

Expr            = Disjunction ;
Disjunction     = Conjunction , { "or" , Conjunction } ;
Conjunction     = Negation , { "and" , Negation } ;
Negation        = "not" , Negation
                | Equality ;
Equality        = Comparison , { ("is" | "is" , "not") , Comparison } ;
Comparison      = Sum , { ("<" | ">" | "<=" | ">=") , Sum } ;
Sum             = Product , { ("+" | "-") , Product } ;
Product         = Unary , { ("*" | "/" | "%") , Unary } ;
Unary           = "-" , Unary
                | "transfigure" , Expr , "into" , TypeName
                | "supplicate" , Expr
                | Access ;

Access          = Primary , { ("." , Identifier , "(" , [ Args ] , ")")
                            | ("." , Identifier)
                            | ("[" , Expr , "]")
                            | ("(" , [ Args ] , ")") } ;   (* call the value: make()(2) *)
Primary         = Identifier , "(" , [ Args ] , ")"      (* named call *)
                | Atom ;
Mutable         = Identifier
                | Mutable , "." , Identifier
                | Mutable , "[" , Expr , "]" ;

Args            = Expr , { "," , Expr } ;
Atom            = NumberLit
                | StringLit
                | "intone" , IntonedLit
                | "Verily"
                | "Nay"
                | "[" , [ Expr , { "," , Expr } ] , "]"
                | "write" , TypeName , "{" , [ AssignList ] , "}"
                | "mystery" , "(" , [ Params ] , ")" , [ "->" , TypeName ] , Block , "amen"
                  (* anonymous mystery: a function value *)
                | "diptych" , "{" , [ DiptychPair , { "," , DiptychPair } , [ "," ] ] , "}"
                | Identifier
                | "(" , Expr , ")" ;

DiptychPair     = Expr , ":" , Expr ;
AssignList      = Assign , { "," , Assign } , [ "," ] ;
Assign          = Identifier , "=" , Expr ;

Identifier      = (Letter | "_") , { Letter | Digit | "_" } ;
TypeName        = Identifier ;
NumberLit       = Digit , { Digit } , [ "." , Digit , { Digit } ] ;
StringLit       = '"' , { StringChar } , '"' ;
IntonedLit      = '"' , { StringChar - ("{" | "}") | "{{" | "}}" | Hole } , '"' ;
Hole            = "{" , Expr , [ ":" , FormatSpec ] , "}" ;
                  (* within a Hole, a quote or backslash is written \" or \\ *)
FormatSpec      = [ [ AnyChar ] , ( "<" | ">" | "^" ) ] , [ "0" ] , [ Width ] ,
                  [ "," ] , [ "." , Decimals ] ;   (* not empty *)
Width           = Digit , { Digit } ;
Decimals        = Digit , { Digit } ;
```

## 4. Operator Precedence and Associativity

From highest binding to lowest:

1. Postfix: named call f(args), member call x.f(args), access . and []
   (postfix forms chain left to right: `Monks.make("A").name`, `names()[0]`)
2. Unary: -, transfigure ... into ..., supplicate ...
3. Multiplicative: * / %
4. Additive: + -
5. Relational: < > <= >=
6. Equality: is, is not
7. Logical negation: not
8. Conjunction: and
9. Disjunction: or

Associativity:

- Binary operators are left-associative.
- Parentheses override precedence.

Examples:

- 2 + 3 * 4 parses as 2 + (3 * 4)
- 9 - 3 - 2 parses as (9 - 3) - 2
- not a is b parses as not (a is b)
- a or b and c parses as a or (b and c)

## 5. Statement Termination Rules

Simple statements terminate with semicolon ;

- proclaim
- inscribe
- amend
- apocrypha
- tradition
- offer
- silence
- expression statement

Structured statements terminate with amen after their syntactic body:

- chant
- discern ... otherwise ...
- vigil ... confess ...
- mystery definition
- icon definition
- contemplate

## 6. Type System Semantics

## 6.1 Canonical Type Families

- Numeric: HolyInt, Int, HolyFloat, Float, Double
- Text: Text, String
- Boolean: Bool, Verily, Nay
- Sequence: Procession
- Map: Diptych
- Void: Void, None
- Unknown runtime object category: Mystery

## 6.2 Runtime Type Classification

An implementation SHOULD classify runtime values into canonical type tags as follows:

- bool -> Bool
- integer -> HolyInt
- float -> HolyFloat
- string -> Text
- list/array -> Procession
- map (Diptych) -> Diptych
- null/none -> Void
- other host object -> Mystery

## 6.3 Assignment Compatibility

Compatibility relation Compatible(declared, actual):

- Exact match is compatible.
- Float-family declared type accepts integer-family actual type.
- Text-family declared type accepts text-family actual type.
- Bool-family declared type accepts bool-family actual type.
- Numeric-family declared type accepts numeric-family actual type, except:
  - Int-family declared type does NOT accept float-family actual type.

Implications:

- HolyFloat <- HolyInt is valid.
- HolyInt <- HolyFloat is invalid.
- Text <- String is valid.
- Bool <- Verily/Nay is valid.

## 6.4 Binary Operator Result Typing

For +, -, *, /, %:

- Text + Text -> Text
- Procession + Procession -> a new Procession (left items, then right items)
- Numeric op Numeric -> Numeric result
- Division / over numeric operands -> HolyFloat
- Modulo % over HolyInt operands -> HolyInt
- For +, -, * over numeric operands:
  - if any operand is float-family -> HolyFloat
  - else -> HolyInt
- Other combinations are type errors.

For <, >, <=, >=:

- Numeric-only
- Result -> Bool
- Other combinations are type errors.

For equality (is, is not):

- Result type -> Bool
- Equality is defined for all operand categories at language level.
- Bool values are only equal to Bool values: `1 is Verily` and `0 is Nay` are `Nay`.
  Numeric operands compare by value across the numeric family (`1 is 1.0` is `Verily`).
  Processions and icons compare element-wise under the same rule.
- `contemplate` patterns match using this same equality.

For logical operators (and, or, not):

- Every evaluated operand MUST be Bool; any other operand is a type error
  ("'and' expects Bool operands, got HolyInt").
- Result type -> Bool.
- `and` and `or` short-circuit left to right: the right operand is evaluated only when the
  left operand does not decide the result (`Nay and e` and `Verily or e` never evaluate `e`).

Conditions of `discern`, `otherwise discern` and `chant` MUST evaluate to Bool.

## 6.4.0 Loops and Loop Control

- `chant c B amen` repeats B while c (Bool) is Verily.
- `litany x in e B amen` evaluates e once and runs B once per item of a snapshot of it:
  the elements of a Procession, the characters of a Text, or the keys of a Diptych (in
  insertion order). Any other value is a type error. Each iteration binds x, untyped, in a
  fresh scope around B, so x is not visible after the loop and closures created in an
  iteration keep that iteration's x.
- `dismiss;` ends the innermost enclosing chant or litany; `again;` skips to its next
  iteration (a chant re-tests its condition). Both close every block they leave.
- `dismiss` and `again` MUST appear inside the body of a chant or litany of the same
  mystery; anywhere else (top level, a loop's condition or iterable, a mystery defined
  inside a loop) is a syntax error reported before the program runs.
- Like `offer`, loop control is not a fault: `vigil` never intercepts it.

## 6.4.0.1 Diptych (map)

- `diptych { k1: v1, k2: v2 }` builds a map. Keys MUST be Text or HolyInt (Bool and
  HolyFloat keys are type errors); a repeated key in a literal is an error.
- `d[k]` reads an entry (missing key: runtime error naming the key); `amend d[k] = v`
  adds or replaces one. `d.k` is never valid, for reads or writes.
- A Diptych equals only another Diptych with equal entries; it is never an icon.
- `measure(d)` is its entry count. It prints as `diptych {"key": value, …}`.

## 6.4.0.2 Indexing (`x[i]`) and printing

- Only a Procession, Text or Diptych can be indexed. A Procession or Text index MUST be a
  HolyInt (Bool and HolyFloat indices are type errors, never coerced); negative indices
  count from the end. Out-of-range indices are runtime errors.
- `amend x[i] = v` is valid for a Procession or Diptych. Text is immutable. Icons and alias
  namespaces are never indexable (read and write them with `.name`, which applies the
  underscore, field-type, closed-record and module-type rules).
- Void prints as `Void`, an icon as it is constructed (`Monk { name = "Antony" }`) and a
  mystery as `<mystery name>`.
- `proclaim` prints Text raw; Processions and Diptychs print in Logos notation at every
  depth (`[Verily, "x"]`, `diptych {"k": [1]}`). A value that contains itself prints the
  repeated reference as `[...]` / `diptych {...}`, and `is` on cyclic values terminates.

## 6.4.0.2a Intoned text (`intone`)

- `intone "…{e}…"` evaluates each hole left to right and yields a Text. Without a format spec
  a value reads exactly as `proclaim` prints it. An ordinary string never interpolates.
- `{{` and `}}` are literal braces. An unmatched brace, an empty hole, a comment inside a hole
  and an unknown spec are syntax errors, reported at their own line and column.
- Width pads (never cuts); numbers align right and everything else left unless `<`, `>` or `^`
  says otherwise, with an optional fill character before it. At most 1000.
- A leading `0`, `,` (thousands) and `.N` (exactly N decimals, at most 100) apply only to
  HolyInt and HolyFloat; other types are runtime errors. A HolyInt is never rounded through
  HolyFloat. `0` cannot be combined with an alignment or `,`.

## 6.4.0.3 Casts (`transfigure`)

- `into HolyInt` / `into HolyFloat` convert numbers and numeric Text (`"12"`); anything else
  is a runtime error.
- `into Text` renders the value (`transfigure 1 into Text` is `"1"`).
- `into Bool` is truthiness, not parsing: `0`, `0.0`, `""`, an empty Procession or Diptych
  and Void become `Nay`; every other value becomes `Verily`. In particular
  `transfigure "Nay" into Bool` is `Verily` (a non-empty Text). Compare Text explicitly
  (`t is "Verily"`) to parse it.

## 6.4.1 Conditional Chains

- `discern (c) B amen` without `otherwise` executes B when c is Verily and does nothing otherwise.
- `discern (c1) B1 otherwise discern (c2) B2 ... otherwise Bn amen` evaluates conditions in
  order and executes only the block of the first condition that is Verily; the final
  `otherwise` block, if present, runs when none is.

## 6.4.2 Member Calls

- `x.f(args)` reads member `f` of `x` with the same rules as attribute access (underscore
  members are forbidden) and calls it. The usual case is a function exported by an alias
  import: `tradition "std:numeri" as Numeri; Numeri.max(1, 2);`.
- Only Logos aggregates (alias namespaces and icon/aggregate values) have callable members,
  and only Logos functions are callable through them; members of other values (Procession,
  Text, functions, host objects) are never callable.
- Calling a member that is not callable is a runtime error naming the member.

## 6.5 Icon Typing: Nominal Schema with Closed Record Behavior

Icon declarations introduce named schemas of typed fields.
Construction by `write IconName { ... }` uses the selected icon schema.

Construction-time guarantees:

- All declared schema fields MUST be provided and satisfy declared types.
- Rejects any undeclared extra fields (strict closed record behavior).
- Only declared icons can be written: `write HolyInt { … }`, `write Module {}` and other
  built-in type names are errors, and built-in type names cannot be declared as icons.
- Field names starting with `_` are reserved (the `__icon__` nominal tag) and cannot be declared.

Assignment-level behavior:

- Variables declared with non-canonical type names (including icon names) enforce strict nominal type matching.
- Untyped Mystery actual values are incompatible with canonical declared types and checked Nominal Icon types.

## 7. Execution and Memory Model

## 7.0 Program Entry

- A program runs its top-level statements in order. Afterwards, if the program defines a
  mystery named `main`, it is invoked once with no arguments (the CLI and test harnesses
  both do this). Imported modules never have their `main` invoked.
- `argv` is the Procession of Text arguments given after the script on the command line
  (`logos prog.lg a b` gives `["a", "b"]`; interpreter flags may appear anywhere; script
  arguments that start with `-` go after `--`).
- `env(name)` is default-deny: it returns the variable's value only for names granted with
  `--allow-env NAME` (`*` for all); any other name reads as unset (`""`).

## 7.1 Environments and Scope (lexical)

Execution uses:

- One global environment per program file (each imported module has its own).
- Local frames: a block pushes a frame for its body, and a function call runs in a fresh
  frame for its parameters.

Scoping is lexical. Every mystery (named or anonymous) captures the local frames that
enclose its definition. A call runs the body on those captured frames plus a fresh
parameter frame; the caller's local frames are not visible to the callee.

Lookup rule:

1. Search the current function's frames from innermost to outermost (its own blocks, its
   parameter frame, then the frames it captured).
2. If not found, search the globals of the file that defined the function.
3. If absent, raise unknown symbol error.

Closures:

- Captured frames are shared, not copied: a closure sees later writes to captured
  variables, and `amend` through a closure updates them for every holder.
- Each execution of a block (for example each `chant` iteration) creates a fresh frame, so a
  closure created in an iteration keeps that iteration's block variables.
- A function keeps the globals of the file that defined it, also when it is called from
  another file (a closure returned by a module, or a main-program function passed into one).

Function values:

- `mystery (params) -> Type { … } amen` evaluates to a function value. Named mysteries are
  values too and can be stored, passed and returned.
- Any expression whose value is a function can be called: `adder(10)(5)`, `fns[0]()`.
- Calling a non-function value is a runtime error naming its type. Host methods read off
  values (`xs.append`) are never callable.
- Function values are opaque (no readable attributes) and compare equal only to themselves.
- Parameters shadow outer bindings and their declared types; a typed parameter keeps its
  declared type for `amend` inside the body.

Declaration rule (inscribe):

- Declares in current local frame if one exists; otherwise in globals.
- An untyped declaration that introduces a new local shadows any outer binding and its
  declared type (the shadow is untyped). Re-declaring in the same frame keeps that frame's
  declared type.

Assignment rule (amend):

- Mutates the nearest visible binding (current function's frames, captured frames, globals).
- If symbol does not exist, raise mutation error.

Shadowing:

- Local declarations may shadow globals and outer locals.
- Popping a frame restores visibility of shadowed bindings.

## 7.2 Argument Passing and Object Identity

Argument passing follows pass-by-sharing semantics:

- Immutable scalar values (numbers, booleans, strings) behave as value-like in practice.
- Procession and Icon values are mutable aggregates and are shared by reference identity.

Consequences:

- Mutating a Procession or Icon inside a callee mutates the same object visible to caller, unless implementation explicitly copies.

## 7.3 Icon and Procession Mutation Semantics

- Procession index mutation updates the underlying list object.
- Icon attribute mutation updates the underlying object map.
- Icon field-type checks apply when mutating declared fields of recognized icon instances.
- Mutating an undeclared field of a recognized icon instance is rejected (closed record),
  including for icons with an empty schema.
- Underscore-prefixed attributes (e.g. the nominal `__icon__` tag) and attributes of
  non-Logos (host) values are never mutable. Values other than icons and alias namespaces
  (Text, numbers, Procession, functions) have no readable attributes either.
- Writing through an alias (`amend Mod.x = v`) is checked against the type the module
  declared for `x`, and `x` must already be an export: alias namespaces are closed.
- Every binding honours a type already declared for the name: `inscribe`, `amend`, a
  `mystery` definition and an un-aliased `tradition` import all fail with a type mismatch
  instead of silently replacing a typed variable with a value of another type.

## 7.4 Tail Call Optimization (TCO) Trampoline

Eligible tail calls:

- A call in direct tail-return position (offer f(...)) is trampoline-eligible when `f` is a
  mystery of the same file. Any other callee (builtin, module or foreign function) is called
  normally; its arguments are evaluated exactly once either way.
- A function that returns through a tail call still enforces its own declared return type:
  the final value must satisfy every return type along the chain, not only the last callee's.

Execution model:

- Instead of growing host call stack for each eligible tail call, runtime iterates in a loop carrying next function and arguments.

Deterministic guarantees:

- For programs where all recursion is trampoline-eligible, host recursion growth from those calls is bounded.
- Call outcome is deterministic relative to language semantics and side effects.

Non-guarantees:

- Non-tail recursive calls are not trampoline-optimized; they are limited by
  `LOGOS_MAX_RECURSION` (default 1000, at most 10000, reported as `Pride: Recursion depth
  exceeded`). An invalid or out-of-range value is an error when the interpreter starts.
  `LOGOS_MAX_TCO` bounds trampoline hops (default 1000000) and is read once at start.
- Implementations may enforce safety limits on trampoline hops.
- External effects (FFI, host I/O timing, floating-point host behavior) can affect observable behavior outside pure expression semantics.

## 7.5 Fault Handling (vigil / confess)

- `vigil B1 confess e B2` executes B1; if a runtime fault occurs, binds its message text to
  `e` and executes B2. `e` is a fresh, untyped local of B2: it shadows (never overwrites)
  any outer binding of the same name and is not visible after the `vigil`.
- Security violations (sandbox, import containment, FFI policy) are terminal and are never
  intercepted by `vigil`.
- Exhausting the host's memory is terminal and is never intercepted.
- Program halts (`depart` / `__sys_exit`) are not faults and are never intercepted.
- Runtime faults carry the source file, line and column of the innermost failing construct
  when known.

- An implementation SHOULD also report the calls a fault passed through, innermost first
  (`in max, called at prog.lg:2:10`). Like counsel, they are not part of the message.

## 7.5.1 Limits

- A Text or Procession that an operation would make longer than an implementation limit is a
  runtime fault. The reference implementation allows 50,000,000 items.

## 7.6 Syntax Errors

- A program the grammar rejects is not executed. Implementations SHOULD report the file,
  line and column of the offending token, what was found, and the tokens that could have
  appeared there (the reference implementation prefixes these messages `Syntax Heresy:`).

## 7.7 Counsel

- An implementation MAY accompany an error with advice for the program's author (the
  reference implementation prints `Counsel: …`). It is not part of the error's text: the
  variable bound by `confess` holds the message alone.

## 8. Implementation Notes (Informative)

This specification is intentionally parser/runtime agnostic.
An implementation may use recursive descent, parser generators, bytecode VMs, direct AST interpretation, or WASM execution, provided observable behavior remains conformant to this Dogma.