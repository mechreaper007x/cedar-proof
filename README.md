# Cedar

A native C17 experimental proof checker and finite-domain compiler, designed for transparent verification, bounded resource usage, and reproducible regression testing.

Cedar checks a supported subset of the AnTT textual core. Its separate finite-domain compiler evaluates and generates C for a restricted program fragment. The checker has no external library dependencies beyond the C standard library.

**Status:** Active research and development; incomplete and unaudited. Cedar is not a production proof system and does not certify arbitrary programs. A passing regression suite is not a proof of soundness.

[Anthropic Rattle](https://github.com/anthropics/rattle) is the original comparison target and source of the pinned compatibility fixtures. Cedar's independent C implementation is not affiliated with Anthropic and does not yet cover all of Rattle's semantics.

[Build](#build) · [Implemented fragment](#implemented-fragment) · [Validation](#validation) · [Contributing](CONTRIBUTING.md) · [Security](SECURITY.md) · [Accessibility](ACCESSIBILITY.md)

## Build

    cc -std=c17 -Wall -Wextra -O2 cedar.c -o cedar
    ./cedar < examples/basic.antt
    ./cedar < examples/nat.antt
    ./cedar < examples/records.antt
    ./cedar < examples/path.antt
    ./cedar < examples/declared.antt
    ./cedar < examples/indexed.antt
    ./cedar < examples/list.antt
    ./cedar < examples/square.antt
    ./cedar --nf sixteen < upstream/antt/fixtures/accept/signatures/Nat.core.antt

Exit 0 means this implementation checked all input declarations. Exit 1 covers diagnostics and limits. Treat any other exit as inconclusive. Axioms are disabled by default. The diagnostic mode `--allow-axioms` reports each declared assumption and marks the result conditional. No proof is supplied for such assumptions.

### Diagnostic and memory reports

Use `./cedar --diagnostic-tsv --stats --allow-axioms < file.core.antt` to reproduce the corpus runner. Both switches are optional and write to stderr. A failure emits an `@cedar` record with category, source line, C rule and escaped declaration before the human-readable message. The runner compares typed errors directly. For older `Unclassified` rules it checks a whitelist of exact messages and the declaration. Parse matches require an explicit parser error. Source validation checks UTF-8 before discarding comments. The range table in unicode_ranges.h combines the pinned AnTT Unicode 15.1 data with control and whitespace ranges. See LICENSE-UNICODE.

Successful checks emit an `@stats` row. The metrics.tsv artifact records retained and peak term slots (both include sentinel zero), cumulative allocations including reused slots, peak reserved cofibration slots, maximum traversal depth and total charged steps. Arena counters measure logical usage. The separate cgroup peak includes compilation, other tools and the test harness.

The term arena reserves 4,194,304 slots. Each slot uses 12 bytes including the tag, scope bound, display hint and two 32-bit payloads. This layout reserves 48 MiB instead of the earlier 60 MiB with separate metadata arrays. The [instrumented corpus](https://github.com/mechreaper007x/cedar-proof/actions/runs/52351641343) recorded a high of 2,293,576 simultaneous slots in CoeCompositeCofibrationVariableTube, which allocated 4,876,304 terms over the check. These figures exclude the stack, auxiliary tables and the rest of the toolchain.

### Surface definitions and diagnostic coverage

An unmarked definition is abstract. A line such as `unfolding a b` between the signature and the first clause opens those definitions for the body. Their dependencies are included transitively. A fresh context prevents that permission from reaching later declarations. An `abbrev` without dependencies is transparent. One with dependencies unfolds only where its dependencies are available. The internal limit is 256 abstract symbols. Once the entire module passes, `--surface --nf` unfolds all checked definitions for display. This happens after proof checking.

The [bounded surface run](https://github.com/mechreaper007x/cedar-proof/actions/runs/53337837394) checked 182 of 877 positive surface fixtures successfully. Of these, 171 were closed and 11 depended on declared axioms. All 54 available normal forms matched. Cedar refused all 707 negative fixtures and matched the expected category and declaration for 166 of them. The other 541 reasons remain unconfirmed. No probe hit a resource limit. The bounded job peaked at 1.5M in the systemd cgroup summary (0B swap) with `MemoryMax=3984588800`. CI fails if any probed surface input hits a resource limit. See the surface diagnostics artifact for the failing rule and line of each refusal.

In surface mode Cedar first checks a small prelude as ordinary core source. It provides `Id`, `refl`, `J`, `tr`, `Unit`, `tt`, `Path`, `IsProp` and `IsSet`. A file may shadow these names. Use `Prim.Id` or `Prim.refl` to select the original through the unshadowed qualifier. Some uses still require explicit universe levels.

Tuples elaborate to records with consecutive numeric labels. Each component is checked at the type determined by the earlier values. An unannotated `let` requires an inferable right-hand side. The kernel reuses checks of active let bindings when the term, context, and face assumptions are identical. There are 64 cache slots. A cache miss takes the ordinary checking path.

Record fields and constructor signatures can use earlier parameter types for universe inference. A grouped dimension binder such as `(i j : 𝕀) → A [ ]` describes a square with no prescribed faces. For specified faces the kernel checks agreement on overlaps. The surface parser distinguishes paths inside constructor arguments from boundaries on the constructor result. A `where` keyword on its own indented line or at the end of a simple equation introduces typed local helpers in declaration order. A helper can capture enclosing variables and use earlier helpers. For data with uniform parameters, a helper may split on a constructor argument and recurse on an immediate recursive field while keeping earlier arguments fixed. Each helper is checked even if unused. Nested blocks and mutually recursive helpers remain unsupported. Anonymous modules with explicit typed parameters support nesting. Inside a module, references to earlier members automatically receive their shared parameters. Outside, callers supply those parameters explicitly. Functions can capture dimension and cofibration parameters. Data and record declarations require ordinary parameter types. Module universe binders are captured before term parameters. A published data or record type can infer a single universe from its first type argument. Constructor patterns pass the declared universe levels and uniform arguments to the kernel eliminator. A split on one sort of a mutual group uses a constant `Unit` motive for each sibling. A field of another sort cannot supply a recursive call to the current function. A leading `unfolding` line in an anonymous module applies to ordinary definition bodies in that scope and its nested modules. Signatures and abbreviations receive no inherited openings. Local fixity declarations and mutually recursive functions remain unsupported. The mutual function block in `CopiesUnderAFace` is one example.

Surface `com` checks the original tubes and cap in a partial section before transport, so an equality at the target cannot hide disagreeing inputs. It transports the cap and each tube into the target type before homogeneous composition. For named functions with explicit parameters and proof obligations, Cedar inserts omitted proof arguments and checks that the current assumptions entail each condition. A blank following a checked prefix can be inferred from the next argument's indexed data type.

Surface data declarations support typed implicit uniform parameters. In constructor signatures Cedar inserts omitted uniform arguments from the declaration context. Outside the group, callers can supply these arguments in braces or let Cedar infer them from the next explicit argument’s type. Constructor fields also accept named arguments such as `cons {n = zero} x nil`. A missing index may come from a later field’s type or from the expected result. Inference looks inside applications of data types, record types and constructors. It never assumes an arbitrary function is injective. A surface `mutual` data block shares one kernel signature. Use identical parameter text across sorts and one line per header and constructor. The current bound is 128 constructors across the group. Mutual function blocks require further work.

For binary operators with a leading implicit type, Cedar can infer that type from a scoped operand or a monomorphic application. A single universe variable can be supplied from the operand type’s declared universe. A bare proof can take implicit arguments from matching positions in its expected result. The kernel checks the complete application, including repeated arguments. These rules cover simple reflexivity proofs. Prefix calls can infer one universe from a direct type argument. For a callback of type `A → B` followed by a value of type `A`, Cedar can specialize a named callback and infer `B` from its declared result. For a parenthesized lambda followed by a value, Cedar can infer a shared input type for all lambda parameters when the callback signature requires it. The value must have a known type. After an explicit prefix, Cedar can infer a hidden value from a direct endpoint of a path lambda supplied after a callback. The kernel checks both endpoints and the callback against the specialized signature. Two hidden types at a shared universe can be determined by two direct arguments or by a callback domain and a value. A partial callback must satisfy its proof obligations at the call site. For a callback of type `(x : A) → B x → R`, Cedar can infer a hidden family `B` by abstracting the supplied callback’s second domain over `x`. For a path applied to one coordinate, Cedar specializes the path family at that coordinate. Typed `let` bindings also supply operand types within their scope. Projection inference substitutes earlier fields into dependent field types. Inside a constructor boundary, a point constructor can supply its group’s uniform parameters to composition inference. A callback’s first binder can carry a written input type. For a partial call with one hidden type, the expected function domain can supply that type. General unification and placeholders constrained by later module parameters remain open.

In a call such as `project _ p`, the declared type of `p` can determine the missing argument when it occurs directly in a matching data or record type. Cedar unfolds outer type aliases and leaves ambiguous arguments under function calls unsolved. The kernel checks the full application. Before reducing large type indices, it compares up to 64 differing nodes for structural identity. A failed comparison falls back to ordinary conversion.

### Experimental surface clauses

Run `./cedar --surface --nf sum` with this example on standard input.

```text
data N : Type 0 where
  z : N
  s : N → N
abbrev add : N → N → N
add z y = y
add (s x) y = s (add x y)
abbrev sum : N
sum = add (s z) (s (s z))
```

The result is `s (s (s z))`. Path constructor clauses bind dimensions after ordinary fields and produce a cube whose faces the kernel checks against earlier methods. Leading implicit parameters can be captured by the split, and recursive calls can leave those parameters implicit.

The right-hand side can also use `elim x [ z ↦ z | s (m → h) ↦ s (s h) ]`, where `h` is the induction hypothesis. The lambda form `elim [ … ]` introduces the subject. In `elim [ … ]`, the goal may depend on the new subject. With `elim x [ … ]`, the goal stays fixed across cases even if it mentions `x`. Use `elim x as P [ … ]` to give an explicit dependent motive. Cedar can also infer motives for distinct variable indices in the lambda form, and constant motives when each constructor lands at fresh fields. For mutually defined data, supply a motive for each sort in declaration order, or a single motive for the selected sort. The other sorts then use `Unit` and cannot provide named hypotheses. Local cases are currently flat.

For an indexed family, a clause split can abstract distinct variable indices. The constructor refines those variables in each branch. A recursive call must agree with the index of the child it uses. A split at `Id A a b` can refine `b` to `a`. A split at `Id A a a` cannot abstract `a`, which is already a uniform parameter. For a single index such as `s n`, Cedar can also select a result type by elimination on a plain index type. At other constructors the type reduces to `Unit`. This supports omitted, incompatible branches such as the empty case of a nonempty vector. General index equations, including nested inversion and transport of dependent contexts, still require work.

For one unindexed inductive argument, Cedar elaborates a flat split into the kernel eliminator. Ordinary variable patterns may precede the split. For example, `plus a (s b) = s (plus a b)` recurses on the second argument. Earlier parameters must refer to the same binders at every recursive call. A local variable that shadows one of those names cannot stand in for it. Each constructor needs a single branch. Direct recursive calls on immediate recursive fields become references to the corresponding induction hypotheses. Trailing variable arguments are bound inside each branch. The kernel checks the generated term before the definition becomes available. Recursive calls on arbitrary computed arguments and general implicit inference remain unsupported.

For independent argument types, Cedar also compiles multiple columns and nested constructor patterns into a tree of eliminators. A result can mention a captured module parameter, an outer variable of a local helper, or a fixed leading implicit parameter. The tree preserves clause order, checks coverage, and rejects unreachable rows. To support deeper recursion on ordinary inductive data, the motive can return a tuple containing the answer and results for a finite set of descendant paths. For example, the branch for `s (s n)` can project the result at `n` from the hypothesis for `s n`. A projection is available only after the branch has matched every constructor on its path. Missing children contribute padding that a recursive call cannot select. Every method and projection is type checked by the existing kernel. This path currently allows at most 32 arguments, 128 rows, 192 columns including expanded fields, and 40 nested splits.

Surface mode also parses declared binary `infix`, `infixl` and `infixr` operators with precedence 0–4,294,967,295, multiple operators per declaration and multi-character symbols. Operator clauses with variable patterns and direct recursion on immediate recursive fields are elaborated; several mixfix and nested-pattern forms are still unsupported.

## Implemented fragment

- Dependent functions, numbered predicative universes, typed local bindings, ascriptions, transparent definitions and substitution with de Bruijn indices.
- First-order data with a telescope of uniform parameters and an index telescope at one declared level. External field types and index terms are checked over the parameters and earlier external fields only: each such universe is absorbed by the declared level, this sort is not mentioned, and earlier recursive fields are not referenced. Constructor results must apply the sort to the uniform parameters in order. Elimination builds a motive over the indices, constructor branches with induction hypotheses at each recursive field's own indices, and the index arguments; constructor applications are checked by verifying their result indices against the expected sort application. The checker also handles selected mutual declarations, universe parameters, dimension binders and constructor boundaries. The boundary checker distinguishes constructor faces from the compound conditions of composition tubes. The natural number example relies on computation under a type family.
- Checked coercion congruence compares `coe` and `fcoe` at the line's source type, and `tcoe` at the declaration's actual level instance with pointwise parameter lines, the sequential dependent source-index telescope and the source principal. It does not equate unrelated principals or add constant-line regularity.
- Anonymous dependent records with ordered fields, flat dependent products, projections and eta conversion. The records example unpacks an existential package.
- Declared nominal records over uniform parameters. Field types are checked over the parameters and earlier fields before the record name exists, and each field universe must be absorbed by the declared level (l_A ≤ l). A declared record converts neither to an anonymous row nor to another declared record with the same fields. Level parameters and anonymous parameters are refused.
- Path and PathP with both endpoint checks. Dimension functions are distinct from ordinary types. Unary Ext supports explicit endpoint faces. Higher-dimensional Ext includes partial face systems and checks coverage where needed. Conversion is incomplete, especially for neutral terms.
- Plain data composition (G1) projects matching constructors under each explicit disjunct. Fields that mention earlier fields in their written domains are transported along the earlier fillers. The equality check for composition tubes compares coverage in both directions and checks bodies in the corresponding face contexts.
- Empty-type equality (E5) applies at a fully applied, unindexed sort after its declaration closes without constructors. An empty assumption alone gives no equality at another type.
- Transport across formal composite types (HU2) has a general face-by-face construction for variable endpoints and newly appearing target sides, including stable cofibration disjuncts, universally equal composite endpoints, and the equal-transport-endpoints correction. The existing distinct-constant-endpoint fast path preserves established readback; unsupported cofibration expressions remain stuck rather than being approximated.
- Fixed limits on nodes, definitions, names, input size, reduction fuel and recursion. The traversal depth limit is 640 and the context has 832 slots, including the body slot. Each declaration gets a budget of 4,000,000 steps. Data declarations support 160 uniform parameters, 128 indices and 128 fields per constructor. Boundary scopes distinguish term and dimension binders across all 832 positions. Completed cofibration splits release unused clause slots before nested checks. The checker reclaims temporary terms after each declaration. Exceeding a limit is a failure.

## Validation

The GitHub Actions job bounds compilation and suite execution at 3,984,588,800 bytes with swap disabled. It checks cgroup settings and reads memory.peak. Checkout and artifact transfer run outside the group. Smoke checks run with GCC, Clang and a sanitizer build. The compatibility sweep uses an optimized Clang binary with an explicit assumption flag. Reproduce by checking out upstream commit 3237c1496bb7566637d2bacf51c67d8c984d4e56 as upstream/ and running bash tests.sh and bash corpus.sh after compilation.

The report compatibility.tsv lists every pinned kernel accept/reject input. Closed and conditional acceptances are separate. The type error category requires both the diagnostic kind and declaration name. Rejections for unsupported syntax do not establish correctness. For accepted closed cases with a normal-form sidecar, normal.sh compares the rendered output with the pinned text after trimming trailing whitespace. The experimental `--surface` mode accepts a subset of surface syntax. The surface.tsv inventory tracks 2,058 regular sources and 16 symlinks separately. For the 877 explicitly marked positive inputs it records checker results and compares available normal forms for closed definitions. The runner also checks 707 regular negative inputs with assumptions enabled. An unexpected acceptance fails CI. A refusal alone does not establish a correct diagnosis. Library, report and unmarked files remain unprobed. A green job is a regression signal. The checker is unaudited and should not be used to certify software.

## Remaining work

Work remains on general inductive families, higher inductives, cubical composition, cofibrations and universe polymorphism. The full toolchain also needs elaboration, tactics, library replay, ownership checking, proof generation, a general compiler and a runtime. The current tests give no memory estimate for the full system. Dependent product and dimension-dependent path normal forms retain scoped binder names; both B6 indexed-family sidecars match the pinned reference.

CI checks 2,291 individual outcomes in baseline.txt. The [reference run](https://github.com/mechreaper007x/cedar-proof/actions/runs/52351187468) accepted all 1,114 valid core fixtures, including 1,012 closed examples and 102 conditional on assumptions. All 92 checked normal forms matched. Cedar rejected all 1,177 invalid fixtures. All 1,177 rejections matched the requested category and each explicitly named declaration. The compatibility artifact contains unresolved.tsv with a header only. A resource limit never counts as a matching diagnostic.

Compilation and testing peaked at 313,311,232 bytes with swap disabled and zero OOM kills. The bounded job ran for about 62 seconds. The separate compiler sweep covered 1,245 unlinked program files. Five passed functional checks and one passed safety checks alone. Cedar reported 1,192 unsupported files and 47 unclassified refusals. The linked examples run separately.

Substitution stores a conservative bound on free variables in one byte per arena slot. The checker skips a subtree only when all its variables fall below the current cutoff. Unknown bounds use the ordinary traversal. The tests compare weakening and substitution against an independent index calculation for 31,304 combinations of binder depth, index, cutoff and operation.

Universe literals are limited to 16,777,216. Substitution can produce larger levels, so the kernel uses checked 64-bit constants and offsets. Level expressions permit up to 640 nested groups, 64 simultaneous level binders and eight distinct variables per normalized maximum. The file has separate limits of 8,192 fresh level names and 8,192 interned forms.

## Finite program compiler

    cc -std=c17 -O2 finite.c -o finite
    ./finite --emit-c < examples/dispatch.rt > generated.c
    cc -std=c17 generated.c dispatch_oracle.c -o compare
    ./compare

The root and its dependencies can contain up to 32 functions in total. Each takes up to six Boolean or byte inputs passed by value, shared reference or independent mutable reference, with a maximum of 1,048,576 input tuples per function. Bodies support scalar returns, conditionals, checked byte arithmetic (`+`, `-`, `*`, `/`, `%`), assignments and lexically scoped scalar bindings. A `let mut` local supports `=` and checked byte `+=` and `-=`. Writing the same local inside its compound assignment operand remains unsupported. Contracts support nonnegative sums, products and integer division up to the C `int` limit. An evaluated zero divisor in a contract or an out-of-range intermediate stops verification. A local stores the initializer's value once, including when a later statement changes its source.

A function can pass scalar values, shared references and independent mutable parameters to earlier helpers, including linked public helpers. Pass a mutable slot as `x` or `&mut *x`. Arguments evaluate left to right. Once exclusively borrowed, the slot cannot be read, modified or borrowed again by later arguments until the call returns. A compound assignment allows reads of its target but rejects writes to it during the right-hand expression. Shared parameters (`&u8` or `&bool`) support reads through `*x`. Pass a reference directly, reborrow with `&*x`, or borrow a scalar parameter, local or literal with `&`. Multiple readers may share a slot. Writes are blocked through the last argument of the call, including inside nested calls. The emitted C passes scalar snapshots and writes back only mutable parameters.

Contracts read a shared input as `x.now` in both `requires` and `ensures`. Mutable inputs use `x.old` for the initial value and `x.new` for the final value in `ensures`. A caller must satisfy the helper's precondition at the point of the call.

Escaping references, general ownership analysis, recursion, forward calls, unbound external declarations and automatic crate discovery remain unsupported. The verifier checks every function, including unused ones. For a called helper it caches the result of each admissible input tuple. A caller reaching an excluded tuple produces a counterexample. Each table uses two bytes per tuple for the encoded result plus one byte per mutable parameter for its final value. A successful call copies these values back to the corresponding caller slots. Tables are released after their last caller. The compiler emits direct calls in C.

    ./finite --emit-c < examples/calls.rt > calls.c
    cc -std=c17 -c calls.c

To link files, supply each dependency in order with `--link NAME FILE`. The root file comes from standard input and must define a function. Linked modules can re-export earlier public functions with `pub use helpers::{first, second};`. Ordinary `use` stays private. Grouped imports and re-exports reuse the original function and its call table. For example, after checking out the pinned upstream fixtures, run

```sh
./finite --link helps upstream/rattle/tests/prover/linked/helps/src/lib.rt --emit-c > linked.c <<'RT'
use helps::at_most;
fn cap(x: u8) -> u8 ensures { result ≤ 10 } { at_most(x,10) }
RT
```

The root can also call `helps::at_most(x,10)` directly. Only public functions in previously supplied modules are visible across files. Verification includes unused functions. Only reachable dependency helpers enter the generated C, with internal linkage. CI exercises a three-file chain against all 65,536 pairs of byte inputs.

To check a supplied implementation of an external interface, use the following command with the pinned upstream checkout.

```sh
printf '%s\n' 'pub fn small() -> u8 ensures { result ≡ 7 } { 7 }' > provider.rt
base=upstream/rattle/tests/prover/linked
./finite --bind declares "$base/declares/src/lib.rt" provider.rt --emit-c < "$base/calls/src/lib.rt" > twice.c
```

The interface must be a single `unsafe extern "Rattle"` block of `pub safe fn` declarations. Cedar generates a forwarding function per declaration and checks every admitted tuple against the supplied public implementation, including its precondition and any writes. Extra implementation exports are hidden. The resulting claim covers that concrete implementation only. Each forwarding function counts against the function budget.

The last root declaration provides `cedar_call`. Earlier root declarations use `cedar_fn_N`, where N is the zero-based function index across all files. A function without an `ensures` or `spec` clause needs an explicit safety attribute and is counted separately.

Explicit scalar contracts support the following restricted form.

```text
fn inc(x: u8) -> u8
    spec { λ run. total (λ _ _. panics_only_if ⊥)
           (λ _ x. x < 255) run (λ _ x result. result ≡ x + 1) }
{ x + 1 }
```

The first lambda argument in each predicate ignores the call context. Subsequent input names must match the declaration in order or use `_` to hide an unused binder. Hidden names cannot occur in that predicate. Total contracts accept `no_effects` and `panics_only_if ⊥` in the closed scalar fragment. Cedar rejects combinations of explicit specs and safety marks. Cedar also accepts `partial` with `any_effects` and still needs a return value for each admissible input to build the call table. A possible arithmetic panic in that case is reported as unsupported. Other effect policies and general lambda expressions remain outside the fragment.

The compiler enumerates the full domain and refuses larger functions. Exit 1 means invalid, unsupported or vacuous. Exit 2 reports a counterexample. The evaluator and code generator are separate from the AnTT core checker. They do not establish equivalence to upstream semantics.

Generated cedar_call takes a writable byte array of the declared length and a distinct return slot. It returns zero on invalid calls and checks the precondition before committing mutations. CI compiles both implementations, exercises every dispatch input and admissible repeat call, and checks four mutated programs plus byte overflow.

programs.tsv inventories individual upstream test files without linking crates. Each verdict reflects only this finite dialect. Some upstream files are intentionally invalid. CI checks the claim category of each of six pinned programs individually. Both explicit specs are also tested with a false postcondition, which must give a counterexample and emit no C. The log groups the most frequent first diagnostics for the remaining programs. This survey does not assign compatibility credit.

## End-to-end checks

The generated code uses straight-line statements, branches and local state instead of output tables. On success it commits updates to writable slots. It cannot certify the JavaScript service or its concurrency model. The upstream.sh checks build four original main functions including claims/total_spec and claims/partial_spec, at_most and the two-function prover/dev example with both native compilers. For at_most, the comparison covers all 65,536 byte pairs. The claims/never_panics example provides a safety claim only.

A finite compiler refusal exits with status 1. The survey distinguishes unsupported features, resource limits, errors in the finite fragment and unclassified parser failures. A counterexample exits with status 2. CI checks that refusals and counterexamples leave the generated C file empty.

CI publishes compatibility.tsv, unresolved.tsv, normal.tsv, programs.tsv and generated.c together. Counts in the job summary describe this pinned corpus. There is no automatic waiver for a time limit, an unsupported operation or a mismatched outcome.
