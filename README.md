# Cedar

C17 implementation work toward an all-C counterpart to [Rattle](https://github.com/anthropics/rattle). The implemented component is an experimental checker for a subset of the AnTT textual core. A separate finite-domain compiler processes a restricted Rattle-like fragment. The checker has no external library dependencies beyond the C library.

## Build

    cc -std=c17 -Wall -Wextra -O2 cedar.c -o cedar
    ./cedar < examples/basic.antt
    ./cedar < examples/nat.antt
    ./cedar < examples/records.antt
    ./cedar < examples/path.antt

Exit 0 means this implementation checked all input declarations. Exit 1 covers diagnostics and limits. Treat any other exit as inconclusive. Axioms are disabled by default. The diagnostic mode `--allow-axioms` reports each declared assumption and marks the result conditional. No proof is supplied for such assumptions.

## Implemented fragment

- Dependent functions, numbered predicative universes, typed local bindings, ascriptions, transparent definitions and substitution with de Bruijn indices.
- First-order data with closed sort fields and direct recursion. Elimination builds a motive, constructor branches and induction hypotheses. The natural number example relies on computation under a type family.
- Anonymous dependent records with ordered fields and projections. The records example unpacks an existential package.
- One-dimensional Path and PathP with interval abstractions, application and both endpoint checks. Conversion is incomplete, especially for neutral terms.
- Fixed limits on nodes, definitions, names, input size, reduction fuel and recursion. The checker reclaims temporary terms after each declaration. Exceeding a limit is a failure.

## Validation

The GitHub Actions job bounds compilation and suite execution at 3,984,588,800 bytes with swap disabled. It checks cgroup settings and reads memory.peak. Checkout and artifact transfer run outside the group. Smoke checks run with GCC, Clang and a sanitizer build. The compatibility sweep uses an optimized Clang binary with an explicit assumption flag. Reproduce by checking out upstream commit 3237c1496bb7566637d2bacf51c67d8c984d4e56 as upstream/ and running bash tests.sh and bash corpus.sh after compilation.

The report compatibility.tsv lists every pinned kernel accept/reject input. Closed and conditional acceptances are separate. The type error category requires both the diagnostic kind and declaration name. Rejections for unsupported syntax do not establish correctness. Normal form sidecars, surface fixtures and Rattle programs remain unchecked. A green job is a regression signal. The checker is unaudited and should not be used to certify software.

## Remaining work

The full target includes general inductive families, higher inductives, cubical composition, cofibrations, universe polymorphism, elaboration, tactics, library replay, compiler frontend, ownership, intermediate forms, proof generation, code generation and runtime. The current tests give no memory estimate for the full system.

CI checks each outcome in baseline.txt individually. The baseline includes 51 closed positive verdicts, 7 conditional positive verdicts and 50 type mismatch diagnostics at the expected declaration. Any missing or changed entry fails the build even when total coverage improves.

## Finite program compiler

    cc -std=c17 -O2 finite.c -o finite
    ./finite --emit-c < examples/dispatch.rt > generated.c
    cc -std=c17 generated.c dispatch_oracle.c -o compare
    ./compare

One function, bool and u8 value arguments or independent mutable slots, a scalar result, conditionals, assignments and checked arithmetic. At most six parameters and 1,048,576 input tuples. The compiler enumerates the full domain and refuses larger functions. Exit 1 means invalid, unsupported or vacuous. Exit 2 reports a counterexample. The evaluator and code generator are separate from the AnTT core checker. They do not establish equivalence to upstream semantics.

Generated cedar_call takes a writable byte array of the declared length and a distinct return slot. It returns zero on invalid calls and checks the precondition before committing mutations. CI compiles both implementations, exercises every dispatch input and admissible repeat call, and checks four mutated programs plus byte overflow.

programs.tsv inventories individual upstream test files without linking crates. Each verdict reflects only this finite dialect. Some upstream files are intentionally invalid. This survey does not assign compatibility credit.
