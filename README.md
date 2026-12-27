# Cedar

Independent experimental C17 checker for a small fragment of AnTT syntax.
The target is an all-C counterpart of [Rattle](https://github.com/anthropics/rattle) within 4,000,000,000 bytes without swap. This is an early kernel prototype. No claim of soundness or compatibility with full AnTT.

## Run

    cc -std=c17 -O2 cedar.c -o cedar
    ./cedar < examples/basic.antt
    bash tests.sh

Exit 0 means the complete input passed this checker. Exit 1 includes parse errors, type errors and resource limits. Treat every other exit as inconclusive. Shell scripts only orchestrate CI. The executable requires the C library.

## Scope

Two lines per declaration, ASCII identifiers, explicit arguments, dependent functions, lambda checking and numbered predicative universes. Global definitions are transparent, closed, and can only reference earlier declarations. Conversion uses beta reduction and unfolding. No recursion, axioms, proof holes, imports, implicit arguments or pattern matching. The frontend uses de Bruijn indices. Scratch terms are released after each check. The arena, recursion depth, number of definitions and reduction budget have fixed caps. Larger inputs may be refused. No disk paging of definitions yet.

## Verification plan

The GitHub Actions job checks the cgroup limits, builds with GCC and Clang and records memory for the job step. Its synthetic corpus is small. Before claiming parity, compare acceptance and rejection against a pinned AnTT version, implement the cubical rules, inductive types, elaboration and libraries, then the Rattle frontend, ownership checks, proof generation, backend and runtime. Validate each against upstream workloads and measure compiler and proof peaks separately. Unsupported inputs must remain errors. A successful CI run only covers the current fixtures.

## Compatibility report

Each build runs the accept and reject core suites from the pinned upstream checkout. Download compatibility.tsv from Actions. An unsupported rejection is never counted as verified. A matching error kind alone does not verify the failing declaration. Positive verdicts do not check normal form sidecars. This job detects crashes and false acceptance. A green build does not indicate complete compatibility.
