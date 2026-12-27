# Contributing to Cedar

Cedar is an experimental independent C17 implementation of a proof-checking core and a restricted finite-domain compiler. Read [README.md](README.md) for the implemented fragment, limits, and upstream comparison.

## Reporting and proposing changes

Use the matching issue template with a minimal reproducible example. Explain the intended semantics before proposing a feature; distinguish unsupported syntax, expected rejection, and a regression. Report security-sensitive findings privately under [SECURITY.md](SECURITY.md).

For a change, start from the latest main branch, create a focused branch, and keep unrelated refactors separate. Include the affected rule or invariant, alternatives considered, and a minimal regression. Do not copy third-party material without permission and attribution. No repository-wide license is currently specified; do not assume that public visibility grants permission to redistribute or relicense code.

## Verification

- Build with GCC and Clang using C17, warnings and pedantic checks as described in the existing workflow.
- Run `bash tests.sh`; for changes to the finite compiler or kernel, run the relevant `finite.sh`, `upstream.sh`, `programs.sh`, `corpus.sh` and `normal.sh` checks with the exact pinned upstream revision in the workflow.
- The complete `bounded-check` workflow uses a cgroup memory limit and disabled swap. A local test without that environment is not equivalent.
- Treat compiler/sanitizer errors, changed locked outcomes, unexpected acceptance and mismatched normal forms as failures. Never loosen checks or rewrite baseline results just to obtain green CI.
- In the PR, state exact commands, observed results, unchanged limitations, and tests not run. No unverified claims.

See [ACCESSIBILITY.md](ACCESSIBILITY.md) for accessible CLI and documentation expectations.
