# Security policy

Cedar is an experimental, unaudited C17 proof checker and finite-domain compiler. It is not a production security boundary and must not be used to certify safety-critical software.

## Reporting a vulnerability privately

Use [Report a vulnerability](https://github.com/mechreaper007x/cedar-proof/security/advisories/new) rather than a public issue for suspected exploitable memory corruption, denial of service, secret exposure, or proof-soundness vulnerabilities. Do not publish credentials, private data, or a working exploit before coordinated disclosure.

Include the commit SHA, compiler/OS, minimal non-sensitive input, command line, expected and actual behavior, sanitizer output or other evidence, and impact. If the issue involves an upstream component, identify its pinned revision. If necessary, omit sensitive details initially and coordinate securely.

## Scope and triage

The current main branch is the active development target; there is no stable supported release or response-time guarantee. Ordinary compatibility gaps and non-security regressions belong in the issue tracker. Treat a checker or compiler crash, false acceptance, unexpected axiomatic assumption, or resource-limit bypass as potentially security-relevant until assessed.

Reports are triaged for reproducibility and impact. Fixes should include a focused regression and preserve pinned fixtures, proof semantics, resource ceilings, and the existing CI checks. Do not change locked outcomes merely to hide a regression.

CodeQL, sanitizer and regression checks are additional defenses, not evidence of complete soundness or absence of vulnerabilities.
