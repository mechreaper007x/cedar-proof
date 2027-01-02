# Cedar | Product requirements and engineering handoff

**Working branch** [agent/cedar-handoff](https://github.com/mechreaper007x/cedar-proof/tree/agent/cedar-handoff)

## Resource and surface work

[Scope-aware traversal](https://github.com/mechreaper007x/cedar-proof/actions/runs/52352382101) took 24,674,582 charged steps across the 1,114 successful inputs, down from 27,850,034 in the [packed arena run](https://github.com/mechreaper007x/cedar-proof/actions/runs/52352033680). This count measures kernel work, not elapsed time. All 2,291 outcomes are pinned. Keep surface.tsv probes separate from those outcomes. A full surface result needs name resolution, elaboration and replay plus the expected declaration, assumptions and normal form where specified.

## Kernel checkpoint at 50bc79f

[Bounded verification](https://github.com/mechreaper007x/cedar-proof/actions/runs/52351187468) recorded 2,291 confirmed core outcomes, including all 1,114 valid fixtures and 1,177 matching rejection diagnostics. All 92 checked normal forms matched. The current program compiler remains limited to a small finite fragment.

- Product formation, lambda checking and application inference use loops for long telescopes and spines. A proof binder still checks each live clause. Keep the paired context and field limit controls when changing stack usage.
- The equality shortcut unfolds only transparent monomorphic definitions and compares syntax with a bounded budget. A miss returns to typed comparison. Keep both the long comparison and the small differing-argument control.
- Preserve the substitution checks across arena reuse. A missing bound must force traversal. The constructor comparison shortcut applies only to a closed transparent value beneath a single recursive constructor in a plain unindexed sort. Recheck the long comparison and its valid twin after changes.
- Keep the paired wide-level tests. Equal presentations of a large offset must convert, and levels separated by 2^32 must fail at the final claim.
- Keep unresolved.tsv empty for the pinned corpus. Convert remaining message-based comparisons to typed diagnostics and add independent tests beyond the baseline. Keep timeouts, resource failures and generic refusals separate from matching diagnostics. Compare the declaration name as well as the judgment.
- The program survey separates unsupported features, invalid fragment inputs, resource limits and unclassified refusals. Investigate the unclassified cases before extending the grammar. Every new construct needs positive and negative controls plus a comparison against an independent oracle for emitted C.

**Earlier implementation snapshot** [ed91b43](https://github.com/mechreaper007x/cedar-proof/commit/ed91b438877ef7035ea220c5369ee5f061cc49a5)

**State** P0, focused P1 HU2 and focused source-typed indexed-transport congruence are verified on [956c789](https://github.com/mechreaper007x/cedar-proof/commit/956c789d781ea95620e964b9fc48506fc5eb227a). Original handoff and failing snapshots below remain historical. Draft [PR #3](https://github.com/mechreaper007x/cedar-proof/pull/3) is review-only; main was not merged.

**First assignment — complete** [Bounded-check #134](https://github.com/mechreaper007x/cedar-proof/actions/runs/52163424542) matched 88 normal forms with zero errors, preserved all 1,836 locked outcomes across 2,291 fixtures, and peaked at 305,864,704 bytes with zero swap/OOM kills. 961 closed positive verdicts, 94 conditional positive verdicts and 781 matched rejection diagnostics; 59 unsupported/rejected valid inputs and 396 unconfirmed rejections remain. The normal-form correction adds no new proof judgments. [Clang #26](https://github.com/mechreaper007x/cedar-proof/actions/runs/52163428799) found zero issues, [Cppcheck #34](https://github.com/mechreaper007x/cedar-proof/actions/runs/52163428857) passed the severity gate with two visible advisories, and [fuzz #28](https://github.com/mechreaper007x/cedar-proof/actions/runs/52163428886) checked 78 seeded cases with no abnormal/inconclusive results. The subsequent focused HU2 milestone is recorded below.

**P1 focused HU2 milestone — complete** [Bounded-check #137](https://github.com/mechreaper007x/cedar-proof/actions/runs/52166403412) passed after generalizing variable-endpoint transport, stable disjuncts, and newly appearing target faces with the pinned HU2 N/O/P/Q/H construction (theory-universe §16.2–16.3). Compared with the P0 artifact: exactly 14 valid failures became accepted (11 closed, 3 conditional), all previous outcomes/88 sidecar results unchanged; one new exact sidecar, `CoeComposite` (`throughAndBack`), matched. 972 closed + 97 conditional + 781 matched diagnostics = 1,850 individually pinned outcomes; 45 valid gaps and 396 unconfirmed rejections remain. Peak 308,805,632 bytes, zero swap and OOM kills. Independent controls cover no-face variable endpoints and omitted identity tube, newly appearing face and omitted Q composition, overlap and missing stable disjunct, reflexive vs endpoint-only cofibration; all intended negatives require path boundary mismatch. [Clang #29](https://github.com/mechreaper007x/cedar-proof/actions/runs/52166409588), [Cppcheck #37](https://github.com/mechreaper007x/cedar-proof/actions/runs/52166409566) and [fuzz #31](https://github.com/mechreaper007x/cedar-proof/actions/runs/52166409611) passed. The next focused indexed-transport milestone is recorded below.

**P1 focused indexed-transport congruence — complete** [Bounded-check #141](https://github.com/mechreaper007x/cedar-proof/actions/runs/52168266863) compares `coe`/`fcoe` source elements at their source type and `tcoe` source indices at the actual level-instantiated dependent source telescope (F6/J9/R12). The already implemented E4/G7 reduction rules now compare their residual terms correctly. Exact artifacts changed only 3 valid failures: `EliminatorOnAnFcoe` and `TcoeThroughAnFcoeMovesItsIndexLine` closed; `TcoeIndicesAreComparedAtTheStart` conditional on 2 existing assumptions. All previous outcomes, 89 normal forms and 1,245 program survey rows unchanged; generated C byte-identical. Independent controls include constant/unit source indices, incorrect source principals, E4 under a restricted endpoint, and a level-1 family with two dependent source indices; all intended negatives report path boundary mismatch. 1,853 total individually pinned outcomes, 42 valid gaps and 396 unconfirmed rejection reasons remain. Peak 309,100,544 bytes, zero swap and OOM kills. [Clang #33](https://github.com/mechreaper007x/cedar-proof/actions/runs/52168273107), [Cppcheck #41](https://github.com/mechreaper007x/cedar-proof/actions/runs/52168273122), and [fuzz #35](https://github.com/mechreaper007x/cedar-proof/actions/runs/52168273187) passed. Further work remains on indexed-level recursive hypotheses and context-sensitive cubical conversion; this milestone does not change those rules or claim a full soundness proof.

## 1. Product goal

Build an independent C17 implementation of the Rattle toolchain that can check the same mathematics and programs within 4 GB of RAM. A developer should be able to check a proof, understand any assumptions, inspect its normal form, verify a program and run the resulting executable with reproducible results. A reviewer should be able to trace each supported rule to its implementation, positive examples and negative tests.

The long-term target includes the AnTT kernel, text and surface languages, elaboration, tactics, libraries, program verification, compiler and runtime. The current deliverable consists of a partial kernel and a separate finite-domain compiler. Passing the kernel corpus alone cannot establish full Rattle compatibility or soundness. No existing result certifies Tomato Live or distributed dispatch correctness.

### Required constraints

- Implement the checker, compiler and runtime in C17. Keep the existing shell and YAML for CI orchestration. Do not introduce an upstream binary, an external prover or a second implementation language to decide judgments.
- Run compilation, tests, fuzzing and benchmarks on GitHub Actions. Keep the user's laptop out of compute workloads. Keep this work separate from the application repository.
- Preserve the mathematical rules, including boundary, scope, positivity, universe, index and conversion checks. Unsupported syntax and resource exhaustion must fail closed. Never infer validity from a timeout, missing proof or an unchecked branch.
- Keep axioms disabled by default. Under `--allow-axioms`, identify assumptions and report conditional results separately. No axiom may silently become a closed proof.
- Use the existing bounded job. It enforces 3,984,588,800 bytes and zero swap for compilation and the suite. Keep that ceiling, check the measured peak and require zero OOM kills. Checkout and artifact transfer are outside that measurement.
- Keep upstream inputs immutable at [3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). A revision update needs a separately reported comparison. Do not vendor the upstream tree, credentials, reports or build output.

## 2. What is verified

| Metric | [Last green run](https://github.com/mechreaper007x/cedar-proof/actions/runs/52160113878) | [Handoff branch run](https://github.com/mechreaper007x/cedar-proof/actions/runs/52161869864) |
|---|---:|---:|
| Implementation | 2adf2f5 | ed91b43 |
| Pinned core inputs | 2,291 | 2,291 |
| Closed positive verdicts | 948 | 961 |
| Positive verdicts conditional on axioms | 94 | 94 |
| Valid inputs rejected or unsupported | 72 | 59 |
| Rejections matching diagnostic category and declaration | 781 | 781 |
| Rejections with unconfirmed reason | 396 | 396 |
| Matched normal forms | 86 | 86 |
| Normal-form errors | 0 | 2 |
| Completed bounded peak in bytes | 304,500,736 | Unavailable |
| Final baseline check | Passed | Did not run |

The current 1,836 observed outcomes comprise 961 + 94 + 781. The committed [baseline](baseline.txt) protects 1,823 individual outcomes. The difference is 13 additional closed verdicts. The pipeline runs [normal.sh](normal.sh) before the baseline comparison and peak report in [ci.sh](ci.sh). The failure therefore leaves both checks pending. The README describes the earlier green run. Neither the 13 additional verdicts nor the final peak should be presented as fully validated until the complete job passes.

There are 1,114 valid and 1,177 invalid inputs. A rejection with an unconfirmed reason means Cedar refused the file but has not demonstrated the intended diagnosis. It does not mean the file was accepted. The normal-form tests are a subset of closed successes and must never be added to the verdict totals.

## 3. First assignment

### What changed

In [inductive.h](inductive.h), `bdry_dep` now interprets HCOM and FCOE boundaries in the dependent induction motive. Previously these cases fell through to ordinary lifting. B5 builds the motive along the composition filler and transports both cap and tube proofs. B6 transports the source proof along the formal coercion filler. The sort being referenced determines the motive for mutual declarations. A fresh dimension changes de Bruijn indices, so lifting must account for both the new dimension and the surrounding method binders.

These changes allowed more files through checking. Two of them have pinned normal forms, which exposed a limitation in the printer. The [main run](https://github.com/mechreaper007x/cedar-proof/actions/runs/52161588988) and the branch run reproduced the same errors.

### Exact failing inputs

All paths below are relative to `upstream/antt/fixtures/accept/indexed-families/` in the Actions checkout.

| Source file | Definition passed to --nf | Observed diagnostic | Expected output |
|---|---|---|---|
| FcoeInBoundaryParametrized.core.antt | method | line 26, unsupported normal form [ind] | [method sidecar](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/fixtures/accept/indexed-families/FcoeInBoundaryParametrized.core.nf) |
| FcoeInBoundary.core.antt | mglueTy | line 39, unsupported normal form [atOne] | [mglueTy sidecar](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/fixtures/accept/indexed-families/FcoeInBoundary.core.nf) |

Use the definition from the second source line. The bracketed declaration in the error differs from the requested definition. Inspect the diagnostic context at the start of normal-form output before attributing the failure to that declaration.

### Likely cause and proposed repair

1. Inspect `render` in [normal.h](normal.h). At the handoff commit its PI case explicitly fails on interval domains and dependent codomains. Both expected outputs contain named dependent products. Confirm the first failing node with a focused remote diagnostic if necessary.
2. Render a dependent product as a named binder followed by its codomain. Render its domain in the old context. Choose a fresh printable name from the available hint, extend the term or dimension context and cofibration environment, render the codomain, then restore the previous state. Preserve existing precedence for nondependent arrows. Keep names escaped through the shared name printer.
3. Inspect PATH rendering after PI works. Both outputs require PathP with a family that refers to the bound dimension. A constant family can still use Path. Keep the endpoints outside the family's binder. Preserve the distinction between a boundary-free extension and a path with endpoints.
4. Inspect binder hints on generated COE and FCOE terms only if the diff requires it. Check for variable capture under nested binders and for loss of hints during substitution. Preserve the meaning of the term independently of its printed name.
5. Add small independent positive and negative tests. Include a dependent product under a lambda, a dimension-dependent path, conflicting binder names, an ordinary arrow, a closed constant path and a malformed boundary. Confirm the two original examples against the unchanged sidecars. Do not add fixture-specific branches, skip output comparison or normalize away meaningful differences.

### Focused reproduction inside the bounded Actions job

Run these commands only in the remote job after the optimized checker has been built and the pinned upstream checkout is available. The normal workflow already checks these cases. A focused diagnostic can temporarily run earlier to shorten feedback.

```bash
set -euo pipefail
base=upstream/antt/fixtures/accept/indexed-families
for file in FcoeInBoundaryParametrized FcoeInBoundary; do
    source_file="$base/$file.core.antt"
    key=$(sed -n '2s/^-- nf: //p' "$source_file")
    test -n "$key"
    timeout 10 ./cedar --nf "$key" < "$source_file" > "$file.actual.nf"
    sed 's/[[:space:]]*$//' "$base/$file.core.nf" > "$file.expected.nf"
    diff -u "$file.expected.nf" "$file.actual.nf"
done
```

### Acceptance gate for this repair

- Both target definitions render successfully and match the pinned output under the existing comparison. At least 88 normal forms match, with zero errors or mismatches.
- Preserve every protected baseline entry and all 13 newly observed closed verdicts. Investigate any changed individual result even when totals improve. No unexpected acceptance, timeout, crash, sanitizer failure or OOM kill.
- Review the new fixture paths and outcomes before extending the baseline. Preserve the original rows. Rerun on the baseline commit. Update the README with the green reference run and its actual peak.
- Report the commit, immutable Actions run link, exact counts, remaining gaps and any evidence that changes the diagnosis. Keep implementation work on the handoff branch for review.

## 4. Repository map and invariants

| Area | Start here | What to preserve |
|---|---|---|
| Text and CLI | [cedar.c](cedar.c), [layout.h](layout.h), [product.h](product.h) | Name marks, shadowing, comments, multiline headers and the distinction between grouped and nested binders |
| Declaration checking | [declarations.h](declarations.h) | Parameter and index scopes, mutual declarations, constructor targets, allowed boundary grammar, completed declarations |
| Kernel | [kernel.h](kernel.h) | Formation, inference, checking, substitution, equality at a known type, resource accounting and arena lifetimes |
| Cubical operations | [cubical.h](cubical.h) | Face entailment, consistent clauses, context restoration, composition and transport at the correct source and target |
| Induction | [inductive.h](inductive.h) | Order of parameters, motives, prior methods, fields and induction hypotheses. Recursive fields carry their own indices |
| Normalization | [normal.h](normal.h), [normal.sh](normal.sh) | Capture-free names, precedence, scope, exact output and nonzero status for unsupported forms |
| Regression evidence | [tests.sh](tests.sh), [corpus.sh](corpus.sh), [ci.sh](ci.sh), [baseline.txt](baseline.txt) | Check expected category and declaration, separate assumptions, retain per-file outcomes and verify memory |
| Finite compiler | [finite.c](finite.c), [finite.sh](finite.sh), [upstream.sh](upstream.sh), [programs.sh](programs.sh) | Checked arithmetic, complete enumeration within the supported domain, correct mutations, generated C agreement |

### Rules that are easy to break

- Terms use arena indices. Never keep a cached result after its arena allocation has been rolled back. Context, substitution cutoff, argument, universe instance and active faces may affect a result. The existing walk cache is scoped to one traversal.
- A failed conversion is different from a comparison that does not apply. Retrying a definitive constructor mismatch through a second recursive path caused exponential work on deep numerals. Keep both negative tests protected.
- Check fields before comparing dependent result indices. Instantiate a later field's type with earlier arguments. Preserve the distinction between a bad argument and a well-typed constructor at the wrong index.
- Empty-type equality is local to the checked type and completed declaration. A variable of an empty type does not justify identifying arbitrary values.
- Face coverage must hold in both directions. No live branch may be dropped. A type with no boundary and one whose boundary vanishes after restriction have different transport rules.
- At this snapshot the traversal limit is 640, the context holds 384 binders, constructors support up to 128 fields, and the declaration budget is 4,000,000 steps. These are implementation limits. Do not obtain a green run by increasing them without measuring stack use, time and peak memory, or by treating an exhausted budget as a mathematical verdict.

## 5. Product roadmap after the repair

The following sequence is a proposed engineering plan. Each milestone needs separate evidence. Additional tests will be needed beyond the pinned fixtures.

| Priority | Deliverable | Evidence required to close it |
|---|---|---|
| P0 | Restore the printer and full regression run | Meet the repair gate in section 3 |
| P1 | Complete kernel behavior for the pinned core | Account for all 1,114 valid and 1,177 invalid cases, with correct assumptions, expected diagnostics and every applicable sidecar. Add independent controls for each rule |
| P1 | Generalize transport, induction and conversion | Compare against the pinned theory and examples for variable endpoints, newly appearing faces, higher inductive boundaries, indexed transports and stuck eliminators. Exercise each at open terms, after substitution and under restriction |
| P1 | Bound resource growth | Measure deep and wide terms separately, retained nodes, temporary allocations, runtime and memory. Recheck adversarially deep input under sanitizers. A limit must produce a controlled diagnostic |
| P2 | Surface language and elaboration | Inventory upstream syntax and interfaces. Resolve names, implicit arguments, levels and constraints into explicit core terms. Replay every accepted result through the kernel and reject unresolved obligations |
| P2 | Tactics, proof generation and libraries | Generate checkable terms, replay the pinned library and test mutations that remove a premise or change a conclusion. Track all trusted assumptions and unsupported declarations |
| P3 | Program front end and verification | Add module resolution, ownership and alias rules, program semantics, contracts and verification conditions. Separate proved claims, counterexamples, unsupported programs and inconclusive results |
| P3 | General compiler and runtime | Compare generated executables with the specified behavior for outputs, errors, effects, arithmetic and memory. Verify linked programs, not just individual files |
| Release | Full compatibility and memory evidence | Publish a versioned feature matrix, trusted code inventory, independent review findings, full replay logs and end-to-end measurements below the cap. Document any remaining deviations explicitly |

### Current finite compiler boundary

The finite compiler handles up to 32 functions in source order with bool and u8 values or independent mutable slots, up to six parameters and 1,048,576 tuples per function. Immutable locals retain their initializer values. Calls require earlier verified functions with scalar arguments, shared references or independent mutable parameters. Preserve the exhaustive linked swap oracle, short-circuit mutation test and borrow conflict checks. Keep the last-caller table lifetime test, the mixed-radix call oracle, the mutation snapshot and the prover/dev cross-function regression. Explicit source modules support public helpers via qualified calls, leading grouped imports or public re-exports. Preserve private imports and prevent extra implementation exports from escaping through bound interfaces. Retain the three-file upstream helper test, the module privacy checks and unused-module counterexamples. Check shared inputs via .now in both contract phases and reject mutable phases on shared inputs. Bind external declarations only to checked concrete implementations. Keep the original linked/declares and linked/calls tests, including rejection of a provider above the declared bound. Unbound external contracts, escaping references, recursion and forward calls remain unsupported. It enumerates its supported domain. A safety-only claim is separate from a postcondition. Check the original total_spec and partial_spec programs in both C compilers. Keep effect policies and binders explicit and treat arithmetic panic under partial correctness as unsupported. The dispatch example and the byte-pair comparison have dedicated oracles. The upstream program survey contains unlinked files, including negative tests. It cannot supply a project-wide pass rate. A general verifier must cover programs outside this finite fragment without silently narrowing their inputs.

### Prioritizing the remaining kernel cases

Download the latest compatibility report after P0. Group valid failures by first diagnostic and failing declaration. For each group, compare a passing and failing example that differ in one premise. Reduce them to small tests before changing the kernel. Review unconfirmed negative examples separately. Only map a diagnostic to a reference category when the responsible rule and declaration agree. A generic refusal does not justify a more specific claim.

## 6. Working agreement for the next agent

Use an independent checkout of the existing branch. The branch already contains the implementation snapshot. Do not reset it to main, force-push, merge, change repository visibility or touch the application project as part of this handoff.

```bash
git clone --branch agent/cedar-handoff --single-branch https://github.com/mechreaper007x/cedar-proof.git
cd cedar-proof
git status --short --branch
git log -3 --oneline
git merge-base --is-ancestor ed91b438877ef7035ea220c5369ee5f061cc49a5 HEAD
```

Read [README.md](README.md), [CONTRIBUTING.md](CONTRIBUTING.md) and [the bounded workflow](.github/workflows/check.yml). Review [the implementation diff](https://github.com/mechreaper007x/cedar-proof/compare/2adf2f5...ed91b43) before editing. The handoff branch is shared. Fetch before pushing, stop on a conflicting remote change and preserve the other agent's work. Stage only intended files. Push focused commits to this branch.

```bash
git push origin HEAD:refs/heads/agent/cedar-handoff
sha=$(git rev-parse HEAD)
gh run list --branch agent/cedar-handoff --commit "$sha" --workflow bounded-check
```

Once the run is listed, use its numeric ID. Watch the run once instead of repeatedly querying it. Set RUN_ID to that ID in your shell and verify the head SHA matches the commit under review.

```bash
gh run view "$RUN_ID" --json headSha,headBranch,status,conclusion,url
gh run watch "$RUN_ID" --interval 30 --exit-status
# For a failed run, inspect the failing step before changing code.
gh run view "$RUN_ID" --log-failed
gh run download "$RUN_ID" --name compatibility --dir "../cedar-report-$RUN_ID"
```

Inspect `compatibility.tsv`, `normal.tsv`, `programs.tsv` and `generated.c` when available. An early failure may leave incomplete artifacts. A successful bounded run must also report preservation of the baseline, the cgroup peak and zero OOM kills. Check which additional analysis workflows ran for the commit and disclose any missing checks.

### Review handback

Provide the branch, commit SHA, run link, rule changed, smallest passing and failing examples, exact before/after counts, measured peak, remaining limitations and next unresolved case. Separate changes in mathematical behavior from improved diagnosis or formatting. A green run is regression evidence. A soundness claim requires a separate argument and review.
