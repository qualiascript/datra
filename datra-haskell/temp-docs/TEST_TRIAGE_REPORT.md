# Test Suite Triage Report

All 6 test suites compile and link cleanly with `-f-liquid` and zero warnings. Source-level tests in `datra-parsing-test` and `datra-interpreting-test` prepare `std.datra` once at startup via explicit `StandardLibraryScope` (no `System.IO.Unsafe`).

## Summary Across All 6 Test Suites

| Test Suite | Total | Pass | Fail | Deferred (`std.datra` `from` / `NaturalLiteral`) | Actionable Remaining |
|---|---:|---:|---:|---:|---:|
| `datra-core-test` | 61 | **61** | 0 | 0 | **0** |
| `datra-types-test` | 40 | **40** | 0 | 0 | **0** |
| `datra-parsing-test` | 19 | **15** | 4 | 4 | **0** |
| `datra-rewrite-stack-test` | 88 | **87** | 1 | 1 | **0** |
| `datra-cli-test` | 31 | **13** | 18 | 18 | **0** |
| `datra-interpreting-test` | 783 | **223** | 560 | 560 | **0** |
| **Total** | **1022** | **439** | **583** | **583** | **0** |

---

## Deferred Failures — `std.datra` Admission & Post-Part-4 (583 failures)

These failures stem from defects tracked for later PRs in [REWRITE_EVALUATION_REFACTOR_PLAN.md](file:///home/alex/Desktop/datra/datra-haskell/docs/REWRITE_EVALUATION_REFACTOR_PLAN.md):

| Cluster | Count | Suites & Details |
|---|---:|---|
| **`std.datra` fails admission / `NaturalLiteral` `WholeCaptureExtent`** | 583 | • `datra-parsing-test` (4): `brace separator semantics`, `dependent arguments and argumentative maps`, `syntax regressions`, `natural maps parse in order`<br>• `datra-rewrite-stack-test` (1): `cyclic from/range hooks enforce finite origins...`<br>• `datra-cli-test` (18): `std.datra` / `NaturalLiteral` / `yield` failures and `/dev/output.datra.error: permission denied` when `build` tries to emit an error beside `/dev/null`<br>• `datra-interpreting-test` (560): source cases loading `AllStandardLibrary` or `ordinals.datra` (includes `StandardLibraryTests`, `OverloadTests`, `IntegrationTests`, `DatraTypeLawTests`, `FunctionTests.application`/`recursion`/`shared argument-schema`, `ScopeTests` source cases, `ordinal library arithmetic`, and `DatraInterpretingTests` source cases) |
| **Known deferred baseline items** *(currently shadowed behind `std.datra`)* | — | • `NaturalLiteral` `WholeCaptureExtent` cases (deferred to `PR 4B`)<br>• `this[i]` / `yield this` (`StandardLibraryTests.hs:31–33`, `ScopeTests.hs:228–236`; deferred post-Part-4) |

---

## Actionable Remaining Failures

**None (0 failures across all 6 test suites).**
