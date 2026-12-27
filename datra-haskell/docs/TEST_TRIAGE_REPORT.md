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
| `datra-interpreting-test` | 782 | **205** | 577 | 559 | **18** |
| **Total** | **1021** | **421** | **600** | **582** | **18** |

---

## Deferred Failures — `std.datra` Admission & Post-Part-4 (582 failures)

These failures stem from defects tracked for later PRs in [REWRITE_EVALUATION_REFACTOR_PLAN.md](file:///home/alex/Desktop/datra/datra-haskell/docs/REWRITE_EVALUATION_REFACTOR_PLAN.md):

| Cluster | Count | Suites & Details |
|---|---:|---|
| **`std.datra` fails admission / `NaturalLiteral` `WholeCaptureExtent`** | 582 | • `datra-parsing-test` (4): `brace separator semantics`, `dependent arguments and argumentative maps`, `syntax regressions`, `natural maps parse in order`<br>• `datra-rewrite-stack-test` (1): `cyclic from/range hooks enforce finite origins...`<br>• `datra-cli-test` (18): `std.datra` / `NaturalLiteral` / `yield` failures and `/dev/output.datra.error: permission denied` when `build` tries to emit an error beside `/dev/null`<br>• `datra-interpreting-test` (559): source cases loading `AllStandardLibrary` (includes `StandardLibraryTests`, `OverloadTests`, `IntegrationTests`, `DatraTypeLawTests`, `FunctionTests.application`/`recursion`/`shared argument-schema`, `ScopeTests` source cases, and `DatraInterpretingTests` source cases) |
| **Known deferred baseline items** *(currently shadowed behind `std.datra`)* | — | • `NaturalLiteral` `WholeCaptureExtent` cases (deferred to `PR 4B`)<br>• `this[i]` / `yield this` (`StandardLibraryTests.hs:31–33`, `ScopeTests.hs:228–236`; deferred post-Part-4) |

---

## Actionable Remaining Failures (18 failures, all in `datra-interpreting-test`)

### 1. Confirmed Architectural / Semantic Items (5 failures)

| # | Cluster | Count | Test & Symptom | Notes / Next Step |
|---|---|---:|---|---|
| 1 | **Constructing `this` forces bindings tail** | 1 | `ScopeTests.hs:218` (`constructing this does not enumerate its family`): `ErrorCall: contextual family tail was forced` | `dependentDeclarationFamilyValueForBindings` (`app/Evaluation/Expression.hs`) runs `admitDeclarationFrame` eagerly, forcing the bindings spine |
| 2 | **Unadmitted layer overlap timing** | 1 | `ScopeTests.hs:897` (`an unadmitted layer detects two names before demanding either body`): fails with `OverlappingNames "item 2"` during `dependentDeclarationFamilyValueForBindings` rather than during `namedAccessValue` | Shares the same choice as #1: decide whether `dependentDeclarationFamilyValueForBindings` should admit eagerly or defer admission until member demand |
| 3 | **Ambient `Datra` reference prevents closed `SourceIdentifierNameIdentity`** | 1 | `DatraInterpretingTests.hs:5295` (`dependent identifier rule identity survives narrowing`): `DecisionUndecidable` | `testConditional` uses `hostDoExpression`, referencing ambient `Datra`, which sets `hasFreeAmbient = True` in `Evaluation.Identifier` -> `OpaqueIdentifierNameIdentity` |
| 4 | **Transfinite opaque capture proof gate** | 1 | `DatraInterpretingTests.hs:2317` (`transfinite position recovery preserves the proof gate`): `AmbiguousStringTemplate` on `Lookup "opaque %(opaqueSchema)"` | Pure `constantStringValue` rejects non-stringifiable `ExpressionBlockValue` without leaking `"do yield 0"`; confirm expected error vs. proof-gate witness |
| 5 | **Coalized function constant injectivity on open domain** | 1 | `ValInjectivityTests.hs:748` (`coalized function acts as a constant value and collides on open domain`): `DeclarationInjectivityUndecidable` | Coalized function constant RHS on an open domain is reported undecided rather than refuted with concrete collision |

### 2. Legacy Non-`Std` Fixtures & Presentation Mismatches (13 failures)

| # | Cluster | Count | Test & Symptom | Cause / Next Step |
|---|---|---:|---|---|
| 1 | **`IntLimit` / `Bool` template compilation without `Std`** | 3 | `ValInjectivityTests` (2): `multiplying IntLimit capture by 0`, `adding Infinity to IntLimit capture` (`AmbiguousStringTemplate`); `DatraInterpretingTests.hs:2041` (`pointwise numerical templates share their decimal inverse`: `finite Boolean siblings` -> `AmbiguousStringTemplate`) | `StringCodec` stays strictly structural (no hardcoded `true`/`false`/`Infinity`); fixtures need `Std` / string-or-integer atoms or `IntLimit` codec support |
| 2 | **Non-`Std` `renderInterpretedValue` presentation gaps** | 4 | `DatraInterpretingTests`: `booleans and Either` (`TemporaryCanonicalPresentationUnavailable BooleanValueKind`), `combinatorial numerical systems` (`BooleanValueKind`), `atlas-map federations` (`MapValueKind`), `declaration projections preserve ordered capture witnesses` (`EitherValueKind`) | Tests demand canonical presentation outside `Std` on `BooleanValueKind` / `MapValueKind` / `EitherValueKind` |
| 3 | **Legacy `AsciiMap`, `IntLimit` & diagnostic fixtures** | 6 | `DatraInterpretingTests`: `literals and arithmetic` (ASCII string map shape/order), `specification` (ASCII string self-spec), `closed infinite valued range` (`negativeInfinity` page count), `integers and integer ranges` (`ird (-1)` presentation without `Std`), `identifier mismatch diagnostics without libraries` (`L255`), `located rejection` (`L255`) | Legacy `AsciiMap` / `withValuePresentation` / diagnostic text expectations |
