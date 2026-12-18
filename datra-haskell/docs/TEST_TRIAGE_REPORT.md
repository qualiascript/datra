# Test Suite Triage Report

All 6 test suites compile and link cleanly with `-f-liquid` and zero warnings. Source-level tests in `datra-parsing-test` and `datra-interpreting-test` prepare `std.datra` once at startup via explicit `StandardLibraryScope` (no `System.IO.Unsafe`), running all 782 tests in `datra-interpreting-test` in **2.74s**.

## Summary Across All 6 Test Suites

| Test Suite | Total | Pass | Fail | Deferred (`std.datra` `from`) | Actionable Remaining |
|---|---:|---:|---:|---:|---:|
| `datra-core-test` | 61 | **61** | 0 | 0 | **0** |
| `datra-types-test` | 40 | **39** | 1 | 0 | **1** |
| `datra-parsing-test` | 19 | **15** | 4 | 4 | **0** |
| `datra-rewrite-stack-test` | 88 | **82** | 6 | 1 | **5** |
| `datra-cli-test` | 31 | **8** | 23 | 23 | **0** |
| `datra-interpreting-test` | 782 | **189** | 593 | 560 | **33** |
| **Total** | **1021** | **394** | **627** | **588** | **39** |

---

## Deferred Failures — `std.datra` Admission & Post-Part-4 (588 failures)

These failures stem from defects tracked for later PRs in [REWRITE_EVALUATION_REFACTOR_PLAN.md](file:///home/alex/Desktop/datra/datra-haskell/docs/REWRITE_EVALUATION_REFACTOR_PLAN.md):

| Cluster | Count | Suites & Details |
|---|---:|---|
| **`std.datra` fails admission with erroneous `UnknownIdentifier "from"`** | 588 | • `datra-parsing-test` (4): `brace separator semantics`, `dependent arguments and argumentative maps`, `syntax regressions`, `natural maps parse in order`<br>• `datra-rewrite-stack-test` (1): `cyclic from/range hooks enforce finite origins...`<br>• `datra-cli-test` (23): 11 report `std.datra: UnknownIdentifier "from"` directly; 12 `build` cases hit `/dev/output.datra.error: permission denied` when `build` tries to emit the `std.datra` error beside `/dev/null`<br>• `datra-interpreting-test` (560): all `programCase` / `expressionCase` / `expectSourceValue` / `ordinals.datra` cases loading `AllStandardLibrary` (includes `StandardLibraryTests`, `OverloadTests`, `IntegrationTests`, `DatraTypeLawTests`, `FunctionTests.application`/`recursion`/`shared argument-schema`, `ScopeTests` source cases, and `DatraInterpretingTests` source cases) |
| **Known deferred baseline items** *(currently shadowed behind `std.datra` `from`)* | — | • `NaturalLiteral` `WholeCaptureExtent` cases (deferred to `PR 4B`)<br>• `this[i]` / `yield this` (`StandardLibraryTests.hs:31–33`, `ScopeTests.hs:228–236`; deferred post-Part-4) |

---

## Actionable Remaining Failures (39 failures)

### 1. Confirmed Bugs & Contract Decisions (15 failures)

| # | Cluster | Count | Suite / Test & Symptom | Notes / Next Step |
|---|---|---:|---|---|
| 1 | **Constructing `this` forces bindings tail** | 1 | `ScopeTests.hs:218` (`constructing this does not enumerate its family`): `ErrorCall: contextual family tail was forced` | `dependentDeclarationFamilyValueForBindings` (`app/Evaluation/Expression.hs`) runs `admitDeclarationFrame` eagerly, forcing the bindings spine |
| 2 | **Unadmitted layer overlap timing** | 1 | `ScopeTests.hs:897` (`an unadmitted layer detects two names before demanding either body`): fails with `OverlappingNames "item 2"` during `dependentDeclarationFamilyValueForBindings` rather than during `namedAccessValue` | Shares the same architectural choice as #1: decide whether `dependentDeclarationFamilyValueForBindings` should admit eagerly or defer admission until member demand |
| 3 | **`DependentArgumentAST` accepts bare `IdentifierReference`** | 1 | `DatraTypesTests.hs:496` (`schema-driven syntax capture`): `prepareSyntaxCapture (syntaxCategoryTypeValue DependentArgumentAST) (ref "captured")` returns `SyntaxCaptureAccepted` instead of `SyntaxCaptureRejected` | Confirm contract: should bare `IdentifierReference` satisfy `DependentArgumentAST` or require explicit `:`? |
| 4 | **`OptionalType` (`T?`) vs `Nothing` subfederation** | 2 | `ValInjectivityTests.hs:413` (`(optval 3) of Int?` → `Just False`); `DatraInterpretingTests.hs:472` (`propOptionalIntegerRangeBranches`: `Nothing ~> (vir (-25) 25)?` → `AtlasMapFederationSpecificationHasNoMatchingMember`) | Check `OptionalType` (`Nothing? : () \| T`) vs `Nothing : ()` in `Evaluation.Expression` / `Specification` |
| 5 | **Optional-name forward/cyclic template matching** | 2 | `DatraRewriteStackTests.hs:2112` (`forward template lets...`: `UnknownIdentifier "tag_opt_name"`); `DatraRewriteStackTests.hs:2562` (`cyclic let templates...`: `UnknownIdentifier "opt_name"`) | Forward/cyclic template heads with `%(a? : Tag)` fail to match/wake |
| 6 | **Isolated rewrite-stack regressions** | 3 | `DatraRewriteStackTests`: `terminal rewrite rejection preserves its cause and type evidence` (`L1197`), `a parenthesized optional schema keeps an unnamed capture slot` (`L1908`), `DemandPhraseSyntax wakes preserve RewriteQualifiedPhrase and SelectOperand boundaries` (`L3285`) | Inspect each assertion against current rewrite-stack semantics (`ProviderQualifiedExpression`, optional unnamed capture slot, unavailable input presentation) |
| 7 | **`Option A` non-stringifiable rule error precedence** | 1 | `ScopeTests.hs:1022`: `rule \`map %(1; 2)\` := 1` looked up as `map 1` returns `AmbiguousStringTemplate` instead of `TemporaryCanonicalPresentationUnavailable MapValueKind` | Confirm whether `AmbiguousStringTemplate` is the intended diagnostic or `TemporaryCanonicalPresentationUnavailable` should surface |
| 8 | **Refined function narrowing out-of-bounds access** | 2 | `FunctionTests`: `narrowed function refinement cannot use the old projection`, `narrowing a sum preserves existential protection` (`AccessRejected (AccessPositionOutOfBounds 0 0)`) | Inspect `makeRefinedFunctionValue` / narrowed `InterpretedMap` order type after `PR 1C` |
| 9 | **Transfinite & slot-ordinal checks** | 2 | `DatraInterpretingTests`: `slot ordinal distinctness` (`L255`), `transfinite position recovery preserves the proof gate` (`L2314`) | Verify `OrdinalFamily` / slot-ordinal distinctness and opaque capture proof-gate contract |

### 2. Test-Harness & Presentation / Order Mismatches (24 failures)

| # | Cluster | Count | Suite / Test & Symptom | Cause / Quick Fix |
|---|---|---:|---|---|
| 1 | **`Int` enumeration witness order `(0, -1)` vs `(0, 1)`** | 5 | `ValInjectivityTests`: `non-injective function on declaration RHS`, `coalized function acts as a constant value`, `multiplying Int capture by 0`, `raising Int capture to 0`, `same-branch unused capture over non-singleton domain` | Alternating `Int` enumeration visits `0, -1, 1, ...`, so the first colliding pair is `(0, -1)` rather than `(0, 1)` |
| 2 | **`IntLimit` / `Bool` template compilation without `Std`** | 3 | `ValInjectivityTests` (2): `multiplying IntLimit capture by 0`, `adding Infinity to IntLimit capture` (`AmbiguousStringTemplate`); `DatraInterpretingTests` (1): `pointwise numerical templates share their decimal inverse` (`AmbiguousStringTemplate` on `Bool` template) | Non-`Std` fixtures need `val` canonical presentation bindings or `IntLimit` / `Bool` codec support matching template compilation |
| 3 | **Non-`Std` `testEvalScope` remaining gaps** | 4 | `DatraInterpretingTests`: `booleans and Either` (`TemporaryCanonicalPresentationUnavailable BooleanValueKind`), `combinatorial numerical systems` (`TemporaryCanonicalPresentationUnavailable BooleanValueKind`), `combined type systems` (`UnknownIdentifier "and_body"`), `atlas-map federations` (`TemporaryCanonicalPresentationUnavailable MapValueKind`) | Tests still call `renderInterpretedValue` (no scope) on `BooleanValueKind` / `MapValueKind` or reference `and_body` outside `Std` |
| 4 | **`StringLang` / `Strings` shape, order & rendering shifts** | 5 | `DatraInterpretingTests`: `literals and arithmetic` (ASCII string map shape/order), `specification` (ASCII string self-spec), `closed infinite valued range` (`negativeInfinity` pageCount == 2), `pointwise string templates` (lexicographic `langFiniteEnumeration` order vs written branch order), `integers and integer ranges` (`ird (-1)` presentation without `Std`) | Legacy `AsciiMap` / written-order / `withValuePresentation` expectations from pre-`PR #112` |
| 5 | **Non-`rule` declarations hitting `DeclarationInjectivityUndecidable`** | 2 | `DatraInterpretingTests`: `callable branch syntax retains structural capture schemas`, `declaration projections preserve ordered capture witnesses` | Pre-`rule`-default test fixtures constructing non-injective / syntax-capture declarations without `[DeclarationRule]` |
| 6 | **Remaining Phase A test-fixture adjustments** | 5 | `DatraInterpretingTests`: `rendered declaration descriptors are presentation only` (`L1921`: order type `[1, 0]` vs `[2]`), `declaration alternatives share a proved name inverse` (`L2085`: `UnknownIdentifier`), `dependent identifier rule identity survives narrowing` (`L5287`: `CanonicalIdentifierExpression` vs `CanonicalNonEmptyString`), `identifier mismatch diagnostics without libraries` (`L255`), `located rejection` (`L255`) | Minor fixture / assertion updates from Phase A test migration |
