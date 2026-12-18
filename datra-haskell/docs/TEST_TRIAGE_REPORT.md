# Test Suite Triage Report (`PR 1D`)

All 6 test suites compile and link cleanly with `-f-liquid` and zero warnings. Source-level tests in `datra-parsing-test` and `datra-interpreting-test` prepare `std.datra` once at startup via explicit `StandardLibraryScope` (no `System.IO.Unsafe`), running all 782 tests in `datra-interpreting-test` in **2.96s**.

## Summary Across All 6 Test Suites

| Test Suite | Total | Pass | Fail | Bucket 0 (Too Early / Deferred) | Buckets 1–4 (Actionable / Triage) |
|---|---:|---:|---:|---:|---:|
| `datra-core-test` | 61 | **61** | 0 | 0 | **0** |
| `datra-types-test` | 40 | **37** | 3 | 0 | **3** |
| `datra-parsing-test` | 19 | **11** | 8 | 4 | **4** |
| `datra-rewrite-stack-test` | 88 | **69** | 19 | 2 | **17** |
| `datra-cli-test` | 31 | **3** | 28 | 23 | **5** |
| `datra-interpreting-test` | 782 | **151** | 631 | 555 | **76** |
| **Total** | **1021** | **332** | **689** | **584** | **105** |

---

## Bucket 0 — Too Early to Fix Right Now / Deferred in Design Doc (584 failures)

These failures are caused by defects explicitly tracked for later PRs in `REWRITE_EVALUATION_REFACTOR_PLAN.md` and should not be worked around in `PR 1D`:

| Cluster | Count | Suites & Details |
|---|---:|---|
| **`std.datra` fails admission with erroneous `UnknownIdentifier "from"`** | 583 | • `datra-parsing-test` (4): `brace separator semantics`, `dependent arguments and argumentative maps`, `syntax regressions`, `natural maps parse in order`<br>• `datra-rewrite-stack-test` (1): `cyclic from/range hooks enforce finite origins...`<br>• `datra-cli-test` (23): 11 report `std.datra: UnknownIdentifier "from"` directly; 12 `build` cases hit `/dev/output.datra.error: permission denied` when `build` tries to emit the `std.datra` error beside `/dev/null`<br>• `datra-interpreting-test` (555): all `programCase` / `expressionCase` / `expectSourceValue` cases loading `AllStandardLibrary` (includes `StandardLibraryTests`, `OverloadTests`, `IntegrationTests`, `DatraTypeLawTests`, `FunctionTests.application`/`recursion`/`shared argument-schema`, `ScopeTests` source cases, and `DatraInterpretingTests` source cases) |
| **Same cyclic-template admission defect (`UnknownIdentifier "span"`)** | 1 | • `datra-rewrite-stack-test` (1): `mutually cyclic let templates resolve with and without explicit signatures` (`minimal NaturalLiteral <-> let Nat cycle`) |
| **Known deferred baseline items** *(currently shadowed behind `std.datra` `from`)* | — | • `WholeCaptureExtent` cases (deferred to `PR 4B`)<br>• `this[i]` / `yield this` (`StandardLibraryTests.hs:31–33`, `ScopeTests.hs:228–236`; deferred post-Part-4) |

---

## Bucket 1 — Pre-Agreed Semantic & Format Shifts from `REWRITE_EVALUATION_REFACTOR_PLAN.md` (39 failures)

Expectations already specified as changed by `PR #112`, `PR 1C`, and `PR 1C.2`:

| Cluster | Count | Suites / Tests | Old Expectation → Current Behavior |
|---|---:|---|---|
| **Unmarked contextual bindings (`PR 1C`)** | 5 | `ScopeTests`: `the public contextual declaration is def-marked`, `a user declaration cannot replace public this / private _this / public it / private _it` | Contextual bindings were `DeclarationDef`-marked (`InconsistentShadowing`) → now unmarked ordinary local bindings that can be shadowed cleanly |
| **Isolated `ScopedExpression` (`a.b === a.(b)`, `PR 1C`)** | 12 | • `DatraRewriteStackTests` (6): `nested host blocks...`, `an explicit provider selects...`, `speculative container propagates verified...`, `verifyDeferredSlots...`, `candidate block-capture admission...`, `PlainContainer siblings...` (`ScopedSourceOpenFailed Datra (UnknownIdentifier "Datra")`)<br>• `DatraRewriteStackTests` (4): `outer publication does not enter a nested frame`, `non-openable scoped sources stay closed`, `waking suspended nodes preserves intermediate scopes`, `provider qualification keeps captures in the caller's scope`<br>• `ScopeTests` (1): `ordered module inputs retain their imported provider` (`retained_second.datra` opens `First` inside `Datra.(...)`)<br>• `ScopeTests` (1): `opening a plain named map requires a declaration family` | `Datra.(...)` previously kept ambient scope open and plain `(opened : 5)` had no family → `ScopedExpression` is now strictly isolated (`openIsolatedProvider`), and plain named maps carry a `DependentDeclarationFamily` so `(opened : 5).opened == 5` |
| **Detached `outerBlock` module test fixture (`PR 1D` plan)** | 8 | `ScopeTests.module preparation` (8 tests): `UnknownIdentifier "module_exports"` | Unclosed `makeExpressionBlockValue` referencing `module_exports` from ambient `rootScope` without capturing it |
| **Pre-`rule`-default canonical presentation (`PR 1D` plan)** | 3 | • `DatraCliTests` (2): `build executes one declared block`, `source and canonical AST execution agree` (`"\"retained\""` → `"value"`)<br>• `ScopeTests` (1): `a higher local declaration wins over overlap` (`"9"` → `"x"`) | Declarations without `rule` are canonical `val`s by default |
| **Canonical AST `string-template` & backtick structured grouping (`PR #112`)** | 6 | • `DatraCliTests` (3): `ast matches its golden file`, `interpret consumes the golden AST`, `build writes the same AST...` (`test/fixtures/cli/retained_provider.ast`)<br>• `DatraParsingTests` (3): `dependent declaration precedence`, `literal templates`, `identifier operator AST syntax` | Old `($ "do %...")` / `EitherType (StringTemplate ...)` → `($ (string-template ...))` / `MapSequence [...]` |
| **Private optional generic moved to evaluation time (`PR #112`)** | 1 | `DatraParsingTests`: `generic source parsing` (`{value? : &_T?} -> Any`) | Old parse-time rejection → parses cleanly and fails evaluation with `PrivateParameterCannotBeOptional "_T"` |
| **Stronger `StringLang` overlap witnesses (`PR #112`)** | 4 | `DatraRewriteStackTests:624`, `ScopeTests:1193`, `DatraInterpretingTests:2034` (`Nothing` → `Just "item 10"`); `FunctionTests` `open images preserve undecided overlap` (`Nothing` → `Just "type tail"`) | Previous heuristic returned `Nothing` (undecided) → exact `StringLang` intersection now proves a concrete overlapping witness |

---

## Bucket 2 — Phase A Mechanical Migration Artifacts & Test-Stub Gaps (26 failures)

Failures introduced purely by test-harness migration off deleted AST/API nodes (`rootScope`, `AST.Conditional`, `AST.AnyType`, `AST.NaturalType`, `AST.BooleanLiteral`, `withCanonicalValueName`, `NamedMapView`):

| Cluster | Count | Suites / Tests | Cause |
|---|---:|---|---|
| **`testConditional` vs `BooleanForm`** | 4 | `ClosureCollectorTests` (`cyclic let`), `DatraInterpretingTests` (`dependent identifier rule identity`, `propConditionalArithmeticRange`), `FunctionTests` (`unnamed generic rows`) | `testConditional` matches `DependentArgument "True" 1` / `"False" 0`, whereas `Equality` returns `BooleanForm` (`booleanValue`) |
| **Non-`Std` tests missing `Std` / `Nat` / `Any` / `Maybe` / `true` in `hostScope`** | 12 | `DatraInterpretingTests`: `ordinals.datra` (`UnknownIdentifier "Std"`, ×5: `canonical results`, `rendering`, `access`, `identifier types`, `typed rejections`), `combinatorial numerical systems` (`BooleanValueKind`), `combined type systems` (`UnknownIdentifier "Any"`), `dependent identifier access` (`Nat` not in `hostScope`), `propOptionalIntegerRangeBranches` (`UnknownIdentifier "Maybe"`), `booleans and Either` (`False is the named zero map`); `FunctionTests` (×2: `BooleanValueKind` presentation without `Std`) | `hostScope` intentionally contains only `Datra`, not `Std`; tests evaluating `Nat`/`Any`/`Maybe`/`Bool` or rendering `BooleanValueKind` without `Std` need explicit local bindings or `stdScope` |
| **Test stub `evaluateNatural` too narrow** | 1 | `DatraTypesTests`: `argument schemas` (`compileParameters evaluateNatural privateOptional`) | Stub `evaluateNatural` only handles `ref "Nat"` and rejects `AsciiStringLiteral "_value"` |
| **`hostScope` adds `Datra` to local layer** | 1 | `ClosureCollectorTests`: `identical declarations in one activation keep their installed slots` | `scopeLocalDeclarationMembers` sees `[same, same, Datra]` (3 entries) instead of 2 |
| **Migrated `selectLexicalDeclaration` stub** | 1 | `DatraRewriteStackTests`: `installBlockPublications preserves AdmittedDeclarations...` | Test passed `\_ _ _ -> Right Nothing` to `selectLexicalDeclaration` |
| **Removed `withCanonicalValueName` in `stdlibFreeScope`** | 2 | `ValInjectivityTests`: `multiplying IntLimit capture by 0...`, `adding Infinity to IntLimit capture...` (`AmbiguousStringTemplate`) | `IntLimit` / `Infinity` / `-Infinity` were bound via `evaluatedDependentDeclaration` instead of real canonical declarations, so template compilation lacked canonical names |
| **Removed `withValuePresentation` / `NamedMapView` / unwrapped lookup payload** | 5 | `DatraInterpretingTests`: `integers and integer ranges` (`ird (-1)` rendering without `"from -1 down"` presentation), `transfinite position recovery`, `named map collisions` (L5319 unnamed lazy map), `identifier mismatch diagnostics`, `located rejection`; `ScopeTests`: `block closure` (L885 `lookupValueFieldName` already unwrapped) *(6 total; 1 counted under `ScopeTests`)* | Test helpers still asserted removed wrapper shapes (`withValuePresentation`, linear lazy-map scan in `namedAccessValue`, `DependentArgument` wrapper on lookup value field) |

---

## Bucket 3 — Confirmed Production Bugs (14 failures)

Clear production regressions contradicting established invariants:

| Bug | Count | Smallest Reproducer | Root Cause |
|---|---:|---|---|
| **`decideFederationDisjointness` rejects `(x : Any) \| Any`** | 13 | `Types.eitherValue (Types.identifierTypeValue tLang Types.anyTypeValue) Types.anyTypeValue` → `Left EitherAlternativesNotDistinct` (`DatraTypesTests` `generic identifier disjointness` + **12 tests** in `FunctionTests.nested generic construction` where `{entries? : Any}` desugars to `(entries : Any) \| Any`) | In [Either.hs](file:///home/alex/Desktop/datra/datra-haskell/src/DatraTypes/Evaluation/Either.hs#L138-L139), `PrimitiveTypeForm AnyPrimitive` runs before checking whether the other side is a public `DependentArgumentTypeForm` (`entries : Any`), falsely treating a public named `Any` as overlapping unnamed `Any` |
| **Constructing `this` forces the bindings list tail** | 1 | `dependentDeclarationFamilyValueForBindings rootEvaluationIdentity (firstBinding : error "tail forced")` (`ScopeTests.hs:218`) | `dependentDeclarationFamilyValueForBindings` forces the spine of the bindings list (`reserveDeclarationOccurrences` / `admitDeclarationFrame`) instead of keeping construction lazy |

---

## Bucket 4 — Ambiguous Failures (Needs Decision Before Updating Tests or Code) (26 failures across 10 clusters)

| # | Cluster | Count | Smallest Input / Site | Old Expected vs. Current Actual | Hypotheses & Recommendation |
|---|---|---:|---|---|---|
| 1 | **`OptionalType` (`T?`) vs `Nothing` subfederation** | 2 | `ScopeTests.hs:1147` (`Nothing of range_0_4?`); `ValInjectivityTests.hs:413` (`(optval 3) of Int?`) | Expected `DecisionProved ()` / `True`; got `DecisionRefuted` / `False` | **Likely Bucket 3 bug or `testNothingExpr` mismatch**: `OptionalType` desugars via `optionalValue` (`Nothing? : () \| T`), whereas `testNothingExpr` is `Nothing? : ()` and `(optval 3)` is `3 ~> Int?`. Worth a 1-check verification of `OptionalType` in `Evaluation.Expression` / `Specification`. |
| 2 | **`Int` enumeration witness order `(0, -1)` vs `(0, 1)`** | 5 | `ValInjectivityTests`: `bad 5`, `fn_val 1`, `z 3`, `p0 3`, `drop 2 3` | Expected collision witness `("bad 0", "bad 1")`; got `("bad 0", "bad -1")` | **Likely stale test**: `Int` Cantor/alternating enumeration yields `0, -1, 1, -2, 2, ...`, so the first two witnesses are `0` and `-1`. Recommend updating the 5 test assertions to accept any distinct colliding pair (or `("... 0", "... -1")`). |
| 3 | **`DependentArgumentAST` accepts bare `IdentifierReference`** | 1 | `DatraTypesTests.hs:496`: `prepareSyntaxCapture (syntaxCategoryTypeValue DependentArgumentAST) (ref "captured")` | Expected `SyntaxCaptureRejected`; got `SyntaxCaptureAccepted (ref "captured")` | **Stale test vs. contract**: bare identifier `x` is a valid `DependentArgument` (`x` with omitted annotation) or must `DependentArgumentAST` require explicit `:`? Recommend confirming contract with user. |
| 4 | **Optional-name forward/cyclic template matching** | 2 | `DatraRewriteStackTests.hs:2112, 2562`: `let rule \`tag_opt_name %(a? : Tag)\` := "ok_name"` applied to `tag_opt_name (a : "one")` / `opt_name "one"` | Expected `Right "\"ok_name\""`; got `Left (UnknownIdentifier "tag_opt_name")` / `"opt_name"` | **Likely Bucket 3 bug**: forward/cyclic template head with `%(a? : Tag)` failed to match or wake. Needs quick check on `StringInterpolation` / `Observe` after Bucket 3 fixes. |
| 5 | **`StringLang` / `Strings` presentation & order shifts** | 5 | • `DatraInterpretingTests`: `literals and arithmetic` (ASCII string map shape/order), `specification` (ASCII string self-spec), `closed infinite valued range` (`negativeInfinity` pageCount == 2)<br>• `pointwise string templates` (`["user:last","user:first","item:last","item:first"]` → `["item:first","item:last","user:first","user:last"]`)<br>• `pointwise numerical templates` (`Bool` template `["falsefalse",...]` → `["00","01","10","11"]`) | Lexicographic `langFiniteEnumeration` order vs written branch order; `Bool` without `Std` renders underlying `0`/`1`; `Strings` byte-string representation vs old `AsciiMap` | **Mostly stale tests** from `PR #112` (lexicographic `langFiniteEnumeration`, `Bool` canonical names live in `Std`, `NonEmptyDatraString` replaced `AsciiMap`). Confirm `negativeInfinity` pageCount (`AtlasPageCount`) and `literals and arithmetic` map-shape check. |
| 6 | **Non-`rule` test declarations hitting `DeclarationInjectivityUndecidable`** | 2 | `DatraInterpretingTests`: `callable branch syntax` (`form %(capture_schema)`), `declaration projections preserve ordered capture witnesses` (`pair %(_first : vnru_2) with %(second : vnru_8)`) | Expected callable / `28`; got `NonInjectiveDeclaration DeclarationInjectivityUndecidable` | **Stale pre-`rule`-default test fixtures**: non-`rule` declarations now require an injectivity proof (and `10 * _first + second` over open ranges is undecidable without `rule`). Recommend marking those test declarations `[DeclarationRule]`. |
| 7 | **`Option A` non-stringifiable rule error precedence** | 1 | `ScopeTests.hs:1021`: `rule \`map %(1; 2)\` := 1` looked up as `map 1` | Expected `TemporaryCanonicalPresentationUnavailable MapValueKind`; got `AmbiguousStringTemplate` | **Stale test vs. error change**: `Strings` template compiler reports `AmbiguousStringTemplate` for non-stringifiable map capture. Recommend checking whether `TemporaryCanonicalPresentationUnavailable` should still surface. |
| 8 | **Unadmitted layer overlap timing** | 1 | `ScopeTests.hs:897`: `dependentDeclarationFamilyValueForBindings` on `[literal, literal]` | Expected `dependentDeclarationFamilyValueForBindings` to succeed and `namedAccessValue` to fail; `dependentDeclarationFamilyValueForBindings` itself now fails with `OverlappingNames "item 2"` | **Design shift**: `dependentDeclarationFamilyValueForBindings` now admits the group up front (rejecting duplicate `"item 2"` eagerly without forcing bodies). Confirm desired timing. |
| 9 | **Rendered descriptor lookup** | 1 | `DatraInterpretingTests.hs:1882` (`testDeclarationDescriptorIsNotAName`) | Expected `UnknownIdentifier "item CaptureDomain"`; got `UnknownIdentifier "missing_payload"` | Our migration changed `domainDeclaration` from `evaluatedDependentDeclaration` to `SuperEllipsisRangePlus (natural 0)` (whose `item CaptureDomain` matched the `rule` template and forced `missing_payload`!). Likely Bucket 2 migration artifact — verify. |
| 10 | **Remaining isolated rewrite-stack & interpreting items** | 6 | • `DatraRewriteStackTests`: `terminal rewrite rejection` (L1197), `parenthesized optional schema` (L1908), `custom let modifier wrapping cyclic declarations` (L2500s), `DemandPhraseSyntax wakes preserve RewriteQualifiedPhrase` (L3281)<br>• `DatraInterpretingTests`: `slot ordinal distinctness`, `atlas-map federations` (`TemporaryCanonicalPresentationUnavailable MapValueKind`) | Individual assertion mismatches (each 1 test) | Inspect each briefly once Bucket 1–3 fixes land. |
