# Evaluation, String Algebra, Declaration Unification, Closure, and Runtime Refactoring Plan

This document specifies the architectural guardrails, separation boundaries, baseline known test failures, and PR-sized implementation plan across `src/`, `app/`, and `test/`:

- **Phase 1A (`PR 1A.1` – `PR 1A.2`)** *(provisional, up for revision)*: Unified 256-bit `StringLang`, `CardinalityWitness`, `StringCodec`, presentation/reserved-name authorities, dead `TemplateForm`/orphan removal, `datra-types-test` compile fix, and string/collection/decoding soundness fixes (`StringTemplate` subfederation, `listTypeValue`, `isEmptyMap`, `evalValues`, `Str` test bindings).
- **Phase 1B (`PR 1B`)**: Per-branch lazy `DeclarationNameEvidence`, stale-knot fixes, `WholeCaptureExtent` lexical-skip vs. committed-rejection separation, and canonical/block policy (clearing all remaining baseline test failures before declaration unification).
- **Phase 1C–1E (`PR 1C` – `PR 1E`)** *(provisional, up for revision)*: Singleton-RHS rule flip (`a : b` fails iff `b` is singleton; `a := b` for singletons), unifying `DependentArgument` into `DependentDeclaration` (bidirectional `it` + eliminating all singleton-name assumptions), and uniform `StringLang`-keyed `NamedMapView`.
- **Phase 2 (`PR 2A` – `PR 2C`)**: Generic scoping & `^T` protection, lean `ClosureContext` (removing `ClosureSelf` and `selfRecursive`), `Inverse`, and `Recursion`.
- **Phase 3 (`PR 3A` – `PR 3B`)**: Unified `EvalM` + acyclic `Declaration`/`Function`/`Scope` splits, and per-scope lazy memoization (Issue 3).
- **Phase 4 (`PR 4A` – `PR 4B`)**: Parser/canonical-parser/escape-syntax & standalone semantic/IO/diagnostic fixes, unified parse/rewrite pipeline, `Stack/Machine.hs` split, and outer monads.

---

## Design Guardrails & Separation of Concerns

Every PR must preserve the following invariants and boundaries:

1. **One sub-phase = one focused PR (with hard stop-checks)**:
   - Complete and verify each PR independently before starting the next. Never combine unrelated refactors across PRs.
   - Refactoring/cleanup PRs must stay small and net-neutral or shrinking in production code (explicitly justify any >400 net production LoC increase).
   - Confirm at least one live production consumer before adding any type, field, or callback record.
   - **Replace, do not layer**: When introducing a unified abstraction in `src/DatraTypes/`, delete the ad hoc implementations and stale parallel representations it replaces in the same PR so old and new paths cannot coexist or diverge.
2. **No static self-recursion analyzer or unagreed diagnostic errors**:
   - Do not retain `selfRecursive :: Bool` on `ClosedBlockFunctionSource` or add a `SelfRecursion` classification / `UndecidableSelfRecursion` diagnostic. Once `ClosureSelf` `_this 0` rewriting is removed, self-recursive and mutually recursive declarations are tracked uniformly by `DeclarationOccurrence`.
   - Never add a new `InterpretingError` or `FunctionFailure` constructor without explicit user sign-off.
   - Valid Datra constructs involving dynamic member access, `Lookup`, `_this`/`_it`, or opened providers (such as `let name := (person : Person -> Str) (do person.name)`) must never be rejected by static closure analysis; unresolved dynamic dependencies degrade cleanly to `UnresolvedFunctionSource`.
3. **Strict laziness across closure & static analysis**:
   - Never invoke `evaluate` or force lazy `ContextualLevel` value thunks during closure collection or static provider walking (preventing `<<loop>>` on self-referential `Fun` `this` and preventing dead-branch evaluation failures).
   - Keep `ScopedExpression` provider metadata (`Maybe DeclarationGroup`) separate from the lazy evaluated value thunk on `ContextualLevel`.
4. **Single authority & acyclic module ownership**:
   - All string-language, cardinality-witness, interpolation-codec, ASCII-byte (`0..255`), reserved/builtin-name, identifier-unwrapping, canonical-presentation, and named-map-view rules belong in `src/DatraLanguage/` or `src/DatraTypes/`. Do not build parallel string-domain or split-matching engines in `app/`; reuse the core authorities and polymorphic `StringInterpolation.Exact` (preserving literal-guided `captureSplits` boundaries).
   - Never introduce singleton-name parallel fast paths (`SimpleIdentifier*`, `LiteralIdentifierName`, `staticDependentArgument`, `Maybe String` slot names) alongside general name families; represent singleton names as the `LangLiteral` / 1-element case of the general `StringLang` / `DependentDeclaration` machinery.
   - Retain concrete single-string types **only** for genuinely concrete already-selected runtime artifacts (`NamedMember`, `DeclarationPresentation SimpleIdentifierString`, and fixed contextual role names in `ContextualDeclaration.hs`).
   - Do not introduce single-implementation callback records (such as a multi-field `Resolver` dictionary) when a concrete context holding `Scope` suffices.
   - Do not import cross-domain utilities across sibling evaluation domains (e.g., `Evaluation/Function/Generics.hs` must not import from `Evaluation/Declaration/Admission.hs`; `DatraHost`/`Module` must not depend on `Expression.hs`).
5. **Boundaries not to blur**:
   - **AST syntax matching vs. evaluated string/name matching**: Keep `StringInterpolation.hs` / `Matching.hs` / `SyntaxRegion.hs` (layout, whitespace gaps, `OptionalType` omission) strictly separate from `StringLang` / `StringCodec`. Share only polymorphic `StringInterpolation/Exact.hs`.
   - **Three distinct value projections**: Keep **source presentation** (`Presentation.hs`: `"\"a\""`, `"$up"`), **interpolation/name text** (`StringCodec`: `"a"`, `"up"`), and **semantic identity** (`Value/Semantics.hs`: `CanonicalAsciiString "a"`, `CanonicalIdentifierExpression (SimpleIdentifierString "up")`) separate; never silently fall back across them.
   - **Name membership (`StringLang`) vs. ordinal enumeration (`OrdinalIndexedFamily`) vs. unevaluated admission skeletons (`Admission.skeletonImage`)**: Preserve O(1) lazy refutation without forcing capture schemas and keep open/transfinite families working without ordinal indexing.
   - **Lexical whole-capture non-match vs. committed syntax rejection**: Keep `WholeCaptureExtent` non-matches separate from `ProperCaptureExtent` committed candidate rejections, and keep fallback rejection policy separate from declaration admission.
6. **Retained for future hookup**:
   - `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`.
   - Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
7. **Test rigor & verification**:
   - Pair every static-refutation or negative/exclusion test with a non-vacuous positive control proving the active branch triggers.
   - Exercise ordinary declarations independently of `std.datra`, covering optional names (`a? : T`), optional values (`T?`), non-singleton/template names (`($"a" | $"b") : T`, `$"a_{Nat}" : T`), specification (`~>`/`<~`), and subfederation (`of`).
   - Run focused `-f-liquid` tests after each PR, and one full `cabal test all -f-liquid` check at the end of `PR 4B`.

---

## Baseline Known Test Failures (Owned by PR 1A.1, PR 1A.2 & PR 1B)

These test failures exist on the base branch and are resolved before Phase 1C begins:

1. **`datra-types-test` compile failure (`OwnedAtlasInsertion`) — owned by `PR 1A.1`**:
   - **Symptom**: Compile error at `test/DatraTypesTests.hs:1578–1594`.
   - **Mechanism**: Test passes a 2-arg lambda `(\targetCell component -> ...)` to `withAtlasMorphismImage`, which expects a 1-arg `OwnedAtlasInsertion` packet (`ownedInsertionTarget` / `ownedInsertionMapping`).
2. **`AST.stringType` (`Str`) and `AST.booleanType` (`Bool`) evaluated in bare `rootScope` — owned by `PR 1A.2` & `PR 1B`**:
   - **Symptom**: `Str type` (`test/DatraInterpretingTests.hs:807`) fails with `UnknownIdentifier "Str"` (with additional bare-`rootScope` `AST.stringType` sites at lines 815, 1683, 1735, 1742, 1791, 1799, 2705); `Boolean type` (`testBooleansAndEither` at line 2617) fails with `TemporaryCanonicalPresentationUnavailable EitherValueKind`.
   - **Mechanism**: `AST.stringType` (`IdentifierReference "Str"` in `AST/Syntax.hs:83`) is evaluated in empty `rootScope` without loading `libs/std.datra` or binding `Str`, and `BooleanType` evaluates to `makeBooleanType` (`EitherForm` without `ValuePresentation`) rather than `std.datra`'s `Bool`.
3. **`NaturalLiteral` `WholeCaptureExtent` rejection during `std.datra` syntax rewriting — owned by `PR 1B`**:
   - **Symptom**: `StandardLibraryTests`, `argumentative maps`, `string templates`, and `std.datra`-parsed `shared argument-schema matrix` cases fail with `RejectedSyntaxCandidates [CandidateRejectionReport { rejectedCandidateExpected = Just (Right "NaturalLiteral"), rejectedCandidateReason = RequiredChildExhausted, ... }]`.
   - **Mechanism**: `libs/std.datra` defines `def $"%(Datra.NaturalLiteral)" := ...` (`WholeCaptureExtent`). `StringInterpolation/Matching.hs` matches it against every AST node, `SyntaxRewriting/Capture.hs` returns `CaptureRejected` for non-`IdentifierReference` nodes, and `SyntaxRewriting/Admission.hs` (`filterFallbackRejectionsAndBlocked`) only filters fallback rejections on `UnresolvedApplication` of length $\ge 2$ (while `enterSequence []` and `finalizeSequenceTree` bypass it). Single-node root expressions fail rewriting, and non-empty `rejections` forces `finalizeNodeEffects` to invoke `observeSemantic` eagerly on every non-numeral AST node.
4. **Eager canonical value evidence across non-`rule` declarations — owned by `PR 1B`**:
   - **Symptom**:
     - `testDeclarationNameImage`: `Left (UnknownIdentifier "missing_schema")`
     - `testCallableBranchSyntax`: `Left AmbiguousStringTemplate`
     - `testDeclarationWitnessOrder` (`open numeric images use the same invocation`): `Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable ...))`
     - `modulePreparationTests` (`ordered module inputs retain their imported provider`): `expected Right "\"retained\""`, got `Right "member"`
   - **Mechanism**: `Evaluation.Scope.scopedDependentDeclarationIsCanonicalValue` returns `True` for every non-`rule` source/evaluated value declaration (not only `val`-marked declarations). `attachCanonicalWitness` demands `prepareDeclarationCanonicalEvidence`: `declarationPreparedBranches` eagerly traverses all branches (`traverse preparedNameBranch branches`), forcing unrelated `missing_schema`/`Expr` branches; non-`rule` open-domain numeric expressions (`10 * _first + second` on `[2..] × [8..]`) hit `ValueImageUndecided`; and `member := First.member` (`test/fixtures/modules/retained_second.datra`) wraps `"retained"` with canonical presentation `"member"`.
5. **Detached `makeExpressionBlockValue` isolation in `modulePreparationTests` — owned by `PR 1B`**:
   - **Symptom**: `modulePreparationTests` (`test/Datra/Interpreter/ScopeTests.hs`) using `outerBlock` fail with `UnknownIdentifier "module_exports"`.
   - **Mechanism**: `outerBlock = makeExpressionBlockValue (makeExpressionBlock [] [] (ref "module_exports"))` has `evaluatedExpressionBlockOrigin = Nothing` and empty captures `[]`, while `module_exports` lives in the ambient `moduleScope`. `prepareModule` -> `executeExpressionInScopeAt` -> `resolveExpressionBlock` -> `replayClosedBlockScope` runs `isolateContextualScope` whenever origin is `Nothing`, stripping all non-contextual layers from `moduleScope`.

---

## Phase 1A — Unified Algebraic String, Cardinality & Codec Pipeline (`src/DatraTypes/`)

> **Status: Provisional design, open to revision.** The algebraic model below (`StringLang`, `CardinalityWitness`, `StringCodec`) is the target model for unifying string sets, template codecs, and cardinality/witnesses in `src/DatraTypes/`. Revisit details before implementing each sub-PR if tighter invariants emerge.

### PR 1A.1 — 256-Bit `StringLang`, `CardinalityWitness`, String Soundness Fixes & Orphan Cleanup (Provisional)
- **Restore `datra-types-test` (`test/DatraTypesTests.hs:1578–1594`)**: Update `withAtlasMorphismImage` call site to 1-arg `OwnedAtlasInsertion` (`ownedInsertionTarget` / `ownedInsertionMapping`) so `datra-types-test` compiles and verifies this PR.
- **Single 8-bit ASCII byte authority (`0..255`) & validated string construction**:
  - Export one `asciiCardinality = 256` / `maxAsciiCode = 255` / `isAsciiByte` authority used across all 7 sites (`DatraLanguage/Identifier.hs:100`, `DatraLanguage/Pretty.hs:348`, `DatraTypes.hs:968`, `Evaluation/Construction.hs:90`, `Evaluation/Value.hs:2373`, `Evaluation/Specification/String.hs:222`).
  - Enforce `< 256` validation at the single `AsciiString` construction boundary instead of letting 15+ call sites bypass it via unvalidated `makeAsciiString` (`Evaluation/Construction.hs:60–85`).
- **Regular/Template String Language IR (`StringLang` + 256-bit `CharSet`)**:
  ```haskell
  data StringLang
    = LangEmpty
    | LangLiteral String
    | LangCharSet CharSet                 -- 256-bit (4 x Word64) Datra ASCII bitset
    | LangConcat [StringLang]
    | LangUnion [StringLang]
    | LangRepeat Natural StringLang       -- L^{\ge k} (e.g. Str = LangRepeat 0 allAscii)
    | LangOpaque (String -> Decision ())  -- fallback for arbitrary DependentSum predicates
  ```
  - Compile `Never`, literals, `Char`, `Str`, `List>=k Char`, `NaturalLiteral` (`"0" | [1-9][0-9]*`), `Int`, `IntLimit`, `EitherForm`, `ConcatenatedMapForm`, `StringTemplate`, and finite/half-infinite integer intervals (in $O(\log_{10} N)$ nodes, without enumeration) into `StringLang`.
  - Provide one Brzozowski-derivative engine over character equivalence classes (minterms, with a fuel guard returning `DecisionUndecidable`) deciding:
    1. **Membership (`s ∈ L`)** (while polymorphic `StringInterpolation/Exact.hs` continues to extract concrete template capture tuples).
    2. **Intersection / Disjointness (`L1 ∩ L2 = ∅?`)** returning the shortest concrete overlap witness `String`.
    3. **Inclusion (`L1 ⊆ L2`, i.e., `of`)** and **Equality (`L1 == L2`)** via $L_1 \cap \overline{L_2} = \emptyset$.
    4. **Exact Cardinality** via structural recursion (`CharSet` `popCount`, union/product rules).
    5. Fast conservative prefix/suffix/alphabet/length bounds when `LangOpaque` is present.
- **String & collection soundness fixes built directly on `StringLang` / `CharSet`**:
  - **Fix `StringTemplate` subfederation false refutation (`Evaluation/Federation.hs:166–228`, `Structural/Subfederation.hs`, `Evaluation/Boolean.hs:57–70`)**: Route string-federation/template inclusion through `StringLang` (`L1 ⊆ L2`) and stop `decidePrimitiveSubfederation` from falling into `missingMember` (`AtlasMapFederationRefuted`) for `StringTemplateAtlasMapFederation`, fixing `$"x_{0..5}" of $"x_{Nat}"` (proves), `$"x_{Nat}" of $"x_{0..5}"` (refutes), cross-form equivalences (`$"x_1{Nat}" of $"x_{Nat}"`, `$"x_{Nat}" of $"x_{NaturalLiteral}"`), and downstream `equalValues`.
  - **Fix `listTypeValue` ignoring `elementType` on strings (`src/DatraTypes/DatraTypes.hs:1094`)**: Replace the blind `AsciiStringValueKind -> pure ()` bypass by validating concrete string characters and `StringLang` `CharSet` alphabets against `elementType` (while preserving the 1-element list fibre for e.g. `"abc" ~> List Str`), rejecting `"abc" ~> List Bool`, `"abc" ~> List (0..5)`, and `$"x_{Nat}" ~> List Bool` while accepting `"abc" ~> List Char`, `"abc" ~> List Str`, and `NaturalLiteral ~> List (48..57)`.
  - **Align empty-string vs. empty-map semantics (`Evaluation/Map.hs:327` `isEmptyMap`, `Value/Semantics.hs`)**: Audit `AsciiStringForm ""` across `isEmptyMap`, `Value/Semantics.hs`, `Map.hs` concatenation, `Overload.hs:629` (`EmptyArgumentSchema`), `ArgumentativeMap.hs:158`, and `Function/Generics.hs:316` so empty-string identity and schema boundaries are consistent.
- **Unified Federation Cardinality & Witnesses (`CardinalityWitness`)**:
  ```haskell
  data CardinalityWitness a
    = CardEmpty          -- proved |S| = 0
    | CardSingleton a    -- proved |S| = 1
    | CardMultiple a a   -- proved |S| >= 2 (provably distinct a1 /= a2)
    | CardNonEmpty a     -- proved |S| >= 1, cardinality unknown
    | CardUnknown
  ```
  - Total monoidal union (`EitherForm`, non-strict across branches) and product/concatenation combinators.
  - Sound `OrdinalIndexedFamily` cardinality: order `0` -> `CardEmpty`; order `1` -> `CardSingleton v0`; finite order `n >= 2` scans for any `vi /= v0` (only certifying `CardSingleton` if all `n` elements prove equal); transfinite order ($\ge \omega$) returns `CardMultiple` when proved injective or `v0 /= v1`, and otherwise `CardNonEmpty` (**never** `CardSingleton`).
  - Covers `EvaluatedStringTemplate` (unblocking infinite template generic binders such as `^$"x_{Nat}"` in `Generics.prepareGenericBinders`), `CoalizationForm` (`Int`/`IntLimit`), `Char`, and structural `naturalLiteralTypeValue` (`DatraTypes.hs:977–1017`, removing its fake `ToStringForm` `staticTarget`, fixing `$"abc_{Nat}" of NaturalLiteral`, and reconciling `ResultContract.hs:28–29, 61–64`).
- **Delete/replace in the same PR**:
  - Remove `StringImage` (`Specification/Decision.hs`), `requiredPrefix`/`requiredSuffix`/`requiredLiterals`/`allowedCharacter`/`stringFederationDistinctMembers`/duplicate `literalString` vs `exactString`/unused `selectMember` in `selectCharacters` (`Specification/String.hs:234–378`), `domainDistinctRepresentatives` 0/1 probing (`ValueImage.hs:1092–1153`, fixing false `UnrecoveredSingletons` certification in `checkUnrecoveredSlots`), `federationRepresentative` (`Either.hs:291–314`), and manual `EitherForm` string-overlap distribution (`Either.hs:192–199`).
  - Delete orphaned modules `src/DatraTypes/Identifiers/SimpleIdentifierType.hs` and `src/DatraTypes/Identifiers/DependentArgumentType.hs`, and either delete or unify orphaned `src/DatraTypes/Strings/AsciiMap.hs` & `src/DatraTypes/Strings/AsciiString.hs` (currently only imported by `test/DatraTypesTests.hs:10–11`).

### PR 1A.2 — Unified `StringCodec`, `evalValues`, Presentation/Reserved-Name Authorities & Dead `TemplateForm` Removal (Provisional)
- **Single `StringCodec` authority (`src/DatraTypes/`)**:
  - One codec table mapping any interpolatable Datra domain (`Str`, `Char`, `Nat`, `Int`, `Bool`, `IntegerLimit`, `IdentifierExpression`, `Nothing`, and unions thereof) to `(toText, fromText, textLanguage :: StringLang)` and sharing one decimal-natural parser/formatter across `DatraTypes.hs` (`parseNaturalValue`, `naturalLiteralTypeValue`), `TemplateNames.hs`, and `ToString.hs`.
  - Drive both expression templates (`Evaluation/ToString.hs`) and declaration templates (`Evaluation/TemplateNames.hs`) from `StringCodec` + `StringLang` so both agree on `1 | 2`, `0 | Infinity`, `Nothing`, `Char`, and `$up`.
  - **Fix `evalValues` on constant non-string targets (`src/DatraTypes/Evaluation/Eval.hs:20–28`)**: Rewrite `evalValues` directly on `StringCodec` + `CardinalityWitness`, matching constant targets via `StringCodec`'s `toText` (without indexing `AsciiStringForm` character 1 via `accessValues matched (makeNatural 1)`, without calling dead `templateValue`, and without leaking source presentation from `canonicalValueText`).
  - Prove template injectivity directly via slot-codec injectivity + `StringLang` unambiguous concatenation.
  - Consolidate the 4 manual capture-index `EvaluatedStringTemplate` builders (`Expression/StringTemplate.hs`, `Declaration/Branch.hs`, `ValueImage.hs`, `ToString.hs`), the 2 Cartesian-product template-branch expanders (`StringParsing.hs:142–180`, `DependentDeclaration.hs:86–115`), and the 5 ad hoc deduplication helpers (`distinctStrings`, `stableUnique`, `nubBy`, `nub`, `allDifferent`).
- **Presentation, reserved-name & string-projection cleanups**:
  - Fix `$up` rendering in `Presentation.hs:52–53` (currently wraps `IdentifierReference` instead of `AsciiStringLiteral`, rendering `$up` as `"$(up)"`).
  - Make `Numerical.integerLimitNameImage` recurse into `EitherForm` so `IntLimit | "none"` renders without `TemporaryCanonicalPresentationUnavailable`.
  - Provide one shared helper in `src/DatraTypes/` for unwrapping `IdentifierExpressionForm`, `CanonicalIdentifierExpression`, and `NothingForm`.
  - Centralize hardcoded names & operators (`"Infinity"`/`"-Infinity"` across 6+ sites in `Presentation.hs`, `TemplateNames.hs`, `DatraHost.hs`; `"up"`/`"down"` in `DatraTypes.hs:1057–1061`; `"Str"` in `AST/Syntax.hs:83`; `"0"` in `Parsing.hs:454`; duplicate `"Any"` in `DatraHost.hs`; duplicate `'-'`/`minusSign` in `CanonicalParsing.hs:254`, `Identifier.hs:81–82`, `TemplateNames.hs:480–481`) into `DatraLanguage/AST/Reserved.hs` / a single builtin-names authority, and update bare-`rootScope` `AST.stringType` test sites in `test/DatraInterpretingTests.hs` (lines 807, 815, 1683, 1735, 1742, 1791, 1799, 2705) to either load `std.datra` or bind `Str` explicitly.
  - Replace raw `show (interpretedSemanticResult ...)` in `Evaluation/TypeFamily/Function.hs:50–51` (`FunctionSpecificationUndecidable`) with `canonicalValueText`.
  - Eliminate redundant `AsciiStringForm` -> `Natural` -> `InterpretedMap` -> `Char` round-trips in `Evaluation/Map.hs:269–273`, align `finishAccess`/`finishStaticAccess` (`Evaluation/Access.hs:257–262, 350–356, 430–434`), and deduplicate `ord` mapping in `RangeSelection.hs:109–113, 211–215`.
  - Tighten stringly-typed identifier fields in `Evaluation/Value/Semantics.hs` and `Evaluation/Value.hs` onto `SimpleIdentifierString` where they carry identifiers.
- **Delete/replace in the same PR**:
  - Delete `AtomicSpellingShape`, `verifySpellingDisjoint`, `decimalBoundary`, `templateStringImage`, and `captureAllowed` from `TemplateNames.hs`.
  - Delete unreachable `TemplateForm` (`Value.hs:957`), `TemplateSemantics`, `CanonicalTemplate`, `ToString.templateValue`, `Projection.templateHoles`/`combineHoles`, and all dead branches across 9 modules (migrating `test/DatraTypesTests.hs:562`), plus redundant `ToStringForm` where `interpretedStringTemplate` is already authoritative.

---

## Phase 1B — Per-Branch Lazy `DeclarationNameEvidence`, `WholeCaptureExtent` & Stale-Knot Fixes

Clears all remaining `app/` baseline test failures and ensures `DependentDeclaration` is clean and lazy before `DependentArgument` unifies into it.

### PR 1B — Per-Branch Lazy Evidence, `WholeCaptureExtent`, Stale-Knot Fixes & Canonical/Block Policy
- **Fix `NaturalLiteral` `WholeCaptureExtent` rejection cascade & eager observation (`app/SyntaxRewriting/`)**:
  - In `Capture.hs`, `Candidates.hs`, `Stack/Machine.hs`, and `Admission.hs`, separate lexical whole-capture non-match (`CaptureNotApplicable` / `CandidateSkipped` on `WholeCaptureExtent`) from committed syntax candidate rejection (`CaptureRejected` / `CandidateRejected` on `ProperCaptureExtent`).
  - Route `enterSequence []` and `finalizeSequenceTree` consistently with `finalizeNodeEffects` so non-numeral root non-applications (`(...)`, `true`, `1 == 1`, `x`) are skipped cleanly without triggering eager `observeSemantic`.
- **Per-branch lazy `DeclarationNameEvidence`** (`src/DatraTypes/Evaluation/Value.hs:1143–1147`):
  - Store `[Either InterpretingError PreparedDependentDeclaration]` (per-branch lazy thunks) with `declarationPreparedBranches = sequence` so selecting one branch or projecting descriptors/ordinals never forces sibling branches.
  - Reuse cached per-branch schemas in `prepareSelectedDeclarationBranch`, `Evaluation/Declaration/Projection.hs` (`sourceDeclarationProjections`, `declarationDescriptorProjection`), and `Closure/Resolver.hs`.
- **Fix stale provisional/pre-rewrite knots**:
  - Fix `buildDeclarationScope` (`Scope/DependentDeclarations.hs:20–58`) tying `provisional` (`UncheckedDeclarations`) and `completed` (`AdmittedDeclarations`) separately so admitted `evidence` selectors/branches do not permanently close over unchecked `provisional` scopes.
  - Fix `Module.retainPreparedWrapper` (`Module.hs:66–81`) leaving stale `evidence` (closing over pre-rewrite `SourceDependentDeclarationImplementation`) attached when replacing the implementation with `EvaluatedDependentDeclarationImplementation`.
- **Clear remaining baseline test failures (#2–#5)**:
  - Tighten `scopedDependentDeclarationIsCanonicalValue` (`Scope.hs`) so non-`rule` declarations do not eagerly force open-domain injectivity proofs or attach unintended canonical presentations.
  - Fix detached `makeExpressionBlockValue` replay isolation (`replayClosedBlockScope` when `evaluatedExpressionBlockOrigin == Nothing`) in `modulePreparationTests`.
  - Resolve `testBooleansAndEither:2617` (`AST.booleanType` presentation in bare `rootScope`).

---

## Phase 1C–1E — Singleton Rule Flip, `DependentArgument` Unification & Uniform `NamedMapView`

> **Status: Provisional design, open to revision.** Both the `a : b` / `a := b` singleton rule flip (`PR 1C`), the unification of `DependentArgument` into `DependentDeclaration` with bidirectional `it` (`PR 1D`), and the `StringLang`-keyed `NamedMapView` (`PR 1E`) are provisional architectural targets and open to revision before implementation.

### PR 1C — Singleton-RHS Rule Flip (`a : b` vs. `a := b`) (Provisional)
- Built directly on `PR 1A.1`'s sound `CardinalityWitness`:
  - `a : b` fails iff `b` is a singleton (`CardSingleton _`), requiring `a := b` for singleton RHS values.
  - `a := b` binds singleton values (flipping the current polarity cleanly in one isolated PR before AST unification so stdlib and test updates are easy to review on their own).

### PR 1D — Unify `DependentArgument` into `DependentDeclaration` (Bidirectional `it` & Eliminate All Singleton-Name Assumptions) (Provisional)
- **Unified declaration/argument representation**:
  - Remove `DependentArgument` / `DependentArgumentTypeForm` / `AssignmentForm` as separate parallel constructs by unifying them with `DependentDeclaration`, allowing `it` on **both** LHS and RHS.
- **Delete all stale singleton-name parallel representations in the same PR**:
  - Delete `SimpleIdentifierDependency`, `LiteralIdentifierName`, `CanonicalSimpleIdentifierType`, `AssignmentSemantics`, `CanonicalAssignment`, `simpleIdentifierName`, `interpretedSimpleIdentifierName`, `FunctionTypeIdentifier`, `staticDependentArgument`, `namedDomainParameter`, `inferredIdentifierAssignmentValue`, `assignIdentifierValues`, and `dependentDeclarationBranchSimpleIdentifier`.
- **Eliminate every singleton-name bug across `src/` and `app/`**:
  1. **`app/Evaluation/Identifier.hs`**: Fix `readsWitness` (`:27–57, 96–114`) so non-`"it"` references (`Nat`, `Str`, local bindings) inside `$"a_{Nat}" : T` do not degrade to `OpaqueIdentifierNameIdentity`; generalize `interpretIdentifierExpression` (`:59–71`) beyond `CanonicalAsciiString` to accept non-singleton families like `$("a" | "b")` and `$"a_{Nat}"`.
  2. **Privacy on general name families**: Replace `privateSimpleIdentifier` / `privateIdentifierUnderlying` (`Evaluation/Identifier.hs:80–91`, `Composition.hs:173–186`, `Structural/Subfederation.hs:68–73`) and `hasPrivateStaticIdentifier` (`Scoping.hs:77–79`, `Parsing.hs`, `CanonicalParsing.hs`) with `StringLang`-level privacy checks (fixing `1 ~> ($"_a" | $"_b") : Nat`, `($"_a" | $"_b") : Nat of Nat`, `$"_a_{Nat}"? : Nat`).
  3. **Overload, Function Arguments & Generics (`Overload.hs`, `FunctionArguments.hs`, `Function.hs`, `Function/Generics.hs`)**:
     - Replace `slotName :: Maybe String` / `RequiredNamedSlot String` / `OptionalNamedSlot String` and `namedParts` (`Overload.hs`) with `StringLang`-based slot matching so `($"a" | $"b")? : Nat`, `$"a_{Nat}"? : Nat`, and `<~` defaults retain named routing and optionality.
     - Stop collapsing multi-name generic binders to `genericNameRepresentative` (`Overload.hs` ×6, `FunctionArguments.hs:114` -> `genericNameIsPrivate`, `FunctionType.hs:104–139`).
     - Validate duplicate/overlapping parameter names via `StringLang` disjointness (`Function.hs:157–164`), fixing `(a : Nat, ($"a" | $"b") : Nat)`; remove singleton restriction from `inverseParameters` (`Function.hs:335–339`).
  4. **Specification, Subfederation, Concatenation, Either, ResultContract & Ordinal Indexing**:
     - `ArgumentativeMap.selectPositionalSlot` (`:295–303`): unwrap general named entries, fixing `(1, 2) ~> (($"a" | $"b") : Nat, c : Nat)`.
     - `Specification.contextuallySpecifyValues` (`:135–144`): infer dynamic single-valued dependent names (`$"a_{it}" : Nat`).
     - `Structural/Subfederation.hs:125–131, 208–226`: compare total vs. non-total named families uniformly (fixing `($"a" | $"b") : 1 of a : 1` returning `DecisionUndecidable` instead of `DecisionRefuted`).
     - `Value/Semantics.hs:78–90, 374–413`: unify dependency compatibility and `optionalAssignment` across singleton and general names.
     - `Federation.decideFederationConcatenation` (`:77–82`) & `Either.identifierAlternativesDisjointness` (`:429–465`): decide name disjointness/overlap via `StringLang` (fixing `(($"a" | $"b") : Nat), (($"c" | $"d") : Nat)` and `(a : Nat) | (($"a" | $"b") : Nat)`).
     - `ResultContract.hs:69–73`: admit general named families instead of unconditionally returning `ineligible`.
     - `OrdinalIndexedFamily.hs:63–74`: compute product order `|names| × |underlying|` for multi-name families (fixing `($"a" | $"b") : (0 to 2)`).
  5. **Lookup, Capture Slots, Syntax Observation & Inversion**:
     - `app/Evaluation/Expression/Lookup.hs:45–52, 109–119`: support non-singleton `~("a" | "b")` and dynamic/template declarations in `scopeLookupKeys`.
     - Capture slots (`StringInterpolation.hs:63–66`, `PreparedDependentSlot`, `Declaration.hs:115, 450, 548`, `Observe.hs:159–164` `expectedCaptureType`, `SyntaxRegion.hs:69–73`, `Admission.hs:252` `precedingCauses`): replace `Maybe String` slot names with general name families (fixing `%(($"a" | $"b") : Nat)`).
     - `Inverse.hs` (`:211–245, 377–381`) & `ValueImage.hs` (`:350–361, 750, 1006–1022`): support non-singleton tagged inversion.

### PR 1E — Uniform `StringLang`-Keyed `NamedMapView` (Provisional)
- **Lift `NamedMapView` uniformly across map constructors**:
  - Pair `NamedMapView`'s lazy `selectMember :: String -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))` with its key domain (`StringLang`).
  - Compose `NamedMapView` uniformly across single/template/multi-branch declarations, `ArgumentativeMap`, `AtlasMap`, `ConcatenatedMap`, `EitherForm` (combining matching branches with `makeDistinctUnion`), and `SpecificationForm` (projecting `source.k ~> target.k` directly by key); unnamed/positional maps have `keyDomain = LangEmpty` and return `NamedFieldNotFound`.
- **Delete/replace in the same PR**:
  - Delete `namedAccessValue`'s positional page-scanner fallback (`pages`, `positionalSpecificationCandidates`, `argumentEvidenceCandidates` in `Evaluation/Access.hs:537–631`).
  - Audit existing tests/diagnostics and retire `NamedFieldMapNotInspectable` and `NamedAccessRequiresFiniteMap` from `NamedAccessFailure` (retaining `NamedFieldNotFound` and `OverlappingNames`).

---

## Phase 2 — Generic Scoping, `^T` Protection, Lean `ClosureContext`, `Inverse` & `Recursion`

### PR 2A — Generic Scoping, Hoisted `GenericNames` & `^T` Existential Protection
- **Delete static-only generic name helpers**: Remove `domainGenericStaticNames` and `domainParameterNames` (`src/DatraLanguage/Scoping.hs`).
- **Shared hoisted generic-name helper (`GenericNames.hs`)**: Add `prepareGenericNameFamily` evaluating each `GenericArgument`'s `genericArgumentName` once in telescope order, hoisting evaluation out of per-reference AST walks. Unify `EitherType` / `MapConcatenation` domain container unwrapping across `FunctionType.hs`, `FunctionArguments.hs`, `Function.hs`, and `Closure.hs`.
- **Fix scoping, validation & `^T` protection bugs**:
  - `src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`): Never bind ordinary parameter names inside `FunctionTypeExpression` `domain`/`codomain` (runtime only binds generics there); pass `emptyChildScope` to non-block `body` expressions in `FunctionApplication (domain -> codomain) body`.
  - `src/DatraTypes/FunctionType.hs` (`forwardGenericBoundReference`): Eliminate quadratic `null (genericBinders expr)` walk and fix `ChildScope` shadowing via hoisted `GenericNameFamily`s.
  - `src/DatraTypes/Evaluation/FunctionArguments.hs`: Eliminate double evaluation of generic binder names/annotations and use Phase 1A's shared identifier unwrapping helper.
  - `app/Evaluation/Function/Generics.hs` & `app/Evaluation/Function.hs`:
    - Fix **`^T` protection leak 1 (dynamic/multi-branch parameter names)**: ensure `validateGenericArgumentsExcept` and `protectEntries` (`Generics.hs:201–204, 450–467`) cover all selected parameter bindings (including non-singleton/template names), never letting `selectedBindings` enter `bodyImported` (`Function.hs:218–222`) unprotected.
    - Fix **`^T` protection leak 2 (nested sub-maps & `EitherType`)**: `ordinaryDomain` (`Function.hs:99–112`) flattens only one level of `ArgumentativeMap`/`AtlasMap`/`MapSequence`, letting parameters inside nested maps or `EitherType` bypass both `validateEntries` and `protectEntries`.
    - Fix **error & undecidability swallowing**: Stop dropping errors/undecidability in `inferGenericArgument` (`Generics.hs:238`) and `isSubfederation` (`Generics.hs:245–246`), propagating `Either InterpretingError` / `Decision` cleanly and rejecting ambiguous generic bindings.

### PR 2B — Lean `ClosureContext` & Removal of `ClosureSelf` / `selfRecursive`
- **Delete `ClosureSelf` and `selfRecursive :: Bool`**: Remove `ClosureSelf` `_this 0` rewriting (`app/Evaluation/Closure.hs:47, 346–363`) and dead `selfRecursive :: Bool` on `ClosedBlockFunctionSource` (`src/DatraTypes/FunctionSource.hs:32`).
- **Replace 10-field `Resolver` with concrete `ClosureContext`**: Replace the callback record (`app/Evaluation/Closure/Resolver.hs`) with a concrete `ClosureContext` holding `Scope` (and the evaluator/policy for lazy schema queries), removing eager `evaluate` calls on `CallerProvider` expressions (`Closure/Resolver.hs:92–97`).
- **Fix closure correctness & laziness bugs**:
  - **Branch schema scope**: Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (reusing `PR 1B`'s cached per-branch schemas and fixing silent failure swallowing in `Closure/Resolver.hs:76–87`).
  - **Self-recursive cycle seeding**: Seed `envActive` with the owning `DeclarationOccurrence` so self-recursive declarations terminate cleanly while preserving all references (single-name, multi-branch, template, qualified `M.f`, `DeclarationBranchApplication`) as written.
  - **Non-forcing `ContextualLevel`**: Store `Maybe DeclarationGroup` separately from the lazy value thunk on `ContextualLevel` (`Value.hs:1211–1214`, `Scope/Contextual.hs`) so static provider walking never forces recursive `Fun` `this` thunks (`<<loop>>`).
  - **Live-scope degradation**: Mark `closureRequiresLiveScope = True` (`UnresolvedFunctionSource`) for dynamic `Lookup`, bare/dynamic `_this`/`_it` not statically proved within local depth, and dynamic `ScopedExpression` providers (including `PreferentialImport` fallthrough and compound branch captures). Keep finite static `Lookup`s self-contained when all keys resolve statically.
  - **Complete capture & shadowing handling**: Collect ambient `DeclarationBranchExpression` / `DeclarationBranchApplication` captures; resolve local template/dynamic block declarations against the block's own declaration occurrences (instead of `declarationStaticNames` in `Closure.hs:279–280`); handle `EitherType` domain parameters in `closeFunctionSignature`.

### PR 2C — Shared AST/Scope Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`
- **Shared AST & scope authorities**: Reuse `AST.stripSyntaxBoundary`, `AST.functionTypeSignature`, `AST.staticReferencePath`, `ContextualDeclaration.bareContextualPrivateRole`, `Scoping.traverseScopedBlockItems`, and `Scope.isExpressionBlockDeclarationBranch` across `Closure.hs`, `Inverse.hs`, `Recursion.hs`, and `Expression.hs`.
- **`app/Evaluation/Inverse.hs`**:
  - Check `Map.lookup name slotByName` before `name == itName`.
  - Include `_it` references at `itDepth > 0`.
  - Respect `childScopeOpensProvider` and `BlockCapture` scoping; use `isBlockCaptureTarget` instead of hardcoded `[blockCapture, yieldCapture]`.
  - Share scoped traversal helpers instead of duplicating `Closure.hs`.
  - Expose three-valued `decideCaptureReference :: ... -> Decision ()` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures, including dynamic `Lookup`, bare `_it`, dynamic `_it k`, and unqualified branch heads) for reuse by `PR 3B`.
- **`app/Evaluation/Expression/Recursion.hs`**: Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), check `ContextualThis` occurrence identity on `withThis`'s layer, and strip `SyntaxBoundary`.
- **`app/Evaluation/Identifier.hs`**: Resolve contextual `it` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.

---

## Phase 3 — Unified `EvalM`, Acyclic Splits & Lazy Memoization (Issue 3)

### PR 3A — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits & Telescope Collapse
- **Unified `EvalM` (`app/DatraTypes/Evaluation.hs`)** replacing manual 3–10 parameter threading (`DeclarationInterpreter`, `ScopedInterpreter`, `DeclarationScopeInstaller`, `evaluate`, `identity`, `scope`, `resolving`, `owner`):
  ```haskell
  data EvalCapabilities = EvalCapabilities
    { capEvalExpression          :: Expression -> EvalM InterpretedValue
    , capInstallDeclarationScope :: Scope -> [DependentDeclaration Expression Expression] -> EvalM Scope
    }

  data EvalEnv = EvalEnv
    { evalCaps      :: EvalCapabilities
    , evalOwner     :: Maybe ScopedDependentDeclaration
    , evalIdentity  :: EvaluationIdentity
    , evalScope     :: Scope
    , evalResolving :: ResolutionStack
    }

  type EvalM = ReaderT EvalEnv (Either InterpretingError)

  deferEval   :: EvalM a -> EvalM (Either InterpretingError a)
  deferEval m = ReaderT (\env -> Right (runReaderT m env))

  captureEval :: (a -> EvalM b) -> EvalM (a -> Either InterpretingError b)
  captureEval f = ReaderT (\env -> Right (\a -> runReaderT (f a) env))
  ```
  - **Hard Laziness & Ownership Invariants**:
    1. Keep cyclic `Scope` knots in pure `let`-bindings; construct lazy thunks via `deferEval`, never via monadic bind (`<-`).
    2. Tie recursive `Fun` / `ContextualThis` `Either` knots directly with `runReaderT`; never use `MonadFix` on `EvalM` (`Either`'s `MonadFix` is strict and blackholes).
    3. Construct all lazy `Either` thunks (`DeclarationNameAlternative`, `DeclarationNameEvidence`, `withDeclarationProvisionalSeed`, `FunctionApplication` argument thunk, `signatureStaticCodomain`) with `deferEval`.
    4. Cross into `src/DatraTypes` library closures via `captureEval`, overriding call-time `evalIdentity`/`ScopeActivation` in `functionInvoke` and keeping `evalResolving` discipline explicit.
    5. Keep two-phase `SelectMember` as `EvalM (Maybe (Either InterpretingError NamedMember))` so membership checks never force bodies.
    6. Clear `evalOwner = Nothing` in `capEvalExpression`; use a local `evalPreservingOwner` only for the 5 transparent wrapper forms (`SyntaxBoundary`, `UnresolvedApplication`, `ReverseMapSpecification`, `EitherType`, `OptionalType`).
- **Acyclic module splits & deduplication**:
  - `app/Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment (`buildDeclarationCanonicalEvidence` + shared `DeclarationCanonicalWitness` wrapper deduplicating `Declaration.hs` and `ValueImage.hs`).
  - `app/Evaluation/Declaration/Invoke.hs`: structural syntax capture, branch invocation, family function construction, unified provisional seeding (`withDeclarationProvisionalSeed` + `seedCallableValue`), `evaluateDeclarationTarget` (unifying all 6 sites and fixing missing seeding in `Projection.hs:144`), `materializeDeclarationBranch` (unifying `Declaration.hs:504–523` and `Projection.hs:147–169`), and unified evaluated-payload + slot-witness application (eliminating 3–4× duplication). Replace `Either` + list-comprehension split with `partitionEithers`/local ADT.
  - `app/Evaluation/Scope/DependentDeclarations.hs`: own `buildDeclarationScope`, `evaluateDeclarationScope*`, and `dependentDeclarationFamilyValueForBindings` (moved out of `Expression.hs` so `DatraHost`/`Module` do not depend on `Expression.hs`).
  - Clean up inconsistent `DependentDeclarationImplementation` predicates in `app/Evaluation/Scope.hs`.
  - Decompose `Evaluation/Function.hs` & `Evaluation/Function/Generics.hs`: move `validateExistentialPackage` and `genericReservationTarget` into `Function/Generics.hs`; collapse the **3×** call-time re-evaluation of ordinary parameter annotations across `prepareWith` and `evaluatePreparedBodyWith` into a single telescope walk (calling `authorizeProtectedValue domainActivation target` before `specifyValues` while passing the protected `target` to `protectWithPoliciesOf domainActivation [target] value`); decompose `createFunctionWithEvaluatedTypes`; separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`; replace `O(n²)` duplicate checks with `Set`.
  - Local monad upgrades: `MaybeT (Either InterpretingError)` in `Inverse.hs` and `Scope/Lookup.hs` (`selectLexicalMember`, `selectFirstLayer`); `StateT` + local `BlockSlot` ADT in `Expression/Block.hs`; replace bare `Bool` in `Projection.hs`.

### PR 3B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)
- Add `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (`src/DatraTypes/Evaluation/Value.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `buildDeclarationScope` and `tieFrameDeclarations`, and reset cleanly in `retainPreparedWrapper`.
  - Strictly gated on `null resolving` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `null resolving`.
    - Parameterized source declarations (`not (null captures)`): memoize when `null resolving` and `decideCaptureReference ... == DecisionRefuted` (`PR 2C`).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

---

## Phase 4 — Parser Bug Fixes, Pipeline Unification, `Stack/Machine.hs` Split & Outer Monads

### PR 4A — Parser, Canonical Parser, Escape Alignment & Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:424–434`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Concatenation & reverse-specification parsing (`app/Parsing.hs:337–371`)**: Delete `templateConcatenation` so `$a, $b, 3`, `$a, $b[0]`, and `$a, $b : Nat` flow through `rangeExpression` and right-associative `mapOperatorTable`; fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse`.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:84–90`)**: Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so `0abc` is not split into `0` + `abc`.
4. **Escape syntax alignment (`app/StringParsing.hs:471–508` vs. `src/DatraLanguage/Pretty.hs:320–351`)**: Reconcile `\?` and 1-digit hex escapes between string parsing and pretty-printing so render/parse round-trips agree.
5. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs`)**: Return `Right source` instead of `Right target` in `specifyExpressionBlock` (sharing `specifyByDecision` with `DeclarationExpression.hs`).
6. **Canonical equality in `optionalAssignmentValue` (`src/DatraTypes/Evaluation/Value/Semantics.hs`)**: Replace raw `sourceType == sourceMissing` with `canonicalResultsProveEqual sourceType sourceMissing`.
7. **Distinct child evaluation identities (`app/Evaluation/Expression.hs`, `Syntax.hs`, `Inverse.hs`)**: Fix reused child-identity `0` sites (`interpretProtectedValues`/`interpretProtectedAtlasMap` indexed traversal, `Conditional`, `MapAccess` lazy prefix, `withReferencedDeclarationBranch`, `Syntax.hs:80`, `Inverse.hs:96`).
8. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs`, `app/ModuleInputs.hs`, `app/cli/Main.hs`)**: Replace lazy `readFile` inside `try` (`LibraryFiles.hs:28`, `cli/Main.hs:378`) with `System.IO.readFile'`; in `resolveModuleInput` (`ModuleInputs.hs:75–84`), check `resolveFileModule` before `bundledLibrary`, falling back only when the local path does not exist (preserving permission errors and missing-local-path diagnostics).
9. **CLI diagnostics & locale (`app/cli/Main.hs`)**: Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` instead of `show`; wire `localeOption` into `GenerateAst`.
10. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**: Translate Romanian `valueKind FunctionValueKind = "funcție"`; render `LookupRequiresString` via `valueKind kind` in both English and Romanian.

### PR 4B — Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split, Outer Monads & Cleanup
- **Single parse+rewrite pipeline (`app/Interpreting/Rewrite.hs`)**: Move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **`SyntaxRewriting/Stack/Machine.hs` & `Stack/Container.hs` cleanup**: Split `Stack/Machine.hs` (885 LoC) into candidate search vs. container engine; remove the `UnadmittedSequenceDeclarations` side-channel, `askMode` hooks (4 sites), and `reverse frames`; eliminate quadratic `tieContainerSlots` / `buildCursors` in `Stack/Container.hs:154–256`; separate fallback rejection policy from declaration admission in `SyntaxRewriting/Admission.hs`.
- **Outer pipeline monads**: `ExceptT ModuleInputFailure IO` (`foldM`) in `ModuleInputs.hs`; `MaybeT IO` in `LibraryFiles.hs`; `ExceptT ParseFailure IO` in `Interpreting/Source.hs`; `CommonOptions`, `CliM = ReaderT CliContext IO`, and shared `writeEvaluatedValue` in `cli/Main.hs` (adding `transformers` to `exe:datra-haskell`).
- **Pure-helper relocation**: Move `liftMaybeResult`/`unconsList` out of `Expression.hs` and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` out of `Declaration/Projection.hs` to their owning value modules.

---

## Regression Tests & PR Checklist

- [ ] **PR 1A.1 — 256-Bit `StringLang`, `CardinalityWitness`, String Soundness Fixes & Orphan Cleanup** *(provisional)*
  - `datra-types-test` compiles and passes (`OwnedAtlasInsertion`).
  - Single 8-bit (`0..255`) ASCII authority & validated string construction enforced; 4 orphaned modules deleted/unified.
  - `StringLang` decides membership, overlap (with shortest witness), inclusion (`of`), equality (`==`), and exact cardinality across `Never`, literals, `Char`, `Str`, `List>=k Char`, `NaturalLiteral`, `Int`, `IntLimit`, integer intervals, `Either`, concatenation, templates, and `LangOpaque`.
  - `$"x_{0..5}" of $"x_{Nat}"` proves, `$"x_{Nat}" of $"x_{0..5}"` refutes, cross-form inclusions (`$"x_1{Nat}" of $"x_{Nat}"`, `$"x_{Nat}" of $"x_{NaturalLiteral}"`) decide cleanly, and `equalValues` agrees.
  - `"abc" ~> List Bool`, `"abc" ~> List (0..5)`, and `$"x_{Nat}" ~> List Bool` fail while `"abc" ~> List Char`, `"abc" ~> List Str`, and `NaturalLiteral ~> List (48..57)` succeed; empty-string vs. empty-map (`isEmptyMap`) semantics consistent across `Map.hs` and `Overload.hs`.
  - `CardinalityWitness` never falsely certifies a length $\ge 3$ family with `v0 == v1 /= v2` as `CardSingleton`; `^$"x_{Nat}"` succeeds; `$"abc_{Nat}" of NaturalLiteral` refutes; `ResultContract` consistent.
- [ ] **PR 1A.2 — `StringCodec`, `evalValues`, Presentation/Reserved-Name Authorities & Dead `TemplateForm` Removal** *(provisional)*
  - `$up` renders as `"$up"` (not `"$(up)"`); `$"x_{$up}" == "x_up"` and `$"x_{$up | $down}"` agree; `ToString` and `TemplateNames` agree on `1 | 2`, `0 | Infinity`, `Nothing`, and `Char`; `evalValues` handles constant non-string targets (including `5`, `12`, `true`, `$up`) via `StringCodec`; `IntLimit | "none"` renders cleanly; zero hardcoded `"Infinity"`/`"-Infinity"`/`"up"`/`"down"`/`"Str"` duplicates; bare-`rootScope` `AST.stringType` tests migrated; `FunctionSpecificationUndecidable` renders via `canonicalValueText`; dead `TemplateForm` deleted.
- [ ] **PR 1B — Per-Branch Lazy `DeclarationNameEvidence`, `WholeCaptureExtent`, Stale-Knot Fixes & Canonical/Block Policy**
  - `WholeCaptureExtent` skips non-matching root non-applications without failing or triggering eager `observeSemantic`, while committed `ProperCaptureExtent` rejections fail.
  - Sibling branches remain unevaluated on branch selection, projection, and closure resolution; admitted declarations close over completed scopes; `retainPreparedWrapper` never leaks stale evidence; all remaining baseline test failures (#2–#5, including `AST.booleanType` presentation) resolved (**full suite green**).
- [ ] **PR 1C — Singleton-RHS Rule Flip (`a : b` vs. `a := b`)** *(provisional)*
  - `a : b` rejects singleton `b` (`a : 1`, `a : "x"`, `a : 0..0`) and accepts non-singleton `b` (`a : Nat`, `a : 0..1`); `a := b` accepts singleton `b`.
- [ ] **PR 1D — Unify `DependentArgument` into `DependentDeclaration` (Bidirectional `it` + General Names)** *(provisional)*
  - Bidirectional `it` on LHS and RHS verified; all stale singleton-name representations deleted.
  - Non-singleton/template named entries work across: `$"a_{Nat}" : Nat == $"a_{Nat}" : Nat`, `$("a" | "b")`, `1 ~> ($"_a" | $"_b") : Nat`, `($"_a" | $"_b") : Nat of Nat`, `($"a" | $"b")? : Nat`, `(1, 2) ~> (($"a" | $"b") : Nat, c : Nat)`, `($"a" | $"b") : 1 of a : 1` refutation, `(($"a" | $"b") : Nat), (($"c" | $"d") : Nat)`, `(a : Nat) | (($"a" | $"b") : Nat)` overlap, `ResultContract`, `OrdinalIndexedFamily` product order on `($"a" | $"b") : (0 to 2)`, `~("a" | "b")` & dynamic `scopeLookupKeys`, multi-name capture slots `%(($"a" | $"b") : Nat)`, and tagged inversion.
- [ ] **PR 1E — Uniform `StringLang`-Keyed `NamedMapView`** *(provisional)*
  - `.field` works uniformly across finite and transfinite named maps (`x := v`, `($"a" | $"b") : Nat`, `$"a_{Nat}" : T`, `ArgumentativeMap`, `AtlasMap`, `ConcatenatedMap`, `Either`, `Specification`, blocks); unnamed maps return `NamedFieldNotFound`; `NamedFieldMapNotInspectable` and `NamedAccessRequiresFiniteMap` retired.
- [ ] **PR 2A — Generic Scoping, `GenericNames` & `^T` Protection**
  - Dynamic/multi-branch/template generic binders shadow outer generics without `domainGenericStaticNames`; `genericNameIsPrivate` catches private members in multi-branch optional generic families; ordinary params do not shadow in `domain`/`codomain` or non-block bodies; `^T` protection holds on dynamic, nested-map, and `EitherType` parameters; `inferGenericArgument` and `isSubfederation` propagate errors and `DecisionUndecidable`.
- [ ] **PR 2B — Lean `ClosureContext` & Removal of `ClosureSelf` / `selfRecursive`**
  - Self-recursive (direct, multi-branch, template, qualified `M.f`) and mutually recursive declarations preserve references and terminate without `_this 0` rewriting; `let name := (person : Person -> Str) (do person.name)` remains valid; `Fun` `this` and `CallerProvider` never `<<loop>>` or eagerly evaluate; ambient branch captures, local template shadowing, `EitherType` domains, and `UnresolvedFunctionSource` degradation verified.
- [ ] **PR 2C — Shared Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`**
  - Capture slot `"it"` shadows contextual `it`; `_it` at `itDepth > 0`, `childScopeOpensProvider`, `BlockCapture`, and `isBlockCaptureTarget` respected; `decideCaptureReference` distinguishes capture-independent vs. dynamic `Lookup`/`_it`/unqualified heads; `lazyRecursivePrefix` handles `this`, zero-capture aliases, multi-branch heads, and `SyntaxBoundary`.
- [ ] **PR 3A — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits & Telescope Collapse**
  - All laziness/cyclic-knot invariants preserved under `EvalM`; collapsed generic telescope walk evaluates parameter annotations once per call while preserving `^T` protection (`authorizeProtectedValue` before `specifyValues`); `DatraHost`/`Module` decoupled from `Expression.hs`.
- [ ] **PR 3B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)**
  - Cyclic `let` chains (zero-capture and capture-independent parameterized RHS, e.g. `from`/`range`) run in linear work; cyclic errors report without `<<loop>>`; memoization disabled when `decideCaptureReference /= DecisionRefuted`.
- [ ] **PR 4A — Parser, Canonical Parser, Escape Alignment & Standalone Bug Fixes**
  - `False := 0 | True := 1`, right-associative `$a, $b, 3` / `$a, $b[0]` / `(a) <~ (b) <~ (c)`, `0abc` canonical lexing, escape round-trip alignment, `specifyExpressionBlock`, distinct child identities, local-over-bundled precedence with permission errors, localized `LookupRequiresString`/`FunctionValueKind`, CLI `canonicalValueText` diagnostics & `--locale`.
- [ ] **PR 4B — Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split & Outer Monads**
  - Single `Interpreting/Rewrite.hs`, split `Stack/Machine.hs` + non-quadratic `Stack/Container.hs`, `ExceptT`/`MaybeT`/`CliM`, final full `cabal test all -f-liquid` verification.
