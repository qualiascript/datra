# Evaluation, Declaration, Closure, and Runtime Refactoring Plan

This document specifies the architectural guardrails, open baseline test failures, and upcoming PR-sized implementation plan across `src/`, `app/`, and `test/`:

- **Part 1 (`PR 1A` – `PR 1C`)**: Structural AST phrase matching, per-branch lazy `DeclarationNameEvidence`, lazy canonical witness presentation, stale-knot fixes, `BooleanType` structural presentation & test suite migration/regression matrix (`PR 1A`); general `NonEmptyStringLang`/`StringLang` dependent names keeping `DependentArgument` AST separate (`PR 1B`); and uniform `StringLang`-keyed `NamedMapView` deleting `Access.hs`'s positional page-scanner fallback (`PR 1C`).
- **Part 2 (`PR 2A.1` – `PR 2D`)**: Singleton-RHS rule flip (`a : b` rejects singleton `b`; `a := b` for singletons, `PR 2A.1`, provisional), `DependentArgument` AST unification into `DependentDeclaration` with bidirectional `it` & structural `IdentifierExpression` sum (`PR 2A.2`, provisional), generic scoping & `^T` protection (`PR 2B`), lean `ClosureContext` removing `ClosureSelf` and `selfRecursive` (`PR 2C`), and shared AST/scope authorities for `Inverse` & `Recursion` (`PR 2D`).
- **Part 3 (`PR 3A` – `PR 3B`)**: Unified `EvalM` + acyclic `Declaration`/`Function`/`Scope` splits (`PR 3A`), and per-scope lazy `DeclarationEvaluationMemo` (`PR 3B`, Issue 3).
- **Part 4 (`PR 4A` – `PR 4B`)**: Parser/canonical-parser & standalone semantic/IO/diagnostic fixes (`PR 4A`), and unified parse/rewrite pipeline, `Stack/Machine.hs` split (including `WholeCaptureExtent` separation), and outer monads (`PR 4B`).

---

## Design Guardrails & Established Architecture

Every PR must preserve the following invariants and boundaries:

1. **One sub-phase = one focused PR (with hard stop-checks)**:
   - Complete and verify each PR independently before starting the next. Never combine unrelated refactors across PRs.
   - Refactoring/cleanup PRs must stay small and net-neutral or shrinking in production code (explicitly justify any >400 net production LoC increase).
   - Confirm at least one live production consumer before adding any type, field, or callback record.
   - **Replace, do not layer**: When introducing a unified abstraction in `src/DatraTypes/`, delete the ad hoc implementations and stale parallel representations it replaces in the same PR so old and new paths cannot coexist or diverge.
2. **No static self-recursion analyzer or unagreed diagnostic errors**:
   - Do not retain `selfRecursive :: Bool` on `ClosedBlockFunctionSource` or add a `SelfRecursion` classification / `UndecidableSelfRecursion` diagnostic. Once `ClosureSelf` `_this 0` rewriting is removed, self-recursive and mutually recursive declarations are tracked uniformly by `DeclarationOccurrence`.
   - Never add or alter a user-facing `InterpretingError` or `FunctionFailure` constructor without explicit user sign-off.
   - Valid Datra constructs involving dynamic member access, `Lookup`, `_this`/`_it`, or opened providers (such as `let name := (person : Person -> Str) (do person.name)`) must never be rejected by static closure analysis; unresolved dynamic dependencies degrade cleanly to `UnresolvedFunctionSource`.
3. **Strict laziness across closure, declaration evidence & static analysis**:
   - Never invoke `evaluate` or force lazy `ContextualLevel` value thunks during closure collection or static provider walking (preventing `<<loop>>` on self-referential `Fun` `this` and preventing dead-branch evaluation failures).
   - Keep `ScopedExpression` provider metadata (`Maybe DeclarationGroup`) separate from the lazy evaluated value thunk on `ContextualLevel`.
   - Selecting one declaration branch, inspecting a descriptor, or attaching a canonical witness must never force unrelated sibling branches or eager presentation formatting.
4. **Single authority & acyclic module ownership**:
   - All string-language (`StringLang`, `NonEmptyStringLang`, `NonEmptyStringFederation`), cardinality-witness (`Evaluation.Cardinality.Witness` & `Evaluation.Cardinality`), interpolation-codec (`StringCodec`), ASCII-byte (`0..255`), reserved/builtin-name, identifier-unwrapping (`Evaluation.Identifier`), canonical-presentation (`Evaluation.Presentation`), and named-map-view rules belong in `src/DatraLanguage/` or `src/DatraTypes/`. `DatraTypes.Strings.Internal.*` and `DatraTypes.Strings.Value` remain hidden in Cabal `other-modules` behind the opaque `DatraTypes.Strings` facade.
   - Concrete strings (`NonEmptyDatraString`) are immutable, strictly nonempty (`""` == `()` == `emptyMapValue`), and indivisible outside `DatraTypes.Strings.Internal.Text`. Identifier expressions, identifier federations, literal declaration heads, and generic name sets are strictly non-empty at the type level (`NonEmptyDatraString` / `NonEmptyStringLang`), and generic witnesses are keyed strictly by position (`MatchedArgumentBindings`).
   - `StringTemplate (StringTemplateBody Expression)` guarantees $\ge 1$ interpolation and no adjacent literals, staying strictly disjoint from `AsciiStringLiteral` with its own structural canonical form.
   - Never introduce singleton-name parallel fast paths (`SimpleIdentifier*`, `LiteralIdentifierName`, `staticDependentArgument`, `Maybe String` slot names) alongside general name families; represent singleton names as the `LangLiteral` / 1-element case of the general `NonEmptyStringLang` / `StringLang` machinery.
   - Retain concrete single-string types **only** for genuinely concrete already-selected runtime artifacts (`NamedMember`, `DeclarationPresentation SimpleIdentifierString`, and fixed contextual role names in `ContextualDeclaration.hs`).
   - Do not introduce single-implementation callback records (such as a multi-field `Resolver` dictionary) when a concrete context holding `Scope` suffices.
   - Do not import cross-domain utilities across sibling evaluation domains (e.g., `Evaluation/Function/Generics.hs` must not import from `Evaluation/Declaration/Admission.hs`; `DatraHost`/`Module` must not depend on `Expression.hs`).
5. **Boundaries not to blur**:
   - **AST syntax matching vs. evaluated string/name matching**: Keep `StringInterpolation.hs` / `Matching.hs` (AST structure, layout, `OptionalType` omission) strictly separate from `StringLang` / `StringCodec`. Share only polymorphic `StringInterpolation/Exact.hs`.
   - **Three distinct value projections**: Keep **source presentation** (`Presentation.hs`: `"\"a\""`, `"$up"`, `DeclarationPresentation`, structural `Minus` over `Infinity`), **interpolation/name text** (`StringCodec`: purely semantic `"a"`, `"up"`, `"5"` — never leaking `DeclarationPresentation`), and **semantic identity** (`Value/Semantics.hs`: `CanonicalNonEmptyString`, `CanonicalIdentifierExpression`) strictly separate; never silently fall back across them.
     - *Future improvement — scope-indexed canonical presentation*: `Evaluation.Presentation` sits inside `src/DatraTypes/` (below `Scope` and `std.datra`) and currently supplies AST-level fallbacks (`BooleanLiteral`, `NothingLiteral`, `BooleanType`, `IdentifierReference "Infinity"`, and `Minus` over it) for computed values not looked up directly from scope. Lifting canonical presentation resolution to a scope-indexed capability in `app/` will remove those fallbacks uniformly across `true`, `false`, `nothing`, `Bool`, `Infinity`, `Int`, and `Nat`.
   - **Name membership (`StringLang`) vs. ordinal enumeration (`OrdinalIndexedFamily`) vs. unevaluated admission skeletons (`Admission.skeletonLang`)**: Preserve $O(1)$ lazy refutation without forcing capture schemas and keep open/transfinite families working without ordinal indexing.
   - **Lexical whole-capture non-match vs. committed syntax rejection**: Keep `WholeCaptureExtent` non-matches separate from `ProperCaptureExtent` committed candidate rejections, and keep fallback rejection policy separate from declaration admission.
6. **Retained for future hookup**:
   - `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`.
   - Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
7. **Test rigor & verification**:
   - Pair every static-refutation or negative/exclusion test with a non-vacuous positive control proving the active branch triggers.
   - Exercise ordinary declarations independently of `std.datra`, covering optional names (`a? : T`), optional values (`T?`), non-singleton/template names (`($"a" | $"b") : T`, `$"a_{Nat}" : T`), specification (`~>`/`<~`), and subfederation (`of`).
   - Run focused `-f-liquid` tests after each PR, and one full `cabal test all -f-liquid` check at the end of `PR 4B`.

*(Separate low-priority dead-code audit: `DependentTypes.hs` (73 LoC), `MapOperators.hs` + `ExpansionOperator.hs` (186 LoC), and 6 `NumericalOperators/*.hs` modules (479 LoC) have 0 `app/` callers and are only imported by `test/DatraTypesTests.hs` — 738 LoC total; evaluate independently once algebraic law tests are reviewed.)*

---

## Open Baseline Test Failures

1. **`datra-types-test` compile failure (`OwnedAtlasInsertion`) — resolved in `PR 1A`**:
   - **Symptom**: Compile error at `test/DatraTypesTests.hs:1578–1594`.
   - **Mechanism**: Test passes a 2-arg lambda `(\targetCell component -> ...)` to `withAtlasMorphismImage`, which expects a 1-arg `OwnedAtlasInsertion` packet (`ownedInsertionTarget` / `ownedInsertionMapping`).
2. **`AST.stringType` (`Str`) and `AST.booleanType` (`Bool`) evaluated in bare `rootScope` — resolved in `PR 1A`**:
   - **Symptom**: Bare-`rootScope` tests referencing removed `AST.stringType` (`test/DatraInterpretingTests.hs:807, 815, 1683, 1735, 1742, 1791, 1799, 2705`) fail to compile / lack `Str` in bare `rootScope`; `Boolean type` (`testBooleansAndEither` at line 2617) fails with `TemporaryCanonicalPresentationUnavailable EitherValueKind`.
   - **Mechanism**: `BooleanType` evaluates to `makeBooleanType` (`EitherForm` over `BooleanForm DatraFalse | BooleanForm DatraTrue` with no stored `ValuePresentation`). Recognizing `EitherForm` over `BooleanForm DatraFalse | BooleanForm DatraTrue` in `Evaluation.Presentation.primitiveValuePresentation` -> `ASTPresentation BooleanType` resolves `BooleanType` structurally, and bare-`rootScope` `Str` tests migrate in `PR 1A`.
3. **`NaturalLiteral` `WholeCaptureExtent` rejection during `std.datra` syntax rewriting — resolved in `PR 4B` (with `Stack/Machine.hs` split)**:
   - **Symptom**: `StandardLibraryTests`, `argumentative maps`, `string templates`, and `std.datra`-parsed `shared argument-schema matrix` cases fail with `RejectedSyntaxCandidates [CandidateRejectionReport { rejectedCandidateExpected = Just (Right "NaturalLiteral"), rejectedCandidateReason = RequiredChildExhausted, ... }]`.
   - **Mechanism**: `libs/std.datra` defines `def $"%(Datra.NaturalLiteral)" := ...` (`WholeCaptureExtent`). `StringInterpolation/Matching.hs` matches it against every AST node, `SyntaxRewriting/Capture.hs` returns `CaptureRejected` for non-`IdentifierReference` nodes, and `SyntaxRewriting/Admission.hs` (`filterFallbackRejectionsAndBlocked`) only filters fallback rejections on `UnresolvedApplication` of length $\ge 2$ (while `enterSequence []` and `finalizeSequenceTree` bypass it). Single-node root expressions fail rewriting, and non-empty `rejections` forces `finalizeNodeEffects` to invoke `observeSemantic` eagerly on every non-numeral AST node.
4. **Non-`rule` canonical-value test fixtures — resolved in `PR 1A`**:
   - **Symptom**:
     - `testDeclarationNameImage`: `Left (UnknownIdentifier "missing_schema")`
     - `testCallableBranchSyntax`: `Left AmbiguousStringTemplate`
     - `testDeclarationWitnessOrder` (`open numeric images use the same invocation`): `Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable ...))`
     - `modulePreparationTests` (`ordered module inputs retain their imported provider`): `expected Right "\"retained\""`, got `Right "member"`
   - **Mechanism**: By design, `Evaluation.Scope.scopedDependentDeclarationIsCanonicalValue` treats every non-`rule` source/evaluated declaration as a canonical value (`rule` is the opt-out modifier for transparent/non-canonical rules). These four test fixtures are stale expectations: `testDeclarationNameImage`, `testCallableBranchSyntax`, and `testDeclarationWitnessOrder` construct non-injective or syntax-capture declarations without `[DeclarationRule]`, and `modulePreparationTests` asserts `renderInterpretedValue == "\"retained\""` on a non-`rule` declaration `member := First.member` (`test/fixtures/modules/retained_second.datra`) whose canonical name is `"member"` while its semantic string value is `"retained"`. Migrate those test expectations and make `DeclarationNameEvidence.declarationPreparedBranches` lazy per branch in `PR 1A`.
5. **Detached `outerBlock` test fixture in `modulePreparationTests` — resolved in `PR 1A`**:
   - **Symptom**: `modulePreparationTests` (`test/Datra/Interpreter/ScopeTests.hs:746`) using `outerBlock` fail with `UnknownIdentifier "module_exports"`.
   - **Mechanism**: `replayClosedBlockScope` (`Evaluation/Expression/Block.hs`) intentionally runs `isolateContextualScope` so closed blocks never leak ambient declarations. The fixture `outerBlock = makeExpressionBlockValue (makeExpressionBlock [] [] (ref "module_exports"))` omits `module_exports` from its closure inputs instead of constructing a closed block via `makeClosedExpressionBlock` (matching `executeScopeLayersIn` in the same file). Update the test fixture in `PR 1A`.

---

## Part 1 — Structural AST Matching, Lazy Declaration Evidence, General Name Families, Uniform `NamedMapView` & Test Suite

### PR 1A — Structural AST Phrase Matching, Per-Branch Lazy `DeclarationNameEvidence`, Stale-Knot Fixes, `BooleanType` Presentation & Test Migration

- **Per-branch lazy `DeclarationNameEvidence`** (`src/DatraTypes/Evaluation/Value.hs`):
  - Change `declarationPreparedBranches` from `Either InterpretingError [PreparedDependentDeclaration]` to `[Either InterpretingError PreparedDependentDeclaration]` (per-branch lazy thunks in `Admission.admittedDeclarationNameEvidence`), calling `sequence` only at whole-declaration sites (`app/Evaluation/Inverse.hs`, `src/DatraTypes/Evaluation/ValueImage.hs`) so selecting one branch or projecting descriptors/ordinals never forces sibling branches.
  - Reuse cached per-branch schemas in:
    - `prepareSelectedDeclarationBranch` (`app/Evaluation/Declaration.hs`) when `all isNothing targets` and admitted evidence is present;
    - `sourceDeclarationProjections` / `declarationDescriptorProjection` (`app/Evaluation/Declaration/Projection.hs`), forcing only the single branch demanded by `memberAt`;
    - `scopeClosureResolver` (`app/Evaluation/Closure/Resolver.hs`) via `scopedDependentDeclarationBranchEvidence`.
- **Lazy canonical witness presentation & `BooleanType` structural presentation**:
  - Remove eager `name <- projectDeclarationSourceName witness` in `attachCanonicalWitness` (`app/Evaluation/Declaration.hs`). To keep `Evaluation.Presentation` acyclic with `DatraTypes.Strings.Internal.Codec` (which imports `Presentation`), store a lazy thunk `canonicalWitnessName :: Either InterpretingError SimpleIdentifierString` on `DeclarationCanonicalWitness` (populated lazily via `SimpleIdentifierString <$> projectDeclarationSourceName witness` in `attachCanonicalWitness` and `Right (SimpleIdentifierString name)` in `ValueImage.makeDeclarationCanonicalEvidence`).
  - Have `withCanonicalValueWitness` attach only `interpretedCanonicalValueWitness`, have `withValuePresentation` clear `interpretedCanonicalValueWitness = Nothing`, have `Evaluation.Presentation.selectValuePresentation` check `interpretedCanonicalValueWitness` before `interpretedValuePresentation <|> primitiveValuePresentation`, and update `SyntaxRewriting.Admission.modifierPresentations` (`app/SyntaxRewriting/Admission.hs:121`) to read presentations via `selectValuePresentation` instead of `interpretedValuePresentation` directly.
  - Recognize `EitherForm` over `BooleanForm DatraFalse | BooleanForm DatraTrue` in `Evaluation.Presentation.primitiveValuePresentation` -> `ASTPresentation BooleanType`, matching `BooleanForm`, `NothingForm`, and `IntegerLimitForm` without storing presentation on `makeBooleanType`.
- **Fix stale provisional/pre-rewrite knots**:
  - `buildDeclarationScope` (`app/Evaluation/Scope/DependentDeclarations.hs:20–57`): separate `prove :: [ScopedDependentDeclaration] -> Either InterpretingError ()` (run on `provisional` to avoid a monadic black hole) from `buildEvidence :: ScopedDependentDeclaration -> DeclarationNameEvidence` (constructed over finalized `AdmittedDeclarations` scopes in `completed`), so admitted `DeclarationNameEvidence` selectors and prepared branches never close over unchecked `provisional` scopes.
  - `retainPreparedWrapper` (`app/Evaluation/Module.hs:70–85`): clear stale pre-rewrite `declarationCanonicalEvidence = Nothing` when wrapping an evaluated module value into `EvaluatedDependentDeclarationImplementation`.
- **Delete string-unparsing AST matcher**:
  - Delete `src/DatraTypes/StringInterpolation/SyntaxRegion.hs` (260 LoC, which calls `renderSourceExpression` and `renderIdentifierString` during semantic matching) and `Matching.hs`'s character-cursor/space-surgery (`literalExpressionCaptures`, `shareGap`, `dropWhileEnd`, `mergeLiterals`, 68 LoC), matching parsed AST phrases structurally with original grouping and layout.
- **Test migration & regression suite**:
  - Fix `datra-types-test` (`OwnedAtlasInsertion` at `test/DatraTypesTests.hs:1578–1594`).
  - Delete obsolete `AsciiMap`/`AsciiString` tests (`test/DatraTypesTests.hs:966–980, 1802–1894`) and `testEval` (`test/DatraInterpretingTests.hs:1052–1127`, migrating template decoding tests directly to `specifyValues` against `CompiledStringTemplate`).
  - Migrate test callers of `withCanonicalValueName` (`DatraTypesTests.hs`, `DatraInterpretingTests.hs`, `ValInjectivityTests.hs`) and delete zero-caller `withCanonicalValueName` from `Evaluation/Value.hs` and `DatraTypes.hs`.
  - Migrate bare-`rootScope` `AST.stringType` / stale `IdenStr` / `$ident` assertions, update the 4 pre-`rule`-default fixtures (`testDeclarationNameImage`, `testCallableBranchSyntax`, `testDeclarationWitnessOrder`, and `modulePreparationTests`'s `retained_first`/`retained_second` assertion) and the detached `outerBlock` fixture (`test/Datra/Interpreter/ScopeTests.hs:746` -> `makeClosedExpressionBlock`).
  - Add the full string/template/codec/cardinality/lazy-evidence regression matrix (all invariants listed in the `PR 1A` checklist below) and verify `-f-liquid` tests green (excluding `std.datra` `WholeCaptureExtent` cases deferred to `PR 4B`).

### PR 1B — General `NonEmptyStringLang` / `StringLang` Dependent Names (Keeping `DependentArgument` AST Separate)

Keeps `DependentArgument` AST, `DependentArgumentTypeForm`, and `AssignmentForm` intact as separate constructs while eliminating every singleton-name bottleneck across `src/` and `app/`:

- **Delete stale singleton-name parallel representations**:
  - Delete `SimpleIdentifierDependency`, `LiteralIdentifierName`, `literalNameValue`, `CanonicalSimpleIdentifierType`, `simpleIdentifierName`, `interpretedSimpleIdentifierName`, `FunctionTypeIdentifier`, `staticDependentArgument`, `namedDomainParameter`, `inferredIdentifierAssignmentValue`, `dependentDeclarationBranchSimpleIdentifier`, `isIdentifierValue` gating in `app/Evaluation/Identifier.hs`, and `scopeLookupKeys` static-string harvesting (`app/Evaluation/Expression/Lookup.hs`).
- **Eliminate every singleton-name bug across `src/` and `app/`**:
  1. **`app/Evaluation/Identifier.hs`**: Fix `readsWitness` so non-`"it"` references (`Nat`, `Str`, local bindings) inside `$"a_{Nat}" : T` do not degrade to `OpaqueIdentifierNameIdentity`; generalize `interpretDependentArgumentName` / `interpretDependentArgumentNameFamily` cleanly onto `NonEmptyStringLang`.
  2. **Privacy on general name families**: Replace `privateSimpleIdentifier` / `privateIdentifierUnderlying` (`Evaluation/Identifier.hs`, `Composition.hs`, `Structural/Subfederation.hs`) and `hasPrivateStaticIdentifier` (`Scoping.hs`, `Parsing.hs`, `CanonicalParsing.hs`) with `identifierIsPrivate` (`NonEmptyStringLang`), fixing `1 ~> ($"_a" | $"_b") : Nat`, `($"_a" | $"_b") : Nat of Nat`, and `$"_a_{Nat}"? : Nat`.
  3. **Overload, Function Arguments & Generics (`Overload.hs`, `FunctionArguments.hs`, `Function.hs`, `Function/Generics.hs`)**:
     - Replace `slotName :: Maybe String` and `namedParts` (`Overload.hs`) with `NonEmptyStringLang`-based slot matching so `($"a" | $"b")? : Nat`, `$"a_{Nat}"? : Nat`, and `<~` defaults retain named routing and optionality.
     - Validate duplicate/overlapping parameter names via `NonEmptyStringLang` disjointness (`Function.hs`), fixing `(a : Nat, ($"a" | $"b") : Nat)`; remove singleton restriction from `inverseParameters` (`Function.hs`).
  4. **Specification, Subfederation, Concatenation, Either, ResultContract & Ordinal Indexing**:
     - `ArgumentativeMap.selectPositionalSlot`: unwrap general named entries, fixing `(1, 2) ~> (($"a" | $"b") : Nat, c : Nat)`.
     - `Specification.contextuallySpecifyValues`: infer dynamic single-valued dependent names (`$"a_{it}" : Nat`).
     - `Structural/Subfederation.hs`: compare total vs. non-total named families uniformly (fixing `($"a" | $"b") : 1 of a : 1` returning `DecisionUndecidable` instead of `DecisionRefuted`).
     - `Value/Semantics.hs`: unify dependency compatibility and `optionalAssignment` across singleton and general names.
     - `Federation.decideFederationConcatenation` & `Either.identifierAlternativesDisjointness`: decide name disjointness/overlap via `NonEmptyStringLang` (fixing `(($"a" | $"b") : Nat), (($"c" | $"d") : Nat)` and `(a : Nat) | (($"a" | $"b") : Nat)`).
     - `ResultContract.hs`: admit general named families instead of unconditionally returning `ineligible`.
     - `OrdinalIndexedFamily.hs`: compute product order `|names| × |underlying|` for multi-name families (fixing `($"a" | $"b") : (0 to 2)`).
  5. **Lookup, Capture Slots, Syntax Observation & Inversion**:
     - `app/Evaluation/Expression/Lookup.hs`: support non-singleton `~("a" | "b")` and dynamic/template declarations in `scopeLookupKeys`.
     - Capture slots (`StringInterpolation.hs`, `PreparedDependentSlot`, `Declaration.hs`, `Observe.hs` `expectedCaptureType`, `Admission.hs` `precedingCauses`): replace `Maybe String` slot names with general `NonEmptyStringLang` name families (fixing `%(($"a" | $"b") : Nat)`).
     - `Inverse.hs` & `ValueImage.hs`: support non-singleton tagged inversion.

### PR 1C — Uniform `StringLang`-Keyed `NamedMapView`

- **Lift `NamedMapView` uniformly across map constructors**:
  - Pair `NamedMapView`'s lazy `selectMember :: String -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))` with its key domain (`StringLang`).
  - Compose `NamedMapView` uniformly across single/template/multi-branch declarations, `ArgumentativeMap`, `AtlasMap`, `ConcatenatedMap`, `EitherForm` (combining matching branches with `makeDistinctUnion`), and `SpecificationForm` (projecting `source.k ~> target.k` directly by key); unnamed/positional maps have `keyDomain = LangEmpty` and return `NamedFieldNotFound`.
- **Delete/replace in the same PR**:
  - Delete `namedAccessValue`'s positional page-scanner fallback (`pages`, `positionalSpecificationCandidates`, `argumentEvidenceCandidates` in `Evaluation/Access.hs:537–631`).
  - Audit existing tests/diagnostics and, with user sign-off, retire `NamedFieldMapNotInspectable` and `NamedAccessRequiresFiniteMap` from `NamedAccessFailure` (retaining `NamedFieldNotFound` and `OverlappingNames`).

---

## Part 2 — Singleton-RHS Rule Flip, `DependentArgument` AST Unification, Generic Scoping, `^T` Protection, Lean `ClosureContext`, `Inverse` & `Recursion`

### PR 2A.1 — Singleton-RHS Rule Flip (`a : b` vs. `a := b`) *(Provisional)*
- Built directly on `Evaluation.Cardinality.Witness`:
  - `a : b` fails iff `b` is a singleton (`CardSingleton _`), requiring `a := b` for singleton RHS values.
  - `a := b` binds singleton values (kept as its own isolated PR before AST unification so stdlib and test updates stay easy to review).

### PR 2A.2 — Unify `DependentArgument` AST into `DependentDeclaration` & Structural `IdentifierExpression` Sum *(Provisional)*
- Remove `DependentArgument` / `DependentArgumentTypeForm` / `AssignmentForm` as separate parallel constructs by unifying them with `DependentDeclaration`, allowing `it` on **both** LHS and RHS.
- Replace `newtype IdentifierExpression expr` (which lowers bare names to `AsciiStringLiteral` and optional names to `OptionalType`) with a structural sum (simple identifier vs structural syntax pattern vs dynamic identifier expression, with optionality as a typed field), deleting `traverseIdentifierExpressionInterpolations` (`AST.hs:134–167`, 34 LoC), 2-case `literalIdentifierName` (`AST.hs:455–464`), `requiredIdentifierExpression` (`AST.hs:498–504`), and duplicate Cartesian `identifierExpressionBranches` (`DependentDeclaration.hs:79–115`, 37 LoC).
- Delete `AssignmentSemantics`, `CanonicalAssignment`, and `assignIdentifierValues`.

### PR 2B — Generic Scoping, Hoisted `GenericNames` & `^T` Existential Protection
- **Delete static-only generic name helpers, `FunctionType.hs` synthetic `representative` rewriting & runtime `isPrivateIdentifier` re-checks**:
  - Remove `domainGenericStaticNames` and `domainParameterNames` (`src/DatraLanguage/Scoping.hs`) and replace `FunctionType.prepareFunctionDomain`'s synthetic `IdentifierReference` rewriting (`FunctionType.hs:104–139`).
  - Carry a structural privacy attribute on slots/binders instead of re-checking `isPrivateIdentifier` (`head == '_'`) across runtime sites (`Overload.hs`, `FunctionArguments.hs`, `Evaluation/Identifier.hs`, `Value.hs`).
- **Shared hoisted generic-name helper (`GenericNames.hs`)**: Add `prepareGenericNames` evaluating each `GenericArgument`'s `genericArgumentName` once in telescope order into `NonEmptyStringLang`, hoisting evaluation out of per-reference AST walks. Unify `EitherType` / `MapConcatenation` domain container unwrapping across `FunctionType.hs`, `FunctionArguments.hs`, `Function.hs`, and `Closure.hs`.
- **Fix scoping, validation & `^T` protection bugs**:
  - `src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`): Never bind ordinary parameter names inside `FunctionTypeExpression` `domain`/`codomain` (runtime only binds generics there); pass `emptyChildScope` to non-block `body` expressions in `FunctionApplication (domain -> codomain) body`.
  - `src/DatraTypes/FunctionType.hs` (`forwardGenericBoundReference`): Eliminate quadratic `null (genericBinders expr)` walk and fix `ChildScope` shadowing via hoisted `NonEmptyStringLang` sets.
  - `src/DatraTypes/Evaluation/FunctionArguments.hs`: Eliminate double evaluation of generic binder names/annotations and use `Evaluation.Identifier`'s shared unwrapping helper.
  - `app/Evaluation/Function/Generics.hs` & `app/Evaluation/Function.hs`:
    - Fix **`^T` protection leak 1 (dynamic/multi-branch parameter names)**: ensure `validateGenericArgumentsExcept` and `protectEntries` (`Generics.hs:201–204, 450–467`) cover all selected parameter bindings (including non-singleton/template names), never letting `selectedBindings` enter `bodyImported` (`Function.hs:218–222`) unprotected.
    - Fix **`^T` protection leak 2 (nested sub-maps & `EitherType`)**: `ordinaryDomain` (`Function.hs:99–112`) flattens only one level of `ArgumentativeMap`/`AtlasMap`/`MapSequence`, letting parameters inside nested maps or `EitherType` bypass both `validateEntries` and `protectEntries`.
    - Fix **error & undecidability swallowing**: Stop dropping errors/undecidability in `inferGenericArgument` (`Generics.hs:238`) and `isSubfederation` (`Generics.hs:245–246`), propagating `Either InterpretingError` / `Decision` cleanly and rejecting ambiguous generic bindings.

### PR 2C — Lean `ClosureContext` & Removal of `ClosureSelf` / `selfRecursive`
- **Delete `ClosureSelf`, `selfRecursive :: Bool`, unused `DependencyPath` tail & string contextual matching**: Remove `ClosureSelf` `_this 0` rewriting (`app/Evaluation/Closure.hs:47, 346–363`), dead `selfRecursive :: Bool` (`src/DatraTypes/FunctionSource.hs:32`), unused multi-segment `DependencyPath` tail (`Closure.hs:405–409`, `DatraTypes/Closure.hs:18`, discarded at `Closure/Resolver.hs:53`), `functionClosureParameterNames :: [String]`, and `Closure.hs:399–400` `contextualRoleNames` string matching (resolving contextual roles structurally).
- **Replace 10-field `Resolver` with concrete `ClosureContext`**: Replace the callback record (`app/Evaluation/Closure/Resolver.hs`) with a concrete `ClosureContext` holding `Scope` (and the evaluator/policy for lazy schema queries), removing eager `evaluate` calls on `CallerProvider` expressions (`Closure/Resolver.hs:92–97`).
- **Fix closure correctness & laziness bugs**:
  - **Branch schema scope**: Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (reusing `PR 1A`'s cached per-branch schemas and fixing silent failure swallowing in `Closure/Resolver.hs:76–87`).
  - **Self-recursive cycle seeding**: Seed `envActive` with the owning `DeclarationOccurrence` so self-recursive declarations terminate cleanly while preserving all references (single-name, multi-branch, template, qualified `M.f`, `DeclarationBranchApplication`) as written.
  - **Non-forcing `ContextualLevel`**: Store `Maybe DeclarationGroup` separately from the lazy value thunk on `ContextualLevel` (`Value.hs:1211–1214`, `Scope/Contextual.hs`) so static provider walking never forces recursive `Fun` `this` thunks (`<<loop>>`).
  - **Live-scope degradation**: Mark `closureRequiresLiveScope = True` (`UnresolvedFunctionSource`) for dynamic `Lookup`, bare/dynamic `_this`/`_it` not statically proved within local depth, and dynamic `ScopedExpression` providers (including `PreferentialImport` fallthrough and compound branch captures). Keep finite static `Lookup`s self-contained when all keys resolve statically.
  - **Complete capture & shadowing handling**: Collect ambient `DeclarationBranchExpression` / `DeclarationBranchApplication` captures; resolve local template/dynamic block declarations against the block's own declaration occurrences (instead of `declarationStaticNames` in `Closure.hs:279–280`); handle `EitherType` domain parameters in `closeFunctionSignature`.

### PR 2D — Shared AST/Scope Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`
- **Shared AST & scope authorities**: Reuse `AST.stripSyntaxBoundary`, `AST.functionTypeSignature`, `AST.staticReferencePath`, `ContextualDeclaration.bareContextualPrivateRole`, `Scoping.traverseScopedBlockItems`, and `Scope.isExpressionBlockDeclarationBranch` across `Closure.hs`, `Inverse.hs`, `Recursion.hs`, and `Expression.hs`.
- **`app/Evaluation/Inverse.hs`**:
  - Delete the `DeclarationSourceWitness` → `projectDeclarationSourceName` → `canonicalRecoverValue` string round-trip (`Inverse.hs:367–372`, `Value.hs:1124–1126`, `ValueImage.hs:144–160`), exposing direct witness evaluation on `DeclarationCanonicalEvidence`.
  - Delete hardcoded `contextualSurfaceName`/`contextualRoleNames` string checks (`Inverse.hs:217, 227, 380, 389, 398`), resolving `it`/`_it` structurally via `ContextualRole` / scope (respecting lexical shadowing and `_it` at `itDepth > 0`).
  - Respect `childScopeOpensProvider` and `BlockCapture` scoping; use `isBlockCaptureTarget` instead of hardcoded `[blockCapture, yieldCapture]`.
  - Share scoped traversal helpers instead of duplicating `Closure.hs`.
  - Expose three-valued `decideCaptureReference :: ... -> Decision ()` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures, including dynamic `Lookup`, bare `_it`, dynamic `_it k`, and unqualified branch heads) for reuse by `PR 3B`.
- **`app/Evaluation/Expression/Recursion.hs`**: Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), check `ContextualThis` occurrence identity on `withThis`'s layer, and strip `SyntaxBoundary`.
- **`app/Evaluation/Identifier.hs`**: Resolve contextual `it` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.

---

## Part 3 — Unified `EvalM`, Acyclic Splits & Lazy Memoization (Issue 3)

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
    - Parameterized source declarations (`not (null captures)`): memoize when `null resolving` and `decideCaptureReference ... == DecisionRefuted` (`PR 2D`).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

---

## Part 4 — Parser Bug Fixes, Pipeline Unification, `Stack/Machine.hs` Split & Outer Monads

### PR 4A — Parser, Canonical Parser & Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:424–434`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Reverse-specification parsing (`app/Parsing.hs:351–371`)**: Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse`.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:84–90`)**: Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so `0abc` is not split into `0` + `abc`.
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs`)**: Return `Right source` instead of `Right target` in `specifyExpressionBlock` (sharing `specifyByDecision` with `DeclarationExpression.hs`).
5. **Canonical equality in `optionalAssignmentValue` (`src/DatraTypes/Evaluation/Value/Semantics.hs`)**: Replace raw `sourceType == sourceMissing` with `canonicalResultsProveEqual sourceType sourceMissing`.
6. **Distinct child evaluation identities (`app/Evaluation/Expression.hs`, `Syntax.hs`, `Inverse.hs`)**: Fix reused child-identity `0` sites (`interpretProtectedValues`/`interpretProtectedAtlasMap` indexed traversal, `Conditional`, `MapAccess` lazy prefix, `withReferencedDeclarationBranch`, `Syntax.hs:80`, `Inverse.hs:96`).
7. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs`, `app/ModuleInputs.hs`, `app/cli/Main.hs`)**: Replace lazy `readFile` inside `try` (`LibraryFiles.hs:28`, `cli/Main.hs:378`) with `System.IO.readFile'`; in `resolveModuleInput` (`ModuleInputs.hs:75–84`), check `resolveFileModule` before `bundledLibrary`, falling back only when the local path does not exist (preserving permission errors and missing-local-path diagnostics).
8. **CLI diagnostics & locale (`app/cli/Main.hs`)**: Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` instead of `show`; wire `localeOption` into `GenerateAst`.
9. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**: Translate Romanian `valueKind FunctionValueKind = "funcție"`; render `LookupRequiresString` via `valueKind kind` in both English and Romanian.

### PR 4B — Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split, Outer Monads & Cleanup
- **Single parse+rewrite pipeline (`app/Interpreting/Rewrite.hs`)**: Move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **`SyntaxRewriting/Stack/Machine.hs` & `Stack/Container.hs` cleanup**: Split `Stack/Machine.hs` (885 LoC) into candidate search vs. container engine; separate lexical `WholeCaptureExtent` non-match from committed `ProperCaptureExtent` rejection across `Capture.hs`, `Candidates.hs`, `Stack/Machine.hs`, and `Admission.hs` (resolving Baseline Failure #3); remove the `UnadmittedSequenceDeclarations` side-channel, `askMode` hooks (4 sites), and `reverse frames`; eliminate quadratic `tieContainerSlots` / `buildCursors` in `Stack/Container.hs:154–256`; separate fallback rejection policy from declaration admission in `SyntaxRewriting/Admission.hs`.
- **Outer pipeline monads**: `ExceptT ModuleInputFailure IO` (`foldM`) in `ModuleInputs.hs`; `MaybeT IO` in `LibraryFiles.hs`; `ExceptT ParseFailure IO` in `Interpreting/Source.hs`; `CommonOptions`, `CliM = ReaderT CliContext IO`, and shared `writeEvaluatedValue` in `cli/Main.hs` (adding `transformers` to `exe:datra-haskell`).
- **Pure-helper relocation & bootstrap cleanup**: Move `liftMaybeResult`/`unconsList` out of `Expression.hs` and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` out of `Declaration/Projection.hs` to their owning value modules; retire `DatraLanguage/AST/Reserved/Bootstrap.hs` (36 LoC) once canonical AST forms finish migrating to `DatraHost` hooks.

---

## Regression Tests & PR Checklist

- [ ] **PR 1A — Structural AST Phrase Matching, Per-Branch Lazy `DeclarationNameEvidence`, Stale-Knot Fixes, `BooleanType` Presentation & Test Suite**
  - **Structural matching & laziness**: `SyntaxRegion.hs` (260 LoC) and `Matching.hs` char-cursor/space-surgery (68 LoC) deleted (zero `renderSourceExpression`/`renderIdentifierString` calls during syntax matching); `attachCanonicalWitness` projects presentation lazily via `selectValuePresentation`; `primitiveValuePresentation` handles structural `BooleanForm DatraFalse | BooleanForm DatraTrue` (`AST.booleanType` renders as `"Bool"`); sibling branches remain unevaluated on branch selection, projection, and closure resolution; admitted declarations close over finalized `AdmittedDeclarations` scopes; `retainPreparedWrapper` never leaks stale `declarationCanonicalEvidence`.
  - **Test migration**: `datra-types-test` (`OwnedAtlasInsertion`) fixed; obsolete `AsciiMap`/`AsciiString`/`testEval` tests deleted; `withCanonicalValueName` migrated & deleted; bare-`rootScope` `AST.stringType`/`IdenStr`/`$ident`, 4 pre-`rule`-default tests, and detached `outerBlock` fixture migrated.
  - **String, template, codec & cardinality regression matrix (stdlib-independent + `std.datra`, excluding `WholeCaptureExtent` cases deferred to `PR 4B`)**:
    - Empty string = empty list: `"" == ()`, `isEmptyMap "" == True`, `"" , "a" == "a"`, `"a" , "" == "a"`, `"" , (1; 2) == (1; 2)`, `"" , Nat == Nat`, `"" of List Bool`, `"" of List Never`, `"" of List Char`, `"" of Str`, `not ("" of InhabitedStr)`, `len "" == 0`, `"" !? f == nothing`, `() | Str` rejected, `() | List Nat` rejected, `Str | (from 0 up)` rejected, `() | InhabitedStr` accepted, `Str | Nat` accepted, `InhabitedStr | List Nat` accepted.
    - `Char`, indexing & bounds: `"a" of Char`, `not (97 of Char)`, `"a" | 97` disjoint, `"abc"[0] == "a"`, `"abc"[0] of Char`, `"abc"[1..3] == "bc"`, `"abc"[2..2] == ""`, `"abc" == >< ("a"; "b"; "c")`, `("abc"[0; 1..])[1][0..2] == "bc"`, `Char , Char /= ""`, `("a" , Char) /= ("a" , NaturalLiteral)`, `"abc" !? f == Just ("a"; "bc")`, `""[0]` -> `AccessRejected`, `""[0..0] == ""`, `""[0..+] == ""`, `fun ("hi:", this)[0..7] == "hi:hi:hi"`, `"\0"` / `"\255"` accepted, `"\x100"` rejected across literals/`$("...")`/templates/`Char`.
    - Strictly non-empty identifiers & `listTypeValue`: `$""`, `let e := ""; $e`, `$"" := 1`, `$"%(Str)" := 1`, `&$(Str)`, `$"" : Nat`, and `$(Str) : Nat` rejected; `$("a b")` and `$"a%Nat" := ...` succeed; `"abc" ~> List Bool`/`List Int`/`List Never` fail while `"abc" ~> List Char`/`List Str`, `NaturalLiteral of List ("0" | ... | "9")`, `"abc" of List (Nat | "a" | "b" | "c")`, and `"" ~> List Bool` succeed.
    - `ListSemantics`/`StreamSemantics`, `StringLang` extensionality & performance: `Char /= NaturalLiteral`, `List Char /= List Nat`, `List Char /= Stream Char`, `Str /= >< (List Nat)`, `List (0..5) of List Nat` proves, `List Nat of List (0..5)` refutes; overlapping unions (`("a", NaturalLiteral) | "a0"`, `("a", ("b" | "c")) | "ab"`, `("a", NaturalLiteral) | Str`, `("a", NaturalLiteral) | $"a%Nat"`) rejected; `NaturalLiteral of ("a", NaturalLiteral)` refuted; `("a" | "ab"), ("bc" | "c")` cardinality = 3; `identifierIsPrivate` on `$"_a%Nat" | $"_b%Nat"` vs `$"_a%Nat" | $"b%Nat"`; depth-20 nested concatenation linear; position-keyed `MatchedArgumentBindings`.
    - `StringCodec`, templates, escapes & syntax: `"arg%(2+2)" == "arg4"` vs `$"arg%(4)" := it + 1; yield arg4` $\to$ `5`; `Infinity`/`-Infinity` presentation; `$up` renders as `"$up"`; `let five := 5; "%five" == "5"`; `"%($up)" == "up"`; singleton-in-union captures (`"%(0 | true)"`, `"%(0 | 1)"`, `"%(nothing | 1)"`, `"%(Infinity | -Infinity)"`); unambiguous vs ambiguous concatenation (`$"%Str%Str"`, `$"%Nat%Nat"`); `~("a" | "b")` & `~$"arg%Nat"`; `CardinalityWitness` (`^$"_T%Nat"`); 256-byte escape round-trip; `\r\n` comments; backtick structured grouping; `SyntaxCapture` structural `DependentArgumentAST` & `IdentifierExpressionAST`.
- [ ] **PR 1B — General `NonEmptyStringLang` / `StringLang` Dependent Names (Keeping `DependentArgument` AST Separate)**
  - Stale singleton-name parallel paths deleted; non-singleton/template named entries work across: `$"a_{Nat}" : Nat == $"a_{Nat}" : Nat`, `$("a" | "b")`, `1 ~> ($"_a" | $"_b") : Nat`, `($"_a" | $"_b") : Nat of Nat`, `($"a" | $"b")? : Nat`, `(1, 2) ~> (($"a" | $"b") : Nat, c : Nat)`, `($"a" | $"b") : 1 of a : 1` refutation, `(($"a" | $"b") : Nat), (($"c" | $"d") : Nat)`, `(a : Nat) | (($"a" | $"b") : Nat)` overlap, `ResultContract`, `OrdinalIndexedFamily` product order on `($"a" | $"b") : (0 to 2)`, `~("a" | "b")` & dynamic `scopeLookupKeys`, multi-name capture slots `%(($"a" | $"b") : Nat)`, and tagged inversion.
- [ ] **PR 1C — Uniform `StringLang`-Keyed `NamedMapView`**
  - `.field` works uniformly across finite and transfinite named maps (`x := v`, `($"a" | $"b") : Nat`, `$"a_{Nat}" : T`, `ArgumentativeMap`, `AtlasMap`, `ConcatenatedMap`, `Either`, `Specification`, blocks); unnamed maps return `NamedFieldNotFound`; positional page-scanner fallback deleted; `NamedFieldMapNotInspectable` and `NamedAccessRequiresFiniteMap` retired (after diagnostic sign-off).
- [ ] **PR 2A.1 — Singleton-RHS Rule Flip (`a : b` vs. `a := b`)** *(provisional)*
  - `a : b` rejects singleton `b` (`a : 1`, `a : "x"`, `a : 0..0`) and accepts non-singleton `b` (`a : Nat`, `a : 0..1`); `a := b` accepts singleton `b`.
- [ ] **PR 2A.2 — Unify `DependentArgument` AST into `DependentDeclaration` & Structural `IdentifierExpression` Sum** *(provisional)*
  - `DependentArgument`/`DependentArgumentTypeForm`/`AssignmentForm` unified into `DependentDeclaration` with bidirectional `it` on LHS and RHS; structural `IdentifierExpression` sum replaces `newtype IdentifierExpression`.
- [ ] **PR 2B — Generic Scoping, `GenericNames` & `^T` Protection**
  - Dynamic/multi-branch/template generic binders shadow outer generics without `domainGenericStaticNames`; `identifierIsPrivate` catches private members in multi-branch optional generic families; ordinary params do not shadow in `domain`/`codomain` or non-block bodies; `^T` protection holds on dynamic, nested-map, and `EitherType` parameters; `inferGenericArgument` and `isSubfederation` propagate errors and `DecisionUndecidable`.
- [ ] **PR 2C — Lean `ClosureContext` & Removal of `ClosureSelf` / `selfRecursive`**
  - Self-recursive (direct, multi-branch, template, qualified `M.f`) and mutually recursive declarations preserve references and terminate without `_this 0` rewriting; `let name := (person : Person -> Str) (do person.name)` remains valid; `Fun` `this` and `CallerProvider` never `<<loop>>` or eagerly evaluate; ambient branch captures, local template shadowing, `EitherType` domains, and `UnresolvedFunctionSource` degradation verified.
- [ ] **PR 2D — Shared Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`**
  - Capture slot `"it"` shadows contextual `it`; `_it` at `itDepth > 0`, `childScopeOpensProvider`, `BlockCapture`, and `isBlockCaptureTarget` respected; `decideCaptureReference` distinguishes capture-independent vs. dynamic `Lookup`/`_it`/unqualified heads; `lazyRecursivePrefix` handles `this`, zero-capture aliases, multi-branch heads, and `SyntaxBoundary`.
- [ ] **PR 3A — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits & Telescope Collapse**
  - All laziness/cyclic-knot invariants preserved under `EvalM`; collapsed generic telescope walk evaluates parameter annotations once per call while preserving `^T` protection (`authorizeProtectedValue` before `specifyValues`); `DatraHost`/`Module` decoupled from `Expression.hs`.
- [ ] **PR 3B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)**
  - Cyclic `let` chains (zero-capture and capture-independent parameterized RHS, e.g. `from`/`range`) run in linear work; cyclic errors report without `<<loop>>`; memoization disabled when `decideCaptureReference /= DecisionRefuted`.
- [ ] **PR 4A — Parser, Canonical Parser & Standalone Bug Fixes**
  - `False := 0 | True := 1`, right-associative `(a) <~ (b) <~ (c)`, `0abc` canonical lexing, `specifyExpressionBlock`, distinct child identities, local-over-bundled precedence with permission errors, localized `LookupRequiresString`/`FunctionValueKind`, CLI `canonicalValueText` diagnostics & `--locale`.
- [ ] **PR 4B — Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split & Outer Monads**
  - Single `Interpreting/Rewrite.hs`, split `Stack/Machine.hs` + `WholeCaptureExtent` separation + non-quadratic `Stack/Container.hs`, `ExceptT`/`MaybeT`/`CliM`, final full `cabal test all -f-liquid` verification.
