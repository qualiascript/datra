# Evaluation, String Pipeline, Closure, and Runtime Refactoring Plan

This document specifies the architectural guardrails, separation boundaries, and phased implementation plan (**Phases 1A, 1B, 2, 3, and 4**) across `src/`, `app/`, and `test/`:

- **Phase 1A**: High-leverage test-suite and P0 soundness unlocks (`datra-types-test`, `WholeCaptureExtent` non-match vs. rejection, `StringTemplate` subfederation).
- **Phase 1B**: String, identifier, presentation, and witness pipeline unification (`src/DatraTypes/`), plus dead `TemplateForm` removal.
- **Phase 2**: Generic scoping, `^T` existential protection fixes, lean closure (`ClosureContext`, removing `ClosureSelf` and `selfRecursive`), `Inverse`, and `Recursion` fixes.
- **Phase 3**: Unified `EvalM`, acyclic `Declaration`/`Function`/`Scope` splits, per-branch lazy `DeclarationNameEvidence`, stale-knot fixes, and per-scope lazy memoization (Issue 3).
- **Phase 4**: Parser/canonical-parser bug fixes, unified parse/rewrite pipeline, `Stack/Machine.hs` split, outer pipeline/CLI monads, and standalone semantic/IO/diagnostic fixes.

---

## Design Guardrails & Separation of Concerns

Every phase must preserve the following invariants and boundaries:

1. **One phase = one focused PR (with hard stop-checks)**:
   - Complete and verify each phase independently before starting the next. Never combine unrelated refactors across phases.
   - Refactoring/cleanup PRs must stay small and net-neutral or shrinking in production code (explicitly justify any >400 net production LoC increase).
   - Confirm at least one live production consumer before adding any type, field, or callback record.
2. **No static self-recursion analyzer or unagreed diagnostic errors**:
   - Do not retain `selfRecursive :: Bool` on `ClosedBlockFunctionSource` or add a `SelfRecursion` classification / `UndecidableSelfRecursion` diagnostic. Once `ClosureSelf` `_this 0` rewriting is removed, self-recursive and mutually recursive declarations are tracked uniformly by `DeclarationOccurrence`.
   - Never add a new `InterpretingError` or `FunctionFailure` constructor without explicit user sign-off.
   - Valid Datra constructs involving dynamic member access, `Lookup`, `_this`/`_it`, or opened providers (such as `let name := (person : Person -> Str) (do person.name)`) must never be rejected by static closure analysis; unresolved dynamic dependencies degrade cleanly to `UnresolvedFunctionSource`.
3. **Strict laziness across closure & static analysis**:
   - Never invoke `evaluate` or force lazy `ContextualLevel` value thunks during closure collection or static provider walking (preventing `<<loop>>` on self-referential `Fun` `this` and preventing dead-branch evaluation failures).
   - Keep `ScopedExpression` provider metadata (`Maybe DeclarationGroup`) separate from the lazy evaluated value thunk on `ContextualLevel`.
4. **Single authority & acyclic module ownership**:
   - All string-image, cardinality-witness, interpolation-codec, identifier-unwrapping, and canonical-presentation rules belong in `src/DatraTypes/`. Do not build parallel string-domain or split-matching engines in `app/`; reuse `StringImage` and polymorphic `StringInterpolation.Exact` (preserving literal-guided `captureSplits` boundaries).
   - Do not introduce single-implementation callback records (such as a multi-field `Resolver` dictionary) when a concrete context holding `Scope` suffices.
   - Do not import cross-domain utilities across sibling evaluation domains (e.g., `Evaluation/Function/Generics.hs` must not import from `Evaluation/Declaration/Admission.hs`; `DatraHost`/`Module` must not depend on `Expression.hs`).
5. **Boundaries not to blur**:
   - **AST syntax matching vs. evaluated string/name matching**: Keep `StringInterpolation.hs` / `Matching.hs` / `SyntaxRegion.hs` (layout, whitespace gaps, `OptionalType` omission) strictly separate from `TemplateNames.hs` / `Specification/String.hs`. Share only polymorphic `StringInterpolation/Exact.hs`.
   - **Three distinct value projections**: Keep **source presentation** (`Presentation.hs`: `"\"a\""`, `"$up"`), **interpolation/name text** (`TemplateNames`/`ToString`: `"a"`, `"up"`), and **semantic identity** (`Value/Semantics.hs`: `CanonicalAsciiString "a"`, `CanonicalIdentifierExpression "up"`) separate; never silently fall back across them.
   - **Name membership vs. ordinal enumeration vs. admission skeletons**: Keep unevaluated `Admission.skeletonImage`, evaluated `StringImage`, and `OrdinalIndexedFamily` distinct so O(1) lazy refutation works without forcing capture schemas and open/transfinite families work without ordinal indexing.
   - **Lexical whole-capture non-match vs. committed syntax rejection**: Keep `WholeCaptureExtent` non-matches separate from `ProperCaptureExtent` committed candidate rejections, and keep fallback rejection policy separate from declaration admission.
6. **Retained for future hookup**:
   - `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`.
   - Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
7. **Test rigor & verification**:
   - Pair every static-refutation or negative/exclusion test with a non-vacuous positive control proving the active branch triggers.
   - Exercise ordinary declarations independently of `std.datra`, covering optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
   - Run focused `-f-liquid` tests after each phase, and one full `cabal test all -f-liquid` check at the end of Phase 4.

---

## Phase 1A — Pre-Unification Test-Suite & P0 Soundness Unlocks

Small, isolated fixes (~50–100 LoC) that restore broken test targets and clear active soundness and performance hazards before touching the string/witness pipeline:

1. **Restore `datra-types-test` (`test/DatraTypesTests.hs`)**:
   - Update `withAtlasMorphismImage` call site (`test/DatraTypesTests.hs:1578–1594`) from the stale 2-arg lambda `(\targetCell component -> ...)` to the 1-arg `OwnedAtlasInsertion` packet (`ownedInsertionTarget` / `ownedInsertionMapping`).
2. **Fix `NaturalLiteral` `WholeCaptureExtent` rejection cascade & eager observation bomb (`app/SyntaxRewriting/`)**:
   - In `SyntaxRewriting/Capture.hs`, `SyntaxRewriting/Candidates.hs`, `SyntaxRewriting/Stack/Machine.hs`, and `SyntaxRewriting/Admission.hs`, distinguish lexical whole-capture non-match (`CaptureNotApplicable` / `CandidateSkipped` on `WholeCaptureExtent`) from committed syntax candidate rejection (`CaptureRejected` / `CandidateRejected` on `ProperCaptureExtent`).
   - Route `enterSequence []` and `finalizeSequenceTree` consistently with `finalizeNodeEffects` so non-numeral root non-applications (`(...)`, `true`, `1 == 1`, `x`) are not falsely rejected by `std.datra`'s `def $"%(Datra.NaturalLiteral)"` and `finalizeNodeEffects` does not eagerly invoke `observeSemantic` on every non-numeral AST node.
3. **Fix `StringTemplate` subfederation false refutation (`src/DatraTypes/Evaluation/Federation.hs`)**:
   - Add the missing `StringTemplateAtlasMapFederation` case in `decidePrimitiveSubfederation` (`Federation.hs:166–228`) instead of falling into `missingMember` (`AtlasMapFederationRefuted`), fixing false `DecisionRefuted` on `$"x_{0..5}" of $"x_{Nat}"` and downstream `equalValues` corruption (`Evaluation/Boolean.hs:57–70`).

---

## Phase 1B — String, Identifier, Presentation & Witness Pipeline Unification (`src/DatraTypes/`)

Establish one clean `src/DatraTypes/` authority for witnesses, interpolation codecs, integer-limit presentation, and string-image projections before building Phase 2 generics/closure work on top of them.

### 1B.1 Single Cardinality & Witness Authority (`DomainWitness`)
- **`src/DatraTypes/Evaluation/Specification/Decision.hs`**:
  - Define a typed cardinality witness summary:
    ```haskell
    data DomainWitness a
      = WitnessEmpty
      | WitnessSingleton a
      | WitnessDistinct a a
      | WitnessOnly a
      | WitnessUnknown
      deriving (Eq, Show, Functor)
    ```
    where `WitnessSingleton a` certifies exact cardinality 1 while `WitnessOnly a` provides a witness without certifying singleton cardinality, with total monoidal combination helpers for unions (`EitherForm`, non-strict across branches), products/concatenations, and finite lists.
- **Fix false singleton certification in `src/DatraTypes/Evaluation/ValueImage.hs`**:
  - Replace `domainDistinctRepresentatives` (`ValueImage.hs:1092–1153`) probing only `finiteOrdinal 0` and `finiteOrdinal 1` + `nubBy valuesProveEqual` (which falsely returns `Just [v0]` and certifies `UnrecoveredSingletons` in `checkUnrecoveredSlots` for any family of length $\ge 3$ where `v0 == v1 /= v2`) with `DomainWitness`. Only return `WitnessSingleton` when the family's cardinality is genuinely proved to be 1; otherwise return `WitnessOnly` or `WitnessDistinct`.
- **Unify the 3 fragmented witness producers**:
  - Consolidate `stringFederationDistinctMembers` (`Specification/String.hs:184–212`), `domainDistinctRepresentatives` (`ValueImage.hs:1092–1153`), and `federationRepresentative` (`Either.hs:291–314`) onto one `DomainWitness` producer covering `NeverForm`, literals, `Char`, `NaturalLiteral`, `EvaluatedStringTemplate` (unblocking infinite template generic binders such as `^$"x_{Nat}"` in `Generics.prepareGenericBinders`), `ConcatenatedMapForm`, `EitherForm` (non-strict), `CoalizationForm` (`Int`/`IntLimit`), `SpecificationForm`, `AssignmentForm`, and `DependentArgumentTypeForm`.
- **Structural `naturalLiteralTypeValue` (`src/DatraTypes/DatraTypes.hs`)**:
  - Make `naturalLiteralTypeValue` (`DatraTypes.hs:977–1017`) structural (carrying `NaturalLiteralDependentSum` directly without ad-hoc probing) so `$"abc_{Nat}" of NaturalLiteral` refutes cleanly.

### 1B.2 Single Identifier-Expression, Interpolation Codec & Integer-Limit Presentation Authority
- **Fix `$up` source presentation bug (`src/DatraTypes/Evaluation/Presentation.hs`)**:
  - Fix `Presentation.hs:52–53` (currently wrapping `IdentifierReference` instead of `AsciiStringLiteral`, which renders `$up` as `"$(up)"` and makes `$"x_{$up}"` fold to `"x_$(up)"` while `$"x_{$up | $down}"` interpolates to `"x_up"`/`"x_down"`).
- **Unify `ToString.hs` and `TemplateNames.hs` interpolation codecs**:
  - Drive both expression templates (`ToString.constantStringText` / `ToString.supportedCapture`) and declaration templates (`TemplateNames.captureNameText` / `canonicalTemplateText` / `decodeTemplateCapture` / `captureSpellingShapes`) from a single interpolation codec table in `src/DatraTypes/` so both agree on concrete number unions (`1 | 2`), `0 | Infinity`, `Nothing`, `Char`, `Nat`, `Int`, `Bool`, `IntegerLimit`, and `IdentifierExpression`.
  - Make `Numerical.integerLimitNameImage` recurse into `EitherForm` so unions like `IntLimit | "none"` do not fall back to `Presentation.primitiveValuePresentation` and crash with `TemporaryCanonicalPresentationUnavailable`.
- **Unified identifier-expression unwrapping**:
  - Provide one shared helper in `src/DatraTypes/` for unwrapping `IdentifierExpressionForm`, `CanonicalIdentifierExpression`, and `NothingForm` (and distinguishing identifier names from ordinary string values) so `Evaluation/Identifier.hs`, `Evaluation/TemplateNames.hs`, `Evaluation/Specification/String.hs`, `Evaluation/ValueImage.hs`, and `Evaluation/FunctionArguments.hs` do not each maintain divergent pattern matches.
- **Eliminate hardcoded `"Infinity"` / `"-Infinity"` & `"up"` / `"down"` literals**:
  - Remove the 6 hardcoded `"Infinity"` / `"-Infinity"` sites (`Presentation.hs:48–49, 60–61`; `TemplateNames.hs:85–86, 196–197, 399–400, 512`) and hardcoded `"up"` / `"down"` (`DatraTypes.hs:1057–1061`), routing integer-limit rendering, parsing, and spelling sets through a single presentation authority.

### 1B.3 Unified `StringImage` Builder, Overlap Engine & Dead `TemplateForm` Removal
- **Single `StringImage` authority**:
  - Unify `Specification/String.hs:234–280` and `TemplateNames.hs:487–523` onto one `StringImage` builder respecting nested `retainedTemplateImage`, `ConcatenatedMapForm`, `NeverForm`, and `CoalizationForm`.
  - Handle `EitherForm` distribution directly inside `decideStringFederationOverlap` (removing manual union distribution in `Either.hs:192–199`) and keep all exact split matching on polymorphic `StringInterpolation.Exact.captureSplits`.
- **Delete dead `TemplateForm`**:
  - Remove unreachable `TemplateForm` (`Value.hs:957`), `ToString.templateValue`, `Projection.templateHoles`, and their dead pattern-match branches across 8+ modules.

---

## Phase 2 — Generic Scoping, `^T` Protection, Lean `ClosureContext`, `Inverse` & `Recursion`

### 2.1 Generic Scoping, Dependent Parameters & `^T` Protection Fixes
- **Delete static-only generic name helpers**:
  - Remove `domainGenericStaticNames` and `domainParameterNames` from `src/DatraLanguage/Scoping.hs`, and remove `staticDependentArgument` / `FunctionTypeIdentifier` once all callers migrate to `GenericNameFamily` / `GenericArgument`.
- **Shared hoisted generic-name helper (`GenericNames.hs`)**:
  - Introduce a single helper (`prepareGenericNameFamily`) that evaluates each `GenericArgument`'s `genericArgumentName` once into a `GenericNameFamily` in telescope order, hoisting evaluation out of per-reference AST walks.
  - Unify `EitherType` / `MapConcatenation` domain container unwrapping across `FunctionType.hs`, `FunctionArguments.hs`, `Function.hs`, and `Closure.hs`.
- **Fix scoping, validation & `^T` existential protection bugs**:
  - **`src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`)**:
    - Never bind ordinary parameter names inside `FunctionTypeExpression` `domain` or `codomain` (runtime only binds generics there).
    - Pass `emptyChildScope` to non-block `body` expressions in `FunctionApplication (domain -> codomain) body` (runtime evaluates `body` in the enclosing scope; only `BlockCapture` arguments of a `DeclarationBranchApplication` enter the function body scope).
  - **`src/DatraTypes/FunctionType.hs` (`forwardGenericBoundReference`)**:
    - Eliminate the quadratic `null (genericBinders expr)` walk and fix `ChildScope` shadowing so nested generic binders shadow outer generics via hoisted `GenericNameFamily`s.
  - **`src/DatraTypes/Evaluation/FunctionArguments.hs`**:
    - Eliminate double evaluation of generic binder names/annotations, handle `CanonicalIdentifierExpression` via Phase 1B's shared unwrapping helper, and fix line 113 private-optional validation (`isPrivateIdentifier (genericNameRepresentative ...)` -> `genericNameIsPrivate` so multi-branch/template generic families containing a private member are rejected).
  - **`app/Evaluation/Function/Generics.hs` & `app/Evaluation/Function.hs`**:
    - Fix **`^T` protection leak 1 (dynamic/multi-branch parameter names)**: `protectEntries` (`Generics.hs:450–467`) currently matches only `namedDomainParameter` (`staticDependentArgument`), letting all remaining `selectedBindings` enter `bodyImported` (`Function.hs:218–222`) unprotected.
    - Fix **`^T` protection leak 2 (nested sub-maps & `EitherType`)**: `ordinaryDomain` (`Function.hs:99–112`) flattens only one level of `ArgumentativeMap`/`AtlasMap`/`MapSequence`, letting parameters inside nested maps or `EitherType` bypass both `validateEntries` and `protectEntries`.
    - Fix **error & undecidability swallowing**: stop dropping errors/undecidability in `inferGenericArgument` (`filter (isRight . ...)`, `Generics.hs:238`) and `isSubfederation` (`either (const False) id`, `Generics.hs:245–246`), propagating `Either InterpretingError` / `Decision` cleanly and rejecting ambiguous generic bindings.

### 2.2 Lean Closure Collection (`ClosureContext`) & Removal of `ClosureSelf`
- **Delete `ClosureSelf` and `selfRecursive :: Bool`**:
  - Delete `ClosureSelf` `_this 0` rewriting (`app/Evaluation/Closure.hs:47, 346–363`), which conflates the enclosing `NamedMap` with the function and corrupts qualified paths (`M.f`), multi-branch/template heads, and captured helpers.
  - Delete `selfRecursive :: Bool` from `ClosedBlockFunctionSource` (`src/DatraTypes/FunctionSource.hs:32`), which has zero production consumers.
- **Replace 10-field `Resolver` with concrete `ClosureContext`**:
  - Replace the callback-heavy `Resolver` record (`app/Evaluation/Closure/Resolver.hs`) with a concrete `ClosureContext` holding `Scope` (and the evaluator/policy needed for lazy schema queries), removing eager `evaluate` calls on `CallerProvider` expressions (`Closure/Resolver.hs:92–97`).
- **Fix closure correctness & laziness bugs**:
  - **Branch schema scope**: Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (instead of `scopedDependentDeclarationScope` without provisional seeding, which silently swallows failures to `defaultCaptures` in `Closure/Resolver.hs:76–87`); reuse cached per-branch schemas once Phase 3 lands.
  - **Self-recursive cycle seeding**: Seed `envActive` with the owning `DeclarationOccurrence` so self-recursive declarations terminate cleanly without double-closing, while preserving all references (single-name, multi-branch, template, qualified `M.f`, `DeclarationBranchApplication`) as written.
  - **Non-forcing `ContextualLevel`**: Store `Maybe DeclarationGroup` separately from the lazy value thunk on `ContextualLevel` (`src/DatraTypes/Evaluation/Value.hs:1211–1214`, `app/Evaluation/Scope/Contextual.hs`) so static provider walking never forces recursive `Fun` `this` thunks (`<<loop>>`).
  - **Live-scope degradation**: Mark `closureRequiresLiveScope = True` (producing `UnresolvedFunctionSource`) for dynamic `Lookup`, bare/dynamic `_this`/`_it` not statically proved within local depth, and dynamic `ScopedExpression` providers (including `PreferentialImport` fallthrough and compound branch captures). Keep finite static `Lookup`s self-contained when all keys resolve statically.
  - **Complete capture & shadowing handling**: Collect ambient `DeclarationBranchExpression` / `DeclarationBranchApplication` captures; resolve local template/dynamic block declarations against the block's own declaration occurrences so they are never misclassified as external captures; handle `EitherType` domain parameters in `closeFunctionSignature`.

### 2.3 Shared Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`
- **Shared AST & scope authorities**:
  - Reuse `AST.stripSyntaxBoundary`, `AST.functionTypeSignature`, `AST.staticReferencePath`, `ContextualDeclaration.bareContextualPrivateRole`, `Scoping.traverseScopedBlockItems`, and `Scope.isExpressionBlockDeclarationBranch` across `Closure.hs`, `Inverse.hs`, `Recursion.hs`, and `Expression.hs`.
- **`app/Evaluation/Inverse.hs`**:
  - Fix capture-slot shadowing order: check `Map.lookup name slotByName` before `name == itName`.
  - Include `_it` references at `itDepth > 0`.
  - Respect `childScopeOpensProvider` and `BlockCapture` scoping during block traversal.
  - Use `isBlockCaptureTarget` instead of hardcoded `[blockCapture, yieldCapture]`.
  - Share scoped traversal helpers instead of duplicating `Closure.hs`.
  - Expose three-valued `decideCaptureReference :: ... -> Decision ()` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures, including dynamic `Lookup`, bare `_it`, dynamic `_it k`, and unqualified branch heads) for reuse by Phase 3 memoization.
- **`app/Evaluation/Expression/Recursion.hs`**:
  - Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), check `ContextualThis` occurrence identity on `withThis`'s layer (instead of raw `isContextualAccessOf` inside named `Fun` declarations), and strip `SyntaxBoundary`.
- **`app/Evaluation/Identifier.hs`**:
  - Resolve contextual `it` in `identifierNameRuleEvidence` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.

---

## Phase 3 — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits & Lazy Memoization (Issue 3)

### 3.1 Unified `EvalM` (`app/DatraTypes/Evaluation.hs`)
Replace manual 3–10 parameter threading (`DeclarationInterpreter`, `ScopedInterpreter`, `DeclarationScopeInstaller`, `evaluate`, `identity`, `scope`, `resolving`, `owner`) across `app/Evaluation/**`:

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

#### Hard Laziness & Ownership Invariants
1. **Pure cyclic `Scope` knots** (`Scope.hs`, `Scope/Frame.hs`, `Scope/DependentDeclarations.hs`): Keep knot tying in pure `let`-bindings; construct lazy thunks via `deferEval`, never via monadic bind (`<-`).
2. **Self-referential `Fun` / `ContextualThis`** (`Expression.hs`, `Scope/Contextual.hs`): Tie the recursive `Either` knot directly with `runReaderT`; never use `MonadFix` on `EvalM` (`Either`'s `MonadFix` is strict and blackholes).
3. **Lazy `Either` thunks** (`DeclarationNameAlternative`, `DeclarationNameEvidence`, `withDeclarationProvisionalSeed`, `FunctionApplication` argument thunk, `signatureStaticCodomain`): Always construct with `deferEval`.
4. **`src/DatraTypes` library closures** (`makeCheckedLazyMapValue`, `NamedMapProjection`, `EvaluatedFunction.functionPrepare`/`functionInvoke`, `withFunctionInverse`, `dependentArgumentTemplateTypeValue`): Cross into `Either InterpretingError` via `captureEval`, overriding call-time `evalIdentity` and `ScopeActivation` in `functionInvoke` and keeping `evalResolving` discipline explicit (empty `[]` for function body execution, defining-time `resolving` preserved where required).
5. **Two-phase `SelectMember`** (`Evaluation/Scope/Lookup.hs`): Keep `EvalM (Maybe (Either InterpretingError NamedMember))` so membership checks never force declaration bodies.
6. **Owner clearing**: `capEvalExpression` clears `evalOwner = Nothing`; `Expression.hs` uses an explicit local `evalPreservingOwner` helper only for the 5 transparent wrapper forms (`SyntaxBoundary`, `UnresolvedApplication`, `ReverseMapSpecification`, `EitherType`, `OptionalType`).

### 3.2 Per-Branch Lazy `DeclarationNameEvidence`, Stale-Knot Fixes & `DeclarationEvaluationMemo` (Issue 3)
- **Per-branch lazy `DeclarationNameEvidence`** (`src/DatraTypes/Evaluation/Value.hs:1143–1147`):
  - Store `[Either InterpretingError PreparedDependentDeclaration]` (per-branch lazy thunks) with `declarationPreparedBranches = sequence` so selecting one branch or projecting descriptors/ordinals never forces sibling branches.
  - Reuse cached per-branch schemas in `prepareSelectedDeclarationBranch`, `Evaluation/Declaration/Projection.hs` (`sourceDeclarationProjections`, `declarationDescriptorProjection`), and Phase 2's `ClosureContext`.
- **Fix stale provisional/pre-rewrite knots & canonical-value policy**:
  - Fix `buildDeclarationScope` (`Scope/DependentDeclarations.hs:20–58`) tying `provisional` (`UncheckedDeclarations`) and `completed` (`AdmittedDeclarations`) separately so admitted `evidence` selectors/branches do not permanently close over unchecked `provisional` scopes.
  - Fix `Module.retainPreparedWrapper` (`Module.hs:66–81`) leaving stale `evidence` (closing over pre-rewrite `SourceDependentDeclarationImplementation`) attached when replacing the implementation with `EvaluatedDependentDeclarationImplementation`.
  - Tighten `scopedDependentDeclarationIsCanonicalValue` (`Scope.hs`) so non-`rule` declarations do not eagerly force open-domain injectivity proofs, and fix detached `makeExpressionBlockValue` replay isolation (`replayClosedBlockScope` when `evaluatedExpressionBlockOrigin == Nothing`).
- **`DeclarationEvaluationMemo` on `ScopedDependentDeclaration`** (`src/DatraTypes/Evaluation/Value.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `buildDeclarationScope` and `tieFrameDeclarations`, and reset cleanly in `retainPreparedWrapper`.
  - Strictly gated on `null resolving` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `null resolving`.
    - Parameterized source declarations (`not (null captures)`): memoize pre-application `implementationValue` when `null resolving` and `decideCaptureReference ... == DecisionRefuted` holds (reusing Phase 2.3's analysis in `Evaluation/Inverse.hs`).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

### 3.3 Acyclic Module Splits, Telescope Collapse & Local Monads
- **Break `Evaluation/Declaration.hs` & decouple `Expression.hs` / `Scope.hs`**:
  - `app/Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment (`buildDeclarationCanonicalEvidence` unifying `attachDeclarationCanonicalEvidence` & `requireDeclarationCanonicalEvidence`, plus shared `DeclarationCanonicalWitness` wrapper deduplicating `Declaration.hs` and `ValueImage.hs`).
  - `app/Evaluation/Declaration/Invoke.hs`: structural syntax capture, runtime branch invocation, family function construction, unified provisional seeding (`withDeclarationProvisionalSeed` + `seedCallableValue`), `evaluateDeclarationTarget` (unifying all 6 provisional-seeded schema-evaluation sites and fixing missing seeding in `Projection.hs:144`), `materializeDeclarationBranch` (unifying `Declaration.hs:504–523` and `Projection.hs:147–169`), and unified evaluated-payload + slot-witness application (eliminating 3–4× duplication across `evaluateCanonicalWitnessPayload`, `selectEvaluatedDeclarationMember`, and `evaluateDependentDeclarationMember`). Replace `Either` + list-comprehension split with `partitionEithers`/local ADT.
  - `app/Evaluation/Scope/DependentDeclarations.hs`: owns `buildDeclarationScope`, `evaluateDeclarationScope*`, and `dependentDeclarationFamilyValueForBindings` (moved out of `Expression.hs` so `DatraHost`/`Module` do not depend on `Expression.hs`).
  - Clean up inconsistent `DependentDeclarationImplementation` predicates in `app/Evaluation/Scope.hs`.
- **Decompose `Evaluation/Function.hs` & `Evaluation/Function/Generics.hs`**:
  - Move `validateExistentialPackage` and `genericReservationTarget` (simplifying the 4-level `Left _ -> Right Nothing` cascade) from `Function.hs` into `Function/Generics.hs`.
  - Collapse the **3×** call-time re-evaluation of ordinary parameter annotations across `prepareWith` (`validateGenericArgumentsExcept`) and `evaluatePreparedBodyWith` (`validateGenericArgumentsExcept` + `prepareProtectedDomain`) into a single telescope walk in `Function/Generics.hs`; **authorize `target` via `authorizeProtectedValue domainActivation target` before calling `specifyValues`** (because `prepareProtectedDomain` evaluates annotations against existentially protected `^T` witnesses) while passing the protected `target` to `protectWithPoliciesOf domainActivation [target] value`.
  - Decompose `createFunctionWithEvaluatedTypes` into focused `EvalM` helpers, separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`, and replace the `O(n²)` duplicate parameter check with a `Set`-based check.
- **Local monad upgrades**:
  - `MaybeT (Either InterpretingError)` in `Evaluation/Inverse.hs` and `Evaluation/Scope/Lookup.hs` (`selectLexicalMember`, `selectFirstLayer`).
  - `StateT` + local `BlockSlot` ADT in `Evaluation/Expression/Block.hs` (`capturedBlockDeclarations`).
  - Replace bare `Bool` in `Projection.hs` (`sourceDeclarationProjections`).

---

## Phase 4 — Parser Bug Fixes, Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split, Outer Monads & Cleanup

### 4.1 Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:424–434`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Concatenation & reverse-specification parsing (`app/Parsing.hs:337–371`)**:
   - Delete `templateConcatenation` so `$a, $b, 3`, `$a, $b[0]`, and `$a, $b : Nat` flow through `rangeExpression` and right-associative `mapOperatorTable`.
   - Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse` for right-associative chaining.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:84–90`)**:
   - Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so identifiers starting with digits (e.g. `0abc`) are not split into `EllipsisNatural 0` + `abc`.
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs`)**:
   - Return `Right source` instead of `Right target` in `specifyExpressionBlock` (and share `specifyByDecision` with `DeclarationExpression.hs`).
5. **Canonical equality in `optionalAssignmentValue` (`src/DatraTypes/Evaluation/Value/Semantics.hs`)**:
   - Replace raw `sourceType == sourceMissing` with `canonicalResultsProveEqual sourceType sourceMissing`.
6. **Distinct child evaluation identities (`app/Evaluation/Expression.hs`, `Syntax.hs`, `Inverse.hs`)**:
   - Fix reused child-identity `0` sites: `interpretProtectedValues`/`interpretProtectedAtlasMap` indexed traversal, `Conditional`, `MapAccess` lazy prefix, `DependentArgument`, `withReferencedDeclarationBranch`, `Syntax.hs:80`, and `Inverse.hs:96`. (`checkedBinary` already uses `interpretAt 0`/`interpretAt 1`.)
7. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs`, `app/ModuleInputs.hs`, `app/cli/Main.hs`)**:
   - Replace lazy `readFile` inside `try` (`LibraryFiles.hs:28` and `cli/Main.hs:378`) with strict reading (`System.IO.readFile'`).
   - In `resolveModuleInput` (`ModuleInputs.hs:75–84`), check `resolveFileModule` before `bundledLibrary`, falling back to `bundledLibrary` **only** when the local path does not exist (`doesFileExist == False` / `isDoesNotExistError`), preserving permission errors (`chmod 000`) and missing-local-path diagnostics when no bundled library matches.
8. **CLI diagnostics & locale (`app/cli/Main.hs`)**:
   - Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` instead of `show`.
   - Wire `localeOption` into `GenerateAst` instead of hardcoding `English`.
9. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**:
   - `Romanian.hs`: translate `valueKind FunctionValueKind = "funcție"`.
   - `English.hs` & `Romanian.hs`: render `LookupRequiresString` using `valueKind kind` instead of raw `show kind`.

### 4.2 Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split, Outer Monads & Pure-Helper Relocation
- **Single parse+rewrite pipeline (`app/Interpreting/Rewrite.hs`)**:
  - Move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **`SyntaxRewriting/Stack/Machine.hs` & `Stack/Container.hs` cleanup**:
  - Split `Stack/Machine.hs` (885 LoC) into candidate search vs. container engine; remove the `UnadmittedSequenceDeclarations` side-channel, `askMode` hooks (4 sites), and `reverse frames`; eliminate quadratic `tieContainerSlots` / `buildCursors` in `Stack/Container.hs:154–256`.
  - Separate fallback rejection policy from declaration admission in `SyntaxRewriting/Admission.hs`.
- **Outer pipeline monads**:
  - `app/ModuleInputs.hs`: `ExceptT ModuleInputFailure IO` (`foldM`, eliminating O(n²) snoc `modules <> [loaded]`).
  - `app/LibraryFiles.hs`: `MaybeT IO`.
  - `app/Interpreting/Source.hs`: `ExceptT ParseFailure IO`.
  - `app/cli/Main.hs` (adding `transformers` to `exe:datra-haskell` in `datra-haskell.cabal`): factor `CommonOptions`, add `type CliM = ReaderT CliContext IO`, and extract `writeEvaluatedValue` shared by `Build`, `Evaluate`, and `InterpretAst`.
- **Pure-helper relocation**:
  - Move `liftMaybeResult`/`unconsList` out of `Expression.hs` to `Evaluation.Optional` (or a dedicated pure module) and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` out of `Declaration/Projection.hs` to their owning value module.

---

## Regression Tests (Ordinary Declarations, No `std.datra` Dependency Unless Testing `std.datra`)

- **Phase 1A**:
  - `datra-types-test` compiles and passes (`withAtlasMorphismImage` with `OwnedAtlasInsertion`).
  - `WholeCaptureExtent` rule (`NaturalLiteral`-style) skips non-matching root non-applications (`(...)`, `true`, `1 == 1`, `x`) without failing or triggering eager `observeSemantic`, while committed `ProperCaptureExtent` syntax rejections still report diagnostics.
  - `$"x_{0..5}" of $"x_{Nat}"` proves subfederation (and `$"x_{Nat}" of $"x_{0..5}"` refutes; `equalValues` agrees).
- **Phase 1B**:
  - `DomainWitness` returns exact `WitnessEmpty` / `WitnessSingleton` / `WitnessDistinct` / `WitnessOnly` / `WitnessUnknown` across `NeverForm`, literals, non-strict `EitherForm` unions, `Char`, `NaturalLiteral`, `EvaluatedStringTemplate`, `ConcatenatedMapForm`, and `CoalizationForm` (`Int`/`IntLimit`).
  - `checkUnrecoveredSlots` does **not** falsely certify a length $\ge 3$ family with `v0 == v1 /= v2` as a singleton (`UnrecoveredSingletons`); infinite template generic binder `^$"x_{Nat}"` succeeds; `$"abc_{Nat}" of NaturalLiteral` refutes cleanly.
  - `$up` renders as `"$up"` (not `"$(up)"`); `$"x_{$up}"` and `$"x_{$up | $down}"` agree (`"x_up"`); `ToString` and `TemplateNames` agree on `1 | 2`, `0 | Infinity`, `Nothing`, and `Char`; `IntLimit | "none"` renders without `TemporaryCanonicalPresentationUnavailable`; `Infinity`/`-Infinity` agree with the single presentation authority.
  - Optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`) covered over unified string/template pipelines.
- **Phase 2**:
  - Generic scoping without `domainGenericStaticNames`: dynamic and multi-branch/template generic binder names shadow outer generics in `Closure.hs`, `forwardGenericBoundReference`, and `FunctionArguments.hs`; private member in a multi-branch/template optional generic family is caught via `genericNameIsPrivate`; ordinary parameter names do not shadow outer captures in `domain`/`codomain` (e.g. `foo %(T : Any) := (T : T -> T) (do yield T)`); non-block `body` expressions in `(x : Nat -> Nat) (makeBlock x)` do not shadow `x` or `it`.
  - `^T` existential protection holds on dynamic/multi-branch parameter names, nested map parameters, and `EitherType` parameters; `inferGenericArgument` and `isSubfederation` propagate errors and `DecisionUndecidable` cleanly.
  - Lean closure without `ClosureSelf` or `selfRecursive`: self-recursive (direct, multi-branch, parameterized template, qualified `M.f`) and mutually recursive declarations preserve references intact, terminate without double-closing, and execute cleanly on closed-block replay; `let name := (person : Person -> Str) (do person.name)` remains valid; `Fun` `this` closure and `CallerProvider` inspection never `<<loop>>` or eagerly evaluate; ambient branch captures, local template block declarations, and `EitherType` domain parameters are captured/shadowed accurately; dynamic `Lookup`, bare/dynamic `_this`/`_it`, and dynamic `ScopedExpression` (`PreferentialImport` fallthrough / compound captures) degrade cleanly to `UnresolvedFunctionSource`.
  - `Inverse.hs`: capture slot named `"it"` takes precedence over contextual `it`; `_it` at `itDepth > 0` is recognized; `childScopeOpensProvider`, `BlockCapture` scoping, and `isBlockCaptureTarget` are respected; `decideCaptureReference` distinguishes capture-independent expressions from dynamic `Lookup`, bare/dynamic `_it`, and unqualified branch heads.
  - `Recursion.hs`: `lazyRecursivePrefix` works through `this`, zero-capture aliases, multi-branch heads, and `SyntaxBoundary`.
- **Phase 3**:
  - Self-referential and mutually recursive cyclic `let` chains (zero-capture and parameterized capture-independent RHS, including the `from`/`range` pattern) evaluate in linear rather than multiplicative work; cyclic errors report cleanly without `<<loop>>`.
  - Per-branch lazy `DeclarationNameEvidence` avoids forcing sibling branches on branch-selected calls, descriptor/ordinal projections, and closure resolution; admitted declarations close over completed scopes and `retainPreparedWrapper` never leaks stale pre-rewrite evidence.
  - Parameterized-declaration memoization gates on `decideCaptureReference == DecisionRefuted` (preserving memoization on capture-independent RHS while disabling it for capture-dependent `Lookup`, `_it`, or unqualified branch heads).
  - Collapsed generic telescope walk evaluates parameter annotations once per call while preserving `^T` existential protection (including `authorizeProtectedValue` before `specifyValues`).
- **Phase 4**:
  - `False := 0 | True := 1` parses as `(False := 0) | (True := 1)`.
  - Right-associative `$a, $b, 3`, `$a, $b[0]`, and chained `(a) <~ (b) <~ (c)` emitting `ReverseMapSpecification`.
  - Canonical parser preserves digit-prefixed identifiers (`0abc`) as identifiers rather than splitting `0` + `abc`.
  - `specifyExpressionBlock` preserves concrete source block; multi-operand forms (`interpretProtectedValues`, `Conditional`, `MapAccess`, `DependentArgument`, `Syntax.hs`, `Inverse.hs`) use distinct child identities.
  - Local module file resolution takes precedence over bundled library name while preserving permission errors (`chmod 000`) and missing-path diagnostics.
  - `LookupRequiresString` renders localized `valueKind` names; Romanian `FunctionValueKind` renders `"funcție"`; CLI `canonicalValueText` failures render localized diagnostics and `GenerateAst` honors `--locale`.

---

## Phased Execution Checklist

- [ ] **Phase 1A — Pre-Unification Test-Suite & P0 Soundness Unlocks**
  - Fix `test/DatraTypesTests.hs:1578–1594` (`OwnedAtlasInsertion`) to restore `datra-types-test`.
  - Separate `WholeCaptureExtent` `CaptureNotApplicable`/`CandidateSkipped` from committed `ProperCaptureExtent` `CaptureRejected`/`CandidateRejected` in `SyntaxRewriting/{Capture,Candidates,Stack/Machine,Admission}.hs`.
  - Add `StringTemplateAtlasMapFederation` handling in `Federation.decidePrimitiveSubfederation`.
  - Verify with `datra-types-test`, `datra-rewrite-stack-test`, and targeted `datra-interpreting-test` (`-f-liquid`).
- [ ] **Phase 1B — String, Identifier, Presentation & Witness Pipeline Unification (`src/DatraTypes/`)**
  - Add `DomainWitness` (`WitnessEmpty | WitnessSingleton | WitnessDistinct | WitnessOnly | WitnessUnknown`), fix false singleton certification in `ValueImage.checkUnrecoveredSlots`, unify all 3 witness producers, and make `naturalLiteralTypeValue` structural.
  - Fix `$up` rendering in `Presentation.hs:52–53`; unify `ToString` & `TemplateNames` codecs; fix `Numerical.integerLimitNameImage` on `EitherForm`; unify identifier-expression unwrapping; eliminate all 6 hardcoded `"Infinity"`/`"-Infinity"` sites and `"up"`/`"down"` literals.
  - Unify `StringImage` builder + `EitherForm` overlap distribution on polymorphic `StringInterpolation.Exact`, and delete dead `TemplateForm` across all modules.
  - Verify with targeted `-f-liquid` tests (`DatraTypesTests`, `ValInjectivityTests`, `ScopeTests`).
- [ ] **Phase 2 — Generics Scoping, `^T` Protection, Lean `ClosureContext`, `Inverse` & `Recursion`**
  - Delete `domainGenericStaticNames`, `domainParameterNames`, `staticDependentArgument`, `FunctionTypeIdentifier`; add hoisted `prepareGenericNameFamily` in `GenericNames.hs`; unify `EitherType`/`MapConcatenation` unwrapping; fix `Scoping.hs`, `FunctionType.hs`, `FunctionArguments.hs` (`genericNameIsPrivate`), and `Function/Generics.hs` (`^T` protection leaks on dynamic/nested/`EitherType` parameters + error/undecidability propagation).
  - Delete `ClosureSelf` and `selfRecursive :: Bool`; replace 10-field `Resolver` with `ClosureContext` (removing eager `evaluate` on `CallerProvider`); add non-forcing `ContextualLevel` (`Maybe DeclarationGroup`); fix branch schema scope (`scopedDependentDeclarationFamilyScope` + provisional seed), `envActive` self-seeding, ambient branch captures, local template shadowing, `EitherType` domains, and `UnresolvedFunctionSource` degradation.
  - Fix `Inverse.hs` (`slotByName` before `itName`, `_it` at `itDepth > 0`, `childScopeOpensProvider`, `BlockCapture`, `isBlockCaptureTarget`, `decideCaptureReference`), `Recursion.hs` (alias follower, `ContextualThis` occurrence, `SyntaxBoundary`), and `Identifier.hs` (`it` resolution).
  - Verify with targeted `-f-liquid` tests (`ClosureCollectorTests`, `ScopeTests`, `ValInjectivityTests`, `DatraInterpretingTests`).
- [ ] **Phase 3 — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits & Lazy Memoization (Issue 3)**
  - Introduce `EvalCapabilities`/`EvalEnv`/`EvalM`/`deferEval`/`captureEval` preserving all laziness and cyclic-knot invariants.
  - Upgrade `DeclarationNameEvidence` to per-branch lazy thunks; fix `buildDeclarationScope` stale provisional knots, `Module.retainPreparedWrapper` stale evidence, `scopedDependentDeclarationIsCanonicalValue`, and detached block replay; add `DeclarationEvaluationMemo` (strictly gated on `null resolving`, zero-capture + capture-independent parameterized RHS).
  - Split `Declaration/Canonical.hs` and `Declaration/Invoke.hs`; move scope/family installation out of `Expression.hs` into `Scope/DependentDeclarations.hs`; decompose `Function.hs`/`Function/Generics.hs` and collapse the 3× call-time generic telescope walk (authorizing `target` in `domainActivation`).
  - Apply local `MaybeT`/`StateT` upgrades in `Inverse.hs`, `Scope/Lookup.hs`, `Expression/Block.hs`.
  - Verify with targeted `-f-liquid` tests (stack + interpreter + perf check on cyclic `let` chain).
- [ ] **Phase 4 — Parser Fixes, Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split, Outer Monads & Cleanup**
  - Fix `Parsing.hs` (`assignmentEitherExpressionWith`, `templateConcatenation`, `reverseSpecificationAfter`), `CanonicalParsing.hs` (`0abc`), `ExpressionBlock.hs`, `Value/Semantics.hs`, remaining reused child-identity `0` sites, strict IO + local-over-bundled precedence, CLI diagnostics/`--locale`, and localization fixes.
  - Unify parse+rewrite pipeline (`Interpreting/Rewrite.hs`); split `Stack/Machine.hs` & fix quadratic `Stack/Container.hs`; separate fallback policy from admission in `SyntaxRewriting/Admission.hs`; apply `ExceptT`/`MaybeT`/`CliM` upgrades; relocate pure helpers (`liftMaybeResult`, projection helpers).
  - Run one full `cabal test all -f-liquid` final cleanup verification.
