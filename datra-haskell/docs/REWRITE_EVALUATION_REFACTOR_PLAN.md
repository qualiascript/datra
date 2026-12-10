# Rewrite Stack, Rule Admission, Evaluation, and Pipeline Refactoring Plan

This document specifies the design and phased implementation plan for the remaining refactoring and bug-fix phases (**Phases 1–4**) across `src/`, `app/`, and `test/`:

- **Phase 1**: Speculation rollback boundary (Issue 2), `SyntaxRewriting` stack & `StackM` refactor, `Exact.hs` unification, and `Scope/Frame.hs` admission preservation.
- **Phase 2**: `rule` admission Option A (Issue 1), `Scoping.hs` / `Closure.hs` soundness fixes, `Declaration`/`Scope`/`Syntax`/`Identifier` module splits, and shared disjointness/local-member helpers.
- **Phase 3**: Unified `EvalM`, typed `Traversable` scope protection, `Declaration`/`Function` splits & telescope collapse, local `MaybeT`/`StateT` upgrades, and per-scope lazy memoization (Issue 3).
- **Phase 4**: Parser/canonical-parser bug fixes & `Parsing/Common.hs`, unified parse/rewrite pipeline & `ExceptT`/`MaybeT`/`CliM`, `AST.hs` `OperatorExpression` removal, standalone value/diagnostic fixes, and dead-code cleanup.

---

## Scope & Confirmed Design Decisions

- **Speculation rollback boundary (Issue 2)**: Run both verified candidate block-capture admission and whole-frame declaration admission *outside* `tryTransaction` rollback so real admission errors propagate directly instead of rolling back valid cycle speculations into misleading `UnknownIdentifier` diagnostics.
- **Rule admission (Issue 1, Option A)**: Exclude `rule` declarations (`DeclarationRule`) from pairwise string-name disjointness (`requireDisjointAlternatives`) so syntax-category, optional-prefix, and non-stringifiable rules are admitted. Non-rule declarations retain pairwise disjointness for canonical presentation. Concrete string lookup skips non-stringifiable `rule` branches cleanly (without masking schema evaluation errors) and reports `OverlappingNames` on any concrete same-frame collision involving `rule`s.
- **Lazy per-scope memoization (Issue 3)**: Memoize **both** zero-capture closed source declarations and capture-independent RHS expressions of parameterized declarations (including closed `rule` declarations), strictly gated on `null resolving`, alongside per-branch lazy schema caching in `DeclarationNameEvidence`.
- **Retained for future hookup**: `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`. Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
- **Execution & verification**: Execute Phases 1–4 in sequence with focused `-f-liquid` tests after each phase, and one full `cabal test all -f-liquid` cleanup run at the end of Phase 4.

---

## Phase 1 — Speculation Rollback Boundary (Issue 2) & `SyntaxRewriting` Stack Refactor

### 1.1 Issue 2: Rollback Boundary & Block-Capture Admission
- **`verifyDeferredSlots`** (`app/SyntaxRewriting/Stack/Speculate.hs`):
  - Remove `admitBlockEffects` from `verifyDeferredSlots` and unexport `admitBlockEffects` from `app/SyntaxRewriting/Stack/Container.hs`.
  - Rewrite `verifyDeferredSlots` with `MaybeT StackM` + `traverse`, returning verified `[(Scope, SelectedCandidate)]` pairs and updated slots instead of a `Bool`.
  - Refresh `ReadyTree` `outcomeSelection` (replacing pre-verification `ExactSelection` with the verified `SelectedCandidate`) and `slotBindings` for verified `SlotDeferredCandidate` entries with empty `slotDeferredInnerFrames`, so stale selections carrying `SemanticPublicationBlocked` / `CaptureTargetDeferred` never leak past verification.
  - Because `finalizeContainer` never checks `slotDeferred`, require all deferred entries in `finalSlots` to verify before accepting partial progress (clearing verified entries; rolling back if any fail).
- **`trySpeculateContainer`** (`app/SyntaxRewriting/Stack/Speculate.hs`):
  - Return a typed `SpeculationOutcome` from inside `tryTransaction`:
    ```haskell
    data SpeculationOutcome
      = SpeculationPartial [ContainerSlot] [(Scope, SelectedCandidate)]
      | SpeculationComplete [ContainerSlot] [(Scope, SelectedCandidate)]
    ```
  - Run `speculateLoop` + `verifyDeferredSlots` inside `tryTransaction`.
  - Run **both** `admitCandidateBlockCaptures` on every verified `(rebasedEnv, verifiedSelected)` **and** `finalizePublishingContainer` (whole-frame admission) **outside** `tryTransaction`. In `MaybeT StackM`, `Right Nothing` rolls back to the next `asum` fallback while `Left err` aborts `settleBlocked` and propagates the real admission error directly.
- **Commit-time candidate block-capture admission** (`app/SyntaxRewriting/Stack/Machine.hs`, `Suspend.hs`, `Speculate.hs`):
  - Remove `stackAdmitCandidate` from `Machine.hs:213` (before `observeCandidateReturn`/`decidePreparedCandidate`) so refuted candidates never fatally abort on invalid block captures and woken candidates (`Suspend.hs` -> `ResumeDecide`) never bypass admission.
  - Rename `ResumeCommit` to `ResumeDeferredCommit` (skipping admission until post-`tryTransaction` verification).
  - On `CandidateAccepted`:
    - In `NormalMode`: run `admitCandidateBlockCaptures` immediately before `commitAcceptedCandidate`.
    - In `SpeculateContainerMode`: if the accepted candidate has any `UnadmittedDeclarations` block capture, record it for post-`tryTransaction` admission on the enclosing `FrameContainer` rather than admitting inside `tryTransaction` (preventing premature rollback against unsettled siblings and preventing `tryTransaction` from swallowing real admission errors).

### 1.2 Concrete `StackM` / `StackEnv` & Module Splits
- **Delete `RewriteStackOperations failure`** (18-field polymorphic dictionary at `Stack/Monad.hs:102-154`):
  ```haskell
  data StackEnv = StackEnv
    { envEvaluator  :: SyntaxEvaluator
    , envSourceSpan :: Maybe SourceSpan
    , envInitial    :: Scope
    , envMode       :: StackMode
    }

  newtype StackM a = StackM (ReaderT StackEnv (StateT Natural (Either SyntaxRewriteFailure)) a)
  ```
  Drop the `failure` type parameter across `StackM`, `StackEnv`, `SubtreeUnzipPolicy`, `runRewriteStack`, and all stack helpers; implement `freshOwner` via `state`; drop the 5–6 callback parameters from `Candidates.hs` (`advanceCaptureContinuation`, `evaluateCandidateCaptures`, `refreshSelectedCandidate`), passing `SyntaxEvaluator` directly.
- **Module splits (strict acyclic DAG)**:
  `Types -> Capture -> Observe / Admission -> Diagnostics -> Candidates -> Stack.Types -> Stack.Monad -> Stack.Container -> Stack.Suspend -> Stack.Machine -> Stack.Speculate -> Stack -> SyntaxRewriting`
  - `app/SyntaxRewriting/Capture.hs`: absorb `forwardsCapturePublications` (`SyntaxRewriting.hs:423-424`); compute `isDeclarationCaptureParameter` once per capture (`Capture.hs:44-45`).
  - `app/SyntaxRewriting/Observe.hs`: extract `candidateApplication`, `bindingsFromObservation`, `expectedHole`, `decideCandidate`, `observeSemantic`, `branchCapture`, `observeOutcome`, and `openFinalizedScopedSource`.
  - `app/SyntaxRewriting/Admission.hs`: extract `declarationEffectsForOutcome`, `modifierPresentations`, `admitCandidateBlockCaptures`, `admitRewrittenDeclarations` (accepting already-tied declarations directly to avoid redundant `publishedDeclarations` rescan), `blockedPublicationFor` (from `Stack/Monad.hs:257-268`), and blocked-publication fallback extraction (from `Stack/Container.hs:302-314`).
  - `app/SyntaxRewriting/Stack/Types.hs`: extract CEK/zipper & suspended-node ADTs from `Stack/Monad.hs:274-445`.
  - `app/SyntaxRewriting/Stack/Monad.hs`: thin `StackEnv`/`StackM` runners and combinators (~80 lines).
  - `app/SyntaxRewriting.hs`: thin public entrypoints (`rewriteStandaloneSyntax`, `rewriteResourceSyntaxLocated`, `runRewriteExpression`, `syntaxRejectionFailure`, `finalizeOrdinary`).

### 1.3 Unified Abstractions, Monadic Upgrades & Type Tightening
- **`src/DatraTypes/StringInterpolation/Exact.hs`**:
  - Share top-level `captureBoundaries` between `matchesExactSkeleton` and `matchExactSegments`, fixing the trailing-capture bug (`captureBoundaries [] text = [length text]`, currently `[0 .. length text]` at line 79).
  - Replace duplicated `stripLiteral` with `Data.List.stripPrefix`.
  - Short-circuit `if null selected then pure [] else ...` in `attempt` (line 68) to avoid evaluating `match remaining suffix` on empty selections.
- **Sequence splicing (`Stack/Machine.hs`)**:
  - Extract `trySpliceIntoSequenceContainer :: [CandidateRejection] -> Maybe ContainerSlotKind -> [Expression] -> [ParentFrame] -> Maybe (ContainerFrame, [ParentFrame])`, replacing 3 duplicated splices (`285-294`, `390-399`, `494-509`) and fixing dropped rejections in `enterLineSplit` (both splice and non-splice branches, `L370, L390-399`) and `enterUngroupedSequence` (`L494-509`).
- **Eliminate duplicated helpers & redundant work**:
  - `publishedDeclarationEffects` & `outcomePublishedDeclarations` in `SyntaxRewriting/Types.hs` (5× `DeclarationPublished` extraction across `SyntaxRewriting.hs`, `Candidates.hs`, `Container.hs`, `Machine.hs`).
  - `observeOutcome` in `SyntaxRewriting/Observe.hs` (3× `RewriteOutcome` observation extraction).
  - `candidateRejectionDetails` smart constructor in `SyntaxRewriting/Types.hs` (2× 9-field record construction).
  - `flattenSequenceExpression` in `Stack/Container.hs` (2× `finalizedSequenceExpressions` / `finalizeOrdinaryShape.sequenceMembers`).
  - `singleDeclarationScope` shared by `Stack/Machine.hs:724` and `Stack/Speculate.hs:182`; compute `slotPendingProvider` once per slot in `Speculate.hs:184, 190`.
  - Unify `trySpeculateSubtree` (`Speculate.hs:109-132`) with `unzipSuspendedSubtree` (`Suspend.hs:174-204`) via `policyMatchContainer`, and unify `rebaseThroughFrames` (`Speculate.hs:258-266`) with `rebaseSingleFrame` (`Suspend.hs:145-170`) via `rebaseParentFrame`.
  - In `processContainerWakes` (`Machine.hs:693-712`), compute `containerSlotCursorsSplit` / `tieFrameDeclarations` once before scanning `cfPendingWakes` instead of per wake.
  - Fix `installBlockPublications.stripLayer` (`app/Evaluation/Scope/Frame.hs:128-134`) to return unaffected local layers untouched (preserving `AdmittedDeclarations` and name/canonical evidence) and filter `(ScopedDependentDeclaration, DeclarationNameEvidence)` pairs if an `AdmittedDeclarations` layer is stripped.
- **Local monads & type tightening**:
  - `decideCandidate` (`Observe.hs`): `traverse checkCapture captures` in `Either CandidateRejectionDetails [CaptureCheck]` (`data CaptureCheck = CaptureProved | CapturePending`).
  - `Candidates.hs:refreshCaptures`: `StateT (Any, CandidateContinuation) Maybe` + `traverse`.
  - `Speculate.hs` & `Suspend.hs`: `MaybeT` + `guard` + `traverse`.
  - Tighten `CandidateHeld (NonEmpty MissingDeclaration) CandidateRejectionDetails` (`Types.hs:124`), eliminating the unreachable `Nothing` arm in `Machine.hs:231-235`.
  - Collapse identical `cfOuterScope`/`cfBaseScope` on `ContainerFrame` into a single `cfScope :: Scope` and drop the duplicate `Scope` argument from `resumeContainerFrame` and `trySpeculateContainer`.
  - Delete dead `[CandidateRejection]` on `evalExpr` (`Machine.hs:129`), `ResumeEval` (`Stack/Monad.hs:434`), and `ProviderFrame` (`Stack/Monad.hs:386`).
  - Delete dead `Bool` on `ResumeFallbackPhrase` (`Stack/Monad.hs:445`, always `False`); replace `allowHoldPhrase :: Bool` in `continueAfterCandidates` (`Machine.hs:359`) with a named ADT.
  - Replace boolean-blind `LocalFrameWake DeclarationOccurrence !Bool !Bool` (`WakeVisibility = WakeAfterPublisher | WakeWholeFrame`, `WakeScanScope = ScanAllSlots | ScanRightSlots`) and `SequenceSlot !Bool` (`SequenceEntryGrouping = UngroupedEntry | GroupedEntry`).
  - Drop unused `ContainerKind` parameter on `containerSlotScope` (`Container.hs:174-186`).
  - Delete dead `completedCaptureRejections` (`Types.hs:217`), `slotGetsOccurrence` (`Stack/Monad.hs:367-368`), dead `AtlasMap`/`MapSequence` arms in `rebuildRewriteChildren` (`Container.hs:380-381`), and unused internal exports across `Diagnostics.hs`, `Stack/Container.hs`, and `Stack/Suspend.hs`.

---

## Phase 2 — `rule` Admission (Issue 1), `Scoping.hs` Soundness Fixes & `Declaration`/`Scope` Split

### 2.1 Issue 1: `rule` Admission Option A & Concrete Lookup
- **`DeclarationAdmissionKind`** (`app/Evaluation/Declaration/Admission.hs`):
  - Carry `data DeclarationAdmissionKind = OrdinaryDeclarationAdmission | RuleDeclarationAdmission` inside `DeclarationNameAlternatives` so **both** admitted frames (`admitDeclarationNames`) and unchecked lookups (`selectDeclarationName` / `prepareDeclarationNameImage`, used by closed-block replay and pre-admission scopes) handle `rule`s uniformly.
  - In `admitDeclarationNames`: attach lazy `DeclarationNameEvidence` to every declaration in the frame (preserving shared `declarationPreparedBranches` for projections), but run pairwise `requireDisjointAlternatives` only across `OrdinaryDeclarationAdmission` declarations. Non-rules retain canonical-presentation disjointness; `rule` declarations capturing syntax categories (`Datra.Expr`, `Datra.DeclarationExpression`), optional prefixes (`if %Bool then ... (else ...)?`), or non-stringifiable value types (`%Bool or %Bool`) are admitted.
- **`selectAdmittedDeclarationName`** (`app/Evaluation/Declaration/Admission.hs`):
  - Force `preparedNameBranch` **first** so genuine schema evaluation failures always propagate, then demand `prepareTemplateNameImage` on the branch's template. For `RuleDeclarationAdmission` branches, treat `Left AmbiguousStringTemplate` and `Left (TemporaryCanonicalPresentationUnavailable _)` from `prepareTemplateNameImage` as `Right Nothing` (non-matching for concrete lookup) instead of failing.
- **`selectDeclarationMemberInGroup`** (`app/Evaluation/Scope/Lookup.hs:174-192`):
  - Under Option A, `AdmittedDeclarations` only guarantees disjointness among non-`rule` declarations. Short-circuit on the first admitted match **only** when `Just _ <- admitted`, `not (scopedDependentDeclarationIsRule declaration)`, **and** `not (any (scopedDependentDeclarationIsRule . fst) remaining)`. Otherwise inspect remaining group members so concrete same-frame `rule`/`rule`, `rule`/non-`rule`, and non-`rule`/`rule` collisions all report `OverlappingNames`.

### 2.2 `Scoping.hs` & `Closure.hs` Soundness Fixes
- **Fix `domain`/`codomain` over-shadowing** (`src/DatraLanguage/Scoping.hs:187-202` & `app/Evaluation/Closure.hs:161-166`):
  - At runtime (`Function.hs:79-89, 213-219`), only generic binders (`domainGenericStaticNames domain`) are in scope while evaluating later domain annotations and `codomain`, never ordinary parameter names. Change `sigScope` / `writtenScope` to bind `domainGenericStaticNames domain` (fixing cases like `foo %(T : Any) := (T : T -> T) (begin yield T)` where `T` in `: T` and `-> T` refers to outer `T`).
- **Fix `FunctionApplication (domain -> codomain) body` over-shadowing** (`src/DatraLanguage/Scoping.hs:185-196` & `app/Evaluation/Closure.hs`):
  - At runtime (`Expression.hs:378`), `body` is evaluated in the **enclosing scope** (only inline block-capture applications like `Datra.begin` delay their block captures into the function body). Currently `Scoping.hs:189-191` shadows `domainNames` + `ContextualIt` for *every* non-`IdentifierReference` `body`, breaking `(x : Nat -> Nat) (makeBlock x)` and `(Nat -> Nat) (f it)` in both `Closure.hs` and `Inverse.hs:exprReferencesCaptures`.
  - Fix `traverseScopedExpressionChildren` so `FunctionApplication (domain -> codomain) body` passes `emptyChildScope` to `body` (no speculative shadowing on arbitrary call expressions), and let `Closure.hs` introduce function-body parameter/generic/`ContextualIt` bindings **only** inside `BlockCapture` arguments of a `DeclarationBranchApplication` body (which `classifyBranchCaptures` already identifies).
- **Fix `Closure/Resolver.hs:76-83` branch schema scope**:
  - Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (instead of `scopedDependentDeclarationScope` without provisional seeding), and reuse cached branch schemas once Issue 3 lands.

### 2.3 Clean Module Splits & Shared Helpers
- **Extract `app/Evaluation/Declaration/Admission.hs`** (leaf module under `Evaluation/Declaration/`):
  - Owns `DeclarationAdmissionKind`, name-image preparation, Option A `admitDeclarationNames`, `admitDeclarationNameAlternatives`, `selectAdmittedDeclarationName`, `prepareDeclarationNameImage`, and pairwise disjointness.
  - Placing `admitDeclarationNames` here keeps `SyntaxRewriting/Admission.hs` decoupled from `Declaration/{Canonical,Invoke,Projection}` and preserves the strict acyclic DAG (`Scope/Frame.hs` continues owning `installBlockPublications` and `publishedDeclarations`).
- **Extract `app/Evaluation/Syntax.hs`** & move `SyntaxEvaluator` to `app/DatraTypes/Evaluation.hs`:
  - Separates rewrite-time type-observation policy (`syntaxEvaluator`, `syntaxExpressionType`, `comparisonType`, `invokeSelectedSyntax`) out of `app/Evaluation/Expression.hs:110-161`.
- **Move `interpretDependentArgumentName` & `interpretDependentArgumentNameFamily`** from `app/Evaluation/Expression.hs:504-529` to `app/Evaluation/Identifier.hs`:
  - Replace boolean-blind `identifierNameRuleEvidence :: Expression -> Maybe (Expression, Bool)` (`Identifier.hs:16`) with `data IdentifierNameRule = StaticIdentifierNameRule Expression | DependentIdentifierNameRule Expression`.
- **Shared helpers**:
  - `checkDistinctPairs` & `requireDisjointNameOverlap` (shared by `Evaluation/Declaration/Admission.hs` and `Evaluation/Function/Generics.hs:98-130`).
  - `scopeLocalDeclarationMembers` (shared by `Evaluation/Scope.hs:146-150` and `Evaluation/Scope/Frame.hs:143-147`).

---

## Phase 3 — Unified `EvalM`, Typed Protection, `Declaration`/`Function` Splits & Lazy Memoization (Issue 3)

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
2. **Self-referential `Fun` / `ContextualThis`** (`Expression.hs:350-354`, `Scope/Contextual.hs`): Tie the recursive `Either` knot directly with `runReaderT`; never use `MonadFix` on `EvalM` (`Either`'s `MonadFix` is strict and blackholes).
3. **Lazy `Either` thunks** (`DeclarationNameAlternative`, `DeclarationNameEvidence`, `withDeclarationProvisionalSeed`, `FunctionApplication` argument thunk, `signatureStaticCodomain`): Always construct with `deferEval`.
4. **`src/DatraTypes` library closures** (`makeCheckedLazyMapValue`, `NamedMapProjection`, `EvaluatedFunction.functionPrepare`/`functionInvoke`, `withFunctionInverse`, `dependentArgumentTemplateTypeValue`): Cross into `Either InterpretingError` via `captureEval`, overriding call-time `evalIdentity` and `ScopeActivation` in `functionInvoke` and keeping `evalResolving` discipline explicit (empty `[]` for function body execution, defining-time `resolving` preserved where required).
5. **Two-phase `SelectMember`** (`Evaluation/Scope/Lookup.hs`): Keep `EvalM (Maybe (Either InterpretingError NamedMember))` so membership checks never force declaration bodies.
6. **Owner clearing**: `capEvalExpression` clears `evalOwner = Nothing`; `Expression.hs` uses an explicit local `evalPreservingOwner` helper only for the 5 transparent wrapper forms (`SyntaxBoundary`, `UnresolvedApplication`, `ReverseMapSpecification`, `EitherType`, `OptionalType`).

### 3.2 Issue 3: Per-Branch Lazy `DeclarationNameEvidence` & `DeclarationEvaluationMemo`
- **Per-branch lazy `DeclarationNameEvidence`** (`src/DatraTypes/Evaluation/Value.hs:1138-1142`):
  - Store `[Either InterpretingError PreparedDependentDeclaration]` (per-branch lazy thunks) with `declarationPreparedBranches = sequence`.
  - Reuse cached per-branch schemas in `prepareSelectedDeclarationBranch`, `Evaluation/Declaration/Projection.hs:63-102` (`sourceDeclarationProjections`, `declarationDescriptorProjection`, avoiding forcing sibling branches during descriptor/ordinal indexing), and `Evaluation/Closure/Resolver.hs:76-83`.
- **`DeclarationEvaluationMemo` on `ScopedDependentDeclaration`** (`src/DatraTypes/Evaluation/Value.hs:1241-1245`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `buildDeclarationScope` (`provisional` and `finalizedScoped`) and `tieFrameDeclarations`, and reset in `retainPreparedWrapper` (`app/Evaluation/Module.hs:66-81`).
  - Strictly gated on `null resolving` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `null resolving`.
    - Parameterized source declarations (`not (null captures)`): memoize pre-application `implementationValue` when `null resolving` and `not (exprReferencesCaptures ...)` holds.
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.
- **Complete `exprReferencesCaptures`** (`app/Evaluation/Inverse.hs:384-404`):
  - Catch `Lookup _` (dynamic scope inspection can observe captures/`it`).
  - Catch unqualified `DeclarationBranchExpression` and `DeclarationBranchApplication` heads (whose `declarationReferenceHead` is not visited by `traverseExpressionChildren`).
  - Catch both `contextualSurfaceName ContextualIt` and `contextualPrivateName ContextualIt` (`contextualRoleNames ContextualIt`) at `itDepth == 0`.

### 3.3 Typed `Traversable` Protection, Module Splits & Deduplications
- **Typed `Traversable` protection** (`app/Evaluation/Scope/Protection.hs:51-104`):
  - Generalize `runProtectedOperation` and `runProtectedOperationWithContract` to `Traversable t => ... -> t InterpretedValue -> (t InterpretedValue -> ...) -> ...` with `runProtected1` (`Identity`), `runProtected2` (`Pair`), and `NonEmpty` for `Expression/StringTemplate.hs`.
  - Eliminates all **17** unreachable `_ -> Right neverValue` / `_ -> Right (neverValue, Nothing)` fallback branches across `Expression.hs` (10), `Expression/Protected.hs` (3), `Declaration.hs`, `Expression/StringTemplate.hs`, `Function.hs`, and `Identifier.hs`.
  - Replace `binaryComparison` (`Expression.hs:579-591`) by delegating to `checkedBinary`; replace manual `nonEmptyToList` (`Scope/Protection.hs:155, 169-170`) with `NonEmpty.toList`.
- **Break `Evaluation/Declaration.hs` (920 lines) into focused modules**:
  - `app/Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment (`buildDeclarationCanonicalEvidence` unifying `attachDeclarationCanonicalEvidence` & `requireDeclarationCanonicalEvidence`, plus shared `DeclarationCanonicalWitness` wrapper deduplicating `Declaration.hs:536-540` and `ValueImage.hs:159`).
  - `app/Evaluation/Declaration/Invoke.hs`: structural syntax capture, runtime branch invocation, family function construction, unified provisional seeding (`withDeclarationProvisionalSeed` + `seedCallableValue`), `evaluateDeclarationTarget` (unifying 6 provisional-seeded schema-evaluation sites and fixing missing provisional seeding in `Projection.hs:137-142`), `materializeDeclarationBranch` (unifying `Declaration.hs:671-686` and `Projection.hs:144-166`), and unified evaluated-payload + slot-witness application (eliminating 3× duplication across `evaluateCanonicalWitnessPayload`, `selectEvaluatedDeclarationMember`, and `evaluateDependentDeclarationMember`). Replace `Either` + list-comprehension split (`Declaration.hs:593-604`) with `partitionEithers`/local ADT.
  - `app/Evaluation/Scope/DependentDeclarations.hs`: owns `buildDeclarationScope`, `evaluateDeclarationScope*`, and `dependentDeclarationFamilyValueForBindings` (sits strictly above `Declaration/*`, deleting `evaluateDeclarationScopeWithoutContextualThis`).
- **Decompose `Evaluation/Function.hs` (471 lines) & `Evaluation/Function/Generics.hs` (494 lines)**:
  - Move `validateExistentialPackage` and `genericReservationTarget` (simplifying the 4-level `Left _ -> Right Nothing` cascade at `Function.hs:314-328`) from `Function.hs` into `Function/Generics.hs`.
  - Collapse back-to-back `validateGenericArgumentsExcept` + `prepareProtectedDomain` (`Function.hs:206-212`) into a single telescope walk in `Function/Generics.hs` so ordinary parameter annotations are evaluated once per call; **authorize `target` in `domainActivation` before calling `specifyValues`** (because `prepareProtectedDomain` evaluates annotations against existentially protected `^T` witnesses) while retaining `protectWithPoliciesOf domainActivation [target] value`.
  - Make `keepSuccessful` and `isSubfederation` (`Generics.hs:250-262`) pure instead of needlessly monadic in `Either`.
  - Decompose `createFunctionWithEvaluatedTypes` (217 lines) into focused `EvalM` helpers, separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`, and replace the `O(n²)` duplicate parameter check (`Function.hs:161-166`) with a `Set`-based check.
- **Local monad & cleanup upgrades**:
  - `MaybeT (Either InterpretingError)` in `Evaluation/Inverse.hs:246-374` (flattening 10+ `Nothing -> Right Nothing` staircases) and `Evaluation/Scope/Lookup.hs:120-170` (`selectLexicalMember`, `selectFirstLayer`).
  - `StateT` + local `BlockSlot` ADT in `Evaluation/Expression/Block.hs:100-139` (`capturedBlockDeclarations`).
  - Replace bare `Bool` in `Projection.hs:64` (`sourceDeclarationProjections`), delete redundant `genericDomainToBodyHandoff` (`Scope/GenericProtection.hs:36-40`), replace `valueAt` (`Expression/Lookup.hs:83-85`) with `genericDrop`, and prune unused external exports (`Projection.hs:sourceDeclarationProjections`, `Block.hs:replayClosedBlockScope`, `Scope.hs:resolveDeclarationBranchReference`/`scopedIdentifierMatchingBranches`/`extendOpenedDependentDeclarations`, `Contextual.hs:contextualLayerRole`/`isContextualLayer`, `Function.hs` `PreparedFunctionSignature` field accessors).

---

## Phase 4 — Parsing, Pipeline, CLI Monads, Standalone Bug Fixes & Dead Code

### 4.1 Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:497-508`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Concatenation & reverse-specification parsing (`app/Parsing.hs:398, 405-418, 430-439`)**:
   - Delete `templateConcatenation` so `$a, $b, 3`, `$a, $b[0]`, and `$a, $b : Nat` flow through `rangeExpression` and right-associative `mapOperatorTable`.
   - Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse` for right-associative chaining.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:106-112`)**:
   - Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so identifiers starting with digits (e.g. `0abc`) are not split into `EllipsisNatural 0` + `abc`.
   - Align `astFunctionType` (`160-164`) to use `astOperatorToken` like other operators; replace `Maybe ()` in `astDependentArgument` (`195-214`) with two focused helpers; inline single-caller `astUnaryForm` (`268-274`).
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs:22-23`)**:
   - Return `Right source` instead of `Right target` in `specifyExpressionBlock` (and share `specifyByDecision` with `DeclarationExpression.hs:33-42`).
5. **Canonical equality in `optionalAssignmentValue` (`src/DatraTypes/Evaluation/Value/Semantics.hs:415`)**:
   - Replace raw `sourceType == sourceMissing` with `canonicalResultsProveEqual sourceType sourceMissing` (and drop unused `_typeAnnotation` parameter at `402-407`).
6. **Distinct child evaluation identities (`app/Evaluation/Expression.hs`)**:
   - Fix `checkedBinary` (`562-565`) to evaluate with `interpretAt 0` / `interpretAt 1`.
   - Audit and fix remaining reused child-identity `0` sites (`interpretProtectedValues`/`interpretProtectedAtlasMap` `572-578` indexed traversal, `Conditional` `305, 310`, `MapAccess` lazy prefix `450, 452`, `DependentArgument` `473, 516`).
7. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs:27`, `app/ModuleInputs.hs:75-111`, `app/cli/Main.hs:378`)**:
   - Replace lazy `readFile` inside `try` (and `Main.hs:readInput`) with strict reading (`System.IO.readFile'`).
   - In `resolveModuleInput`, check `resolveFileModule` before `bundledLibrary`, falling back to `bundledLibrary` **only** when the local path does not exist (`doesFileExist == False` / `isDoesNotExistError`), preserving permission errors (`chmod 000`) and missing-local-path diagnostics when no bundled library matches.
8. **CLI diagnostics & locale (`app/cli/Main.hs:42, 133-144, 274-305`)**:
   - Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` instead of `show`.
   - Wire `localeOption` into `GenerateAst` instead of hardcoding `English`.
9. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**:
   - `Romanian.hs:488`: translate `valueKind FunctionValueKind = "funcție"`.
   - `English.hs:384-387` & `Romanian.hs:385-388`: render `LookupRequiresString` using `valueKind kind` instead of raw `show kind`.

### 4.2 Shared Parsing, Pipeline, CLI & Pure-Helper Cleanups
- **`app/Parsing/Common.hs`**: extract shared `spanned`/`located`, `bareIdentifierToken`, and `ensureDatraExtension` (shared by `Parsing.hs`, `CanonicalParsing.hs`, `LibraryFiles.hs`, and `ModuleInputs.hs`).
- **`app/Parsing.hs` simplification**: remove dead constructor imports/arms (`MapExpansion`, `MapSequence`, `FunctionApplication`), duplicate alternatives (`572`, `606`), redundant wrappers (`bareIdentifier`, `stringExpression`, `privateDependentName`, `logicalLineBreak`, `arrowExpressionWithLayer`'s unused layer arg, `maybeThenExpressionFrom` constant tuple, single-caller `operand` threading, manual `applicationArguments` recursion -> `many`, `isJust <$> optional`), and cache `symbolicSyntaxLiteral` in a CAF `Set`.
- **Single parse+rewrite pipeline**: move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **Outer pipeline monads**:
  - `app/ModuleInputs.hs`: `ExceptT ModuleInputFailure IO` (`foldM`, eliminating O(n²) snoc `modules <> [loaded]`).
  - `app/LibraryFiles.hs`: `MaybeT IO`.
  - `app/Interpreting/Source.hs`: `ExceptT ParseFailure IO`.
  - `app/Runtime.hs`: shared `runLocatedInScope` for `evaluateLocatedInScope`/`executeLocatedInScope`.
  - `app/DatraHost.hs`: collapse `evaluated` (`73-81`) into `canonicalMember`.
  - `app/cli/Main.hs` (adding `transformers` to `exe:datra-haskell` in `datra-haskell.cabal`): factor `CommonOptions`, add `type CliM = ReaderT CliContext IO`, and extract `writeEvaluatedValue` shared by `Build`, `Evaluate`, and `InterpretAst`.
- **Pure-helper relocation**: move `liftMaybeResult`/`unconsList` out of `Expression.hs` to `Evaluation.Optional` (or a dedicated pure module) and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` out of `Declaration/Projection.hs` to their owning value module.

### 4.3 `AST.hs` Simplification & Remaining Dead Code
- **Delete 55-constructor `OperatorExpression` shadow ADT + `toOperatorExpression`/`lower`** (`src/DatraLanguage/AST.hs:532-599, 655-775`): replace with a direct `lowerExpression :: Expression -> Expression` consumed by `Pretty.hs`, `AST/Source.hs` (preserving `renderSourceExpression` without `normalizeExpression`), and `test/DatraParsingTests.hs:2730`.
- **Fix misattached/stale Haddock comments in `src/DatraLanguage/AST.hs`**: orphaned `WithExpression` doc attached to `MapAccess` (`299-301`), stale `function-body declaration` note on `traverseRewriteChildren` (`782-783`), and duplicate `-- |` headers on `DeclarationModifier` (`87-91`).
- **Delete remaining zero-caller & vestigial symbols**:
  - `SymbolLiteral` (`IdentifierExpression.hs`, `AST.hs`), `StringTypeSymbol` (`AST/Reserved.hs`, `AST/Reserved/Bootstrap.hs`), `GenericBoundMismatch` (`Diagnostics/Application.hs`, locales), `EvaluatedAsciiStringMember` (`Evaluation/Value.hs:462`), `MissingNativeArgument` (`Evaluation/Error.hs:85`, locales), `RedundantAssignment` (`Evaluation/Error.hs:162`, locales — verify/remove stale test at `test/DatraInterpretingTests.hs:4691-4694`), `applicationSpine` (`Application.hs:66-67`), vestigial `isCanonical :: Bool` in `DependentArgumentTypeSemantics` (`Value/Semantics.hs:150`, `Evaluation/Identifier.hs`), unused exports (`AST.hs:traverseDependentDeclaration`, `English.hs:englishOrdinal`/`englishRangeDescription`, `Romanian.hs:romanianOrdinal`, `StringParsing.hs:interpolationToken`), and empty directory `app/DatraHost/`.

---

## New Regression Tests (Ordinary Declarations, No `std.datra` Dependency)

- **Phase 1**:
  - Speculative container failing whole-frame admission **or** verified block-capture admission propagates the real admission error (e.g. duplicate non-rule names, invalid schema) instead of rolling back to `UnknownIdentifier`.
  - Non-deferred sibling candidate accepted during `SpeculateContainerMode` with an `UnadmittedDeclarations` block capture admits safely after settlement rather than rolling back or swallowing errors.
  - Dropped rejections preserved across `enterLineSplit` (both splice and non-splice branches) and `enterUngroupedSequence`.
  - `verifyDeferredSlots` refreshes `ReadyTree` `outcomeSelection`/`slotBindings` and never leaves unverified `slotDeferred` entries on partial progress.
  - Candidate block-capture admission does not abort on refuted candidates and is enforced on wake.
  - `Exact.hs` trailing-capture decoding only evaluates the full-length boundary and short-circuits empty matches.
  - `installBlockPublications` preserves `AdmittedDeclarations` on unaffected outer local layers.
- **Phase 2**:
  - Syntax-category (`Datra.Expr`), optional-prefix (`if ... (else ...)?`), and non-stringifiable (`%Bool or %Bool`) `rule` declarations admitted alongside non-rules; overlapping non-rules still rejected with `OverlappingNames` / canonical presentation disjointness.
  - Concrete same-frame collisions (`rule`/`rule`, `rule`/non-`rule`, non-`rule`/`rule`) report `OverlappingNames`.
  - Concrete string lookup matching a `rule`'s literal skeleton skips non-stringifiable `rule` branches cleanly (in both admitted and unchecked scopes) while still propagating genuine schema evaluation errors.
  - `Scoping.hs` / `Closure.hs` / `Inverse.hs`: ordinary parameter names do not shadow outer captures in `domain`/`codomain` (e.g. `foo %(T : Any) := (T : T -> T) (begin yield T)`), and arbitrary non-block `body` expressions in `(x : Nat -> Nat) (makeBlock x)` do not shadow `x` or `it`.
  - Coverage across optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
- **Phase 3**:
  - Self-referential and mutually-recursive cyclic `let` chain (zero-capture and parameterized capture-independent RHS, including the `from`/`range` pattern) evaluates in linear rather than multiplicative work (eliminating the ~2.45s slow stack test).
  - Cyclic error reports cleanly without `<<loop>>`.
  - Per-branch lazy `DeclarationNameEvidence` avoids forcing sibling branches on branch-selected calls, descriptor/ordinal projections, and closure resolution.
  - `exprReferencesCaptures` catches `contextualPrivateName ContextualIt`, `Lookup`, and unqualified `DeclarationBranchExpression`/`DeclarationBranchApplication` heads.
  - Collapsed generic telescope walk preserves `^T` existential protection on ordinary parameter annotations.
- **Phase 4**:
  - `False := 0 | True := 1` parses as `(False := 0) | (True := 1)`.
  - Right-associative `$a, $b, 3`, `$a, $b[0]`, and chained `(a) <~ (b) <~ (c)` emitting `ReverseMapSpecification`.
  - Canonical parser preserves digit-prefixed identifiers (`0abc`) as identifiers rather than splitting `0` + `abc`.
  - `specifyExpressionBlock` preserves concrete source block; `checkedBinary` and multi-operand forms use distinct child identities.
  - Local module file resolution takes precedence over bundled library name while preserving permission errors (`chmod 000`) and missing-path diagnostics.
  - `LookupRequiresString` renders localized `valueKind` names; Romanian `FunctionValueKind` renders `"funcție"`; CLI `canonicalValueText` failures render localized diagnostics and `GenerateAst` honors `--locale`.

---

## Phased Execution Checklist

- [ ] **Phase 1 — Issue 2 (Speculation Rollback) & `SyntaxRewriting` Stack Refactor**
  - Replace `RewriteStackOperations` with `StackM`/`StackEnv`; split `SyntaxRewriting/Observe.hs`, `SyntaxRewriting/Admission.hs`, and `SyntaxRewriting/Stack/Types.hs`; move `forwardsCapturePublications` to `Capture.hs`.
  - Fix rollback boundary (both verified block-capture admission and `finalizePublishingContainer` outside `tryTransaction`), `SpeculateContainerMode` sibling block-capture admission, `verifyDeferredSlots` `ReadyTree` refresh & partial-progress verification, commit-time `admitCandidateBlockCaptures`, `trySpliceIntoSequenceContainer` rejection preservation (including `enterLineSplit` non-splice), `Exact.hs` shared `captureBoundaries`/`stripPrefix` + short-circuit, `Frame.hs:stripLayer` `AdmittedDeclarations` preservation, `admitBlockEffects` tied declarations, and `processContainerWakes` deduplication.
  - Tighten types (`CandidateHeld NonEmpty`, `cfScope`, `WakeVisibility`/`WakeScanScope`, `SequenceEntryGrouping`, drop dead `[CandidateRejection]`/`Bool`/`ContainerKind` fields), unify `unzipSuspendedSubtree`/`trySpeculateSubtree` & `rebaseParentFrame`, upgrade local monads (`MaybeT`/`StateT`/`Either`), and delete dead fields/exports.
  - Add Phase 1 regression tests; verify: `cabal test datra-rewrite-stack-test -f-liquid`.

- [ ] **Phase 2 — Issue 1 (`rule` Admission Option A), `Scoping.hs` Fixes & `Declaration`/`Scope` Split**
  - Extract `Evaluation/Declaration/Admission.hs` (`DeclarationAdmissionKind`, Option A `admitDeclarationNames`, error-preserving `selectAdmittedDeclarationName`), `Evaluation/Syntax.hs` (`syntaxEvaluator`, `syntaxExpressionType`, `invokeSelectedSyntax`; `SyntaxEvaluator` in `DatraTypes/Evaluation.hs`), and move `interpretDependentArgumentName*` to `Evaluation/Identifier.hs` (with typed `IdentifierNameRule`).
  - Update `Scope/Lookup.hs:selectDeclarationMemberInGroup` short-circuit guard for `rule` collisions; share `checkDistinctPairs`/`requireDisjointNameOverlap` and `scopeLocalDeclarationMembers`.
  - Fix `Scoping.hs` & `Closure.hs` (`domain`/`codomain` generic-only scoping and non-block `FunctionApplication` body scoping) and `Closure/Resolver.hs` (`FamilyScope` + provisional seeding).
  - Add Phase 2 regression tests (covering optional names, optional values, `~>`/`<~`, `of`); verify: `cabal test datra-rewrite-stack-test -f-liquid` and targeted `datra-interpreting-test` (`-f-liquid`).

- [ ] **Phase 3 — `EvalM`, Typed Protection, `Declaration`/`Function` Splits & Issue 3 Memoization**
  - Introduce `EvalM` / `EvalEnv` / `EvalCapabilities` (`deferEval`, `captureEval`, `evalPreservingOwner`) in `DatraTypes/Evaluation.hs`; delete `DeclarationInterpreter`, `ScopedInterpreter`, `DeclarationScopeInstaller`, and `evaluateDeclarationScopeWithoutContextualThis`.
  - Generalize `Scope/Protection.hs` to `Traversable` (`runProtected1`, `runProtected2`, `NonEmpty`), removing all 17 `_ -> Right neverValue` fallbacks and folding `binaryComparison` into `checkedBinary`.
  - Split `Evaluation/Declaration/Canonical.hs` and `Evaluation/Declaration/Invoke.hs`; move `evaluateDeclarationScope*`/`dependentDeclarationFamilyValueForBindings` to `Evaluation/Scope/DependentDeclarations.hs`; move `validateExistentialPackage`/`genericReservationTarget` to `Function/Generics.hs`, collapse generic telescope walk (with `domainActivation` authorization), and decompose `Function.hs`.
  - Upgrade `Inverse.hs` & `Scope/Lookup.hs` to `MaybeT`, `Expression/Block.hs` to `StateT` + `BlockSlot`; prune unused exports and `genericDomainToBodyHandoff`.
  - Implement Issue 3: per-branch lazy `DeclarationNameEvidence` (reused by `Invoke`, `Projection`, `Resolver`), `null resolving`-gated `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (reset in `retainPreparedWrapper`), and complete `exprReferencesCaptures` (`Lookup`, unqualified branch heads, `contextualPrivateName ContextualIt`).
  - Add Phase 3 regression tests; verify: `cabal test datra-rewrite-stack-test -f-liquid` (confirming cyclic `from`/`range` runtime drops from ~2.45s), `datra-interpreting-test`, and `libs/std.datra` loading cleanly.

- [ ] **Phase 4 — Parsing, Pipeline, CLI Monads, Standalone Bug Fixes & Dead Code**
  - Extract `app/Parsing/Common.hs` and shared `parseAndRewriteDatraSourceInScope`; fix `assignmentEitherExpressionWith`, `templateConcatenation`, `reverseSpecificationAfter`, and `CanonicalParsing.hs` digit-prefixed identifier lexing; simplify `Parsing.hs`, `CanonicalParsing.hs`, `Runtime.hs`, `DatraHost.hs`; upgrade `ModuleInputs.hs`/`LibraryFiles.hs`/`Interpreting/Source.hs` to `ExceptT`/`MaybeT` and `cli/Main.hs` to `CliM` + `CommonOptions` + `writeEvaluatedValue`.
  - Apply remaining standalone fixes: `specifyExpressionBlock` (`specifyByDecision`), `optionalAssignmentValue` `canonicalResultsProveEqual`, `checkedBinary` & multi-operand child identities, strict `readFile'`, local-over-bundled module precedence, CLI `canonicalValueText` diagnostics & `GenerateAst` `--locale`, and `Romanian.hs`/`English.hs` locale fixes.
  - Move `liftMaybeResult`/`unconsList` and `appendProjections`/`emptyProjection` to their owning value modules; replace `OperatorExpression` shadow ADT + `lower` in `AST.hs` with direct `lowerExpression`; fix misattached/stale Haddock comments; delete remaining dead constructors/symbols/exports and empty `app/DatraHost/`.
  - Add Phase 4 regression tests; run final cleanup check once: `cabal test all -f-liquid`.
