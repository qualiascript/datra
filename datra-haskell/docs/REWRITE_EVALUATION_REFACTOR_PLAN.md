# Rewrite Stack, Rule Admission, Evaluation, and Pipeline Refactoring Plan

This document specifies the design and phased implementation plan for the remaining refactoring and bug-fix phases (**Phases 1–4**) across `src/`, `app/`, and `test/`:

- **Phase 1**: Speculation rollback boundary (Issue 2), `SyntaxRewriting` stack & `StackM` refactor, `Exact.hs` unification & trailing-capture fix, and `Scope/Frame.hs` admission preservation.
- **Phase 2**: `rule` admission Option A (Issue 1), `GenericNameFamily`-based scoping (removing `domainGenericStaticNames`), occurrence-based self-recursion & dynamic contextual/path closure refactor, and `Declaration`/`Scope`/`Syntax`/`Identifier` module splits.
- **Phase 3**: Unified `EvalM`, `Declaration`/`Function` splits & telescope collapse, local `MaybeT`/`StateT` upgrades, and per-scope lazy memoization (Issue 3).
- **Phase 4**: Parser/canonical-parser bug fixes, unified parse/rewrite pipeline & `ExceptT`/`MaybeT`/`CliM`, and standalone value/diagnostic/IO fixes.

---

## Scope & Confirmed Design Decisions

- **Speculation rollback boundary (Issue 2)**: Run both verified candidate block-capture admission and whole-frame declaration admission *outside* `tryTransaction` rollback so real admission errors propagate directly instead of rolling back valid cycle speculations into misleading `UnknownIdentifier` diagnostics.
- **Rule admission & temporary presentation boundary (Issue 1, Option A)**: Exclude `rule` declarations (`DeclarationRule`) from pairwise string-name disjointness (`requireDisjointAlternatives`) so syntax-category, optional-prefix, and non-stringifiable rules are admitted. Non-rule declarations retain pairwise disjointness for canonical presentation. Concrete string lookup keeps `selectAdmittedDeclarationName` strict: non-matching keys are refuted in O(1) by `nameAlternativeSkeleton` without forcing schemas, while concrete lookups whose key actually matches a `rule`'s skeleton propagate lack of string representation as an explicit temporary boundary (`TemporaryCanonicalPresentationUnavailable` / `AmbiguousStringTemplate`) rather than silently treating the rule as absent. Concrete same-frame collisions involving `rule`s report `OverlappingNames`.
- **Self-recursion, contextual resolution & dynamic paths**: Do not rewrite self-recursive calls to `_this 0` (alpha-equality between distinct self-recursive definitions like `f` vs `g` is not a required invariant). Identify self-recursive and mutually recursive declarations uniformly by `DeclarationOccurrence` across single-name, multi-branch, dynamic-head, parameterized-template, and qualified-path forms. Represent self-recursion (and capture-reference analysis) with the three-valued `Decision` (`DecisionProved` / `DecisionRefuted` / `DecisionUndecidable`) combined via `decideAny`: provably safe dynamic `Lookup`s, dynamic `ScopedExpression` providers, and dynamic contextual accessors (`_this k`/`_it k`) whose string image, target family, or depth domain is proved disjoint from the owning declaration (or where the owner is out of scope / shadowed) yield `DecisionRefuted` and do not trigger self-recursion marking; proved unshadowed matches yield `DecisionProved`; only genuinely unprovable/unrefutable dynamic cases yield `DecisionUndecidable`. Never match contextual roles (`this`/`it`/`_this`/`_it`) by raw surface spelling alone.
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
  - `app/SyntaxRewriting/Capture.hs`: absorb `forwardsCapturePublications` (`SyntaxRewriting.hs:423-424`).
  - `app/SyntaxRewriting/Observe.hs`: extract `candidateApplication`, `bindingsFromObservation`, `expectedHole`, `decideCandidate`, `observeSemantic`, `branchCapture`, `observeOutcome`, and `openFinalizedScopedSource`.
  - `app/SyntaxRewriting/Admission.hs`: extract `declarationEffectsForOutcome`, `modifierPresentations`, `admitCandidateBlockCaptures`, `admitRewrittenDeclarations` (accepting already-tied declarations directly to avoid redundant `publishedDeclarations` rescan), `blockedPublicationFor` (from `Stack/Monad.hs:257-268`), and blocked-publication fallback extraction (from `Stack/Container.hs:302-314`).
  - `app/SyntaxRewriting/Stack/Types.hs`: extract CEK/zipper & suspended-node ADTs from `Stack/Monad.hs:274-445`.
  - `app/SyntaxRewriting/Stack/Monad.hs`: thin `StackEnv`/`StackM` runners and combinators (~80 lines).
  - `app/SyntaxRewriting.hs`: thin public entrypoints (`rewriteStandaloneSyntax`, `rewriteResourceSyntaxLocated`, `runRewriteExpression`, `syntaxRejectionFailure`, `finalizeOrdinary`).

### 1.3 Structural Fixes, Monadic Upgrades & Type Tightening
- **`src/DatraTypes/StringInterpolation/Exact.hs`**:
  - Share top-level `captureBoundaries` between `matchesExactSkeleton` and `matchExactSegments`, fixing the trailing-capture bug (`captureBoundaries [] text = [length text]`, currently `[0 .. length text]` at line 79).
  - Replace duplicated `stripLiteral` with `Data.List.stripPrefix`.
  - Short-circuit `if null selected then pure [] else ...` in `attempt` (line 68) to avoid evaluating `match remaining suffix` on empty selections.
- **Sequence splicing (`Stack/Machine.hs`)**:
  - Extract `trySpliceIntoSequenceContainer :: [CandidateRejection] -> Maybe ContainerSlotKind -> [Expression] -> [ParentFrame] -> Maybe (ContainerFrame, [ParentFrame])`, replacing 3 duplicated splices (`285-294`, `390-399`, `494-509`) and fixing dropped rejections in `enterLineSplit` (both splice and non-splice branches, `L370, L390-399`) and `enterUngroupedSequence` (`L494-509`).
- **Structural unification & admission preservation**:
  - `observeOutcome` in `SyntaxRewriting/Observe.hs` (3× `RewriteOutcome` observation extraction).
  - Unify `trySpeculateSubtree` (`Speculate.hs:109-132`) with `unzipSuspendedSubtree` (`Suspend.hs:174-204`) via `policyMatchContainer`, and unify `rebaseThroughFrames` (`Speculate.hs:258-266`) with `rebaseSingleFrame` (`Suspend.hs:145-170`) via `rebaseParentFrame`.
  - In `processContainerWakes` (`Machine.hs:693-712`), compute `containerSlotCursorsSplit` / `tieFrameDeclarations` once before scanning `cfPendingWakes` instead of per wake.
  - Fix `installBlockPublications.stripLayer` (`app/Evaluation/Scope/Frame.hs:128-134`) to return unaffected local layers untouched (preserving `AdmittedDeclarations` and name/canonical evidence) and filter `(ScopedDependentDeclaration, DeclarationNameEvidence)` pairs if an `AdmittedDeclarations` layer is stripped.
- **Local monads & semantic ADTs**:
  - `decideCandidate` (`Observe.hs`): `traverse checkCapture captures` in `Either CandidateRejectionDetails [CaptureCheck]` (`data CaptureCheck = CaptureProved | CapturePending`).
  - `Candidates.hs:refreshCaptures`: `StateT (Any, CandidateContinuation) Maybe` + `traverse`.
  - `Speculate.hs` & `Suspend.hs`: `MaybeT` + `guard` + `traverse`.
  - Tighten `CandidateHeld (NonEmpty MissingDeclaration) CandidateRejectionDetails` (`Types.hs:124`), eliminating the unreachable `Nothing` arm in `Machine.hs:231-235`.
  - Replace `allowHoldPhrase :: Bool` in `continueAfterCandidates` (`Machine.hs:359`) with a named ADT, and replace boolean-blind `LocalFrameWake DeclarationOccurrence !Bool !Bool` (`WakeVisibility = WakeAfterPublisher | WakeWholeFrame`, `WakeScanScope = ScanAllSlots | ScanRightSlots`) and `SequenceSlot !Bool` (`SequenceEntryGrouping = UngroupedEntry | GroupedEntry`).

---

## Phase 2 — `rule` Admission (Issue 1), Generic/Self-Recursion/Contextual Scoping & `Declaration`/`Scope` Split

### 2.1 Issue 1: `rule` Admission Option A & Temporary Stringification Boundary
- **`DeclarationAdmissionKind`** (`app/Evaluation/Declaration/Admission.hs`):
  - Carry `data DeclarationAdmissionKind = OrdinaryDeclarationAdmission | RuleDeclarationAdmission` inside `DeclarationNameAlternatives` so **both** admitted frames (`admitDeclarationNames`) and unchecked lookups (`selectDeclarationName` / `prepareDeclarationNameImage`, used by closed-block replay and pre-admission scopes) handle `rule`s uniformly.
  - In `admitDeclarationNames`: attach lazy `DeclarationNameEvidence` to every declaration in the frame (preserving shared `declarationPreparedBranches` for projections), but run pairwise `requireDisjointAlternatives` only across `OrdinaryDeclarationAdmission` declarations. Non-rules retain canonical-presentation disjointness; `rule` declarations capturing syntax categories (`Datra.Expr`, `Datra.DeclarationExpression`), optional prefixes (`if %Bool then ... (else ...)?`), or non-stringifiable value types (`%Bool or %Bool`) are admitted.
- **`selectAdmittedDeclarationName` & temporary presentation boundary** (`app/Evaluation/Declaration/Admission.hs`, `src/DatraTypes/Evaluation/TemplateNames.hs`):
  - Keep `selectAdmittedDeclarationName` **strict** — do **not** skip `AmbiguousStringTemplate` or `TemporaryCanonicalPresentationUnavailable` into `Right Nothing`.
  - When a concrete lookup key does not match a `rule`'s literal skeleton (e.g. looking up `"from"`, `"Nat"`, `"List"` alongside `rule %Bool or %Bool` or `rule fun %(Datra.Expr)`), `selectStringImageMember (nameAlternativeSkeleton alternative) key == DecisionRefuted` skips the rule in O(1) without forcing `preparedNameBranch` or `preparedNameImage`.
  - When a concrete lookup key **does** match a `rule`'s skeleton (e.g. string lookup of `"fun 1"` or `"a of b"`), `preparedNameBranch` and `preparedNameImage` are demanded, and any lack of string representation propagates explicitly as the temporary migration boundary (`TemporaryCanonicalPresentationUnavailable` / `AmbiguousStringTemplate`) rather than silently treating the matching rule as absent (which would conflate unavailable evidence with refutation and risk outer-scope shadow bypass).
- **`selectDeclarationMemberInGroup`** (`app/Evaluation/Scope/Lookup.hs:174-192`):
  - Under Option A, `AdmittedDeclarations` only guarantees disjointness among non-`rule` declarations. Short-circuit on the first admitted match **only** when `Just _ <- admitted`, `not (scopedDependentDeclarationIsRule declaration)`, **and** `not (any (scopedDependentDeclarationIsRule . fst) remaining)`. Otherwise inspect remaining group members so concrete same-frame `rule`/`rule`, `rule`/non-`rule`, and non-`rule`/`rule` collisions report `OverlappingNames` (or surface the temporary boundary when a matching rule lacks string representation).

### 2.2 Generic Scoping, Occurrence-Based Self-Recursion & Dynamic Contextual/Path Handling
- **Remove stale `domainGenericStaticNames` (use `GenericNameFamily` / `GenericArgument` instead)**:
  - Generic binder names (`genericArgumentName :: IdentifierExpression Expression`) are arbitrary evaluated `IdentifierExpression`s producing a `GenericNameFamily` (multi-branch unions, dynamic expressions, templates), not just static `SimpleIdentifierString`s. Delete `domainGenericStaticNames` from `src/DatraLanguage/Scoping.hs` (and delete `domainParameterNames` if no valid caller remains).
  - **`app/Evaluation/Closure.hs:153-167` (`closeFunctionSignature`)**: Already receives `genericNames :: [GenericNameFamily]` and `evaluatedParams :: [String]`. Close each generic binder's `genericArgumentName` in the enclosing scope and its `genericArgumentBound` with only *earlier* `GenericNameBound`s (matching runtime telescope order); close ordinary domain annotations and `codomain` with all `GenericNameBound`s from `genericNames` (never ordinary parameter names); close the body with `GenericNameBound`s + `evaluatedParams` + `ContextualIt`.
  - **`src/DatraTypes/FunctionType.hs:145-177` (`forwardGenericBoundReference`) & `app/Evaluation/Function/Generics.hs:87-94`**: Accept a nested-generic binder predicate backed in `Generics.hs` by evaluating nested `genericBinders domain` into `GenericNameFamily`s via `evaluate` (respecting telescope order on nested `genericArgumentName`/`genericArgumentBound`) rather than `domainGenericStaticNames`.
  - **`src/DatraTypes/Evaluation/FunctionArguments.hs:92-105` (`genericReferences`)**: Use the `evaluate` parameter already in scope in `compileParametersWithGenerics` (or a shared nested-generic name-family helper) to check shadowing of outer `GenericBinder GenericNameFamily`s inside nested `FunctionTypeExpression`s.
  - **`src/DatraLanguage/Scoping.hs:185-202` (`traverseScopedExpressionChildren`)**:
    - Never bind ordinary parameter names in `FunctionTypeExpression` `domain` or `codomain` (runtime only binds generics there).
    - Pass `emptyChildScope` to `body` in `FunctionApplication (domain -> codomain) body` (runtime evaluates `body` in the enclosing scope; only `BlockCapture` arguments of a `DeclarationBranchApplication` enter the function body scope, which `Closure.hs` introduces via `classifyBranchCaptures`).
    - For nested `FunctionTypeExpression`s in `Closure.hs`, close `genericArgumentName` in the enclosing scope and resolve nested generic binders via `envResolver` rather than relying on static-only names.
- **Occurrence-based, three-valued self-recursion (`Decision ()`) without `_this 0` rewriting**:
  - Derive `Ord` on `Decision` (`src/DatraTypes/Evaluation/Specification/Decision.hs`), replace the boolean `selfRecursive :: Bool` on `ClosedBlockFunctionSource` (`src/DatraTypes/FunctionSource.hs`) with `Decision ()` (also stored on `UnresolvedFunctionSource (Decision ()) Expression` and exposed uniformly via `functionSourceSelfRecursion :: FunctionSource -> Decision ()`), and replace `closureSelfReferenced :: Bool` in `ClosureState` with `closureSelfRecursion :: Decision ()` (initialized to `DecisionRefuted` and combined across subexpressions via `decideAny`, so `DecisionProved ()` > `DecisionUndecidable` > `DecisionRefuted`).
  - Delete `ClosureSelf` rewriting (never rewrite self-recursive calls to `contextualAccess ContextualThis` / `_this 0`, which denotes the block's `NamedMap` rather than the enclosing function and corrupts qualified paths like `M.f`, multi-branch/template heads, and nested blocks/mutual peers). Treat self-recursive and mutually recursive declarations uniformly by `DeclarationOccurrence` through `ClosingCapture` in `Closure.hs`: preserve every reference as written (single-name `f`, multi-branch `"f" | "g"`, dynamic-head, parameterized template `f %Nat`, qualified `M.f`, or `DeclarationBranchApplication`), retain the owning declaration in `closureCollected`, and terminate cycles cleanly by `DeclarationOccurrence`.
  - Replace the 0-capture-only `declarationSelf :: Maybe DeclarationOccurrence` (`app/Evaluation/Expression.hs:474-478`, `app/DatraTypes/Closure.hs`) with `SelfClosureTarget` carrying the owning declaration's `DeclarationOccurrence` together with its `DeclarationNameAlternatives` (skeleton + lazy `StringImage`s) and visibility, covering both 0-capture and parameterized declarations. When a reference resolves directly or transitively to `selfOcc`, record `DecisionProved ()` in `closureSelfRecursion`.
- **Three-valued decisions for dynamic `Lookup`, dynamic paths, non-static local declarations & contextual resolution**:
  - **Dynamic `Lookup` (`app/Evaluation/Closure.hs`)**:
    - Derive a static `StringImage` upper bound for the lookup query without forcing unrelated schemas: singleton image for `AsciiStringLiteral`, `skeletonImage` (refined with typed/evaluated capture domains) for `StringTemplate`, `evaluatedStringNameImage` for typed parameters/bindings where `valueProducesStrings` holds (and immediate `DecisionRefuted` when the operand's type is proved non-string, since runtime `Lookup` rejects non-strings), structural concatenation for `MapConcatenation`, branch-wise `decideAny` for `EitherType`/`Conditional`, and known static codomain images for `FunctionApplication`.
    - Decide self-recursion against `SelfClosureTarget` using `decideStringImageOverlap` / `selectStringImageMember` skeleton-first (refining to `preparedNameImage` only when skeletons overlap, and accounting for nearer local shadowing in `envBound`):
      - **`DecisionRefuted`**: `selfOcc` is not in scope (e.g. non-`let` declaration or every name in `selfOcc`'s image is shadowed by nearer locals), or `decideStringImageOverlap` refutes every alternative of `selfOcc` (e.g. `?"other"`, `?"item_$n"` with `n : Nat` against `f`, `?k` with `k : ("a" | "b")` against `f`, or a provably non-string operand). Provably safe dynamic lookups **never** trigger self-recursion marking.
      - **`DecisionProved ()`**: overlap yields a concrete unshadowed witness string reaching `selfOcc` (e.g. `?"f"`, `?k` with `k : ("f" | "other")`, or `?s` with `s : Str` against finite unshadowed `"f"`).
      - **`DecisionUndecidable`**: overlap can neither be proved nor refuted statically (e.g. compatible open images like `?"op $n"` vs `op %Int`, an opaque `Any`-typed query `?(compute x)`, or a query matching a non-stringifiable `rule`'s skeleton).
    - **Closure completeness**: when the query's `StringImage` has finite keys (`finiteStringImageKeys == Just keys`), resolve every key through `envResolver` so the closure collects all reachable dependencies and remains a self-contained `ClosedBlockFunctionSource`; when the query's `StringImage` is open/unbounded, mark `closureRequiresLiveScope = True` (producing `UnresolvedFunctionSource selfDecision expr`) while preserving the exact `Decision ()` self-recursion marking.
  - **Dynamic paths (`ScopedExpression` in `app/Evaluation/Closure.hs`)**: Do not capture outer-scope bindings for a member accessed through an opened provider (`(getMod ()).f`, `(if c then M1 else M2).f`, `M@body`); preserve qualified path structure. Decide self-recursion via `Decision`: `DecisionRefuted` when the provider is proved incapable of exposing `selfOcc` (e.g. closed/non-dependent value or known family without `selfOcc`) or the static member selector is proved disjoint from `selfOcc`; `DecisionProved ()` when statically resolved to `selfOcc`; `DecisionUndecidable` (and `closureRequiresLiveScope = True`) otherwise.
  - **Non-static local block declarations (`Closure.hs:279`, `closeBlockItems`)**: Do not rely solely on `declarationStaticNames decl` to identify local block declarations; resolve local block occurrences (including template heads like ``let `f %(_i : Nat)` := ...`` and dynamic heads) against the block's own declaration occurrences so local template/dynamic calls are never misclassified as external captures.
  - **Dynamic contextual accessors & spelling-independent contextual resolution**:
    - In `Closure.hs` (`L185, 399-400`): resolve surface `this`/`it` through the contextual declaration layer rather than raw `name `elem` contextualRoleNames role`. Static `_this d`/`_it d` with `d < contextualDepth role depths` (and dynamic `_this k`/`_it k` whose depth domain is proved `< contextualDepth role depths`) yield `DecisionRefuted` for outer self-recursion and do not require the live scope; bare `_this`/`_it` and dynamic `_this k`/`_it k` not proved `< contextualDepth role depths` set `closureRequiresLiveScope = True` (and record `DecisionUndecidable` for `_this` when `selfOcc` lives in an enclosing `ContextualThis` frame).
    - In `Evaluation/Inverse.hs` (`decideCaptureReference` / `exprReferencesCaptures`): use the same three-valued `Decision` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures) so provably safe `Lookup` queries (whose `StringImage` is proved disjoint from the active capture/`it` slot names) yield `DecisionRefuted` and preserve capture-independence, while overlapping/opaque `Lookup`, bare `_it`, dynamic `_it k`, and unqualified `DeclarationBranchExpression`/`DeclarationBranchApplication` heads yield `DecisionProved ()` or `DecisionUndecidable`.
    - In `Evaluation/Identifier.hs` (`identifierNameRuleEvidence`): resolve contextual `it` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.
    - In `Evaluation/Expression/Recursion.hs` (`lazyRecursivePrefix`): unfold only on proved self-recursion, use `isContextualDeclarationReference findDeclaration ContextualThis captured` on the `Fun value` arm inside `IdentifierReference` (`L55-56`), and follow zero-capture aliases by `DeclarationOccurrence` in `isSelf` (`L50-53`) so multi-branch heads (`let ("xs" | "ys") := 1 ; ys`) and user aliases (`def self := this`) work uniformly.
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
    - Parameterized source declarations (`not (null captures)`): memoize pre-application `implementationValue` when `null resolving` and `decideCaptureReference ... == DecisionRefuted` holds (reusing Phase 2.2's three-valued `Decision ()` analysis in `app/Evaluation/Inverse.hs`, so provably disjoint or non-string `Lookup`s preserve memoization while overlapping/opaque `Lookup`, unqualified `DeclarationBranchExpression`/`DeclarationBranchApplication` heads, `contextualRoleNames ContextualIt` at `itDepth == 0`, bare `_it`, and unbounded dynamic `_it k` yield `DecisionProved ()` or `DecisionUndecidable` and disable memoization).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

### 3.3 Module Splits, Telescope Collapse & Local Monads
- **Break `Evaluation/Declaration.hs` (920 lines) into focused modules**:
  - `app/Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment (`buildDeclarationCanonicalEvidence` unifying `attachDeclarationCanonicalEvidence` & `requireDeclarationCanonicalEvidence`, plus shared `DeclarationCanonicalWitness` wrapper deduplicating `Declaration.hs:536-540` and `ValueImage.hs:159`).
  - `app/Evaluation/Declaration/Invoke.hs`: structural syntax capture, runtime branch invocation, family function construction, unified provisional seeding (`withDeclarationProvisionalSeed` + `seedCallableValue`), `evaluateDeclarationTarget` (unifying 6 provisional-seeded schema-evaluation sites and fixing missing provisional seeding in `Projection.hs:137-142`), `materializeDeclarationBranch` (unifying `Declaration.hs:671-686` and `Projection.hs:144-166`), and unified evaluated-payload + slot-witness application (eliminating 3× duplication across `evaluateCanonicalWitnessPayload`, `selectEvaluatedDeclarationMember`, and `evaluateDependentDeclarationMember`). Replace `Either` + list-comprehension split (`Declaration.hs:593-604`) with `partitionEithers`/local ADT.
  - `app/Evaluation/Scope/DependentDeclarations.hs`: owns `buildDeclarationScope`, `evaluateDeclarationScope*`, and `dependentDeclarationFamilyValueForBindings` (sits strictly above `Declaration/*`).
- **Decompose `Evaluation/Function.hs` (471 lines) & `Evaluation/Function/Generics.hs` (494 lines)**:
  - Move `validateExistentialPackage` and `genericReservationTarget` (simplifying the 4-level `Left _ -> Right Nothing` cascade at `Function.hs:314-328`) from `Function.hs` into `Function/Generics.hs`.
  - Collapse back-to-back `validateGenericArgumentsExcept` + `prepareProtectedDomain` (`Function.hs:206-212`) into a single telescope walk in `Function/Generics.hs` so ordinary parameter annotations are evaluated once per call; **authorize `target` in `domainActivation` before calling `specifyValues`** (because `prepareProtectedDomain` evaluates annotations against existentially protected `^T` witnesses) while retaining `protectWithPoliciesOf domainActivation [target] value`.
  - Decompose `createFunctionWithEvaluatedTypes` (217 lines) into focused `EvalM` helpers, separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`, and replace the `O(n²)` duplicate parameter check (`Function.hs:161-166`) with a `Set`-based check.
- **Local monad upgrades**:
  - `MaybeT (Either InterpretingError)` in `Evaluation/Inverse.hs:246-374` (flattening 10+ `Nothing -> Right Nothing` staircases) and `Evaluation/Scope/Lookup.hs:120-170` (`selectLexicalMember`, `selectFirstLayer`).
  - `StateT` + local `BlockSlot` ADT in `Evaluation/Expression/Block.hs:100-139` (`capturedBlockDeclarations`).
  - Replace bare `Bool` in `Projection.hs:64` (`sourceDeclarationProjections`).

---

## Phase 4 — Parser Bug Fixes, Pipeline/CLI Monads & Standalone Semantic Fixes

### 4.1 Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:497-508`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Concatenation & reverse-specification parsing (`app/Parsing.hs:398, 405-418, 430-439`)**:
   - Delete `templateConcatenation` so `$a, $b, 3`, `$a, $b[0]`, and `$a, $b : Nat` flow through `rangeExpression` and right-associative `mapOperatorTable`.
   - Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse` for right-associative chaining.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:106-112`)**:
   - Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so identifiers starting with digits (e.g. `0abc`) are not split into `EllipsisNatural 0` + `abc`.
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs:22-23`)**:
   - Return `Right source` instead of `Right target` in `specifyExpressionBlock` (and share `specifyByDecision` with `DeclarationExpression.hs:33-42`).
5. **Canonical equality in `optionalAssignmentValue` (`src/DatraTypes/Evaluation/Value/Semantics.hs:415`)**:
   - Replace raw `sourceType == sourceMissing` with `canonicalResultsProveEqual sourceType sourceMissing`.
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

### 4.2 Unified Parse/Rewrite Pipeline, Outer Monads & Pure-Helper Relocation
- **Single parse+rewrite pipeline**: move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **Outer pipeline monads**:
  - `app/ModuleInputs.hs`: `ExceptT ModuleInputFailure IO` (`foldM`, eliminating O(n²) snoc `modules <> [loaded]`).
  - `app/LibraryFiles.hs`: `MaybeT IO`.
  - `app/Interpreting/Source.hs`: `ExceptT ParseFailure IO`.
  - `app/cli/Main.hs` (adding `transformers` to `exe:datra-haskell` in `datra-haskell.cabal`): factor `CommonOptions`, add `type CliM = ReaderT CliContext IO`, and extract `writeEvaluatedValue` shared by `Build`, `Evaluate`, and `InterpretAst`.
- **Pure-helper relocation**: move `liftMaybeResult`/`unconsList` out of `Expression.hs` to `Evaluation.Optional` (or a dedicated pure module) and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` out of `Declaration/Projection.hs` to their owning value module.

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
  - Concrete string lookup of an unrelated key skips non-matching `rule`s via `nameAlternativeSkeleton` without forcing schemas; a concrete lookup whose key matches a non-stringifiable `rule`'s skeleton propagates the explicit temporary boundary (`TemporaryCanonicalPresentationUnavailable` / `AmbiguousStringTemplate`) rather than silently reporting `UnknownIdentifier` or falling through to an outer scope.
  - Generic scoping without `domainGenericStaticNames`: dynamic and multi-branch/template generic binder names shadow outer generics properly in `Closure.hs`, `forwardGenericBoundReference`, and `FunctionArguments.hs`; ordinary parameter names do not shadow outer captures in `domain`/`codomain` (e.g. `foo %(T : Any) := (T : T -> T) (begin yield T)`); arbitrary non-block `body` expressions in `(x : Nat -> Nat) (makeBlock x)` do not shadow `x` or `it`.
  - Occurrence-based three-valued self-recursion (`Decision ()`) & dynamic paths/contextuals:
    - `DecisionProved ()`: direct, multi-branch (`"f" | "g"`), parameterized template (`f %Nat`), qualified (`M.f`), mutual recursion, and proved-overlapping dynamic `Lookup`s (`?"f"`, `?k` with `k : ("f" | "other")`) record `DecisionProved ()`, retain references intact, and execute cleanly on closed-block replay.
    - `DecisionRefuted`: provably safe dynamic `Lookup`s (`?"other"`, `?"item_$n"` with `n : Nat` against `f`, `?k` with `k : ("a" | "b")`, non-string operands, non-`let` declarations, or shadowed `selfOcc`), provably safe dynamic `ScopedExpression` providers, and bounded local `_this k`/`_it k` yield `DecisionRefuted`, never trigger self-recursion marking, and keep finite safe lookups self-contained (`ClosedBlockFunctionSource`).
    - `DecisionUndecidable`: opaque `?(compute x)`, compatible open images (`?"op $n"` vs `op %Int`), lookups matching a non-stringifiable `rule` skeleton, bare `_this`/`_it`, unbounded `_this k`/`_it k`, and unresolved dynamic `ScopedExpression` providers yield `DecisionUndecidable` and `UnresolvedFunctionSource` without falsely closing or equating distinct ambient scopes.
    - Local template/dynamic block declarations are not captured externally; `lazyRecursivePrefix` unfolds only on proved self-recursion and works through `this` and aliases inside named `Fun` declarations and multi-branch heads; `decideCaptureReference` yields `DecisionRefuted` for provably disjoint `Lookup`s while returning `DecisionProved ()` / `DecisionUndecidable` for overlapping/opaque `Lookup`, `contextualPrivateName ContextualIt`, bare `_it`, dynamic `_it k`, and unqualified branch heads.
  - Coverage across optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
- **Phase 3**:
  - Self-referential and mutually-recursive cyclic `let` chain (zero-capture and parameterized capture-independent RHS, including the `from`/`range` pattern) evaluates in linear rather than multiplicative work (eliminating the ~2.45s slow stack test).
  - Cyclic error reports cleanly without `<<loop>>`.
  - Per-branch lazy `DeclarationNameEvidence` avoids forcing sibling branches on branch-selected calls, descriptor/ordinal projections, and closure resolution.
  - Parameterized-declaration memoization gates on `decideCaptureReference == DecisionRefuted` (preserving memoization on provably disjoint `Lookup`s while disabling it for overlapping/opaque `Lookup`, `contextualPrivateName ContextualIt`, bare `_it`, dynamic `_it k`, and unqualified `DeclarationBranchExpression`/`DeclarationBranchApplication` heads).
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
  - Fix rollback boundary (both verified block-capture admission and `finalizePublishingContainer` outside `tryTransaction`), `SpeculateContainerMode` sibling block-capture admission, `verifyDeferredSlots` `ReadyTree` refresh & partial-progress verification, commit-time `admitCandidateBlockCaptures`, `trySpliceIntoSequenceContainer` rejection preservation (including `enterLineSplit` non-splice), `Exact.hs` shared `captureBoundaries`/`stripPrefix` + trailing-capture fix + short-circuit, `Frame.hs:stripLayer` `AdmittedDeclarations` preservation, `admitBlockEffects` tied declarations, and `processContainerWakes` deduplication.
  - Tighten semantic ADTs (`CandidateHeld NonEmpty`, `WakeVisibility`/`WakeScanScope`, `SequenceEntryGrouping`, `allowHoldPhrase`), unify `unzipSuspendedSubtree`/`trySpeculateSubtree` & `rebaseParentFrame`, and upgrade local monads (`MaybeT`/`StateT`/`Either`).
  - Add Phase 1 regression tests; verify: `cabal test datra-rewrite-stack-test -f-liquid`.

- [ ] **Phase 2 — Issue 1 (`rule` Admission Option A), Generic/Self-Recursion/Contextual Scoping & `Declaration`/`Scope` Split**
  - Extract `Evaluation/Declaration/Admission.hs` (`DeclarationAdmissionKind`, Option A `admitDeclarationNames`, strict temporary-boundary `selectAdmittedDeclarationName`), `Evaluation/Syntax.hs` (`syntaxEvaluator`, `syntaxExpressionType`, `invokeSelectedSyntax`; `SyntaxEvaluator` in `DatraTypes/Evaluation.hs`), and move `interpretDependentArgumentName*` to `Evaluation/Identifier.hs` (with typed `IdentifierNameRule` and scope-based contextual `it` resolution).
  - Update `Scope/Lookup.hs:selectDeclarationMemberInGroup` short-circuit guard for `rule` collisions; share `checkDistinctPairs`/`requireDisjointNameOverlap` and `scopeLocalDeclarationMembers`.
  - Delete `domainGenericStaticNames` and switch `Closure.hs`, `FunctionType.hs`, `Function/Generics.hs`, `FunctionArguments.hs`, and `Scoping.hs` to `GenericNameFamily` / `GenericArgument`-based scoping (fixing `domain`/`codomain` and non-block `FunctionApplication` body scoping) and fix `Closure/Resolver.hs` (`FamilyScope` + provisional seeding).
  - Derive `Ord` on `Decision`; replace `selfRecursive :: Bool` / `closureSelfReferenced :: Bool` with three-valued `Decision ()` (`functionSourceSelfRecursion`, `UnresolvedFunctionSource (Decision ()) Expression`, `decideAny`); replace 0-capture-only `declarationSelf` with `SelfClosureTarget`; delete `ClosureSelf` `_this 0` rewriting; unify self-recursion & mutual recursion by `DeclarationOccurrence` via `ClosingCapture`; implement three-valued `Decision` analysis for dynamic `Lookup` (`decideStringImageOverlap` / `nameAlternativeSkeleton` refutation + finite-key closure), dynamic `ScopedExpression` providers, dynamic `_this k`/`_it k`, bare `_this`/`_it`, non-static local block declarations, `Inverse.hs` (`decideCaptureReference`), and `Recursion.hs` (`lazyRecursivePrefix` proved-only unfolding, `Fun`, & alias handling).
  - Migrate/add Phase 2 regression tests (covering optional names, optional values, `~>`/`<~`, `of`, dynamic paths/contextuals/generic names, and all three `Decision ()` self-recursion/capture-reference outcomes); verify: `cabal test datra-rewrite-stack-test -f-liquid` and targeted `datra-interpreting-test` (`-f-liquid`).

- [ ] **Phase 3 — `EvalM`, `Declaration`/`Function` Splits & Issue 3 Memoization**
  - Introduce `EvalM` / `EvalEnv` / `EvalCapabilities` (`deferEval`, `captureEval`, `evalPreservingOwner`) in `DatraTypes/Evaluation.hs`; delete `DeclarationInterpreter`, `ScopedInterpreter`, and `DeclarationScopeInstaller`.
  - Split `Evaluation/Declaration/Canonical.hs` and `Evaluation/Declaration/Invoke.hs`; move `evaluateDeclarationScope*`/`dependentDeclarationFamilyValueForBindings` to `Evaluation/Scope/DependentDeclarations.hs`; move `validateExistentialPackage`/`genericReservationTarget` to `Function/Generics.hs`, collapse generic telescope walk (with `domainActivation` authorization), and decompose `Function.hs`.
  - Upgrade `Inverse.hs` & `Scope/Lookup.hs` to `MaybeT`, `Expression/Block.hs` to `StateT` + `BlockSlot`, and replace bare `Bool` in `Projection.hs:sourceDeclarationProjections`.
  - Implement Issue 3: per-branch lazy `DeclarationNameEvidence` (reused by `Invoke`, `Projection`, `Resolver`) and `null resolving`-gated `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (reset in `retainPreparedWrapper`, gating parameterized RHS memoization on Phase 2's `decideCaptureReference == DecisionRefuted`).
  - Add Phase 3 regression tests; verify: `cabal test datra-rewrite-stack-test -f-liquid` (confirming cyclic `from`/`range` runtime drops from ~2.45s), `datra-interpreting-test`, and `libs/std.datra` loading cleanly.

- [ ] **Phase 4 — Parser Bug Fixes, Pipeline/CLI Monads & Standalone Semantic Fixes**
  - Share `parseAndRewriteDatraSourceInScope`; fix `assignmentEitherExpressionWith`, `templateConcatenation`, `reverseSpecificationAfter`, and `CanonicalParsing.hs` digit-prefixed identifier lexing; upgrade `ModuleInputs.hs`/`LibraryFiles.hs`/`Interpreting/Source.hs` to `ExceptT`/`MaybeT` and `cli/Main.hs` to `CliM` + `CommonOptions` + `writeEvaluatedValue`.
  - Apply remaining standalone fixes: `specifyExpressionBlock` (`specifyByDecision`), `optionalAssignmentValue` `canonicalResultsProveEqual`, `checkedBinary` & multi-operand child identities, strict `readFile'`, local-over-bundled module precedence, CLI `canonicalValueText` diagnostics & `GenerateAst` `--locale`, and `Romanian.hs`/`English.hs` locale fixes.
  - Move `liftMaybeResult`/`unconsList` and `appendProjections`/`emptyProjection` to their owning value modules.
  - Add Phase 4 regression tests; run final cleanup check once: `cabal test all -f-liquid`.
