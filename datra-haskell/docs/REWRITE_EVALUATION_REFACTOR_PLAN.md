# Rewrite Stack, Rule Admission, Evaluation, and Pipeline Refactoring Plan

This document specifies the design and phased implementation plan for the refactoring and bug-fix phases (**Phases 1, 2, 2.5, 3, and 4**) across `src/`, `app/`, and `test/`:

- **Phase 1**: Speculation rollback boundary (Issue 2), `SyntaxRewriting` stack & `StackM` refactor, `Exact.hs` unification & trailing-capture fix, and `Scope/Frame.hs` admission preservation.
- **Phase 2**: `rule` admission Option A (Issue 1), `GenericNameFamily`-based scoping (removing `domainGenericStaticNames` & `domainParameterNames`), occurrence-based self-recursion & dynamic contextual/path closure refactor, and `Declaration`/`Scope`/`Syntax`/`Identifier` module splits.
- **Phase 2.5**: Single-authority consolidation, duplicate-abstraction removal, rewrite-stack & closure/domain/generics invariant hardening, witness-representative cleanup, and `Evaluation/Closure/SelfRecursion.hs` extraction.
- **Phase 3**: Unified `EvalM`, acyclic `Declaration`/`Function` splits & telescope collapse, local `MaybeT`/`StateT` upgrades, and per-scope lazy memoization (Issue 3).
- **Phase 4**: Parser/canonical-parser bug fixes, unified parse/rewrite pipeline & `ExceptT`/`MaybeT`/`CliM`, distinct child evaluation identities, and standalone value/diagnostic/IO fixes.

---

## Scope & Confirmed Design Decisions

- **Speculation rollback boundary (Issue 2)**: Run both verified candidate block-capture admission and whole-frame declaration admission *outside* `tryTransaction` rollback so real admission errors propagate directly instead of rolling back valid cycle speculations into misleading `UnknownIdentifier` diagnostics.
- **Rule admission & temporary presentation boundary (Issue 1, Option A)**: Exclude `rule` declarations (`DeclarationRule`) from pairwise string-name disjointness (`requireDisjointAlternatives`) so syntax-category, optional-prefix, and non-stringifiable rules are admitted. Non-rule declarations retain pairwise disjointness for canonical presentation. Concrete string lookup keeps `selectAdmittedDeclarationName` strict: non-matching keys are refuted in O(1) by `nameAlternativeSkeleton` without forcing schemas, while concrete lookups whose key actually matches a `rule`'s skeleton propagate lack of string representation as an explicit temporary boundary (`TemporaryCanonicalPresentationUnavailable` / `AmbiguousStringTemplate`) rather than silently treating the rule as absent. Concrete same-frame collisions involving `rule`s (and intra-`rule` multi-branch collisions) report `OverlappingNames`.
- **Self-recursion, contextual resolution & dynamic paths**: Do not rewrite self-recursive calls to `_this 0` (alpha-equality between distinct self-recursive definitions like `f` vs `g` is not a required invariant). Identify self-recursive and mutually recursive declarations uniformly by `DeclarationOccurrence` across single-name, multi-branch, dynamic-head, parameterized-template, and qualified-path forms. Represent self-recursion (and capture-reference analysis) with the three-valued `Decision` (`DecisionProved` / `DecisionRefuted` / `DecisionUndecidable`) combined via `decideAny`: provably safe dynamic `Lookup`s, dynamic `ScopedExpression` providers, and dynamic contextual accessors (`_this k`/`_it k`) whose string image, target family, or depth domain is proved disjoint from the owning declaration (or where the owner is out of scope / shadowed) yield `DecisionRefuted` and do not trigger self-recursion marking; proved unshadowed matches yield `DecisionProved`; only genuinely unprovable/unrefutable dynamic cases yield `DecisionUndecidable`. Never match contextual roles (`this`/`it`/`_this`/`_it`) by raw surface spelling alone.
- **Lazy per-scope memoization (Issue 3)**: Memoize **both** zero-capture closed source declarations and capture-independent RHS expressions of parameterized declarations (including closed `rule` declarations), strictly gated on `null resolving && null syntaxBindings`, alongside per-branch lazy schema caching in `DeclarationNameEvidence`.
- **Retained for future hookup**: `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`. Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
- **Execution & verification**: Execute Phases 1, 2, 2.5, 3, and 4 in sequence with focused `-f-liquid` tests after each phase, and one full `cabal test all -f-liquid` cleanup run at the end of Phase 4.

---

## Phase 1 — Speculation Rollback Boundary (Issue 2) & `SyntaxRewriting` Stack Refactor

### 1.1 Issue 2: Rollback Boundary & Block-Capture Admission
- **`verifyDeferredSlots`** (`app/SyntaxRewriting/Stack/Speculate.hs`):
  - Remove `admitBlockEffects` from `verifyDeferredSlots` and unexport `admitBlockEffects` from `app/SyntaxRewriting/Stack/Container.hs`.
  - Rewrite `verifyDeferredSlots` with `MaybeT StackM` + `traverse`, returning verified `[(Scope, SelectedCandidate)]` pairs and updated slots instead of a `Bool`.
  - For verified `SlotDeferredCandidate` entries with empty `slotDeferredInnerFrames`, refresh `ReadyTree` `outcomeSelection` (replacing pre-verification `ExactSelection _` with `ExactSelection verifiedSelected`, preserving `PrefixSelection`/`NoSelection`) and `slotBindings` (threading refreshed `slotBindings` left-to-right so subsequent slots' `cursorScope` reflects refreshed bindings), ensuring stale selections carrying `SemanticPublicationBlocked` / `CaptureTargetDeferred` never leak past verification.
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
  - Remove `stackAdmitCandidate` from `Machine.hs:210` (before `observeCandidateReturn`/`decidePreparedCandidate`) so refuted candidates never fatally abort on invalid block captures and woken candidates (`Suspend.hs` -> `ResumeDecide`) never bypass admission.
  - Rename `ResumeCommit` to `ResumeDeferredCommit` (skipping admission until post-`tryTransaction` verification).
  - On `CandidateAccepted`:
    - In `NormalMode`: run `admitCandidateBlockCaptures` immediately before `commitAcceptedCandidate`.
    - In `SpeculateContainerMode`: if the accepted candidate has any `UnadmittedDeclarations` block capture, record `SlotDeferredCandidate (init frames) selected` on the **outermost** speculating `FrameContainer` (`last frames`, never the nearest `PlainContainer` `FrameContainer` which `finalizeContainer` reconstructs and would drop) so it survives `PlainContainer` finalization, rebases through `init frames` during `verifyDeferredSlots`, and admits cleanly outside `tryTransaction`.

### 1.2 Concrete `StackM` / `StackEnv` & Module Splits
- **Delete `RewriteStackOperations failure`** (18-field polymorphic dictionary at `Stack/Monad.hs:101-153`):
  ```haskell
  data StackEnv = StackEnv
    { envEvaluator  :: SyntaxEvaluator
    , envSourceSpan :: Maybe SourceSpan
    , envInitial    :: Scope
    , envMode       :: StackMode
    }

  newtype StackM a = StackM (ReaderT StackEnv (StateT Natural (Either SyntaxRewriteFailure)) a)
  ```
  Drop the `failure` type parameter across `StackM`, `StackEnv`, `SubtreeUnzipPolicy`, `runRewriteStack`, and all stack helpers; implement `freshOwner` via `state`; drop the callback parameters from `Candidates.hs` (`advanceCaptureContinuation` needs no callbacks; `evaluateCandidateCaptures` and `refreshSelectedCandidate` take `SyntaxEvaluator` directly).
- **Module splits (strict acyclic DAG)** — expose new modules in `datra-haskell.cabal` (`library datra-runtime`):
  `Types -> Capture -> Observe / Admission -> Diagnostics -> Candidates -> Stack.Types -> Stack.Monad -> Stack.Container -> Stack.Suspend -> Stack.Machine -> Stack.Speculate -> Stack -> SyntaxRewriting`
  - `app/SyntaxRewriting/Capture.hs`: absorb `forwardsCapturePublications` (`SyntaxRewriting.hs:416-417`).
  - `app/SyntaxRewriting/Observe.hs`: extract `candidateApplication`, `bindingsFromObservation`, `expectedHole`, `decideCandidate`, `observeSemantic`, `branchCapture`, `observeOutcome`, `openFinalizedScopedSource`, and `finalizeOrdinary` (`SyntaxRewriting.hs:203-209`, needed by `Stack.Container` & `Stack.Machine`).
  - `app/SyntaxRewriting/Admission.hs`: extract `declarationEffectsForOutcome`, `modifierPresentations`, `admitCandidateBlockCaptures`, `admitRewrittenDeclarations` (accepting `Scope` + already-tied `[ScopedDependentDeclaration]` directly to avoid redundant `publishedDeclarations` rescan), `blockedPublicationFor` (`Stack/Monad.hs:256-267`), and blocked-publication fallback extraction (`Stack/Container.hs:284-314`, accepting `SemanticObservation`).
  - `app/SyntaxRewriting/Diagnostics.hs`: absorb `syntaxRejectionFailure` (`SyntaxRewriting.hs:478-480`) and `rejectQualifiedSource` (`SyntaxRewriting.hs:196-199`, called by `Stack.Machine`).
  - `app/SyntaxRewriting/Candidates.hs`: absorb scope-level `candidatesFor` (`SyntaxRewriting.hs:482-486`).
  - `app/SyntaxRewriting/Stack/Types.hs`: extract CEK/zipper & suspended-node ADTs from `Stack/Monad.hs:273-441`.
  - `app/SyntaxRewriting/Stack/Monad.hs`: thin `StackEnv`/`StackM` runners and combinators.
  - `app/SyntaxRewriting.hs`: thin public entrypoints (`rewriteStandaloneSyntax`, `rewriteResourceSyntaxLocated`, `runRewriteExpression`).

### 1.3 Structural Fixes, Monadic Upgrades & Type Tightening
- **`src/DatraTypes/StringInterpolation/Exact.hs`**:
  - Share top-level `captureBoundaries` between `matchesExactSkeleton` and `matchExactSegments`, fixing the trailing-capture bug (`captureBoundaries [] text = [length text]`, currently `[0 .. length text]` at line 79).
  - Replace duplicated `stripLiteral` with `Data.List.stripPrefix`.
  - Short-circuit `if null selected then pure [] else ...` in `attempt` (line 68) to avoid evaluating `match remaining suffix` on empty selections.
- **Sequence splicing (`Stack/Machine.hs`)**:
  - Extract `trySpliceIntoSequenceContainer :: [CandidateRejection] -> Maybe ContainerSlotKind -> [Expression] -> [ParentFrame] -> Maybe (ContainerFrame, [ParentFrame])`, replacing 3 duplicated splices (`commitMatchSequence` `282-291`, `enterLineSplit` `365-366 & 386-395`, `enterUngroupedSequence` `490-505`), avoiding duplicate rejections in `commitMatchSequence`, and fixing dropped rejections in `enterLineSplit` (both splice and non-splice branches) and `enterUngroupedSequence`.
- **Structural unification & admission preservation**:
  - `observeOutcome` in `SyntaxRewriting/Observe.hs` (3× `RewriteOutcome` observation extraction at `Candidates.hs:204-206`, `Stack/Monad.hs:224-226`, and `openFinalizedScopedSource`), preserving `SemanticRequiresInvocation` for the first two sites and keeping the `observeSyntaxExpression` fallback on `SemanticRequiresInvocation` inside `openFinalizedScopedSource`.
  - Unify `trySpeculateSubtree` (`Speculate.hs:110-133`) with `unzipSuspendedSubtree` (`Suspend.hs:173-203`) via `policyMatchContainer`, and unify `rebaseThroughFrames` (`Speculate.hs:256-265`) with `rebaseSingleFrame` (`Suspend.hs:144-169`) via `rebaseParentFrame`.
  - In `processContainerWakes` (`Machine.hs:680-708`), compute `containerSlotCursorsSplit` / `tieFrameDeclarations` once before scanning `cfPendingWakes` instead of per wake.
  - Fix `installBlockPublications.stripLayer` (`app/Evaluation/Scope/Frame.hs:118-134`) to return unaffected local layers untouched (preserving `AdmittedDeclarations` and name/canonical evidence) and filter `(ScopedDependentDeclaration, DeclarationNameEvidence)` pairs by `fst` if an `AdmittedDeclarations` layer is stripped.
- **Local monads & semantic ADTs**:
  - `decideCandidate` (`Observe.hs`): `traverse checkCapture captures` in `Either CandidateRejectionDetails [CaptureCheck]` (`data CaptureCheck = CaptureProved | CapturePending`).
  - `Candidates.hs:refreshCaptures`: `StateT (Any, CandidateContinuation) Maybe` + `traverse`.
  - `Speculate.hs` & `Suspend.hs`: `MaybeT` + `guard` + `traverse`.
  - Tighten `CandidateHeld (NonEmpty MissingDeclaration) CandidateRejectionDetails` (`Types.hs:127`), eliminating the unreachable `Nothing` arm in `Machine.hs:228-236`.
  - Replace `allowHoldPhrase :: Bool` in `continueAfterCandidates` (`Machine.hs:354-362`) with a named ADT (`AllowHoldPhrase | DisallowHoldPhrase`), and replace boolean-blind `LocalFrameWake DeclarationOccurrence !Bool !Bool` (`WakeVisibility = WakeAfterPublisher | WakeWholeFrame`, `WakeScanScope = ScanAllSlots | ScanRightSlots`) and `SequenceSlot !Bool` (`SequenceEntryGrouping = UngroupedEntry | GroupedEntry`).

---

## Phase 2 — `rule` Admission (Issue 1), Generic/Self-Recursion/Contextual Scoping & `Declaration`/`Scope` Split

### 2.1 Issue 1: `rule` Admission Option A & Temporary Stringification Boundary
- **`DeclarationAdmissionKind`** (`app/Evaluation/Declaration/Admission.hs`):
  - Carry `data DeclarationAdmissionKind = OrdinaryDeclarationAdmission | RuleDeclarationAdmission` inside `DeclarationNameAlternatives` so **both** admitted frames (`admitDeclarationNames`) and unchecked lookups (`selectDeclarationName` / `prepareDeclarationNameImage`, used by closed-block replay and pre-admission scopes) handle `rule`s uniformly.
  - In `admitDeclarationNames`: attach lazy `DeclarationNameEvidence` to every declaration in the frame (preserving shared `declarationPreparedBranches` for projections), but run pairwise `requireDisjointAlternatives` only across `OrdinaryDeclarationAdmission` declarations. Non-rules retain canonical-presentation disjointness; `rule` declarations capturing syntax categories (`Datra.Expr`, `Datra.DeclarationExpression`), optional prefixes (`if %Bool then ... (else ...)?`), or non-stringifiable value types (`%Bool or %Bool`) are admitted.
- **`selectAdmittedDeclarationName` & temporary presentation boundary** (`app/Evaluation/Declaration/Admission.hs`, `src/DatraTypes/Evaluation/TemplateNames.hs`):
  - Keep `selectAdmittedDeclarationName` **strict** — do **not** skip `AmbiguousStringTemplate` or `TemporaryCanonicalPresentationUnavailable` into `Right Nothing`.
  - When a concrete lookup key does not match a `rule`'s literal skeleton (e.g. looking up `"from"`, `"Nat"`, `"List"` alongside `rule %Bool or %Bool` or `rule fun %(Datra.Expr)`), `selectNameDomainMember (nameAlternativeSkeleton alternative) key == DecisionRefuted` skips the rule in O(1) without forcing `preparedNameBranch` or `preparedNameImage`.
  - When a concrete lookup key **does** match a `rule`'s skeleton (e.g. string lookup of `"fun 1"` or `"a of b"`), `preparedNameBranch` and `preparedNameImage` are demanded, and any lack of string representation propagates explicitly as the temporary migration boundary (`TemporaryCanonicalPresentationUnavailable` / `AmbiguousStringTemplate`) rather than silently treating the matching rule as absent (which would conflate unavailable evidence with refutation and risk outer-scope shadow bypass).
  - For `RuleDeclarationAdmission`, after a branch matches in `selectAdmittedDeclarationName`, continue inspecting remaining branches of the same `rule` so intra-`rule` overlapping branches (e.g. `rule ("a" | "a") := 1`) report `OverlappingNames` (or propagate temporary boundaries) consistently with separate `rule`s.
- **`selectDeclarationMemberInGroup`** (`app/Evaluation/Scope/Lookup.hs:174-192`):
  - Under Option A, `AdmittedDeclarations` only guarantees disjointness among non-`rule` declarations. Once an admitted non-`rule` matches, skip remaining admitted non-`rule` members (preserving laziness on sibling non-rule schemas) and inspect only remaining `rule` (or unadmitted) members so concrete same-frame `rule`/`rule`, `rule`/non-`rule`, and non-`rule`/`rule` collisions report `OverlappingNames` (or surface the temporary boundary when a matching rule lacks string representation).

### 2.2 Generic Scoping, Occurrence-Based Self-Recursion, Algebraic `NameDomain` & Dynamic Contextual/Path Handling
- **Remove `SimpleIdentifierString`-only scoping shortcuts (`domainGenericStaticNames`, `domainParameterNames`, `staticDependentArgument`, `FunctionTypeIdentifier`)**:
  - Generic binder names (`genericArgumentName :: IdentifierExpression Expression`) and dependent parameter names are arbitrary evaluated `IdentifierExpression`s (multi-branch unions, dynamic expressions, templates, or `it`-dependent names), not just static `SimpleIdentifierString`s. Delete `domainGenericStaticNames`, `domainParameterNames`, and `staticDependentArgument` from `src/DatraLanguage/Scoping.hs`, and unify `functionTypeIdentifiers :: Expression -> [Expression]` in `src/DatraTypes/FunctionType.hs`.
  - Share `GenericNameFamily` binder evaluation (`prepareGenericNameFamily`, `prepareGenericBindersWith`, `genericArgumentNameAccepts`) in `src/DatraTypes/Evaluation/GenericNames.hs` (using `StateT Int` for telescope positions) and use `State Int` (`nextSlotIndex`) in `src/DatraTypes/Evaluation/Overload.hs` (`argumentSchemaFromValue`, `normalizeArgumentSchema`).
  - **`app/Evaluation/Closure.hs` (`closeFunctionSignature`)**: Close each generic binder's `genericArgumentName` in the enclosing scope and its `genericArgumentBound` with only *earlier* `GenericNameBound`s (matching runtime telescope order); close ordinary domain annotations and `codomain` with all `GenericNameBound`s from `genericNames` (never ordinary parameter names); close the body with `GenericNameBound`s + evaluated parameters + `ContextualIt`.
  - **`src/DatraTypes/FunctionType.hs` (`traverseFunctionTypeGenerics`, `forwardGenericBoundReference`) & `app/Evaluation/Function/Generics.hs`**: Use `traverseFunctionTypeGenerics` with a `String`-based nested-generic predicate backed by `genericArgumentNameAccepts` respecting telescope order; validate `functionTypeIdentifiers` and protect ordinary domain parameters (`protectEntries`) semantically via `dependentArgumentParts` without assuming `SimpleIdentifierString`.
  - **`src/DatraTypes/Evaluation/FunctionArguments.hs`**: Handle dependent parameters uniformly via `dependentArgumentParts` + evaluation (including dynamic single names, multi-branch unions, and `it`-dependent names), validating optional private names against `StringImage`; use `traverseFunctionTypeGenerics` + `genericArgumentNameAccepts` in `genericReferences`.
  - **`src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`)**:
    - Never bind ordinary parameter names in `FunctionTypeExpression` `domain` or `codomain` (runtime only binds generics there).
    - Pass `emptyChildScope` to `body` in `FunctionApplication (domain -> codomain) body` (runtime evaluates `body` in the enclosing scope; non-block bodies like `(x : Nat -> Nat) (makeBlock x)` do not bind `x` or `it`).
    - In `Closure.hs` and `Inverse.hs`, explicitly recognize nested `FunctionApplication (FunctionTypeExpression domain codomain) (DeclarationBranchApplication ref captures)` targeting `ExpressionBlockDeclarationHook` so nested `do` bodies (including 1-arg `do yield x` with omitted `BlockCapture`) introduce the nested function's generic binders, ordinary parameter names (via `DatraTypes.FunctionType.functionTypeIdentifiers`), `ContextualIt`, and `ContextualThis`.
    - For nested `FunctionTypeExpression`s in `Closure.hs`, close `genericArgumentName` in the enclosing scope and resolve nested generic binders via `envResolver` rather than static-only names.
- **Algebraic `NameDomain` (`src/DatraTypes/Evaluation/NameDomain.hs`)**:
  - Represent static upper bounds on canonical names with a 6-constructor algebraic ADT (`EmptyNameDomain | LiteralNameDomain String | UnknownNameDomain | EvaluatedNameDomain InterpretedValue | UnionNameDomain NameDomain NameDomain | ConcatNameDomain NameDomain NameDomain`).
  - Summary projections (`finiteNameDomainKeys`, `nameDomainPrefix`, `nameDomainSuffix`, `nameDomainRequiredLiterals`, `nameDomainAllowedCharacter`, `selectNameDomainMember`) are derived structurally with O(|affix|) literal prefix/suffix matching and zero hardcoded character bounds.
  - Because Datra values in general have canonical string forms (lacking one is only a temporary boundary), open template segments stay `UnknownNameDomain` rather than classifying values as non-string; evaluated Datra federations delegate directly to `evaluatedStringNameImage` and `decideFederationDisjointness` as the single authority.
  - `Admission.hs` uses `skeletonNameDomain` directly for `nameAlternativeSkeleton :: NameDomain`.
- **Occurrence-based `SelfRecursion` without `_this 0` rewriting, piping undecided self-recursion to a diagnostic error**:
  - Keep `Evaluation.Specification.Decision` strictly inside specification proofs; decouple `DatraTypes.FunctionSource` by introducing a dedicated decided ADT `data SelfRecursion = NonRecursive | SelfRecursive` stored on `ClosedBlockFunctionSource SelfRecursion Expression ExpressionBlock` and `UnresolvedFunctionSource SelfRecursion Expression`, exposed via `functionSourceSelfRecursion :: FunctionSource -> SelfRecursion`.
  - During closure analysis (`app/Evaluation/Closure.hs`), track internal 3-valued `SelfRecursionAnalysis` (`AnalyzedNonRecursive | AnalyzedSelfRecursive | AnalyzedSelfRecursionUndecidable (Maybe Expression)`), where proved self-recursion dominates undecidability (`AnalyzedSelfRecursive` > `AnalyzedSelfRecursionUndecidable` > `AnalyzedNonRecursive`).
  - When `closeFunctionBlock` finishes with `AnalyzedSelfRecursionUndecidable offendingExpr` (or fails to analyze a `let` declaration's self-recursion), fail cleanly with `FunctionEvaluationFailed (UndecidableSelfRecursion offendingExpr)` (`src/DatraTypes/Evaluation/Error.hs`, localized in `Diagnostics/Locales/English.hs` and `Diagnostics/Locales/Romanian.hs`), propagated directly by `app/Evaluation/Function.hs`.
  - Delete `ClosureSelf` rewriting (never rewrite self-recursive calls to `contextualAccess ContextualThis` / `_this 0`). Treat self-recursive and mutually recursive declarations uniformly by `DeclarationOccurrence` through `ClosingCapture` in `Closure.hs`: preserve every reference as written (single-name `f`, multi-branch `"f" | "g"`, dynamic-head, parameterized template `f %Nat`, qualified `M.f`, or `DeclarationBranchApplication`), retain the owning declaration in `closureCollected`, and terminate cycles cleanly by `DeclarationOccurrence`.
  - Add ambient branch resolution (`DeclarationBranchExpression` / `DeclarationBranchApplication` with `provider == Nothing`) to `Closure.hs` / `Resolver`, skipping local block declarations tracked by normalized head + branch ordinal, so parameterized template recursion (`f %Nat`) detects `SelfRecursive` and collects dependencies.
  - Replace 0-capture-only `declarationSelf :: Maybe DeclarationOccurrence` (`app/Evaluation/Expression.hs`, `app/DatraTypes/Closure.hs`) with `SelfClosureTarget` carrying the owning declaration's `DeclarationOccurrence`, `DeclarationNameAlternatives` (`NameDomain` skeleton + lazy `StringImage`s), and visibility, covering both 0-capture and parameterized declarations. Carry typed parameter/generic bindings in `FunctionClosureTarget` / `BoundName` (`LexicalBound String (Maybe InterpretedValue)`, `GenericNameBound GenericNameFamily (Maybe InterpretedValue)`).
- **Dynamic `Lookup`, dynamic paths, non-static local declarations & contextual resolution**:
  - **Dynamic `Lookup` (`app/Evaluation/Closure.hs` & `Evaluation.NameDomain`)**:
    - Derive a static `NameDomain` upper bound for the lookup query without forcing unrelated schemas: `LiteralNameDomain` for `AsciiStringLiteral`, `ConcatNameDomain` over literal/evaluated/unknown segments for `StringTemplate` and `MapConcatenation`, `EvaluatedNameDomain` for typed parameters/bindings, `UnionNameDomain` for `EitherType`/`Conditional`, and `UnknownNameDomain` for opaque expressions.
    - Decide self-recursion against `SelfClosureTarget` skeleton-first via `decideNameDomainOverlap` / `decideNameDomainImageOverlap` (refining to `preparedNameImage` and `decideFederationDisjointness` only when skeletons overlap, and accounting for nearer local shadowing in `envBound`):
      - **`AnalyzedNonRecursive`**: `selfOcc` is not in scope (non-`let` declaration or every name in `selfOcc`'s image is shadowed by nearer locals), or overlap is refuted for every alternative of `selfOcc` (e.g. `?"other"`, `?"item_$n"` with `n : Nat` against `f`, `?k` with `k : ("a" | "b")` against `f`, or a federation proved disjoint from `selfOcc` by `decideFederationDisjointness`).
      - **`AnalyzedSelfRecursive`**: overlap yields a concrete unshadowed witness string reaching `selfOcc` (e.g. `?"f"`, `?k` with `k : ("f" | "other")`, or `?s` with `s : Str` against finite unshadowed `"f"`).
      - **`AnalyzedSelfRecursionUndecidable (Just expr)`**: overlap can neither be proved nor refuted statically (e.g. compatible open images like `?"op $n"` vs `op %Int`, opaque `?(compute x)` via `UnknownNameDomain`, or a query matching a non-stringifiable `rule`'s skeleton) — piped to `FunctionEvaluationFailed (UndecidableSelfRecursion (Just expr))` unless another branch proves `AnalyzedSelfRecursive`.
    - **Closure completeness**: always close `operand` itself (`closeExpr operand`); when `finiteNameDomainKeys == Just keys`, resolve every unshadowed key through `envResolver` so the closure collects all reachable dependencies and remains a self-contained `ClosedBlockFunctionSource`; when `finiteNameDomainKeys == Nothing`, set `closureRequiresLiveScope = True` (producing `UnresolvedFunctionSource selfRecursion expr` whenever self-recursion is decided).
  - **Qualified & dynamic paths (`ScopedExpression` & `M.f` in `app/Evaluation/Closure.hs` & `Resolver.hs`)**: Do not capture outer-scope bindings for a member accessed through an opened provider (`(getMod ()).f`, `(if c then M1 else M2).f`, `M@body`); preserve qualified path structure. Inspect static path tails lazily without forcing payloads to detect `M.f` reaching `selfOcc`. Classify self-recursion as `AnalyzedNonRecursive` when the provider is proved incapable of exposing `selfOcc` or the static member selector is proved disjoint from `selfOcc`, `AnalyzedSelfRecursive` when statically resolved to `selfOcc`, and `AnalyzedSelfRecursionUndecidable (Just expr)` (with `closureRequiresLiveScope = True`) otherwise.
  - **Non-static local block declarations (`Closure.hs`, `closeBlockItems`)**: Do not rely solely on `declarationStaticNames decl` to identify local block declarations; resolve local block occurrences (including template heads like ``let `f %(_i : Nat)` := ...`` and dynamic heads) against the block's own declaration occurrences so local template/dynamic calls are never misclassified as external captures.
  - **Dynamic contextual accessors & spelling-independent contextual resolution**:
    - In `Closure.hs`: resolve surface `this`/`it` through the contextual declaration layer rather than raw `name `elem` contextualRoleNames role`. Check bare and dynamic `_this`/`_it` **before** `isLocallyBound`: static `_this d`/`_it d` with `d < contextualDepth role depths` (and dynamic `_this k`/`_it k` whose depth domain is proved `< contextualDepth role depths`) yield `AnalyzedNonRecursive` for outer self-recursion and do not require the live scope; bare `_this`/`_it` and dynamic `_this k`/`_it k` not proved `< contextualDepth role depths` set `closureRequiresLiveScope = True` (and record `AnalyzedSelfRecursionUndecidable (Just expr)` for `_this` when `selfOcc` lives in an enclosing `ContextualThis` frame).
    - In `Evaluation/Inverse.hs`: use a dedicated `data CaptureDependency = CaptureIndependent | UsesCaptures | CaptureDependencyUnknown` with conservative `mayDependOnCaptures` (defaulting `CaptureDependencyUnknown` to `True`) and `NameDomain` for `Lookup` queries so provably disjoint `Lookup`s and disjoint static template heads (such as `do %_b yield %_e`) yield `CaptureIndependent`, while overlapping/opaque `Lookup`, `contextualPrivateName ContextualIt`, bare `_it`, dynamic `_it k`, and matching/dynamic branch heads yield `UsesCaptures` or `CaptureDependencyUnknown`.
    - In `Evaluation/Identifier.hs` (`identifierNameRuleEvidence`): resolve contextual `it` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.
    - In `Evaluation/Expression/Recursion.hs` (`lazyRecursivePrefix`): unfold only on proved self-recursion, install a lazy `ContextualThis` layer (`extendContextualScope ContextualThis (Left OperationHasNoEffect)`) on `captured` before running `isContextualDeclarationReference findDeclaration ContextualThis` on `Fun` arms so top-level `let xs := fun (1, this)` resolves `this`, and follow zero-capture aliases by `DeclarationOccurrence` in `isSelf` so multi-branch heads (`let ("xs" | "ys") := 1 ; ys`) and user aliases (`def self := this`) work uniformly.
- **Fix `Closure/Resolver.hs:76-83` branch schema scope**:
  - Reuse cached `scopedDependentDeclarationBranchEvidence` when admitted, and evaluate uncached branch capture schemas in `scopedDependentDeclarationFamilyScope` with provisional seeding (passed via a seeding callback in Phase 2 to keep `Closure/Resolver.hs` acyclic below `Declaration.hs`, then replaced by `Declaration/Seed.hs` in Phase 3).

### 2.3 Clean Module Splits & Shared Helpers
- **Extract `app/Evaluation/Declaration/Admission.hs`** (leaf module under `Evaluation/Declaration/`, exposed in `datra-haskell.cabal`):
  - Owns `DeclarationAdmissionKind`, `DeclarationNameAlternatives`, name-image preparation, Option A `admitDeclarationNames`, `admitDeclarationNameAlternatives`, `selectAdmittedDeclarationName`, `prepareDeclarationNameImage`, and pairwise disjointness.
  - Keeping `admitDeclarationNames` here decouples `SyntaxRewriting/Admission.hs` from `Declaration/{Seed,Payload,Canonical,Invoke,Projection}` and preserves the strict acyclic DAG (`Scope/Frame.hs` continues owning `installBlockPublications` and `publishedDeclarations`).
- **Move `SyntaxEvaluator` and `DeclarationCapture`** (`Declaration.hs:78-101`) to `app/DatraTypes/Evaluation.hs` (avoiding any upward import cycle between `DatraTypes.Evaluation` and `Evaluation.Declaration`).
- **Extract `app/Evaluation/Syntax.hs`** (sits above `Evaluation/Expression.hs`; exposed in `datra-haskell.cabal`):
  - Separates rewrite-time type-observation policy (`syntaxEvaluator`, `syntaxExpressionType`, `comparisonType`, `invokeSelectedSyntax`) out of `app/Evaluation/Expression.hs:110-161`. Update its 4 callers (`Interpreting/Source.hs`, `StandardLibrary.hs`, `DatraRewriteStackTests.hs`, `ScopeTests.hs`).
- **Move `interpretDependentArgumentName` & `interpretDependentArgumentNameFamily`** from `app/Evaluation/Expression.hs:490-515` to `app/Evaluation/Identifier.hs`:
  - Replace boolean-blind `identifierNameRuleEvidence :: Expression -> Maybe (Expression, Bool)` (`Identifier.hs:16`) with `data IdentifierNameRule = StaticIdentifierNameRule Expression | DependentIdentifierNameRule Expression`.
- **Shared helpers**:
  - `checkDistinctPairs` & `requireDisjointNameOverlap` (shared by `Evaluation/Declaration/Admission.hs` and `Evaluation/Function/Generics.hs:99-131`).
  - `scopeLocalDeclarationMembers` (shared by `Evaluation/Scope.hs:143-147` and `Evaluation/Scope/Frame.hs:143-147`).

---

## Phase 2.5 — Single-Authority Consolidation, Invariant Hardening & Witness Cleanup

### 2.5.1 Rewrite Stack Invariants & Module Boundaries (`app/SyntaxRewriting/`)
- **Unified right-hand container slots (`Stack/Types.hs`, `Stack/Container.hs`, `Stack/Machine.hs`)**:
  - Replace the split right-hand lists (`cfRightVisited`, `cfRightTodo`) on `ContainerFrame` with a single ordered `cfRight :: [ContainerRightSlot]` (`VisitedSlot ContainerSlot | PendingSlot ContainerSlotKind Expression`) and update `SlotCursor.cursorRight` to `[ContainerRightSlot]`. `trySpliceIntoSequenceContainer` prepends spliced `PendingSlot`s directly onto `cfRight`, preserving exact source order between `cfLeftRev` and any previously visited right slots; `processContainerWakes` scans `cfLeftRev` and the leading `VisitedSlot` prefix of `cfRight`, retaining wakes across any leading `PendingSlot`s when later `VisitedSlot`s remain.
- **Rejection routing & wake purpose gating (`Stack/Machine.hs`, `Stack/Suspend.hs`)**:
  - In `commitMatchSequence`, pass `[]` to `trySpliceIntoSequenceContainer` and route losing-candidate `rejections` to `finishLeaf` / `continueApplication`, preventing losing rejections from failing an enclosing `NoSelection` container.
  - Factor `leafAcceptsPhraseRestart :: SuspendedLeafKind -> Bool` (`LeafHeldPhrase` or `LeafHeldCandidate` with `RewritePhrase`) and gate `DemandPhraseSyntax` with it in both `leafDemands` and `policyMatchLeaf`, preventing `RewriteQualifiedPhrase` from losing provider qualification and `SelectOperand` from hitting `RewriteStackExhausted`.
- **Speculation boundary & verification hardening (`Stack/Types.hs`, `Stack/Container.hs`, `Stack/Speculate.hs`, `Stack/Machine.hs`)**:
  - Generalize `SlotDeferredCandidate` to `SlotDeferredWork = DeferredCandidate [ParentFrame] SelectedCandidate | DeferredSequenceAdmission [ParentFrame] [RewriteDeclarationEffect]`. When `finalizeContainer` runs on a `SequenceContainer` in `SpeculateContainerMode`, leave `outcomeDeclarations = UnadmittedDeclarations allEffects` and record `DeferredSequenceAdmission` for non-capture nested sequences so nested multi-declaration blocks settle across cycles and run `admitBlockEffects` outside `tryTransaction`.
  - Add `nodeHasDeferredCapture :: SuspendedNode -> Bool` and require no remaining `SuspendedTree` slot to retain `CaptureTargetDeferred` before committing `SpeculationPartial`.
  - In `verifyDeferredSlots` / `refreshSlot`, check whether a newly proved `ExactSelection` on a publishing slot yields previously unpublished declaration effects (propagating `DeclarationInvalidModifiers` via `UnadmittedDeclarations` and rolling back speculation if a new `DeclarationPublished` was absent from `tied`).
- **Scoped `namedBindingsFor` propagation (`Stack/Types.hs`, `Stack/Machine.hs`, `Stack/Container.hs`, `Stack/Speculate.hs`)**:
  - Add `containerPropagatesNamedBindings :: ContainerKind -> Bool` (`True` only for `SequenceContainer`, `ArgumentativeMap`, `MapConcatenation`, `FunctionTypeExpression`, and `FunctionApplication`), gating `namedBindingsFor` and `slotBindings` collection/threading to eliminate eager `observeSyntaxExpression` forcing and sibling binding leaks across unrelated `PlainContainer`s (e.g. `Conditional` branches). Deduplicate the double `namedBindingsFor` call on operand candidate refutation (`Machine.hs:continueApplication` / `returnOperandRefuted`).
- **Single-authority module boundaries**:
  - Keep `SlotTraversalState`, `advanceSlotState`, and `containerSlotScope` private in `Stack/Container.hs`; export `initialContainerSlotScope`, `nextContainerSlotScope`, `rebaseContainerFrame`, `traverseContainerSlots`, `sequenceExpression`, `plainContainerExpression`, and `finalizeOrdinaryShape`, unifying container finalization in `Stack/Machine.hs` (`finalizeContainer` / `finalizeSequenceTree`) and removing the dead `PlainContainer -> throwExhausted` branch.
  - Move `rootScopeOf`, `singleFrameScope`, and `frameTrapsContinuation` to `Stack/Suspend.hs`.
  - Move `finalizeNodeEffects` and `admitBlockEffects` (parameterized by `SyntaxEvaluator`) to `SyntaxRewriting/Admission.hs` and extract `unadmittedBlockCaptureEffects` (removing `Admission`/`Observe` imports from `Stack/Container.hs`).
  - Move `namedBindingsFor`, `refreshSelected`, and `observeCandidateReturn` out of `Stack/Monad.hs` to keep `Stack/Monad.hs` a leaf module; centralize `initialOwnerCounter` and `syntheticOccurrence` in `Stack/Monad.hs` (unexporting `ownerIdentity`).
  - Drop the redundant `sourceExpr` field from `ScopedBodyFrame` (`outcomeExpression srcOutcome` is already carried).

### 2.5.2 Single-Authority String/Image, Witness, `NameDomain` & Generic/Parameter Cleanup (`src/DatraTypes/`)
- **Shared list/string/image primitives**:
  - Extract one polymorphic `listSplits :: [a] -> [([a], [a])]` (`zip <$> inits <*> tails`) and delete the 3 duplicated splitting helpers (`Specification/String.hs:characterSplits`, `NameDomain.hs:characterSplits`, and manual `[0..length]`/`drop`/`splitAt` indexing in `StringInterpolation/Exact.hs`).
  - Export and reuse `distinctStrings`, `sharedPrefix`, and `combineAllowed` from `Evaluation.Specification.String` (deleting copies in `NameDomain.hs` and `TemplateNames.hs`); add `Functor StringImage` / `mapStringImage` in `Evaluation.Specification.Decision` (eliminating manual witness-erasure updates in `GenericNames.hs` and `Specification/Subfederation.hs`); move `asciiStringValue` into `Evaluation.Construction` and delete `GenericNames.hs:asciiStringChecked`.
- **Single witness-representative authority (`Evaluation.Specification.String`, `Evaluation.ValueImage`, `DatraTypes.hs`)**:
  - Fix `stringFederationDistinctMembers` on `EitherForm` to collect witnesses from whichever branch yields them instead of returning `Nothing` when one branch is opaque.
  - Consolidate string and value witness generation behind primitive/dependent-sum witness operations (matching `ValueImage.hs`'s range-bound representatives rather than hardcoded `'a'` / `"0"` / `"1"` literals in `String.hs`), and replace `naturalLiteralTypeValue`'s incomplete `take 2` witness probing with structural `allowedCharacter` / federation refutation.
- **`Evaluation.NameDomain` invariants, template soundness & overlap authority**:
  - Export `NameDomain` opaquely; distribute `decideNameDomainImageOverlap` over `UnionNameDomain`; fix empty × infinite in `finiteNameDomainKeys`; collapse `UnknownNameDomain <> UnknownNameDomain = UnknownNameDomain` and right-nested literals in `concatNameDomain`; handle `CanonicalIdentifierExpression` and recursive `IdentifierExpressionForm`/`NothingForm` unwrapping in `evaluatedIdentifierNameDomain`.
  - Add `evaluatedTemplateSegmentNameDomain :: InterpretedValue -> NameDomain` so non-string federations interpolated into `StringTemplate`s (`Nat`, `Int`, `Bool`, etc.) remain `unknownNameDomain` instead of being falsely refuted by `selectFederationMember (makeAsciiString ...)` (fixing `let item_0 := (n : Nat -> Any) (do ?("item_$n"))`).
  - Add `expressionNameDomainWith :: Monad m => (SimpleIdentifierString -> m NameDomain) -> Expression -> m NameDomain` in `Evaluation.NameDomain` (shared by `Closure.hs` and `Inverse.hs`), and move `checkDistinctPairs`, `requireDisjointNameOverlap`, and `requireDisjointImageOverlap` out of `Evaluation.Declaration.Admission` into `Evaluation.NameDomain` so `Function/Generics.hs` no longer imports declaration admission.
- **Generics, dependent parameters & `Overload.hs`**:
  - Hoist `prepareGenericNameFamily` out of `\candidate ->` in `GenericNames.hs:genericArgumentNameAccepts` and out of `\name ->` in `FunctionArguments.hs:genericReferences` and `FunctionType.hs:forwardGenericBoundReference` to avoid re-evaluating generic binders on every identifier visit.
  - Route evaluated `IdentifierExpressionBody` values through `evaluatedIdentifierNameDomain` in `FunctionArguments.hs` and `Function/Generics.hs`, match `CanonicalIdentifierExpression` alongside `CanonicalAsciiString`, inspect `UnionNameDomain` branches recursively for private optional parameters, and eliminate double evaluation/validation between `validateArgumentativeMapName` and `compileDependentSlot`.
  - Change `Function/Generics.hs:matchingDomainParameters` to return `Either InterpretingError (Maybe ...)` so evaluation errors (including `it`-dependent names and temporary boundaries) and `DecisionUndecidable` are never silently dropped (preventing silent bypass of generic validation and `^T` existential protection).
  - Simplify `Overload.hs` (`argumentSchemaBindings` via `templateSlots`, shared `optionalNamedParts`/`namedParts` helper, `Data.List.find` replacing `findSlot`), eliminate quadratic `null (genericBinders expr)` re-walks in `FunctionType.hs`, and respect `ChildScope` in `firstMatchingReference` and `genericReferences`.

### 2.5.3 Closure, Self-Recursion, Contextuals, Inverse & Lazy Recursion Consolidation (`app/Evaluation/`)
- **Non-forcing static contextual providers (`DatraTypes.Contextual`, `Evaluation.Scope.Contextual`, `Evaluation.Scope`)**:
  - Carry an optional pre-known `Maybe DeclarationGroup` alongside the lazy `Either InterpretingError InterpretedValue` on `ContextualLevel` when installed from a known declaration group, so `staticProviderStep` inspects it without ever forcing lazy `ContextualLevel` thunks (preventing `<<loop>>` on self-referential `Fun` `this` thunks).
- **Delete the single-implementation `Resolver` callback record (`app/DatraTypes/Closure.hs`, `app/Evaluation/Closure/Resolver.hs`, `app/Evaluation/Closure.hs`)**:
  - Replace the 10-field `Resolver` callback record with a 4-field `ClosureContext` (`ccEvaluate`, `ccResolving`, `ccSeedDeclaration`, `ccSelect`) plus direct `Scope` fields on `BlockClosureTarget`, `FunctionClosureTarget`, and `CloseEnv`, moving the scope-resolution queries directly into `Evaluation.Closure.Resolver` (or `Evaluation.Scope`) as ordinary functions taking `ClosureContext` and `Scope`.
- **Single authorities across AST, Contextual, Scoping & Scope**:
  - `DatraLanguage.AST`: delete `Inverse.hs:unwrapFunctionType` (reuse `AST.functionTypeSignature`); unify `Closure.hs:referencePath` and `Scope.hs:staticPathSegments` into `staticReferencePath :: Expression -> Maybe (NonEmpty String)`.
  - `DatraLanguage.ContextualDeclaration`: strip `SyntaxBoundary` in `contextualAccessRole`; add `bareContextualPrivateRole :: Expression -> Maybe ContextualRole` shared by `Closure.hs` and `Inverse.hs`.
  - `DatraLanguage.Scoping`: extract `traverseScopedBlockCapture` / `traverseScopedBlockItems` shared by `Closure.hs` and `Inverse.hs`.
  - `Evaluation.Scope` & `Evaluation.Scope.Contextual`: extract `resolveContextualRoleInScope` (replacing `Identifier.hs:resolvesTopContextualIt` and closure contextual lookup), `isExpressionBlockDeclarationBranch` (shared by closure and `Inverse.hs`), parameterized `walkStaticProviderPath` (replacing duplicate walks in `Scope.hs` and closure resolution), and define `scopedDeclarationHasNoCaptures` via `not . declarationHasCaptures`.
- **Closure, `SelfClosureTarget`, `ScopedExpression`, `Inverse` & `Recursion` soundness/laziness fixes**:
  - Pass `Maybe SelfClosureTarget` into `attachBlock` at the `FunctionApplication` call site (`Expression.hs` / `Function.hs`) instead of baking it at `FunctionTypeExpression` evaluation time (`let sig := (Nat -> Nat); let f := sig (do f (it - 1))`).
  - Replace frozen `selfClosureInScope` / `selfClosureInEnclosingThisFrame` booleans on `SelfClosureTarget` with a scope-local query checking immediate depth-0 `ContextualThis` membership (via the non-forcing `ContextualLevel` group), so `collectDependency` never leaks outer `envSelf` flags into unrelated helper scopes.
  - Fix `?"_this"` / `?"_it"` contextual checks: restrict `isLocalContextualSurface` to surface names, test `queryDomain` against `_this`/`_it` in `closeLookup`, and always include `_it` in `Inverse.hs:activeNameDomain` regardless of `itDepth`.
  - Fix `ScopedExpression` & branch-provider soundness/laziness: handle `_this 0 . f` fallthrough, `it.f` local-shadowing override, multi-segment `this.sub.f`, `M.f` local shadowing vs outer capture/live-scope, `EnclosingProvider`/`CallerProvider` branch self-recursion and depth adjustment; replace eager `evaluate` in `CallerProvider` branch lookup with lazy `resolveStaticDeclarationBranch`, avoid eager static evaluation in `Closure.hs:depthProvedWithin`, and skip `refineAlternative` for shadowed singleton alternatives.
  - Fix local template/dynamic shadowing (`BoundName` retaining `NameDomain` with 3-valued `Decision ()` shadowing, `lookupBoundValue` respecting `NameDomainBound`, `exprMentionsBound` covering contextuals/lookups, `envOpenedUnknownProvider` respected in `expressionNameDomain`/`depthProvedWithin`) and stop treating `EitherType` domain branches as unconditionally bound parameters in `Closure.hs` and `Inverse.hs` (matching `Overload.hs`).
  - Fix `Recursion.hs`: unify the two zero-capture alias walkers, verify `ContextualThis` against `withThis`'s own `ContextualDeclarationLayer` occurrence (fixing `let t := this; (fun (1, t)) @ 1`), and strip `SyntaxBoundary` in `lazyRecursivePrefix` / `recursivePrefixFor` (and in expression-block branch checks).
- **Cohesion split for `app/Evaluation/Closure.hs`**:
  - Deduplicate internal helpers (`resolveIdentifierKey`, `resolveAmbientBranch`, `Control.Monad.filterM`) and extract **`app/Evaluation/Closure/SelfRecursion.hs`** (exposed in `datra-haskell.cabal`) owning `SelfRecursionAnalysis`, lattice combination, `checkNameAgainstSelfTarget`, `analyzeLookupAgainstSelf`, and selector/contextual/dynamic self-recursion rules, leaving `Closure.hs` focused on traversal, lexical/provider bindings, and transitive dependency collection.

---

## Phase 3 — Unified `EvalM`, Typed Protection, `Declaration`/`Function` Splits & Lazy Memoization (Issue 3)

### 3.1 Unified `EvalM` (`app/DatraTypes/Evaluation.hs`)
Replace manual parameter threading (`DeclarationInterpreter` in `Declaration.hs:407`, `ScopedInterpreter` in `DatraTypes/Evaluation.hs:17`, `DeclarationScopeInstaller` in `Expression/Block.hs:42-47`, plus `evaluate`, `identity`, `scope`, `resolving`, `owner`) across the 15 `app/Evaluation/**` modules:

```haskell
data EvalCapabilities = EvalCapabilities
  { capEvalExpression          :: Expression -> EvalM InterpretedValue
  , capInstallDeclarationScope :: Scope -> [DependentDeclaration Expression Expression] -> EvalM Scope
  , capMemoizeDeclaration      :: ScopedDependentDeclaration -> Maybe DeclarationEvaluationMemo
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

Keep `Evaluation/Declaration/Branch.hs` (`prepareDependentDeclarationBranchWith`) and `Evaluation/Scope/Lookup.hs` (`selectDeclarationMemberInGroup`) callable directly in `Either` without `EvalEnv` (required by `SyntaxRewriting` and `ScopeTests.hs`).

#### Hard Laziness & Ownership Invariants
1. **Pure cyclic `Scope` knots** (`Scope.hs`, `Scope/Frame.hs`, `Scope/DependentDeclarations.hs`): Keep knot tying in pure `let`-bindings (including `finalizedEvidence`'s self-reference via `attachCanonical`); construct lazy thunks via `deferEval`, never via monadic bind (`<-`).
2. **Self-referential `Fun` / `ContextualThis`** (`Expression.hs:342-346`, `Scope/Contextual.hs`): Tie the recursive `Either` knot directly with `runReaderT`; never use `MonadFix` on `EvalM` (`Either`'s `MonadFix` is strict and blackholes).
3. **Lazy `Either` thunks**: Always construct with `deferEval` across `DeclarationNameAlternative`, `DeclarationNameEvidence`, `DeclarationEvaluationMemo`, `withDeclarationProvisionalSeed`, `FunctionApplication` argument/seed thunks (sharing a single `deferEval` `rawArg` thunk between signature seeding and application), `MapSpecification` provisional seed, `signatureStaticCodomain`, `withFunctionInverse` lazy proofs, `ContextualLevel` thunks, and `DeclarationProjections`.
4. **`src/DatraTypes` library closures**: Cross into `Either InterpretingError` via `captureEval` across `makeCheckedLazyMapValue`, `NamedMapProjection`, `EvaluatedFunction` (`functionPrepare`, `functionInvoke`, `functionAttachBlock`), `withFunctionInverse`, `makeDependentSumValue`, `makeDeclarationCanonicalEvidence`, `dependentArgumentTemplateTypeValue`, `Resolver`, and `SyntaxEvaluator`. Override call-time `evalIdentity` and `ScopeActivation` in `functionInvoke` and keep `evalResolving` discipline explicit (empty `[]` for function body execution, defining-time `resolving` preserved for generic/domain/dynamic-codomain checks and family invocation).
5. **Two-phase `SelectMember`** (`Evaluation/Scope/Lookup.hs`): Keep `EvalM (Maybe (Either InterpretingError NamedMember))` so membership checks never force declaration bodies.
6. **Owner clearing**: `capEvalExpression` clears `evalOwner = Nothing`; `Expression.hs` uses explicit local `evalPreservingOwner` (no identity bump, for `SyntaxBoundary`) and `evalPreservingOwnerAt` (with `childEvaluationIdentity`, for `UnresolvedApplication`, `ReverseMapSpecification`, `EitherType`, `OptionalType`) for the 5 transparent wrapper forms.

### 3.2 Issue 3: Per-Branch Lazy `DeclarationNameEvidence` & `DeclarationEvaluationMemo`
- **Per-branch lazy `DeclarationNameEvidence`** (`src/DatraTypes/Evaluation/Value.hs:1137-1141`):
  - Store `declarationPreparedBranchThunks :: [Either InterpretingError PreparedDependentDeclaration]` and retain `declarationPreparedBranches = sequence . declarationPreparedBranchThunks` as a function.
  - Reuse cached per-branch schemas in `prepareSelectedDeclarationBranch`, `Evaluation/Declaration/Projection.hs:62-101` (`sourceDeclarationProjections`, `declarationDescriptorProjection`, avoiding forcing sibling branches during descriptor/ordinal indexing), and `Evaluation/Closure/Resolver.hs:76-83`.
- **`DeclarationEvaluationMemo` on `ScopedDependentDeclaration`** (`src/DatraTypes/Evaluation/Value.hs:1240-1244`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Update all 4 construction sites (`Scope.hs:437`, `Scope/Frame.hs:62-64`, `Scope/DependentDeclarations.hs:45-46`, and `SyntaxRewriting/Stack/Speculate.hs:180-181`) and both record-update sites (`buildDeclarationScope.finalizedScoped` rebuilding the memo over `finalizedScoped`/`scopeAt`, and `Evaluation/Module.hs:75-81` `retainPreparedWrapper` resetting `scopedDeclarationMemo = Nothing`).
  - Keep `Scope/Frame.hs` pure by providing `tieFrameDeclarationsWith :: (ScopedDependentDeclaration -> Maybe DeclarationEvaluationMemo) -> ...` (with `tieFrameDeclarations = tieFrameDeclarationsWith (const Nothing)` for pure callers/tests) and wiring `capMemoizeDeclaration` / `SyntaxEvaluator` memoization hooks into `SyntaxRewriting/Stack/Container.hs`, `SyntaxRewriting/Types.hs`, and `Evaluation/Expression/Block.hs`.
  - Strictly gate both memo reads and memo installations on `null resolving && null syntaxBindings` (and `SourceDependentDeclarationImplementation` only — never `BoundDeclarationSyntax` or provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Cache pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`scopedDeclarationHasNoCaptures scoped` and `null syntaxBindings`): memoize unconditionally when `null resolving`.
    - Parameterized or mixed-branch source declarations: memoize pre-application `implementationValue` when `null resolving && null syntaxBindings` and `decideCaptureReference ... == DecisionRefuted` holds against the union of **all** capture slot names across **all** branches (including syntax-category capture slots) plus `ContextualIt`.
  - Reuse across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

### 3.3 Acyclic Module Splits, Telescope Collapse & Local Monads
- **Break `Evaluation/Declaration.hs` (919 lines) into a strictly acyclic DAG** (exposing new modules in `datra-haskell.cabal`):
  ```
  Declaration.Admission (Phase 2)   Declaration.Branch
                  \                     /
                   Declaration.Seed (below Closure.Resolver & Function)
                          |
              Closure.Resolver -> Function
                          |
                 Declaration.Payload
                          |
                Declaration.Canonical
                          |
                 Declaration.Invoke
                          |
               Declaration.Projection
                          |
           Scope.DependentDeclarations
                          |
               Evaluation.Expression
  ```
  - `app/Evaluation/Declaration/Seed.hs`: owns `seedCallableValue` (moved from `Function.hs:354-392`), `withDeclarationProvisionalSeed`, `evaluateDeclarationDefinitionActive`, and `evaluateDeclarationTarget` (unifying 6 provisional-seeded schema-evaluation sites and fixing missing provisional seeding in `Projection.hs:138-141` and `Closure/Resolver.hs:76-83`).
  - `app/Evaluation/Declaration/Payload.hs`: owns `applyDeclarationValue`, `applyDeclarationCallableToValues`, `evaluateDeclarationPayload`, `evaluateDependentDeclarationPayload`, and `evaluateCanonicalWitnessPayload`.
  - `app/Evaluation/Declaration/Canonical.hs`: owns `@val` canonical evidence & witness attachment (`buildDeclarationCanonicalEvidence` unifying `attachDeclarationCanonicalEvidence` & `requireDeclarationCanonicalEvidence`, plus shared `DeclarationCanonicalWitness` wrapper deduplicating `Declaration.hs:534-538` and `ValueImage.hs:159`).
  - `app/Evaluation/Declaration/Invoke.hs`: owns structural syntax capture, runtime branch invocation, family function construction, `materializeDeclarationBranch` (unifying `Declaration.hs:665-685` and `Projection.hs:143-165`), and unified evaluated-payload + slot-witness application (eliminating 3× duplication across `evaluateCanonicalWitnessPayload`, `selectEvaluatedDeclarationMember`, and `evaluateDependentDeclarationMember`). Replace `Either` + list-comprehension split (`Declaration.hs:591-603`) with `partitionEithers`/local ADT.
  - `app/Evaluation/Scope/DependentDeclarations.hs`: owns `buildDeclarationScope`, `evaluateDeclarationScope*`, and `dependentDeclarationFamilyValueForBindings` (sits strictly above `Declaration/*`; `Block.hs` and `Function.hs` invoke it via `capInstallDeclarationScope`).
- **Decompose `Evaluation/Function.hs` (470 lines) & `Evaluation/Function/Generics.hs` (482 lines)**:
  - Move `validateExistentialPackage` and `genericReservationTarget` (simplifying the 4-level `Left _ -> Right Nothing` cascade at `Function.hs:312-326`) from `Function.hs` into `Function/Generics.hs`.
  - Collapse back-to-back `validateGenericArgumentsExcept` + `prepareProtectedDomain` (`Function.hs:204-210`) into a single `prepareAndValidateProtectedDomain` telescope walk in `Function/Generics.hs` so ordinary parameter annotations are evaluated once per call: explicitly authorize both `target` and `value` with `authorizeProtectedValue domainActivation` before calling `specifyValues` (never `runProtected2`, which silently turns unauthorized operands into `Right neverValue`), while retaining `protectWithPoliciesOf domainActivation [target] value` on the original protected `target`.
  - Decompose `createFunctionWithEvaluatedTypes` into focused `EvalM` helpers, separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`, and replace the `O(n²)` duplicate parameter check (`Function.hs:159-164`) with a `Set`-based check.
- **Local monad upgrades**:
  - `MaybeT (Either InterpretingError)` / `MaybeT EvalM` in `Evaluation/Inverse.hs:206-374` (flattening `Nothing -> Right Nothing` staircases) and `Evaluation/Scope/Lookup.hs:120-170` (`selectLexicalMember`, `selectFirstLayer`).
  - `StateT` + local `BlockSlot` ADT in `Evaluation/Expression/Block.hs:88-138` (`capturedBlockDeclarations`).
  - Replace bare `Bool` in `Projection.hs:63` (`sourceDeclarationProjections`).

---

## Phase 4 — Parser Bug Fixes, Pipeline/CLI Monads & Standalone Semantic Fixes

### 4.1 Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:424-435`)**: Add `dependentArgumentStart` (mirroring `dependentArgumentExpressionParser` at `373-380`) and restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Concatenation & reverse-specification parsing (`app/Parsing.hs:327-371`)**:
   - Delete `templateConcatenation` so `$a, $b, 3`, `$a, $b[0]`, and `$a, $b : Nat` flow through `dependentArgumentExpressionParser <|> rangeExpression` and right-associative `mapOperatorTable`.
   - Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse` for right-associative chaining.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:84-90`)**:
   - Guard `Lexer.decimal` with `try (Lexer.decimal <* notFollowedBy (satisfy isIdentifierCharacter))` in `astAtomicExpressionToken` so identifiers starting with digits (e.g. `0abc`) backtrack cleanly to `astNamedAtom` instead of splitting into `EllipsisNatural 0` + `abc`.
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily.hs`, `ExpressionBlock.hs:22-28`, `DeclarationExpression.hs:33-42`)**:
   - Define shared `specifyByDecision` directly in `src/DatraTypes/Evaluation/TypeFamily.hs` (calling `decideExpressionBlockSubfederation` and `decideDeclarationExpressionSubfederation`) and return `Right source` instead of `Right target`, removing the redundant `specifyExpressionBlock`/`specifyDeclarationExpression` wrappers.
5. **Canonical equality in `optionalAssignmentValue` (`src/DatraTypes/Evaluation/Value/Semantics.hs:411`)**:
   - Replace raw `sourceType == sourceMissing` with `canonicalResultsProveEqual sourceType sourceMissing`.
6. **Distinct child evaluation identities**:
   - Fix all 5 remaining reused child-identity `0` sites in `app/Evaluation/Expression.hs`:
     - `Conditional` (`301-305`): use `0`, `1`, `2`.
     - `MapAccess` lazy recursive prefix (`436-443`): use `interpretAt 1 insertionOperand`.
     - `MapSpecification sourceOperand (DependentArgument name Nothing)` (`448-452`): pass child index `1` to `interpretDependentArgumentName`.
     - `DependentArgument nameExpression (Just typeAnnotationExpression)` (`458-460`): use distinct `0` and `1`.
     - `interpretProtectedValues` & `interpretProtectedAtlasMap` (`549-555`): use `zipWithM interpretAt [0 ..] expressions`.
   - Fix the 3 additional reused child-identity `0` sites outside `Expression.hs`:
     - `app/Evaluation/Expression/StringTemplate.hs:32-34`: indexed child identities across template interpolations.
     - `app/Evaluation/Declaration/Invoke.hs` (`applyCallableToCaptures`, currently `Declaration.hs:205-221`): indexed child identities across multi-capture branch applications.
     - `app/Evaluation/Function.hs:92` (`prepareFunctionSignature`): distinct child identities across generic binders, validation, parameters, and static codomain.
7. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs:28`, `app/ModuleInputs.hs:75-111`, `app/cli/Main.hs:375-378`)**:
   - Replace lazy `readFile` (and `forceText` in `ModuleInputs.hs:98-108`) with strict `System.IO.readFile'` (bumping `base` lower bound to `>= 4.15` in `datra-haskell.cabal` if desired for accurate bounds).
   - In `resolveModuleInput`, attempt `resolveFileModule` before `bundledLibrary`, falling back to `bundledLibrary` **only** when the caught `IOException` satisfies `isDoesNotExistError` (avoiding a racy `doesFileExist` check), preserving permission errors (`chmod 000`) and missing-local-path diagnostics when no bundled library matches.
8. **CLI diagnostics & locale (`app/cli/Main.hs:42, 133-144, 274-305`)**:
   - Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` (with `withoutSourceSpan`) instead of `show`, while keeping a separate `datraErrorOrFail` helper in `writeEvaluatedValue` so `executeLocatedInScope` / `evaluateLocatedInScope` preserve their `SourceSpan`.
   - Wire `localeOption` into `GenerateAst` instead of hardcoding `English`.
9. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**:
   - `Romanian.hs:479`: translate `valueKind FunctionValueKind = "funcție"`.
   - `English.hs:378-381` & `Romanian.hs:379-382`: render `LookupRequiresString` using `valueKind kind` instead of raw `show kind`.

### 4.2 Unified Parse/Rewrite Pipeline, Outer Monads & Pure-Helper Relocation
- **Single parse+rewrite pipeline**: Extract `app/Interpreting/Rewrite.hs` (`rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope`, exposed in `datra-haskell.cabal` and re-exported by `Interpreting/Source.hs`) below `StandardLibrary.hs` and `ModuleInputs.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional `--module`-vs-raw-source error ordering when `--module` is supplied).
- **Outer pipeline monads**:
  - `app/ModuleInputs.hs`: `ExceptT ModuleInputFailure IO` (`foldM`, eliminating O(n²) snoc `modules <> [loaded]` and repeated `installPreparedModules`).
  - `app/LibraryFiles.hs`: `MaybeT IO`.
  - `app/Interpreting/Source.hs`: `ExceptT ParseFailure IO`.
  - `app/cli/Main.hs` (adding `transformers >= 0.5 && < 0.7` to `exe:datra-haskell` in `datra-haskell.cabal`): factor `CommonOptions`, add `type CliM = ReaderT CliContext IO`, and extract `writeEvaluatedValue` shared by `Build`, `Evaluate`, and `InterpretAst`.
- **Pure-helper relocation**:
  - Move `liftMaybeResult` and `unconsList` (`app/Evaluation/Expression.hs:558-574`) into `app/Evaluation/Expression/Protected.hs` (which already owns `contextuallySpecify`, or a dedicated `app/Evaluation/Expression/Optional.hs` in `datra-runtime`).
  - Move `appendProjections`, `appendOrdinalProjections`, and `emptyProjection` (`app/Evaluation/Declaration/Projection.hs:103-115`) into `src/DatraTypes/Evaluation/Value.hs` and re-export them through `DatraTypes`.

---

## New Regression Tests (Ordinary Declarations, No `std.datra` Dependency)

- **Phase 1**:
  - Speculative container failing whole-frame admission **or** verified block-capture admission propagates the real admission error (e.g. duplicate non-rule names, invalid schema) instead of rolling back to `UnknownIdentifier`.
  - Non-deferred sibling candidate accepted during `SpeculateContainerMode` with an `UnadmittedDeclarations` block capture (including inside a `PlainContainer` `DeclarationExpression`) admits safely after settlement rather than rolling back or swallowing errors.
  - Dropped rejections preserved across `enterLineSplit` (both splice and non-splice branches) and `enterUngroupedSequence`.
  - `verifyDeferredSlots` refreshes `ReadyTree` `outcomeSelection` (for `ExactSelection`) and `slotBindings`, and never leaves unverified `slotDeferred` entries on partial progress.
  - Candidate block-capture admission does not abort on refuted candidates and is enforced on wake.
  - `Exact.hs` trailing-capture decoding only evaluates the full-length boundary and short-circuits empty matches.
  - `installBlockPublications` preserves `AdmittedDeclarations` on unaffected outer local layers.
- **Phase 2**:
  - Syntax-category (`Datra.Expr`), optional-prefix (`if ... (else ...)?`), and non-stringifiable (`%Bool or %Bool`) `rule` declarations admitted alongside non-rules; overlapping non-rules still rejected with `OverlappingNames` / canonical presentation disjointness.
  - Concrete same-frame collisions (`rule`/`rule`, `rule`/non-`rule`, non-`rule`/`rule`) and intra-`rule` multi-branch collisions report `OverlappingNames`.
  - Concrete string lookup of an unrelated key skips non-matching `rule`s via `nameAlternativeSkeleton` without forcing schemas (and skips sibling admitted non-rules after an admitted non-rule matches); a concrete lookup whose key matches a non-stringifiable `rule`'s skeleton propagates the explicit temporary boundary (`TemporaryCanonicalPresentationUnavailable` / `AmbiguousStringTemplate`) rather than silently reporting `UnknownIdentifier` or falling through to an outer scope.
  - Generic scoping & non-simple parameter names: dynamic and multi-branch/template generic binder names and dependent parameters work uniformly across `Closure.hs`, `FunctionType.hs`, `Function/Generics.hs`, and `FunctionArguments.hs`; ordinary parameter names do not shadow outer captures in `domain`/`codomain` (e.g. `foo %(T : Any) := (T : T -> T) (do yield T)`); nested `(x : Nat -> Nat) (do yield x)` still binds `x`/`it`/`this`, whereas arbitrary non-block `body` expressions in `(x : Nat -> Nat) (makeBlock x)` do not shadow `x` or `it`.
  - Occurrence-based `SelfRecursion`, `UndecidableSelfRecursion` diagnostics & dynamic paths/contextuals:
    - `SelfRecursive`: direct, multi-branch (`"f" | "g"`), parameterized template (`f %Nat`), qualified (`M.f`), mutual recursion, and proved-overlapping dynamic `Lookup`s (`?"f"`, `?k` with `k : ("f" | "other")`, `?s` with `s : Str`) record `SelfRecursive`, retain references intact, and execute cleanly on closed-block replay.
    - `NonRecursive`: provably safe dynamic `Lookup`s (`?"other"`, `?"item_$n"` with `n : Nat` against `f`, `?k` with `k : ("a" | "b")`, federation-disjoint operands, non-`let` declarations, or shadowed `selfOcc`), provably safe dynamic `ScopedExpression` providers, and bounded local `_this k`/`_it k` record `NonRecursive`, never trigger self-recursion marking, and keep finite safe lookups self-contained (`ClosedBlockFunctionSource`).
    - `FunctionEvaluationFailed (UndecidableSelfRecursion _)`: opaque `?(compute x)` lookup, compatible open images (`?"op $n"` vs `op %Int`), lookups matching a non-stringifiable `rule` skeleton, bare `_this`, unbounded `_this k`, and unresolved dynamic `ScopedExpression` providers reaching a visible `let` self declaration fail with localized `UndecidableSelfRecursion` diagnostics (unless another branch already proves `SelfRecursive`).
    - Local template/dynamic block declarations are not captured externally; `lazyRecursivePrefix` unfolds only on proved self-recursion and works through `this` and aliases inside named `Fun` declarations (including top-level `Fun`) and multi-branch heads; `analyzeCaptureDependency` yields `CaptureIndependent` for provably disjoint `Lookup`s and disjoint static template heads (like `do`), while returning `UsesCaptures` / `CaptureDependencyUnknown` for overlapping/opaque `Lookup`, `contextualPrivateName ContextualIt`, bare `_it`, dynamic `_it k`, and matching/dynamic branch heads.
  - Coverage across optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
- **Phase 2.5**:
  - Rewrite stack: sequence splicing with visited right slots in `cfRight` preserves source order and lexical visibility; `commitMatchSequence` losing rejections do not fail an enclosing `NoSelection` container; `DemandPhraseSyntax` wakes never strip provider qualification on `RewriteQualifiedPhrase` or crash `SelectOperand`; nested multi-declaration sequences inside `SpeculateContainerMode` defer admission via `DeferredSequenceAdmission` and run `admitBlockEffects` outside `tryTransaction`; `SpeculationPartial` rejects remaining `SuspendedTree` slots holding `CaptureTargetDeferred`; `refreshSlot` detects newly published or invalid declaration effects when a deferred `ExactSelection` becomes `SemanticProved`; `PlainContainer` siblings (e.g. `Conditional` branches) neither force nor leak `slotBindings`.
  - Witnesses, `NameDomain`, generics & dependent parameters: `stringFederationDistinctMembers` preserves witnesses when one `EitherForm` branch is opaque, and `naturalLiteralTypeValue` refutes structurally without finite probing gaps (e.g. `("1", (NaturalLiteral | "x"))`); `let item_0 := (n : Nat -> Any) (do ?("item_$n"))` recognizes non-string template interpolations (`Nat`/`Int`/`Bool`) instead of falsely refuting them; `decideNameDomainImageOverlap` distributes over `UnionNameDomain` and `finiteNameDomainKeys` handles empty × infinite; `matchingDomainParameters` propagates `InterpretingError` and `DecisionUndecidable` without bypassing generic validation or `^T` protection; dynamic `$x` / `$_x?` / `NothingForm` / `CanonicalIdentifierExpression` parameter and generic names work uniformly without duplicate evaluation.
  - Closure, contextuals, `Inverse` & `Recursion`: `staticProviderStep` never forces lazy `ContextualLevel` thunks (no `<<loop>>` on self-referential `Fun` `this`); `let sig := (Nat -> Nat); let f := sig (do f (it - 1))` detects `f`'s self-recursion via `FunctionApplication`-time `SelfClosureTarget`; transitive helper collection does not leak outer `envSelf` flags; `?"_this"` / `?"_it"` and nested `(?"_it") 1` in `Inverse.hs` obey contextual boundaries; `ScopedExpression` handles `_this 0 . f`, `it.f` vs local `f`, multi-segment `this.sub.f`, `M.f` local shadowing vs outer capture/live-scope, and `EnclosingProvider`/`CallerProvider` branch recursion without eager evaluation; local template/dynamic block declarations shadow cleanly via 3-valued `NameDomain` and `EitherType` domain branches are not treated as unconditionally bound; `let t := this; (fun (1, t)) @ 1` distinguishes outer `this` from `fun`'s own `ContextualThis` layer and `SyntaxBoundary`-wrapped forms work in `contextualAccessRole` / `lazyRecursivePrefix`.
  - Cross-cutting coverage across optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
- **Phase 3**:
  - Self-referential and mutually-recursive cyclic `let` chain (zero-capture and parameterized capture-independent RHS, including the `from`/`range` pattern) evaluates in linear rather than multiplicative work (eliminating the ~2.45s slow stack test).
  - Cyclic error reports cleanly without `<<loop>>`.
  - Per-branch lazy `DeclarationNameEvidence` avoids forcing sibling branches on branch-selected calls, descriptor/ordinal projections, and closure resolution.
  - Parameterized-declaration memoization gates on `null resolving && null syntaxBindings` and `not . mayDependOnCaptures` across all branches' capture slots (preserving memoization on provably disjoint `Lookup`s and `do` while disabling it for overlapping/opaque `Lookup`, syntax-only capture bindings, `contextualPrivateName ContextualIt`, bare `_it`, dynamic `_it k`, and matching/dynamic branch heads).
  - Collapsed generic telescope walk preserves `^T` existential protection on ordinary parameter annotations and rejects unauthorized foreign targets.
- **Phase 4**:
  - `False := 0 | True := 1` parses as `(False := 0) | (True := 1)`.
  - Right-associative `$a, $b, 3`, `$a, $b[0]`, and chained `(a) <~ (b) <~ (c)` emitting `ReverseMapSpecification`.
  - Canonical parser preserves digit-prefixed identifiers (`0abc`) as identifiers rather than splitting `0` + `abc`.
  - `specifyByDecision` preserves concrete source block; multi-operand forms (`Conditional`, `MapAccess`, `DependentArgument`, `AtlasMap`, `StringTemplate`, `applyCallableToCaptures`, `prepareFunctionSignature`) use distinct child identities.
  - Local module file resolution takes precedence over bundled library name while preserving permission errors (`chmod 000`) and missing-path diagnostics.
  - `LookupRequiresString` renders localized `valueKind` names; Romanian `FunctionValueKind` renders `"funcție"`; CLI `canonicalValueText` failures render localized diagnostics without dropping spans on execute/evaluate errors, and `GenerateAst` honors `--locale`.

---

## Phased Execution Checklist

- [x] **Phase 1 — Issue 2 (Speculation Rollback) & `SyntaxRewriting` Stack Refactor**
  - Replace `RewriteStackOperations` with `StackM`/`StackEnv`; split `SyntaxRewriting/Observe.hs`, `SyntaxRewriting/Admission.hs`, and `SyntaxRewriting/Stack/Types.hs` (exposing them in `datra-haskell.cabal`); move `forwardsCapturePublications` to `Capture.hs`, `syntaxRejectionFailure`/`rejectQualifiedSource` to `Diagnostics.hs`, `candidatesFor` to `Candidates.hs`, and `finalizeOrdinary` to `Observe.hs`.
  - Fix rollback boundary (both verified block-capture admission and `finalizePublishingContainer` outside `tryTransaction`), `SpeculateContainerMode` sibling block-capture recording on `last frames`, `verifyDeferredSlots` `ReadyTree` (`ExactSelection` only) & `slotBindings` refresh and partial-progress verification, commit-time `admitCandidateBlockCaptures`, `trySpliceIntoSequenceContainer` rejection preservation (including `enterLineSplit` non-splice and no duplicate rejections in `commitMatchSequence`), `src/DatraTypes/StringInterpolation/Exact.hs` shared `captureBoundaries`/`stripPrefix` + trailing-capture fix + short-circuit, `Frame.hs:stripLayer` `AdmittedDeclarations` preservation, `admitRewrittenDeclarations` tied declarations, and `processContainerWakes` deduplication.
  - Tighten semantic ADTs (`CandidateHeld NonEmpty`, `WakeVisibility`/`WakeScanScope`, `SequenceEntryGrouping`, `HoldPhrasePolicy`), unify `unzipSuspendedSubtree`/`trySpeculateSubtree` & `rebaseParentFrame`, and upgrade local monads (`MaybeT`/`StateT`/`Either`).
  - Add Phase 1 regression tests; verify: `cabal test datra-rewrite-stack-test -f-liquid`.

- [x] **Phase 2 — Issue 1 (`rule` Admission Option A), Generic/Self-Recursion/Contextual Scoping & `Declaration`/`Scope` Split**
  - Move `SyntaxEvaluator` and `DeclarationCapture` to `DatraTypes/Evaluation.hs`; extract `Evaluation/Declaration/Admission.hs` (`DeclarationAdmissionKind`, Option A `admitDeclarationNames`, strict temporary-boundary `selectAdmittedDeclarationName` with intra-`rule` overlap check using `NameDomain` skeletons), `Evaluation/Syntax.hs` (above `Evaluation/Expression.hs`; expose both in `datra-haskell.cabal`), and move `interpretDependentArgumentName*` to `Evaluation/Identifier.hs` (with typed `IdentifierNameRule` and scope-based contextual `it` resolution).
  - Update `Scope/Lookup.hs:selectDeclarationMemberInGroup` to scan only remaining `rule`/unadmitted entries after an admitted non-rule match; share `checkDistinctPairs`/`requireDisjointNameOverlap` and `scopeLocalDeclarationMembers`.
  - Delete `domainGenericStaticNames`, `domainParameterNames`, `staticDependentArgument`, and `FunctionTypeIdentifier`; share `GenericNameFamily` binder evaluation in `src/DatraTypes/Evaluation/GenericNames.hs` (`StateT Int`) and monadic slot indexing in `src/DatraTypes/Evaluation/Overload.hs` (`State Int`); switch `Closure.hs`, `FunctionType.hs`, `Function/Generics.hs`, `FunctionArguments.hs`, and `Scoping.hs` to semantic `GenericNameFamily` / `dependentArgumentParts` scoping (fixing `domain`/`codomain`, nested `do` bodies, and non-block `FunctionApplication` bodies); fix `Closure/Resolver.hs` (`FamilyScope` + provisional seeding callback + branch evidence reuse).
  - Introduce algebraic `Evaluation.NameDomain` (delegating evaluated federations to `evaluatedStringNameImage` & `decideFederationDisjointness`), dedicated `SelfRecursion = NonRecursive | SelfRecursive` on `FunctionSource` (`functionSourceSelfRecursion`, `UnresolvedFunctionSource SelfRecursion Expression`), and `FunctionFailure.UndecidableSelfRecursion (Maybe Expression)` (localized in English & Romanian); replace 0-capture-only `declarationSelf` with `SelfClosureTarget`; delete `ClosureSelf` `_this 0` rewriting; unify self-recursion & mutual recursion by `DeclarationOccurrence` via `ClosingCapture` (including ambient `DeclarationBranch*` and qualified `M.f`); implement dynamic `Lookup` (`NameDomain` + `decideNameDomainOverlap`/`decideNameDomainImageOverlap` + finite-key closure), dynamic `ScopedExpression` providers, dynamic/bare `_this`/`_it`, non-static local block declarations, `Inverse.hs` (`CaptureDependency` / `analyzeCaptureDependency`), and `Recursion.hs` (`lazyRecursivePrefix` proved-only unfolding, `ContextualThis` layer in `Fun`, & alias handling).
  - Migrate/add Phase 2 regression tests (covering optional names, optional values, `~>`/`<~`, `of`, dynamic paths/contextuals/generic & parameter names, `SelfRecursive`/`NonRecursive`/`UndecidableSelfRecursion`, and `CaptureDependency`); verify: `cabal test datra-rewrite-stack-test -f-liquid` and targeted `datra-interpreting-test` (`-f-liquid`).

- [ ] **Phase 2.5 — Single-Authority Consolidation, Invariant Hardening & Witness Cleanup**
  - Rewrite stack (`app/SyntaxRewriting/`): unify `ContainerFrame` right-side slots into `cfRight :: [ContainerRightSlot]` (`VisitedSlot` | `PendingSlot`); route `commitMatchSequence` rejections cleanly; gate `DemandPhraseSyntax` via `leafAcceptsPhraseRestart`; generalize `SlotDeferredWork` (`DeferredCandidate` | `DeferredSequenceAdmission`), guard `SpeculationPartial` with `nodeHasDeferredCapture`, and check newly published/invalid declaration effects in `refreshSlot`; gate `namedBindingsFor`/`slotBindings` with `containerPropagatesNamedBindings` and deduplicate operand-refutation lookup; enforce single-authority module boundaries (`Container.hs` pure with private traversal helpers, unified `finalizeContainer`/`finalizeSequenceTree` in `Machine.hs`, `Suspend.hs` frame-scope helpers, `Admission.hs` `finalizeNodeEffects`/`admitBlockEffects`/`unadmittedBlockCaptureEffects`, leaf `Monad.hs` + centralized `initialOwnerCounter`/`syntheticOccurrence`, drop redundant `ScopedBodyFrame.sourceExpr`).
  - String/image, witness, `NameDomain`, generics & `Overload` (`src/DatraTypes/`): introduce single polymorphic `listSplits = zip <$> inits <*> tails` (deleting copies in `String.hs`, `NameDomain.hs`, and manual indexing in `Exact.hs`); share `distinctStrings`/`sharedPrefix`/`combineAllowed`, `Functor StringImage`/`mapStringImage`, and `Evaluation.Construction:asciiStringValue`; fix `stringFederationDistinctMembers` `EitherForm` handling, unify witness generation behind primitive/dependent-sum operations, and make `naturalLiteralTypeValue` structural; export `NameDomain` opaquely with `UnionNameDomain` overlap distribution, empty × infinite `finiteNameDomainKeys`, `concatNameDomain` normalization, `evaluatedTemplateSegmentNameDomain`, shared `expressionNameDomainWith`, and overlap-disjointness helpers moved from `Declaration/Admission.hs`; hoist `prepareGenericNameFamily`, route `FunctionArguments.hs`/`Function/Generics.hs` through `evaluatedIdentifierNameDomain`, propagate `Either InterpretingError` from `matchingDomainParameters`, simplify `Overload.hs`, and fix `FunctionType.hs` quadratic walks & `ChildScope`.
  - Closure, contextuals, `Inverse` & `Recursion` (`app/Evaluation/`): carry optional pre-known `Maybe DeclarationGroup` on `ContextualLevel` so `staticProviderStep` never forces lazy thunks; delete the 10-field `Resolver` callback record in favor of a 4-field `ClosureContext` + direct `Scope` fields; consolidate single authorities in `AST` (`functionTypeSignature`, `staticReferencePath`), `ContextualDeclaration` (`SyntaxBoundary` stripping, `bareContextualPrivateRole`), `Scoping` (`traverseScopedBlockCapture`/`Items`), and `Scope`/`Scope.Contextual` (`resolveContextualRoleInScope`, `isExpressionBlockDeclarationBranch`, `walkStaticProviderPath`, `scopedDeclarationHasNoCaptures`); pass `SelfClosureTarget` at `FunctionApplication`, replace frozen `SelfClosureTarget` booleans with scope-local queries, fix `?"_this"`/`?"_it"` & `Inverse.hs:activeNameDomain`, fix `ScopedExpression`/branch-provider/local-template-shadowing/`EitherType`-domain bugs, unify `Recursion.hs` alias walkers + `ContextualThis` occurrence identity + `SyntaxBoundary` stripping, and extract `app/Evaluation/Closure/SelfRecursion.hs` (exposed in `datra-haskell.cabal`).
  - Add Phase 2.5 ordinary-declaration regression tests; verify: `cabal build datra-runtime -f-liquid`, `cabal test datra-rewrite-stack-test -f-liquid`, and targeted `datra-interpreting-test` (`-f-liquid`).

- [ ] **Phase 3 — `EvalM`, `Declaration`/`Function` Splits & Issue 3 Memoization**
  - Introduce `EvalM` / `EvalEnv` / `EvalCapabilities` (`deferEval`, `captureEval`, `evalPreservingOwner`, `evalPreservingOwnerAt`, `capMemoizeDeclaration`) in `DatraTypes/Evaluation.hs`; delete `DeclarationInterpreter`, `ScopedInterpreter`, and `DeclarationScopeInstaller`; keep `Declaration/Branch.hs` and `Scope/Lookup.hs:selectDeclarationMemberInGroup` callable in `Either`.
  - Split `Evaluation/Declaration.hs` cleanly into `Evaluation/Declaration/Seed.hs`, `Evaluation/Declaration/Payload.hs`, `Evaluation/Declaration/Canonical.hs`, and `Evaluation/Declaration/Invoke.hs` (exposing them in `datra-haskell.cabal`); move `evaluateDeclarationScope*`/`dependentDeclarationFamilyValueForBindings` to `Evaluation/Scope/DependentDeclarations.hs`; move `validateExistentialPackage`/`genericReservationTarget` to `Function/Generics.hs`, collapse generic telescope walk (`prepareAndValidateProtectedDomain` using `authorizeProtectedValue`), and decompose `Function.hs`.
  - Upgrade `Inverse.hs` & `Scope/Lookup.hs` to `MaybeT`, `Expression/Block.hs` to `StateT` + `BlockSlot`, and replace bare `Bool` in `Projection.hs:sourceDeclarationProjections`.
  - Implement Issue 3: per-branch lazy `DeclarationNameEvidence` (reused by `Invoke`, `Projection`, `Resolver`) and `null resolving && null syntaxBindings`-gated `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (populated in `buildDeclarationScope` and via `tieFrameDeclarationsWith` hooks, updated at all 4 construction sites including `Speculate.hs:findGuardedDeferral`, reset in `retainPreparedWrapper`, gating parameterized/mixed-branch RHS memoization on `not . mayDependOnCaptures` across all branches' capture slots).
  - Add Phase 3 regression tests; verify: `cabal test datra-rewrite-stack-test -f-liquid` (confirming cyclic `from`/`range` runtime drops from ~2.45s), `datra-interpreting-test`, and `libs/std.datra` loading cleanly.

- [ ] **Phase 4 — Parser Bug Fixes, Pipeline/CLI Monads & Standalone Semantic Fixes**
  - Extract `app/Interpreting/Rewrite.hs` (`rewriteDatraSourceInScope`, `parseAndRewriteDatraSourceInScope`; expose in `datra-haskell.cabal` and re-export from `Interpreting/Source.hs`); fix `assignmentEitherExpressionWith`, `templateConcatenation`, `reverseSpecificationAfter`, and `CanonicalParsing.hs` digit-prefixed identifier lexing (`try`); upgrade `ModuleInputs.hs`/`LibraryFiles.hs`/`Interpreting/Source.hs` to `ExceptT`/`MaybeT` and `cli/Main.hs` to `CliM` + `CommonOptions` + `writeEvaluatedValue` (adding `transformers` to `exe:datra-haskell`).
  - Apply remaining standalone fixes: `specifyByDecision` in `TypeFamily.hs`, `optionalAssignmentValue` `canonicalResultsProveEqual`, distinct child identities across the 5 `Expression.hs` sites + `StringTemplate.hs` + `applyCallableToCaptures` + `prepareFunctionSignature`, strict `readFile'`, local-over-bundled module precedence via `isDoesNotExistError`, CLI `canonicalValueText` diagnostics (preserving `SourceSpan` on execute/evaluate errors) & `GenerateAst` `--locale`, and `Romanian.hs`/`English.hs` locale fixes.
  - Move `liftMaybeResult`/`unconsList` to `Evaluation/Expression/Protected.hs` (or `Evaluation/Expression/Optional.hs`) and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` to `src/DatraTypes/Evaluation/Value.hs` (re-exported via `DatraTypes`).
  - Add Phase 4 regression tests; run final cleanup check once: `cabal test all -f-liquid`.
