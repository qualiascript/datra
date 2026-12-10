# Rewrite Stack, Rule Admission, and Evaluation Refactoring Plan

This document specifies the design and phased implementation plan for resolving rule-declaration admission, speculation rollback diagnostics, and cyclic `let` evaluation performance, together with structural refactoring across `src/`, `app/`, and `test/` (monadic simplification, single-responsibility module splits, deduplication, dead-pathway deletion, and test alignment with production paths).

## Scope & Confirmed Design Decisions

- **Rule admission (Option A)**: `rule` declarations (`DeclarationRule`) are excluded from pairwise string-name disjointness (`requireDisjointAlternatives`) so syntax-category and precedence-ordered rules are admitted. Non-rule declarations retain pairwise disjointness for canonical presentation. Concrete string lookup skips non-stringifiable `rule` branches cleanly and still reports `OverlappingNames` on concrete same-frame collisions.
- **Speculation rollback boundary**: Whole-frame declaration admission runs *outside* `tryTransaction` rollback so frame admission errors propagate directly instead of rolling back valid cycle speculations into misleading `UnknownIdentifier` diagnostics.
- **Lazy per-scope memoization**: Memoize **both** zero-capture closed source declarations and capture-independent RHS expressions of parameterized declarations (including closed `rule` declarations), strictly gated on `null resolving`, alongside per-branch lazy schema caching in `DeclarationNameEvidence`.
- **Retained for future hookup**: `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) is kept intact for eventual `with_body` integration. Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
- **`Datra.do_body` and AST `FunctionBody` (`do` blocks) removal**: Remove the dead `Datra.do_body` rule from `libs/std.datra` (`rule \`do %(_b : Datra.Block?) yield %(_e : Datra.Expr)\` := ...`). Removing AST `FunctionBody` (`do` blocks) while keeping `ExpressionBlock` (`begin` blocks) also requires replacing the single remaining source-function construction path in `Expression.hs` / `Function.hs` / `libs/std.datra:40, 52-68` (see Section *`Datra.do_body` & AST `FunctionBody` Removal Inventory* below).
- **Execution**: Phases 0–4 in sequence, with targeted test runs after each phase and a single full suite run (`cabal test all -f-liquid`) at completion.

---

## Core Semantic Specifications (Issues 1–3)

### Issue 1: `rule` Admission and Concrete Lookup
- **`admitDeclarationNames`** (`app/Evaluation/Scope/DependentDeclarations.hs`): Attach lazy `DeclarationNameEvidence` to every declaration in the frame (preserving shared `declarationPreparedBranches` for `dependentDeclarationProjections`), but run pairwise `requireDisjointAlternatives` only across **non-`rule`** declarations. Non-rules keep canonical-presentation disjointness; `rule` declarations capturing syntax categories (`Datra.Expr`, `Datra.DeclarationExpression`), optional prefixes (`if %Bool then ... (else ...)?`), or non-stringifiable value types (`%Bool or %Bool`) are admitted.
- **`selectAdmittedDeclarationName`** (`app/Evaluation/Declaration/Admission.hs`): When matching a concrete string against an admitted `rule` branch whose `preparedNameImage` is non-stringifiable (`AmbiguousStringTemplate` or `TemporaryCanonicalPresentationUnavailable`), return `Right Nothing` (non-matching for concrete lookup) instead of failing.
- **`selectDeclarationMemberInGroup`** (`app/Evaluation/Scope/Lookup.hs`): Do not short-circuit on the first admitted match when unproved `rule` entries are present in the same frame; check remaining group members so concrete same-frame collisions report `OverlappingNames`.

### Issue 2: Speculation Rollback Boundary
- **`verifyDeferredSlots`** (`app/SyntaxRewriting/Stack/Speculate.hs`): Remove `admitBlockEffects` from `verifyDeferredSlots` and unexport `admitBlockEffects` from `app/SyntaxRewriting/Stack/Container.hs`. Retain refreshed `SelectedCandidate` values produced during verification and clear only verified deferred entries (not on partial progress).
- **`trySpeculateContainer`** (`app/SyntaxRewriting/Stack/Speculate.hs`): Keep only deferred-candidate verification inside `tryTransaction`, returning `Maybe (Either [ContainerSlot] [ContainerSlot])`. Run `finalizePublishingContainer` (which performs whole-frame admission) *outside* `tryTransaction` so frame admission errors propagate directly out of `StackM` instead of rolling back valid cycle speculations.
- **Candidate block-capture admission** (`app/SyntaxRewriting/Stack/Machine.hs`, `Suspend.hs`, `Speculate.hs`): Run candidate block-capture admission only at acceptance/commit time (not before `observeCandidateReturn`/`decidePreparedCandidate`), ensuring refuted candidates cannot fatally abort, woken candidates cannot bypass admission, and speculation does not swallow admission failures with `isRight`.

### Issue 3: Per-Scope Lazy Memoization
- **Per-branch lazy `DeclarationNameEvidence`** (`src/DatraTypes/Evaluation/Value.hs`): Store `[Either InterpretingError PreparedDependentDeclaration]` (per-branch lazy thunks) with `declarationPreparedBranches = sequence`, so branch-selected runtime calls (`prepareSelectedDeclarationBranch`) reuse cached branch schemas without forcing sibling branches.
- **`DeclarationEvaluationMemo`** on `ScopedDependentDeclaration` (`src/DatraTypes/Evaluation/Value.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly across `buildDeclarationScope` (`provisional` and `finalizedScoped`) and `tieFrameDeclarations`, and reset in `retainPreparedWrapper` (`app/Evaluation/Module.hs`).
  - Strictly gated on `null resolving` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): `implementationScope == captured`; memoize unconditionally when `null resolving`.
    - Parameterized source declarations (`not (null captures)`): memoize pre-application `implementationValue` when `null resolving` and the RHS does not reference captures, `ContextualIt` (`contextualRoleNames ContextualIt`), `Lookup`, `GenericIntroductionExpression`, or unqualified capture/contextual branch refs.
  - Reused in `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

---

## New Constructs & Monadic Architecture

### 1. Unified `EvalM` (`app/DatraTypes/Evaluation.hs`)
Replace manual 3–6 parameter threading (`evaluate`, `identity`, `scope`, `resolving`, `owner`, `installBody`, `selectCapture`) across `app/Evaluation/**`:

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

#### Hard Laziness Boundaries (Invariants)
1. **Pure cyclic `Scope` knots** (`installLocalDeclarationLayer`, `tieFrameDeclarations`, `buildDeclarationScope`): Keep knot tying in pure `let`-bindings; construct lazy thunks via `deferEval`, never via monadic bind (`<-`).
2. **Self-referential `Fun` / `ContextualThis`** (`Expression.hs`, `Scope/Contextual.hs`): Tie the recursive `Either` knot directly with `runReaderT`; never use `MonadFix` on `EvalM` (`Either`'s `MonadFix` is strict and blackholes).
3. **Lazy `Either` thunks** (`DeclarationNameAlternative`, `DeclarationNameEvidence`, `withDeclarationProvisionalSeed`, `FunctionApplication` argument thunk, `signatureStaticCodomain`): Always construct with `deferEval`.
4. **`src/DatraTypes` library closures** (`makeCheckedLazyMapValue`, `NamedMapProjection`, `EvaluatedFunction.functionPrepare`/`functionInvoke`, `withFunctionInverse`, `dependentArgumentTemplateTypeValue`): Cross into `Either InterpretingError` via `captureEval`, overriding call-time `evalIdentity` and `ScopeActivation` in `functionInvoke`.
5. **Two-phase `SelectMember`** (`Evaluation/Scope/Lookup.hs`): Keep `EvalM (Maybe (Either InterpretingError NamedMember))` so membership checks never force declaration bodies.

### 2. Specialized `StackM` (`app/SyntaxRewriting/Stack/Monad.hs`)
Replace the 18-field polymorphic `RewriteStackOperations failure` dictionary with a concrete environment:

```haskell
data StackEnv = StackEnv
  { envEvaluator  :: SyntaxEvaluator
  , envSourceSpan :: Maybe SourceSpan
  , envInitial    :: Scope
  , envMode       :: StackMode
  }

newtype StackM a = StackM (ReaderT StackEnv (StateT Natural (Either SyntaxRewriteFailure)) a)
```

The 12 constant operations are imported and called directly; `freshOwner` uses `state`; `Candidates.hs` helpers drop 5–6 callback parameters.

### 3. Local Monad & Typed-Combinator Upgrades
- **Typed `Traversable` protection** (`app/Evaluation/Scope/Protection.hs`): Generalize `runProtectedOperation` and `runProtectedOperationWithContract` to `Traversable t => ... -> t InterpretedValue -> (t InterpretedValue -> ...) -> ...` with `runProtected1` (`Identity`), `runProtected2` (`Pair`), and `NonEmpty` for `Expression/StringTemplate.hs`. Eliminates all 17 unreachable `_ -> Right neverValue` fallback branches.
- **`MaybeT (Either InterpretingError)`**: Flatten 12 nested `Nothing -> Right Nothing` staircases in `Evaluation/Inverse.hs` and simplify `selectFirstLayer` (`asum`) / `selectLexicalMember` in `Evaluation/Scope/Lookup.hs`.
- **`ReaderT` / `StateT` / `MaybeT`**:
  - `Evaluation/Closure.hs`: `ReaderT (ClosureEnv effect) (StateT ClosureState effect)` removes 3 threaded parameters from 5 recursive functions.
  - `prepareDependentDeclarationBranchWith`: `StateT Natural` + `traverse` removes duplicated `NonEmpty`/`[]` helpers.
  - `capturedBlockDeclarations` & `Candidates.hs:refreshCaptures`: `StateT` replaces manual tuple threading.
  - `Speculate.hs` (`trySpeculateContainer`, `verifyDeferredSlots`) & `Suspend.hs`: `MaybeT`, `guard`, `empty`.
  - `SyntaxRewriting.hs:decideCandidate`: `traverse checkCapture` in `Either`.
  - `ModuleInputs.hs`, `StandardLibrary.hs`, `Interpreting/Source.hs`, `LibraryFiles.hs`: `ExceptT` / `MaybeT` (`foldM`, `tryIO`).
  - `Main.hs`: `type CliM = ReaderT CliContext IO` carrying `(locale, errorPath)` + shared `writeEvaluatedValue`.

---

## Module Splits & Unified Abstractions

### Module Boundaries
1. **Break `Evaluation/Declaration.hs` (1,025 lines) and the `Scope <-> Declaration` cycle**:
   - `Evaluation/Declaration/Admission.hs` (leaf module): name-image preparation, Option A `rule`/non-`rule` disjointness admission, `selectAdmittedDeclarationName`.
   - `Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment.
   - `Evaluation/Declaration/Invoke.hs`: runtime branch invocation & family function construction.
   - Move `SyntaxEvaluator` to `app/DatraTypes/Evaluation.hs` (without the ignored `Scope` parameter on `observeSyntaxTarget`).
   - Move `tieFrameDeclarations`, `frameLayerScopeAt`, `installFrameLayer` from `Evaluation/Scope.hs` into `Evaluation/Scope/DependentDeclarations.hs` (which now imports only `Evaluation/Declaration/Admission.hs`).
   - Move `capturedBlockDeclarations` into `Evaluation/Expression/Block.hs`.
   - Decompose `createFunctionWithEvaluatedTypes` (`Evaluation/Function.hs`) into focused top-level `EvalM` helpers.
2. **Split `SyntaxRewriting/Stack/Monad.hs` (461 lines)**:
   - `SyntaxRewriting/Stack/Types.hs`: CEK zipper & suspended-node types.
   - Move capture-target predicates (`unwrapCaptureTarget`, `isBlockCaptureTarget`, `forwardsCapturePublications`) to `SyntaxRewriting/Capture.hs`.
   - Consolidate `DeclarationPublicationBlocked` lifecycle and pure AST shape reconstruction (`rebuildRewriteChildren`/`finalizeOrdinaryShape`).
3. **Parsing, CLI & Cabal**:
   - Extract `app/` into an internal Cabal sublibrary in `datra-haskell.cabal` (eliminating 4× module list duplication and 4× recompilation).
   - Extract `app/Parsing/Common.hs` (`spanned`/`located` shared between `Parsing.hs` and `CanonicalParsing.hs`, plus shared `.datra` extension helper).
   - Move `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `Main.hs` share one pipeline.
   - Move pure helpers (`liftMaybeResult`/`unconsList`, `appendProjections`/`appendOrdinalProjections`/`emptyProjection`) out of `Expression.hs` and `Declaration/Projection.hs` to their owning value modules.

### Unified Helpers
- **`ContextualRole.contextualRoleNames :: ContextualRole -> [String]`** (`src/DatraLanguage/ContextualRole.hs`): single authority for `[contextualSurfaceName role, contextualPrivateName role]`, shared by `Evaluation/Closure.hs` and `exprReferencesCaptures`.
- **`exprReferencesCaptures`** (`Evaluation/Inverse.hs` / shared): ~10-line traversal over `DatraLanguage.AST.expressionChildren` checking capture names, `contextualRoleNames ContextualIt`, `Lookup`, `GenericIntroductionExpression`, and unqualified `DeclarationBranchExpression`/`DeclarationBranchApplication` heads.
- **Declaration evaluation helpers**:
  - `evaluateDeclarationTarget` (unifies 4 copies of provisional-seeded schema evaluation + fixes missing provisional seeding in `Projection.hs:137`).
  - `materializeDeclarationBranch` (unifies `Declaration.hs:778` and `Projection.hs:144`).
  - `resolveStaticDeclarationBranch` (unifies `Expression.hs:657` and `Inverse.hs:365`).
  - `buildDeclarationCanonicalEvidence` (unifies `attachDeclarationCanonicalEvidence` and `requireDeclarationCanonicalEvidence`) and shared `DeclarationCanonicalWitness` wrapper.
  - `checkDistinctPairs` / `requireDisjointNameOverlap` (shared by `Function/Generics.hs` and `Declaration/Admission.hs`).
  - `scopeLocalDeclarationMembers` (shared by `Scope.hs` and `Scope/DependentDeclarations.hs`).
  - Unified telescope walk in `Function/Generics.hs` (collapsing back-to-back `validateGenericArgumentsExcept` + `prepareProtectedDomain` so ordinary parameter annotations are evaluated once per call; pure `keepSuccessful`, `isSubfederation`, and `reservationTarget`).
- **Rewrite stack & interpolation helpers**:
  - `Exact.hs`: share `captureBoundaries` and `stripLiteral` between `matchesExactSkeleton` and `matchExactSegments` (fixing trailing-capture `captureBoundaries [] text = [length text]` and short-circuiting empty `selected`).
  - `trySpliceIntoSequenceContainer` (3× in `Machine.hs`, fixing dropped rejections in `enterLineSplit` and `enterUngroupedSequence`).
  - `flattenSequenceExpressions` (3×), `publishedDeclarations` (5×), `CandidateRejectionDetails` smart constructor (2×), `RewriteOutcome` observation extraction (3×).
  - Unify `trySpeculateSubtree` with `unzipSuspendedSubtree`, and `rebaseThroughFrames` with `rebaseSingleFrame`; tighten `CandidateHeld` to `NonEmpty MissingDeclaration`.
  - Pass already-tied declarations from `admitBlockEffects` and avoid redundant `tieFrameDeclarations` in `processContainerWakes`.
  - Fix `installBlockPublications.stripLayer` to preserve `AdmittedDeclarations` on unaffected local layers.

---

## Deleted Pathways & Dead Code

1. **`RewriteStackOperations` 18-field dictionary** (`SyntaxRewriting/Stack/Monad.hs`) and exported `admitBlockEffects` (`Container.hs`).
2. **Ignored `Scope` parameter on `SyntaxEvaluator.observeSyntaxTarget`** (`Evaluation/Declaration.hs`, `Evaluation/Expression.hs`, `SyntaxRewriting.hs`).
3. **`Resolver.resolveContextualDepth`**, `contextualBoundDepth`, and the dead lookup branch in `Evaluation/Closure.hs:117-122` (keep the `_this n`/`_it n` short-circuit guard).
4. **`ScopedDependentDeclaration.scopedDeclarationFamilyCapturedScope`** (`src/DatraTypes/Evaluation/Value.hs`; `scopedDependentDeclarationFamilyScope = scopedDeclarationCapturedScope`).
5. **`DeclarationCanonicalEvidence.canonicalProjectName`** (`src/DatraTypes/Evaluation/Value.hs`; call `projectDeclarationSourceName` directly) and stored `canonicalPresentValue` closure (convert to a plain function).
6. **`ScopeHandoffDecision.RejectScopeProtection`** (`src/DatraTypes/Scope/Protection.hs`).
7. **`BlockExecutionResult.blockExecutionCompletedScope`** (`app/DatraTypes/Evaluation.hs` — return `InterpretedValue` directly from block execution; migrate the 3 test sites reading the discarded scope).
8. **`DependencyRoot.ContextualRoot ContextualRole`** narrowed to `ContextualThisRoot` (`app/DatraTypes/Closure.hs`).
9. **`DeclarationInterpreter`, `ScopedInterpreter`, `DeclarationScopeInstaller`**, and the 3-dummy-callback shim `evaluateDeclarationScopeWithoutContextualThis`.
10. **17 unreachable `_ -> Right neverValue` fallback branches** in protected operations.
11. **55-constructor `OperatorExpression` shadow ADT + `lower`** (`src/DatraLanguage/AST.hs:525-773`) replaced with direct `Expression -> Expression` lowering.
12. **Zero-caller dead symbols**: `declarationLiterals` (`StringInterpolation.hs`), `applicationSpine` (`Application.hs`), `completedCaptureRejections` (`SyntaxRewriting/Types.hs`), dead `AtlasMap`/`MapSequence` arms in `rebuildRewriteChildren` (`Container.hs`), `slotGetsOccurrence` (`Stack/Monad.hs`), `SymbolLiteral`, `StringTypeSymbol`, `GenericBoundMismatch`, `EvaluatedAsciiStringMember`, `MissingNativeArgument`, `RedundantAssignment`, vestigial `isCanonical :: Bool` in `DependentArgumentTypeSemantics`, `genericDomainToBodyHandoff` duplicate, redundant `Parsing.hs` aliases/rules (`eitherExpressionWithOperator`, `bareIdentifier`, `stringExpression`, `logicalLineBreak`, `arrowExpressionWithLayer`'s unused layer arg, `maybeThenExpressionFrom` constant tuple), and unused internal exports.
13. **`Datra.do_body` rule in `libs/std.datra:49-50`** (and AST `FunctionBody` / `do` blocks once its replacement for source functions is confirmed; see below).

---

## `Datra.do_body` & AST `FunctionBody` (`do` Blocks) Removal Inventory

Auditing `rule \`do %(_b : Datra.Block?) yield %(_e : Datra.Expr)\` := (Datra.Block?; Datra.Expr -> Datra.FunctionBody) Datra.do_body` reveals three distinct layers that must be kept clearly separated from `ExpressionBlock` (`begin` blocks, which are kept):

1. **Unimplemented `std.datra` rule (remove immediately)**:
   - `libs/std.datra:49-50`: `rule \`do %(_b : Datra.Block?) yield %(_e : Datra.Expr)\` := (Datra.Block?; Datra.Expr -> Datra.FunctionBody) Datra.do_body` — `Datra.do_body` does not exist in `app/DatraHost.hs`, and `app/Parsing.hs` already does not parse `do ... yield ...` into `FunctionBody`.
2. **AST `FunctionBody` (`do` blocks) — currently the *only* source-function AST path**:
   - **AST & syntax**: `AST.Expression.FunctionBody` (`src/DatraLanguage/AST.hs:276`), `FunctionBodyValue` (`AST.hs:568`), `ReservedWord.DoWord` (`AST/Reserved.hs:14`), `CanonicalParsing.hs:120` (`astBlock Reserved.DoWord FunctionBody`), `Pretty.hs:143-144`, `AST/Source.hs:59-60, 163`, `FunctionType.hs:62, 146`.
   - **Syntax rewriting**: `FunctionBodyContainer` / `FunctionBodySlot` (`SyntaxRewriting/Stack/Monad.hs:347, 353, 373, 380, 386`, `Container.hs:357-369`, `Machine.hs:475-476, 539-553`).
   - **Syntax capture**: `SyntaxCapture.hs:106-108` (`FunctionBodyAST -> FunctionBody {}`).
   - **Evaluation & closure/inverse**: `Evaluation/Expression.hs:368-390` (the *only* call site of `createFunctionWithEvaluatedTypes`), `Evaluation/Function.hs:238-254` (builds `FunctionSource` from `FunctionBody`), `Evaluation/Closure.hs:84, 145-150, 196`, `Evaluation/Inverse.hs:53, 424`.
   - **`libs/std.datra` consumers**: line 40–41 (`rule \`with %(List Datra.Expr) %(Datra.FunctionBody)\``) and lines 52–59, 66–68 (`List`, `InhabitedList`, `Just`, `Maybe`, `Stream`, `Collection`, `Args` all use `do ... yield ...`).
   - **Tests**: `FunctionTests.hs`, `ScopeTests.hs`, `ClosureCollectorTests.hs`, `DatraRewriteStackTests.hs`, `OverloadTests.hs` (`functionBodySpellingTests`, including `"begin block is not a function body"`), `ValInjectivityTests.hs`, `DatraInterpretingTests.hs`, `DatraParsingTests.hs`, `DatraTypesTests.hs`, `StandardLibraryTests.hs`, `DatraTypeLawTests.hs`.
3. **Runtime `FunctionBody` values (distinct from AST `do` blocks — currently used by `DatraHost`)**:
   - `makeFunctionBodyValue` / `makePrimitiveFunctionBody` / `interpretedFunctionBody` (`src/DatraTypes/Evaluation/Value.hs:610-656`), `FunctionBodySemantics` / `CanonicalFunctionBody` (`Value/Semantics.hs:110, 164, 227, 260`), `FunctionBodyAST` (`Evaluation/DatraType.hs:29`), `TypeFamily/Primitive.hs:39-40`, `DatraHost.hs:46, 58-63` (`Datra.FunctionBody`, `let_body`, `def_body`, `rule_body`, `parse_natural_body`, `from_body`, `range_body`), `Evaluation/Function.hs:336-360` (`applyFunction` combining `(sig) body` via `interpretedFunctionBody`), and `Evaluation/Declaration.hs:536` (`selectSeededValue`).

> **Prerequisite for deleting Layer 2 (AST `FunctionBody`)**: `ExpressionBlock` (`begin ... yield ...`) is not yet wired to construct source functions (`(sig) (begin ... yield ...)` fails today because `Datra.begin` closes over the caller scope immediately and `applyFunction` only matches `interpretedFunctionBody`). Deleting `AST.FunctionBody` therefore requires confirming the replacement source-function representation (e.g., unifying source function bodies onto `ExpressionBlock` / `begin`, or keeping runtime primitive function bodies via `makePrimitiveFunctionBody` while replacing AST `FunctionBody`).

---

## Standalone Bug Fixes (Phase 4)

- `src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs:22-23`: `specifyExpressionBlock` returns `Right source` instead of erasing the block with `Right target`.
- `app/Evaluation/Expression.hs:563-566`: `checkedBinary` evaluates operands with `interpretAt 0` / `interpretAt 1` (and `binaryComparison` delegates to `checkedBinary`).
- `app/Parsing.hs:401-421, 438-442`: Fix `templateConcatenation` pre-parsing `MapConcatenation` before right-associative `mapOperatorTable`; align `reverseSpecificationAfter` to emit `ReverseMapSpecification`.
- `app/LibraryFiles.hs:27` & `app/ModuleInputs.hs:76`: Replace lazy `readFile` inside `try` with strict file reading; check `resolveFileModule` before `bundledLibrary` so local paths (e.g. `./local/std.datra`) are not hijacked.
- `app/Main.hs:274-304`: Route `canonicalValueText` errors through `diagnosticOrFail` instead of raw `show`; honor `localeOption` in `GenerateAst`.
- `src/DatraLanguage/Diagnostics/Locales/Romanian.hs:488`: Translate `valueKind FunctionValueKind`.

---

## Test Migrations, Removals, and New Coverage

### Migrations & Removals
- **`test/DatraRewriteStackTests.hs`**:
  - Migrate the **7 inline `observeSyntaxTarget` mock tests** (`testCaptureTargetObservationReuse`, `testNonLetDoesNotWakeEarlierSlot`, `testOutOfOrderSourceVisibility`, `testUnrelatedLetDoesNotWakeSuspended`, `testWakePreservesIntermediateScopes`, `testDeltaOnlySpeculativeVerification`, `testValidCycleAlongsideGenuinelyMissingIdentifier`), **2 `rewriteTestSyntax` deferral tests** (`testDeferredCaptureDoesNotAdvance`, `testCaptureWakePreservesCompletedPrefix`), and **3 stubbed `\_ _ _ _ -> Right anyTypeValue` tests** (`testSelectedReturnObservationReuse`, `testTerminalRewriteRejectionEvidence`, `testCaptureValueObservationReuse`) to place rules in the real lexical `AtlasMap` and run through real `syntaxEvaluator` (wrapping with an `IORef` counter only where call counts are asserted).
  - Fix **`testAcceptedOperandMatch`** and **`testHeldOperandMatch`** to bind `operand_type` in the rule's lexical scope (matching production's lexical capture-schema rule) and test caller bindings / `let unlock` through the operand's argument expression. Delete `rewriteTestSyntax`.
- **`test/Datra/Interpreter/ClosureCollectorTests.hs`**:
  - Delete obsolete `testContextualDepth` (`445-457`) and `resolveContextualDepth` from `emptyResolver`.
  - Migrate the 12 synthetic `Resolver Identity` mock tests (`207-373`, `459-475`) to run through `evaluateExpressionInScope` / `executeExpressionBlock` + real `closureResolver` (resolving `testQualifiedRoot`/`testSharedRoot` divergence from production).
- **`test/Datra/Interpreter/ScopeTests.hs`** & **`test/Datra/Interpreter/ValInjectivityTests.hs`**:
  - Keep `WithExpression` tests (since `WithExpression` is retained for `with_body`).
  - Move `"ordinary declaration lookup preserves a block value"` out of `withExpressionTests`; fix `blockScope` (`548-551`) and `moduleScope` (`750-755`) misuse of `ContextualDeclarationLayer ContextualIt` to use ordinary scopes/blocks; replace hand-built `EvaluatedFunction` (`1297-1307`) with a real evaluated function; remove `RejectScopeProtection` test (`1344`); migrate the 3 `blockExecutionCompletedScope` assertions (`ScopeTests.hs:470, 1200`, `ValInjectivityTests.hs:467`) to real block/expression evaluation.
- **`test/Datra/TestSupport.hs`**: Consolidate duplicated `parseDatra`, `parseDatraAst`, `renderParseFailure`, `ref`, `templateLiteral`, `testStringTemplate`, and `assertAstRoundTrip` from `DatraParsingTests.hs` and `DatraRewriteStackTests.hs`, and route `evaluateClosedLocatedExpression` through `Runtime.evaluateLocatedInScope`.

### New Regression Tests (Ordinary Declarations, No `std.datra` Dependency)
- **Phase 1**: Speculative container failing frame admission propagates the real admission error (e.g. duplicate non-rule names, invalid schema) instead of rolling back to `UnknownIdentifier`; dropped rejections preserved across `enterLineSplit`/`enterUngroupedSequence`; `verifyDeferredSlots` preserves refreshed selections; candidate block-capture admission does not abort on refuted candidates and is enforced on wake; `Exact.hs` trailing-capture decoding.
- **Phase 2**: Syntax-category (`Datra.Expr`), optional-prefix (`if ... (else ...)?`), and non-stringifiable (`%Bool or %Bool`) `rule` declarations admitted alongside non-rules; overlapping non-rules still rejected with `OverlappingNames` / canonical presentation disjointness; concrete same-frame `rule` collision reports `OverlappingNames`; concrete string lookup matching a `rule`'s literal skeleton skips non-stringifiable `rule` branches cleanly; coverage across optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
- **Phase 3**: Self-referential / mutually-recursive cyclic `let` chain (zero-capture and parameterized capture-independent RHS) evaluates in linear rather than multiplicative work; cyclic error reports cleanly without `<<loop>>`; `exprReferencesCaptures` catches `contextualPrivateName ContextualIt` and `Lookup`.
- **Phase 4**: `specifyExpressionBlock` preserves concrete source block; `checkedBinary` distinct child identities; right-associative `templateConcatenation` and `<~`; local file resolution precedence over bundled library name.

---

## Phased Execution Checklist

- [ ] **Phase 0 — Cabal Sublibrary, Dead-Pathway Removal & Test Alignment**
  - Extract `app/` internal sublibrary in `datra-haskell.cabal`.
  - Remove `rule \`do ... yield ...\` := ... Datra.do_body` from `libs/std.datra` (and remove/migrate AST `FunctionBody` per confirmed source-function replacement design).
  - Delete `resolveContextualDepth`, ignored `Scope` param on `observeSyntaxTarget`, `scopedDeclarationFamilyCapturedScope`, `canonicalProjectName` (plain `presentCanonicalValue`), `RejectScopeProtection`, `BlockExecutionResult.blockExecutionCompletedScope`, `ContextualRoot` payload.
  - Migrate tests in `DatraRewriteStackTests.hs`, `ClosureCollectorTests.hs`, `ScopeTests.hs`, `ValInjectivityTests.hs`, and consolidate `TestSupport.hs`.
  - Verify: `cabal test datra-rewrite-stack-test datra-interpreting-test -f-liquid`.

- [ ] **Phase 1 — Issue 2 (Speculation Rollback) & `SyntaxRewriting` Stack Refactor**
  - Replace `RewriteStackOperations` with `StackM`/`StackEnv`; split `SyntaxRewriting/Stack/Types.hs`; move capture predicates to `Capture.hs`.
  - Fix rollback boundary (`finalizePublishingContainer` outside `tryTransaction`), `verifyDeferredSlots` selection refresh, commit-time `stackAdmitCandidate`, `trySpliceIntoSequenceContainer` rejection preservation, `Exact.hs` trailing capture, `CandidateHeld` `NonEmpty`, subtree/rebase unifications, and `StackM`/`MaybeT`/`StateT` cleanups.
  - Add Phase 1 regression tests; verify: `cabal test datra-rewrite-stack-test -f-liquid`.

- [ ] **Phase 2 — Issue 1 (`rule` Admission Option A) & `Declaration`/`Scope` Split**
  - Extract `Evaluation/Declaration/Admission.hs`; move `SyntaxEvaluator` to `DatraTypes/Evaluation.hs` and frame-tying helpers to `Scope/DependentDeclarations.hs`.
  - Implement Option A in `admitDeclarationNames`, `selectAdmittedDeclarationName`, and `selectDeclarationMemberInGroup`.
  - Unify `evaluateDeclarationTarget` (fixing `Projection.hs:137`), `materializeDeclarationBranch`, `resolveStaticDeclarationBranch`, `checkDistinctPairs`, `scopeLocalDeclarationMembers`; fix `stripLayer` preserving `AdmittedDeclarations`; avoid redundant `tieFrameDeclarations` in `processContainerWakes`.
  - Add Phase 2 regression tests; verify: `cabal test datra-interpreting-test datra-rewrite-stack-test -f-liquid`.

- [ ] **Phase 3 — `EvalM`, Local Monads & Issue 3 (Lazy Per-Scope Memoization)**
  - Implement `Traversable` protection combinators (`Protection.hs`), `MaybeT` (`Inverse.hs`, `Scope/Lookup.hs`), `StateT` (`prepareDependentDeclarationBranchWith`, `capturedBlockDeclarations`), `ReaderT` (`Closure.hs`), `contextualRoleNames`, and `expressionChildren`-based `exprReferencesCaptures`.
  - Collapse duplicated generic telescope walk in `Function/Generics.hs`; split `Declaration/Canonical.hs`, `Declaration/Invoke.hs`, and `createFunctionWithEvaluatedTypes`.
  - Migrate evaluation modules to `EvalM` with `deferEval`/`captureEval` preserving all 5 laziness boundaries.
  - Add per-branch lazy `DeclarationNameEvidence` and `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (zero-capture + capture-independent RHS, strictly gated on `null resolving`, reset in `retainPreparedWrapper`).
  - Add Phase 3 regression & performance tests; verify: `cabal test datra-interpreting-test datra-rewrite-stack-test -f-liquid`.

- [ ] **Phase 4 — Outer Pipeline Monads, Standalone Bug Fixes & Remaining Dead Code**
  - Extract `Parsing/Common.hs`; unify `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs`; apply `ExceptT`/`MaybeT`/`CliM` to `ModuleInputs`, `StandardLibrary`, `Interpreting/Source`, `LibraryFiles`, `Main`.
  - Apply standalone bug fixes (`specifyExpressionBlock`, `checkedBinary`, `Parsing.hs`, `LibraryFiles`/`ModuleInputs`, `Main.hs`, `Romanian.hs`).
  - Delete `OperatorExpression` shadow ADT + `lower` and remaining verified 0-caller symbols.
  - Add Phase 4 regression tests; verify with single final full run: `cabal test all -f-liquid`.
