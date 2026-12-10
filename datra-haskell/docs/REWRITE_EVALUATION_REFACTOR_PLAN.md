# Rewrite Stack, Rule Admission, and Evaluation Refactoring Plan

This document specifies the design and phased implementation plan for resolving rule-declaration admission, speculation rollback diagnostics, and cyclic `let` evaluation performance, together with structural refactoring across `src/`, `app/`, and `test/` (monadic simplification, single-responsibility module splits, deduplication, dead-pathway deletion, and test alignment with production paths).

## Scope & Confirmed Design Decisions

- **Rule admission (Option A)**: `rule` declarations (`DeclarationRule`) are excluded from pairwise string-name disjointness (`requireDisjointAlternatives`) so syntax-category and precedence-ordered rules are admitted. Non-rule declarations retain pairwise disjointness for canonical presentation. Concrete string lookup skips non-stringifiable `rule` branches cleanly and still reports `OverlappingNames` on concrete same-frame collisions.
- **Speculation rollback boundary**: Whole-frame declaration admission runs *outside* `tryTransaction` rollback so frame admission errors propagate directly instead of rolling back valid cycle speculations into misleading `UnknownIdentifier` diagnostics.
- **Lazy per-scope memoization**: Memoize **both** zero-capture closed source declarations and capture-independent RHS expressions of parameterized declarations (including closed `rule` declarations), strictly gated on `null resolving`, alongside per-branch lazy schema caching in `DeclarationNameEvidence`.
- **Retained for future hookup**: `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) is kept intact for eventual `with_body` integration. Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
- **Source function bodies unified onto `ExpressionBlock` (`begin`) & `AST.FunctionBody` (`do`) deleted**: Delete `Datra.do_body` from `libs/std.datra`, delete `AST.FunctionBody` (`do` blocks), `DoWord`, `FunctionBodyContainer`/`FunctionBodySlot`/`FunctionDeclSlot`, `SyntaxCategory.FunctionBodyAST`, and `Datra.FunctionBody`. Source functions attach `EvaluatedExpressionBlock` (`begin ... yield ...`) to an explicit `FunctionTypeExpression` (`->`), using `-> Any` in `libs/std.datra` where codomains are unconstrained. Primitive host function bodies (`Datra.let_body`, `def_body`, `rule_body`, `parse_natural_body`, `from_body`, `range_body`) move to a dedicated non-syntax `PrimitiveFunctionBodyPrimitive`.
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
1. **Closure & Contextual (`this`/`it`) Single-Responsibility Split**:
   - `src/DatraLanguage/AST.hs`: export `stripSyntaxBoundary` and `functionTypeSignature` (eliminating duplicate `unwrapFunctionType`/`unwrapSyntaxBoundary` loops).
   - `src/DatraLanguage/ContextualRole.hs`: single authority for role names via `contextualRoleNames :: ContextualRole -> [String]`.
   - `src/DatraLanguage/ContextualDeclaration.hs`: single authority for contextual accessor syntax via `contextualAccessRole :: Expression -> Maybe (ContextualRole, Natural)` (recognizing `_this n`/`_it n` and empty-map depth-0 calls), with `isContextualAccessOf` defined in terms of it.
   - `src/DatraTypes/FunctionSource.hs`: `functionSourceHasEqualityEvidence (ContextualFunctionSource _ _) = False` so live contextual accessor functions never falsely prove equality across distinct contextual stacks.
   - `src/DatraTypes/Evaluation/SyntaxCapture.hs` (re-exported from `DatraTypes`): single authority for `isBlockCaptureTarget :: InterpretedValue -> Bool` alongside `isDeclarationExpressionTarget`.
   - `app/Evaluation/Scope/Contextual.hs`: owns runtime contextual layer inspection and isolation (`contextualLayerRole`, `isContextualLayer`, `isolateContextualScope`), replacing duplicated `filter (isJust . dependentDeclarationLayerIdentity)` expressions.
   - `app/Evaluation/Scope/Frame.hs`: cycle-free leaf owning frame-level `let` knot-tying (`DeclarationPublication`, `tieFrameDeclarations`, `frameLayerScopeAt`, `installFrameLayer`), shared by `Evaluation/Expression/Block.hs`, `Evaluation/Scope/DependentDeclarations.hs`, and `SyntaxRewriting/Stack/Container.hs`.
   - `app/Evaluation/Scope.hs`: owns declaration-family opening/wrapping (`dependentDeclarationsForValue`, `openDeclarationProvider`, `dependentDeclarationFamilyValue`) alongside `extendOpenedDependentDeclarations`, removing unnecessary dependencies on `Evaluation/Scope/DependentDeclarations.hs` from `Evaluation/Closure/Resolver.hs` and `Evaluation/Expression/Block.hs`.
   - `app/Evaluation/Declaration/Branch.hs`: holds `prepareDependentDeclarationBranchWith` (shared by `Evaluation/Declaration.hs` and `Evaluation/Closure/Resolver.hs` without introducing an import cycle with `Evaluation/Function.hs`).
   - `app/DatraTypes/Closure.hs`: drops `DependencyRoot` (`type DependencyPath = NonEmpty String`), replaces raw `Int -> effect [Bool]` with structural `CaptureScoping = ExpressionCapture | BlockCapture` via `classifyBranchCaptures :: DeclarationBranchReference Expression -> [Expression] -> effect [(CaptureScoping, Expression)]`, and groups closure inputs into `BlockClosureTarget` and `FunctionClosureTarget`.
   - `app/Evaluation/Closure.hs`: pure AST closure traversal in `ReaderT (ClosureEnv effect) (StateT ClosureState effect)` with no scope, syntax-category, or native-hook imports; tracks per-role local contextual depth (`envContextualDepths`) across every construct that binds `this` (`ExpressionBlock`/`begin`, `Fun`) or `it` (function body, `MaybeThen`, `DependentArgument` name-family, parameterized `DependentDeclaration` implementation); marks free outer contextual references (`_role d` with `d >= localDepth role`, including via ordinary `def rule this := _this 0` and transitive aliases) unclosed so closures over distinct outer contextual values never falsely prove equality; unifies `closeBlockItems` and `closeFunctionSignature`.
   - `app/Evaluation/Closure/Resolver.hs`: thin adapter bridging `(ScopedInterpreter, ResolutionStack, Scope)` to `Resolver (Either InterpretingError)`, delegating `classifyBranchCaptures` uniformly to `resolveStaticDeclarationBranch` + `prepareDependentDeclarationBranchWith` + structural `pairBranchCaptures` + `isBlockCaptureTarget` (no `Int` indices, no `ExpressionBlockDeclarationHook` special-case, falling back to `ExpressionCapture` when a schema is deferred/unavailable).
   - `app/Evaluation/Expression/Block.hs`: single authority for `ExpressionBlock` semantics (no `WithExpression`): owns `constructExpressionBlock` (moving `ExpressionBlockDeclarationHook` construction, `capturedBlockDeclarations`, and lazy `closeExpressionBlockWith` out of `Evaluation/Declaration.hs`), `resolveExpressionBlock` (single live-origin vs `replayClosedBlockScope` dispatch shared by `executeExpressionBlockAt` and `Evaluation/Function.hs`), `replayClosedBlockScope`, and `executeExpressionBlockAt`. Move `evaluateWithExpressionAt` to `Evaluation/Expression/With.hs` (breaking the `Block -> Scope.DependentDeclarations -> Declaration -> Function -> Block` module cycle into a strict acyclic DAG).
2. **Syntactic Scoping & Standalone-Identifier Boundary Hygiene (`src/DatraLanguage/Scoping.hs`)**:
   - **`src/DatraLanguage/Scoping.hs`**: single pure AST authority for static lexical scoping and binder extraction:
     - `staticIdentifierNames :: IdentifierExpression Expression -> [SimpleIdentifierString]` (recursing through `SyntaxBoundary`, `OptionalType`, `EitherType`, `IdentifierExpression`), `declarationStaticNames`, `domainParameterNames :: Expression -> [SimpleIdentifierString]`, `hasPrivateStaticIdentifier`, and `dependentArgumentParts` / `staticDependentArgument`.
     - `ScopedChild` + `traverseScopedExpressionChildren` (backed by `traverseExpressionChildren` for all non-scoping constructors), owning every AST lexical and contextual (`this`/`it`) scope boundary (`Fun`, `MaybeThen`, `DependentArgument`, `FunctionApplication` with `functionTypeSignature`, `FunctionTypeExpression`, `DeclarationExpression` with branch captures and local `ContextualIt`, and `ScopedExpression` provider).
   - **Shared consumers & evaluated outer parameters**: Both `app/Evaluation/Closure.hs` and `app/Evaluation/Inverse.hs` (`exprReferencesCaptures`) consume `DatraLanguage.Scoping`, eliminating 65+ lines of constructor boilerplate and `Inverse.hs`'s `goDecl` scoping drift. `app/Evaluation/Function.hs` passes already-evaluated parameter names (`parameterBindings schema`) into `FunctionClosureTarget` so outer functions do not rely on static AST extraction; `domainParameterNames` handles nested unevaluated signatures. Delete `bindingNames`, `declarationBindingNames`, `parameterNames`, `parameterNamesFrom`, `genericLiteralNames`, and dead `bodyDeclaration`/`retainDeclaration` in `AST.hs:traverseExpressionWith`.
   - **Eliminate over-restrictive `literalIdentifierName` / `dependentDeclarationSingletonName` dependencies**:
     - `src/DatraTypes/Evaluation/Value.hs` (`evaluatedInputSemantics`) & `Value/Semantics.hs`: carry `IdentifierExpression Expression` (`dependentDeclarationBindingHead`) instead of `SimpleIdentifierString` in `FunctionSemantics`/`CanonicalFunction`/`ExpressionBlockSemantics`/`CanonicalExpressionBlock` so captured multi-branch and template declarations remain structurally comparable.
     - `app/Evaluation/Expression/Lookup.hs` (`scopeLookupKeys`): enumerate all static literal keys via `staticIdentifierNames` rather than restricting to singleton names.
     - `app/Evaluation/Scope.hs` (`scopedDeclarationHasNoCaptures`), `app/Evaluation/Expression.hs` (`declarationSelf`), & `app/Evaluation/Expression/Recursion.hs` (`lazyRecursivePrefix`, `isContextualDeclarationReference`): guard on zero-capture declarations rather than singleton names.
     - `app/Evaluation/Scope/Lookup.hs` (`selectForwardedDeclarationSyntax`): match with `isBoundDeclarationSyntax candidate && declarationAcceptsName candidate name`.
     - `app/Parsing.hs` & `app/CanonicalParsing.hs`: share `hasPrivateStaticIdentifier` (and use it in `FunctionArguments.hs:validateArgumentativeMapName` for private multi-branch optional parameters).
     - `app/SyntaxRewriting/Stack/Monad.hs` (`blockedPublicationFor`) & `app/SyntaxRewriting.hs` (`precedingCauses`): carry `blockedPublicationHead :: IdentifierExpression Expression` on `BlockedDeclarationPublication` and match against `staticIdentifierNames`.
     - `src/DatraTypes/StringInterpolation.hs`: delete zero-caller `declarationLiterals`.
   - **Retained standalone-identifier boundaries** (the only sites matching a single standalone identifier): `Evaluation/Module.hs` (`prepareModule`, sole caller of `dependentDeclarationSingletonName`), `StringInterpolation.hs` (`declarationBranchMatcherPlan`/`declarationBranchApplication` via `dependentDeclarationBranchSimpleIdentifier`, and `captureDescriptor`), `SyntaxRegion.hs` (bare lexeme rendering), `Expression.hs:interpretDependentArgumentName` (fast path before `interpretDependentArgumentNameFamily`), `Inverse.hs` & `ValueImage.hs` (standalone tagged assignment inverse), `staticDependentArgument` in `FunctionArguments.hs`/`Generics.hs`/`FunctionType.hs`, and runtime concrete-value `simpleIdentifierName` (`Value.hs`, `Access.hs`, `Protected.hs`).
3. **Break `Evaluation/Declaration.hs` (995 lines), `Evaluation/Expression.hs` (684 lines), and `Evaluation/Function.hs` (445 lines) along clean single responsibilities**:
   - `Evaluation/Declaration/Admission.hs` (leaf module): name-image preparation, Option A `rule`/non-`rule` disjointness admission, `selectAdmittedDeclarationName`.
   - `Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment.
   - `Evaluation/Declaration/Invoke.hs`: structural syntax capture, runtime branch invocation, family function construction, and unified provisional cyclic seeding (`withDeclarationProvisionalSeed` + `seedCallableValue`, handling both `interpretedFunctionBody` and `interpretedExpressionBlock` uniformly across signature evaluation and declaration lookup/invocation).
   - `Evaluation/Syntax.hs`: rewrite-time `SyntaxEvaluator` adapter (`syntaxExpressionType`, `comparisonType`, `syntaxEvaluator`, `invokeSelectedSyntax`), separating rewrite-time type-observation policy from `Evaluation/Expression.hs`. Move `SyntaxEvaluator` type to `app/DatraTypes/Evaluation.hs` (without the ignored `Scope` parameter on `observeSyntaxTarget`).
   - `Evaluation/Identifier.hs`: absorb `interpretDependentArgumentName` and `interpretDependentArgumentNameFamily` from `Evaluation/Expression.hs` alongside `interpretIdentifierExpression`, `interpretSimpleDependentArgument`, and `identifierNameRuleEvidence`.
   - `Evaluation/Function/Generics.hs`: absorb existential (`^`) dependent-sum package validation (`validateExistentialPackage`) and generic-family envelope reservation (`genericReservationTarget`) from `Evaluation/Function.hs` alongside `splitExistentialRow`, `genericFamilyEnvelope`, and `genericFunctionCoalizedMapView`.
   - `Evaluation/Function.hs`: decompose `createFunctionWithEvaluatedTypes` into focused top-level `EvalM` helpers, and separate signature-body attachment (`attachBodyToSignature` for both `EvaluatedExpressionBlock` and `PrimitiveFunctionBody`) from overloaded call dispatch in `applyFunction`.
   - `Evaluation/Scope/DependentDeclarations.hs`: owns `buildDeclarationScope`, `admitDeclarationNames`, `installBlockPublications`, `publishedDeclarations`, and (once `EvalM` lands) `evaluateDeclarationScope*` / `dependentDeclarationFamilyValueForBindings`, importing only `Evaluation/Scope.hs`, `Evaluation/Scope/Frame.hs`, and `Evaluation/Declaration/Admission.hs`.
4. **Split `SyntaxRewriting.hs` (491 lines) and `SyntaxRewriting/Stack/Monad.hs` (461 lines)**:
   - `SyntaxRewriting/Observe.hs`: candidate semantic observation, `expectedHole`, `decideCandidate`, `branchCapture`, `bindingsFromObservation`, `candidateApplication`.
   - `SyntaxRewriting/Admission.hs`: `declarationEffectsForOutcome`, `modifierPresentations` (canonical witness unwinding), `admitCandidateBlockCaptures`, `admitRewrittenDeclarations`, and blocked-publication cause attribution (`precedingCauses`, `expectsDeclarationResult`).
   - `SyntaxRewriting.hs`: thin public entrypoints (`rewriteStandaloneSyntax`, `rewriteResourceSyntaxLocated`) and `StackEnv` wiring.
   - `SyntaxRewriting/Stack/Types.hs`: CEK zipper & suspended-node types.
   - Move `forwardsCapturePublications` to `SyntaxRewriting/Capture.hs` (deleting duplicate `unwrapCaptureTarget` / `isBlockCaptureTarget` in `SyntaxRewriting.hs`).
   - Consolidate `DeclarationPublicationBlocked` lifecycle and pure AST shape reconstruction (`rebuildRewriteChildren`/`finalizeOrdinaryShape`).
5. **Parsing, CLI & Cabal**:
   - Extract `app/` into an internal Cabal sublibrary (`datra-runtime`) in `datra-haskell.cabal` (eliminating 4× module list duplication and 4× recompilation).
   - Extract `app/Parsing/Common.hs` (`spanned`/`located` shared between `Parsing.hs` and `CanonicalParsing.hs`, plus shared `.datra` extension helper).
   - Move `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `Main.hs` share one pipeline.
   - Move pure helpers (`liftMaybeResult`/`unconsList`, `appendProjections`/`appendOrdinalProjections`/`emptyProjection`) out of `Expression.hs` and `Declaration/Projection.hs` to their owning value modules.

### Unified Helpers
- **`ContextualRole.contextualRoleNames`** (`src/DatraLanguage/ContextualRole.hs`) & **`ContextualDeclaration.contextualAccessRole`** (`src/DatraLanguage/ContextualDeclaration.hs`): single authority for `this`/`_this`/`it`/`_it` names and accessor forms, shared by `Evaluation/Closure.hs`, `Evaluation/Inverse.hs` (fixing missed `_it 0` in `slotNameSet` and `analyzeExpressionInverter`), and `Evaluation/Identifier.hs`.
- **`DatraLanguage.Scoping`** (`src/DatraLanguage/Scoping.hs`): single authority for `staticIdentifierNames`, `declarationStaticNames`, `domainParameterNames`, `hasPrivateStaticIdentifier`, `staticDependentArgument`, and `traverseScopedExpressionChildren`, consumed by `Evaluation/Closure.hs`, `Evaluation/Inverse.hs`, `Parsing.hs`, `CanonicalParsing.hs`, `FunctionArguments.hs`, `Function/Generics.hs`, `FunctionType.hs`, `Expression/Lookup.hs`, and `SyntaxRewriting.hs`.
- **`resolveExpressionBlock`** (`app/Evaluation/Expression/Block.hs`): single authority for live-origin vs `replayClosedBlockScope` dispatch, shared by `executeExpressionBlockAt` and `Evaluation/Function.hs`.
- **`seedCallableValue` / `withDeclarationProvisionalSeed`**: single authority for cyclic declaration provisional seeding across `Evaluation/Declaration` and `Evaluation/Expression` (covering both `PrimitiveFunctionBody` and `EvaluatedExpressionBlock` bodies).
- **`exprReferencesCaptures`** (`Evaluation/Inverse.hs`): ~15–20 line leaf predicate over `DatraLanguage.Scoping.traverseScopedExpressionChildren` checking free capture names, unshadowed `ContextualIt` (`contextualAccessRole` and `contextualRoleNames ContextualIt` at local `ContextualIt` depth 0), `Lookup`, `GenericIntroductionExpression`, and unqualified `DeclarationBranchExpression`/`DeclarationBranchApplication` heads.
- **Declaration evaluation helpers**:
  - `evaluateDeclarationTarget` (unifies 4 copies of provisional-seeded schema evaluation + fixes missing provisional seeding in `Projection.hs:137`).
  - `materializeDeclarationBranch` (unifies `Declaration.hs:778` and `Projection.hs:144`).
  - `resolveStaticDeclarationBranch` (`Evaluation/Scope.hs`, unifies `Expression.hs`, `Inverse.hs`, and `Closure/Resolver.hs`).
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
3. **`Resolver.resolveContextualDepth`**, `contextualBoundDepth`, **`DependencyRoot` (`AmbientRoot`/`ContextualThisRoot`)**, **`FixedThisBound`**, **`explicitSelf`** in `Evaluation/Function.hs`, dead **`closeExpression`**, and the erroneous `FunctionApplication (IdentifierReference name) (EllipsisNatural 0)` arm in `Evaluation/Closure.hs:referencePath`.
4. **`ScopedDependentDeclaration.scopedDeclarationFamilyCapturedScope`** (`src/DatraTypes/Evaluation/Value.hs`; `scopedDependentDeclarationFamilyScope = scopedDeclarationCapturedScope`).
5. **`DeclarationCanonicalEvidence.canonicalProjectName`** (`src/DatraTypes/Evaluation/Value.hs`; call `projectDeclarationSourceName` directly) and stored `canonicalPresentValue` closure (convert to a plain function).
6. **`ScopeHandoffDecision.RejectScopeProtection`** (`src/DatraTypes/Scope/Protection.hs`).
7. **`BlockExecutionResult.blockExecutionCompletedScope`** (`app/DatraTypes/Evaluation.hs` — return `InterpretedValue` directly from block execution; migrate the 3 test sites reading the discarded scope).
8. **`DeclarationInterpreter`, `ScopedInterpreter`, `DeclarationScopeInstaller`**, and the 3-dummy-callback shim `evaluateDeclarationScopeWithoutContextualThis`.
9. **17 unreachable `_ -> Right neverValue` fallback branches** in protected operations.
10. **55-constructor `OperatorExpression` shadow ADT + `lower`** (`src/DatraLanguage/AST.hs:525-773`) replaced with direct `Expression -> Expression` lowering.
11. **Zero-caller & superseded symbols**: `declarationLiterals` (`StringInterpolation.hs`), `bindingNames` (`DependentDeclaration.hs`), `declarationBindingNames`/`parameterNames` (`Closure.hs`), `parameterNamesFrom` (`Inverse.hs`), `genericLiteralNames` (`FunctionType.hs`), dead `bodyDeclaration`/`retainDeclaration` (`AST.hs:traverseExpressionWith`), `applicationSpine` (`Application.hs`), `completedCaptureRejections` (`SyntaxRewriting/Types.hs`), dead `AtlasMap`/`MapSequence` arms in `rebuildRewriteChildren` (`Container.hs`), `slotGetsOccurrence` (`Stack/Monad.hs`), `SymbolLiteral`, `StringTypeSymbol`, `GenericBoundMismatch`, `EvaluatedAsciiStringMember`, `MissingNativeArgument`, `RedundantAssignment`, vestigial `isCanonical :: Bool` in `DependentArgumentTypeSemantics`, `genericDomainToBodyHandoff` duplicate, redundant `Parsing.hs` aliases/rules (`eitherExpressionWithOperator`, `bareIdentifier`, `stringExpression`, `logicalLineBreak`, `arrowExpressionWithLayer`'s unused layer arg, `maybeThenExpressionFrom` constant tuple), and unused internal exports.
12. **`Datra.do_body` (`libs/std.datra:49-50`), `AST.FunctionBody`, `DoWord`, `FunctionBodyContainer`/`FunctionBodySlot`/`FunctionDeclSlot`, `SyntaxCategory.FunctionBodyAST`, `Datra.FunctionBody`, and bare `makeFunctionBodyValue` source construction** (unified onto `ExpressionBlock` / `begin` + `PrimitiveFunctionBodyPrimitive`; see below).

---

## Source Function Body Unification (`ExpressionBlock` / `begin`)

Unifying source function bodies onto `ExpressionBlock` (`begin ... yield ...`) eliminates the duplicated block AST (`FunctionBody`), separates host primitive bodies from AST syntax categories, and keeps function construction unambiguous for future body-driven codomain inference.

### 1. Explicit Function Signature Authority (`FunctionTypeExpression`)
- **Single unambiguous syntactic boundary**: Source function construction always attaches a body (`EvaluatedExpressionBlock` or primitive host body) to a `FunctionTypeExpression` (`domain -> codomain`). Bare `GenericIntroductionExpression` remains rejected outside `FunctionTypeExpression` (`GenericIntroductionOutsideFunctionType`).
- **Why omitted-`->` application (`lhs (begin ...)`) is not added**:
  - `FunctionApplication lhs beginCall` is syntactically indistinguishable from calling a higher-order function with a first-class `ExpressionBlock` argument (e.g., `run (begin yield it + 1)` where `it` belongs to the enclosing function vs `Nat (begin yield it + 1)` where `it` would bind a new parameter).
  - Keeping `FunctionTypeExpression` as the sole owner keeps `AST.attachedFunctionSignature`, `Evaluation/Closure.hs` (`closeFunctionSignature`), `Evaluation/Declaration.hs` (`withDeclarationProvisionalSeed`), `SyntaxRewriting.hs` (`expectsDeclarationResult`), and `Evaluation/Expression.hs` unambiguous and single-path.
  - Call-site generic argument inference (`Evaluation/Function/Generics.hs`, `argumentSchemaInferredGenericNames`, `inferGenericArgument`) is orthogonal and remains active.
  - Future body-driven codomain inference attaches cleanly to `FunctionTypeExpression` / `PreparedFunctionSignature.signatureStaticCodomain` via an explicit syntactic codomain form rather than overloading `FunctionApplication`.
- **`libs/std.datra` updates**:
  - Remove `rule \`do %(_b : Datra.Block?) yield %(_e : Datra.Expr)\` := (Datra.Block?; Datra.Expr -> Datra.FunctionBody) Datra.do_body`.
  - Update `with` (`std.datra:40-41`) from `Datra.FunctionBody` to `Datra.ExpressionBlock`.
  - Update `List`, `InhabitedList`, `Just`, `Maybe`, `Stream`, `Collection`, and `Args` (`std.datra:52-68`) to use explicit `-> Any` and `begin ... yield ...`.

### 2. Separate Host Primitive Bodies from `SyntaxCategory`
- **Delete `SyntaxCategory.FunctionBodyAST`** (`src/DatraTypes/Evaluation/DatraType.hs`, `SyntaxCapture.hs`, `DatraHost.hs:46`), leaving `SyntaxCategory` strictly for real AST categories (`ExpressionAST`, `DependentArgumentAST`, `BlockAST`, `IdentifierExpressionAST`).
- **Introduce `PrimitiveFunctionBodyPrimitive`** (non-syntax `PrimitiveType` in `Evaluation/DatraType.hs` and `TypeFamily/Primitive.hs`):
  - Keeps `makePrimitiveFunctionBody` and `interpretedFunctionBody` for the 6 host primitive bodies (`Datra.let_body`, `def_body`, `rule_body`, `parse_natural_body`, `from_body`, `range_body`).
  - Removes `makeFunctionBodyValue` as a general source-function constructor (internal to `makePrimitiveFunctionBody` only).

### 3. Unified Source Function Construction & Structural Closure (`FunctionSource`)
- **Structural source representation** (`src/DatraTypes/FunctionSource.hs`):
  - Add `ClosedBlockFunctionSource Bool Expression ExpressionBlock` (recording `selfRecursive`, closed `FunctionTypeExpression` signature, and closed `ExpressionBlock` body). Pure function types (`Nat -> Nat`) continue using `ClosedFunctionSource ClosedExpression`.
  - Eliminates the need for `AST.FunctionBody` inside `FunctionSource` and `ClosedExpression` while preserving structural function equality (`Eq`/`Ord`) across both closed source captures and `ExpressionBlock` normalization.
- **Lazy block & function closure collection** (`app/Evaluation/Closure.hs`, `app/Evaluation/Closure/Resolver.hs`):
  - `EvaluatedExpressionBlock` stores both its live `EvaluatedExpressionBlockOrigin` (executed directly in same-scope execution without forcing closure collection) and a lazy `Maybe EvaluatedExpressionBlockClosure` (used only for cross-scope replay, equality, and serialization).
  - `closeFunctionBlock` closes `(domain, codomain, bodyDecls, yieldedExpr)` with evaluated parameter names from `parameterBindings schema` (and `domainParameterNames` for nested unevaluated signatures), `genericNames`, and local `ContextualIt` / `ContextualThis` depths tracked uniformly via `DatraLanguage.Scoping`; `selfRecursive` is `True` solely when closure collection actually rewrites a `ClosureSelf` back-edge (never merely because an enclosing `begin` block has `ContextualThis`).
  - Because signature-bound parameter and generic names are in `envBound`, any outer declaration sharing a parameter name (e.g., `n := 100; f := ({n? : Nat} -> Nat) (begin x := 1; yield n + x)`) is excluded from the function's captured declarations, preserving semantic function equality regardless of outer shadowed bindings.
  - Free outer contextual references (`_this d` / `_it d` with `d >= localDepth role`, or ambient `this`/`it` resolving to a `ContextualDeclarationLayer` when `localDepth role == 0`) mark the closure unresolved (`UnresolvedFunctionSource` / `Nothing`) so closures capturing distinct outer contextual values never falsely compare equal while live execution continues via the captured scope.
- **Unified block-to-function attachment** (`app/Evaluation/Expression.hs`, `app/Evaluation/Function.hs`, `app/Evaluation/Declaration.hs`):
  - `createFunctionWithEvaluatedTypes` drops `Maybe` on `annotatedSignature` (always takes `(Expression, Expression)`) and accepts an `EvaluatedExpressionBlock` (using live `origin` directly when same-scope, or `replayClosedBlockScope` for deserialized/cross-scope blocks, underneath the function's generic binders, parameter bindings, `ContextualIt`, and body declarations).
  - Supports all three call patterns through the same constructor:
    1. **Direct typed block**: `FunctionApplication (FunctionTypeExpression domain codomain) bodyExpr` when `bodyExpr` evaluates to `EvaluatedExpressionBlock` (via `Datra.begin`, `Std.begin`, or a pre-evaluated block variable `b`).
    2. **First-class signature variable**: `applyFunction` attaches either `interpretedFunctionBody` (primitive host body) or `interpretedExpressionBlock` (`EvaluatedExpressionBlock`) to a signature-only `EvaluatedFunction` (`functionInvoke = Nothing, functionSource = Nothing`).
    3. **Provisional declaration seeding** (`Evaluation/Declaration.hs:selectSeededValue`): converts either `interpretedFunctionBody` or `interpretedExpressionBlock` into a provisional callable during cyclic declaration resolution.

### 4. Deletions & Test Migrations
- **Delete**: `AST.Expression.FunctionBody`, `FunctionBodyValue`, `ReservedWord.DoWord`, `Pretty.hs` / `AST/Source.hs` / `CanonicalParsing.hs` / `FunctionType.hs` / `Inverse.hs` `FunctionBody` arms, `FunctionBodyContainer` / `FunctionBodySlot` / `FunctionDeclSlot` / `enterFunctionBody` in `SyntaxRewriting/Stack/*`.
- **Migrate tests**: Update `FunctionTests.hs`, `OverloadTests.hs` (replace `"begin block is not a function body"` with positive `begin` function-body + outer-shadowing equality + first-class block/signature attachment tests), `ClosureCollectorTests.hs`, `ScopeTests.hs`, `ValInjectivityTests.hs`, `DatraRewriteStackTests.hs`, `DatraParsingTests.hs`, `StandardLibraryTests.hs`, `DatraInterpretingTests.hs`, and `DatraTypeLawTests.hs`.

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
  - Migrate the 12 synthetic `Resolver Identity` mock tests (`207-373`, `459-475`) to run through `evaluateExpressionInScope` / `executeExpressionBlock` + real `scopeClosureResolver` (resolving `testQualifiedRoot`/`testSharedRoot` divergence from production).
- **`test/Datra/Interpreter/ScopeTests.hs`** & **`test/Datra/Interpreter/ValInjectivityTests.hs`**:
  - Keep `WithExpression` tests (since `WithExpression` is retained for `with_body`).
  - Move `"ordinary declaration lookup preserves a block value"` out of `withExpressionTests`; fix `blockScope` (`548-551`) and `moduleScope` (`750-755`) misuse of `ContextualDeclarationLayer ContextualIt` to use ordinary scopes/blocks; replace hand-built `EvaluatedFunction` (`1297-1307`) with a real evaluated function; remove `RejectScopeProtection` test (`1344`); migrate the 3 `blockExecutionCompletedScope` assertions (`ScopeTests.hs:470, 1200`, `ValInjectivityTests.hs:467`) to real block/expression evaluation.
- **`test/Datra/TestSupport.hs`**: Consolidate duplicated `parseDatra`, `parseDatraAst`, `renderParseFailure`, `ref`, `templateLiteral`, `testStringTemplate`, and `assertAstRoundTrip` from `DatraParsingTests.hs` and `DatraRewriteStackTests.hs`, and route `evaluateClosedLocatedExpression` through `Runtime.evaluateLocatedInScope`.

### New Regression Tests (Ordinary Declarations, No `std.datra` Dependency)
- **Phase 0.3**:
  - Source function from `(sig) (begin ... yield ...)`, outer variable shadowed by parameter does not leak into function closure or break function equality, first-class block variable `(sig) b` preserves its defining lexical captures, first-class signature variable `Sig (begin ...)`, nested `begin` inside a captured peer, cyclic declaration seeded from an `EvaluatedExpressionBlock` body, and primitive host function bodies (`Datra.let_body`, `from_body`, etc.) continue attaching cleanly.
  - Contextual `this`/`it` closure invariants: identical capture-free functions at top level vs inside `begin` compare equal (`selfRecursive = False`); recursive `self 0` preserves argument `0`; closures referencing outer `_this 1` or `_it 1` do not falsely compare equal across distinct outer values while still executing correctly in live scope; `MaybeThen` (`!?`) binds local `it`; user-authored `this := 23` in a resource without contextual `this` is captured normally when referenced from a function signature; `_it 0` is recognized by `Evaluation/Inverse.hs` (`exprReferencesCaptures` and `analyzeExpressionInverter`).
- **Phase 0.4**:
  - Multi-branch literal declarations (`a | b := ...`) are enumerated by `Lookup`, remain structurally comparable when captured inside closed functions/`ExpressionBlock`s, support zero-capture self-recursion (`_this 0`), and attribute blocked-publication causes cleanly.
  - `exprReferencesCaptures` respects local `DeclarationExpression` captures and local `ContextualIt` via `DatraLanguage.Scoping`; private multi-branch optional names (`("_a" | "b")? : Nat`) are rejected consistently.
- **Phase 1**: Speculative container failing frame admission propagates the real admission error (e.g. duplicate non-rule names, invalid schema) instead of rolling back to `UnknownIdentifier`; dropped rejections preserved across `enterLineSplit`/`enterUngroupedSequence`; `verifyDeferredSlots` preserves refreshed selections; candidate block-capture admission does not abort on refuted candidates and is enforced on wake; `Exact.hs` trailing-capture decoding.
- **Phase 2**: Syntax-category (`Datra.Expr`), optional-prefix (`if ... (else ...)?`), and non-stringifiable (`%Bool or %Bool`) `rule` declarations admitted alongside non-rules; overlapping non-rules still rejected with `OverlappingNames` / canonical presentation disjointness; concrete same-frame `rule` collision reports `OverlappingNames`; concrete string lookup matching a `rule`'s literal skeleton skips non-stringifiable `rule` branches cleanly; coverage across optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
- **Phase 3**: Self-referential / mutually-recursive cyclic `let` chain (zero-capture and parameterized capture-independent RHS) evaluates in linear rather than multiplicative work; cyclic error reports cleanly without `<<loop>>`; `exprReferencesCaptures` catches `contextualPrivateName ContextualIt` and `Lookup`.
- **Phase 4**: `specifyExpressionBlock` preserves concrete source block; `checkedBinary` distinct child identities; right-associative `templateConcatenation` and `<~`; local file resolution precedence over bundled library name.

---

## Phased Execution Checklist

- [x] **Phase 0 — Cabal Sublibrary, Dead-Pathway Removal, `ExpressionBlock` Function Bodies, Closure/Contextual Cleanup, Scoping Hygiene & Test Alignment**
  - [x] **0.1**: Extract `app/` internal sublibrary (`datra-runtime`) in `datra-haskell.cabal`, and delete `resolveContextualDepth`, ignored `Scope` param on `observeSyntaxTarget`, `scopedDeclarationFamilyCapturedScope`, `canonicalProjectName` (plain `presentCanonicalValue`), `RejectScopeProtection`, `BlockExecutionResult.blockExecutionCompletedScope`.
  - [x] **0.2**: Migrate tests in `DatraRewriteStackTests.hs`, `ClosureCollectorTests.hs`, `ScopeTests.hs`, `ValInjectivityTests.hs`, and consolidate `TestSupport.hs`.
  - [x] **0.3**: Unify source function bodies onto `ExpressionBlock` (`begin`), introduce `PrimitiveFunctionBodyPrimitive`, add `ClosedBlockFunctionSource`, delete `Datra.do_body`, `AST.FunctionBody`, `DoWord`, `FunctionBodyContainer`/`FunctionBodySlot`/`FunctionDeclSlot`, `SyntaxCategory.FunctionBodyAST`, `Datra.FunctionBody`, update `libs/std.datra` (`-> Any` + `begin`), unify provisional seeding (`EvaluatedExpressionBlock` + `PrimitiveFunctionBody`), and execute the Closure, Contextual (`this`/`it`), and `ExpressionBlock` single-responsibility split (`contextualRoleNames`, `contextualAccessRole`, `SyntaxCapture.isBlockCaptureTarget`, `Scope.resolveStaticDeclarationBranch` & provider opening, `Scope/Contextual.hs`, `Scope/Frame.hs`, `Declaration/Branch.hs`, `Expression/Block.hs`, `Expression/With.hs`, lean `ReaderT`/`StateT` `Evaluation/Closure.hs`, thin `Evaluation/Closure/Resolver.hs`, `_it 0` fix in `Evaluation/Inverse.hs` & `Evaluation/Identifier.hs`).
  - [x] **0.4**: Extract `src/DatraLanguage/Scoping.hs` (`staticIdentifierNames`, `declarationStaticNames`, `domainParameterNames`, `hasPrivateStaticIdentifier`, `dependentArgumentParts`/`staticDependentArgument`, `ChildScope`, `traverseScopedExpressionChildren`), route both `Evaluation/Closure.hs` and `Evaluation/Inverse.hs` (`exprReferencesCaptures`) through it, pass evaluated `parameterBindings schema` into `FunctionClosureTarget`, delete `bindingNames`/`declarationBindingNames`/`parameterNames`/`parameterNamesFrom`/`genericLiteralNames`/`declarationLiterals`/dead `AST.hs` bindings, and remove all non-essential `literalIdentifierName` / `dependentDeclarationSingletonName` dependencies (`Value.hs`/`Value/Semantics.hs` `evaluatedInputSemantics`, `Expression/Lookup.hs` `scopeLookupKeys`, `Scope.hs` `scopedDeclarationHasNoCaptures` for `Expression.hs` & `Recursion.hs`, `Scope/Lookup.hs` `selectForwardedDeclarationSyntax`, `Parsing.hs`/`CanonicalParsing.hs`/`FunctionArguments.hs`, `Stack/Monad.hs`/`SyntaxRewriting.hs` `blockedPublicationHead`).
  - [x] Resolve remaining Phase 0.3/0.4 test assertions, add Phase 0.4 regression tests, and verify non-stdlib `datra-rewrite-stack-test`, `datra-interpreting-test`, `datra-parsing-test`, plus compiling `datra-cli-test` (`-f-liquid`).

- [ ] **Phase 1 — Issue 2 (Speculation Rollback) & `SyntaxRewriting` Stack Refactor**
  - Replace `RewriteStackOperations` with `StackM`/`StackEnv`; split `SyntaxRewriting/Observe.hs`, `SyntaxRewriting/Admission.hs`, and `SyntaxRewriting/Stack/Types.hs`; move `forwardsCapturePublications` to `Capture.hs`.
  - Fix rollback boundary (`finalizePublishingContainer` outside `tryTransaction`), `verifyDeferredSlots` selection refresh, commit-time `stackAdmitCandidate`, `trySpliceIntoSequenceContainer` rejection preservation, `Exact.hs` trailing capture, `CandidateHeld` `NonEmpty`, subtree/rebase unifications, and `StackM`/`MaybeT`/`StateT` cleanups.
  - Add Phase 1 regression tests; verify: `cabal test datra-rewrite-stack-test -f-liquid`.

- [ ] **Phase 2 — Issue 1 (`rule` Admission Option A) & `Declaration`/`Scope` Split**
  - Extract `Evaluation/Declaration/Admission.hs`, `Evaluation/Syntax.hs` (`syntaxEvaluator`, `syntaxExpressionType`, `invokeSelectedSyntax`), and move `interpretDependentArgumentName*` to `Evaluation/Identifier.hs`; move `SyntaxEvaluator` to `DatraTypes/Evaluation.hs`.
  - Implement Option A in `admitDeclarationNames`, `selectAdmittedDeclarationName`, and `selectDeclarationMemberInGroup`.
  - Unify `evaluateDeclarationTarget` (fixing `Projection.hs:137`), `materializeDeclarationBranch`, `checkDistinctPairs`, `scopeLocalDeclarationMembers`; fix `stripLayer` preserving `AdmittedDeclarations`; avoid redundant `tieFrameDeclarations` in `processContainerWakes`.
  - Add Phase 2 regression tests; verify: `cabal test datra-interpreting-test datra-rewrite-stack-test -f-liquid`.

- [ ] **Phase 3 — `EvalM`, Local Monads & Issue 3 (Lazy Per-Scope Memoization)**
  - Implement `Traversable` protection combinators (`Protection.hs`), `MaybeT` (`Inverse.hs`, `Scope/Lookup.hs`), and `StateT` (`capturedBlockDeclarations`).
  - Collapse duplicated generic telescope walk and absorb existential package validation + envelope reservation into `Function/Generics.hs`; split `Declaration/Canonical.hs`, `Declaration/Invoke.hs`, `attachBodyToSignature`, and `createFunctionWithEvaluatedTypes`; move declaration-scope assembly (`evaluateDeclarationScope*`, `dependentDeclarationFamilyValueForBindings`) into `Scope/DependentDeclarations.hs`.
  - Migrate evaluation modules to `EvalM` with `deferEval`/`captureEval` preserving all 5 laziness boundaries.
  - Add per-branch lazy `DeclarationNameEvidence` and `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (zero-capture + capture-independent RHS, strictly gated on `null resolving`, reset in `retainPreparedWrapper`).
  - Add Phase 3 regression & performance tests; verify: `cabal test datra-interpreting-test datra-rewrite-stack-test -f-liquid`.

- [ ] **Phase 4 — Outer Pipeline Monads, Standalone Bug Fixes & Remaining Dead Code**
  - Extract `Parsing/Common.hs`; unify `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs`; apply `ExceptT`/`MaybeT`/`CliM` to `ModuleInputs`, `StandardLibrary`, `Interpreting/Source`, `LibraryFiles`, `Main`.
  - Apply standalone bug fixes (`specifyExpressionBlock`, `checkedBinary`, `Parsing.hs`, `LibraryFiles`/`ModuleInputs`, `Main.hs`, `Romanian.hs`).
  - Delete `OperatorExpression` shadow ADT + `lower` and remaining verified 0-caller symbols.
  - Add Phase 4 regression tests; verify with single final full run: `cabal test all -f-liquid`.
