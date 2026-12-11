# Evaluation, String Pipeline, Closure, and Runtime Refactoring Plan

This document specifies the current architectural guardrails and phased implementation plan (**Phases 1–4**) across `src/`, `app/`, and `test/`:

- **Phase 1**: String, identifier, presentation, and witness pipeline unification (`src/DatraTypes/`).
- **Phase 2**: Generic scoping, lean closure (`ClosureContext`, removing `ClosureSelf` and `selfRecursive`), `Inverse`, and `Recursion` fixes.
- **Phase 3**: Unified `EvalM`, acyclic `Declaration`/`Function` splits, per-branch lazy `DeclarationNameEvidence`, and per-scope lazy memoization (Issue 3).
- **Phase 4**: Parser/canonical-parser bug fixes, unified parse/rewrite pipeline, outer pipeline/CLI monads, and standalone semantic/IO/diagnostic fixes.

---

## Design Guardrails & Separation of Concerns

Every phase must preserve the following invariants:

1. **One phase = one focused PR**: Complete and verify each phase independently before starting the next. Never combine unrelated refactors across phases, and verify production consumers before generalizing metadata or adding new types.
2. **No static self-recursion analyzer or new diagnostic errors**:
   - Do not retain `selfRecursive :: Bool` on `ClosedBlockFunctionSource` or add a `SelfRecursion` classification / `UndecidableSelfRecursion` diagnostic. Once `ClosureSelf` `_this 0` rewriting is removed, self-recursive and mutually recursive declarations are tracked uniformly by `DeclarationOccurrence`.
   - Valid Datra constructs involving dynamic member access, `Lookup`, `_this`/`_it`, or opened providers (such as `let name := (person : Person -> Str) (do person.name)`) must never be rejected by static closure analysis; unresolved dynamic dependencies degrade cleanly to `UnresolvedFunctionSource`.
3. **Strict laziness across closure & static analysis**:
   - Never invoke `evaluate` or force lazy `ContextualLevel` value thunks during closure collection or static provider walking (preventing `<<loop>>` on self-referential `Fun` `this` and preventing dead-branch evaluation failures).
   - Keep `ScopedExpression` provider metadata (`Maybe DeclarationGroup`) separate from the lazy evaluated value thunk on `ContextualLevel`.
4. **Single authority & acyclic module ownership**:
   - All string-image, witness, `ToString`, identifier-unwrapping, and canonical-presentation rules belong in `src/DatraTypes/`. Do not build parallel string-domain or split-matching engines in `app/`; reuse `StringImage` and polymorphic `StringInterpolation.Exact` (preserving literal-guided `captureSplits` boundaries).
   - Do not introduce single-implementation callback records (such as a multi-field `Resolver` dictionary) when a concrete context holding `Scope` suffices.
   - Do not import cross-domain utilities across sibling evaluation domains (e.g., `Evaluation/Function/Generics.hs` must not import from `Evaluation/Declaration/Admission.hs`; shared helpers belong in `DatraTypes`).
5. **Retained for future hookup**:
   - `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`.
   - Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
6. **Test rigor & verification**:
   - Pair every static-refutation or negative test with a non-vacuous positive control proving the positive branch actually triggers.
   - Exercise ordinary declarations independently of `std.datra`, covering optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
   - Run focused `-f-liquid` tests after each phase, and one full `cabal test all -f-liquid` check at the end of Phase 4.

---

## Phase 1 — String, Identifier, Presentation & Witness Pipeline Unification (`src/DatraTypes/`)

Establish one clean `src/DatraTypes/` authority for witnesses, identifier unwrapping, integer-limit presentation, and string-image projections before building Phase 2 generics/closure work on top of them.

### 1.1 Single Witness Authority (`DomainWitness`)
- **`src/DatraTypes/Evaluation/Specification/Decision.hs`**:
  - Define a typed witness summary:
    ```haskell
    data DomainWitness a
      = WitnessEmpty
      | WitnessSingleton a
      | WitnessDistinct a a
      | WitnessUnknown
      deriving (Eq, Show, Functor)
    ```
    with total monoidal combination helpers for unions (`EitherForm`), products/concatenations, and finite lists.
- **`src/DatraTypes/Evaluation/Specification/String.hs`**:
  - Provide `stringFederationWitness :: InterpretedValue -> DomainWitness String` as the single witness producer for string federations (`NeverForm`, literals, `Char`, `NaturalLiteral`, `StringTemplate`, `ConcatenatedMapForm`, `EitherForm`, `CoalizationForm`, `SpecificationForm`, `AssignmentForm`, `TemplateForm`).
  - Ensure `EitherForm` combines left and right witnesses properly (preserving `WitnessDistinct` across branches without dropping or collapsing union alternatives).
- **`src/DatraTypes/Evaluation/ValueImage.hs` & `src/DatraTypes/DatraTypes.hs`**:
  - Unify `domainWitness` and `templateDomainWitness` on `DomainWitness`, removing ad-hoc `take 2` probing.
  - Make `naturalLiteralTypeValue` structural (carrying `NaturalLiteralDependentSum` directly without ad-hoc probing).

### 1.2 Single Identifier-Expression & Integer-Limit Presentation Authority
- **Unified identifier-expression unwrapping**:
  - Provide one shared helper in `src/DatraTypes/` for unwrapping `IdentifierExpressionForm`, `CanonicalIdentifierExpression`, and `NothingForm` (and distinguishing identifier names from ordinary string values) so `Evaluation/Identifier.hs`, `Evaluation/TemplateNames.hs`, `Evaluation/Specification/String.hs`, `Evaluation/ValueImage.hs`, and `app/Evaluation/FunctionArguments.hs` do not each maintain divergent pattern matches.
- **Eliminate hardcoded `"Infinity"` / `"-Infinity"` literals**:
  - `src/DatraTypes/Evaluation/TemplateNames.hs` currently hardcodes `"Infinity"` and `"-Infinity"` in four separate places (`renderIntegerLimit` at lines 85–86, limit decoding at lines 196–197, `LiteralSpelling` at lines 399–400, and character allowlist at line 512), and `src/DatraTypes/Evaluation/Presentation.hs` hardcodes `"Infinity"` at lines 48–49 and 60–61.
  - Route integer-limit rendering, parsing, and spelling sets through a single presentation/canonical-value authority (deriving the positive/negative infinity tokens once from the canonical integer-limit presentation/host definition rather than duplicating raw string constants across `TemplateNames.hs` and `Presentation.hs`).

### 1.3 Unified String-Valued Sets vs `StringTemplate` `ToString` Coercion
- Clarify and unify the boundary between:
  1. **String-valued sets** (`valueProducesStrings` / `stringFederationImage` in `Evaluation/Specification/String.hs`) — values whose members are ASCII strings.
  2. **`StringTemplate` capture coercion** (`Evaluation/TemplateNames.hs` / `Evaluation/ToString.hs`) — values accepted as template interpolations (`Str`, `Char`, `Nat`, `Int`, `Bool`, `IntegerLimit`, `IdentifierExpression`, unions thereof) and projected to text.
- Expose union-aware `StringImage` composition directly in `src/DatraTypes/Evaluation/Specification/String.hs` (reusing `StringImage` and polymorphic `StringInterpolation.Exact.captureSplits` with literal-guided boundaries; never re-implementing `StringImage` or regressing `captureSplits` to unguided `listSplits`).

---

## Phase 2 — Generic Scoping, Lean `ClosureContext`, `Inverse` & `Recursion`

### 2.1 Generic Scoping & Dependent Parameter Cleanup
- **Delete static-only generic name helpers**:
  - Remove `domainGenericStaticNames` and `domainParameterNames` from `src/DatraLanguage/Scoping.hs`, and remove `staticDependentArgument` / `FunctionTypeIdentifier` once all callers migrate to `GenericNameFamily` / `GenericArgument`.
- **Shared hoisted generic-name helper (`GenericNames.hs`)**:
  - Introduce a single helper (`prepareGenericNameFamily`) that evaluates each `GenericArgument`'s `genericArgumentName` once into a `GenericNameFamily` in telescope order, hoisting evaluation out of per-reference AST walks.
- **Fix scoping & validation bugs**:
  - **`src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`)**:
    - Never bind ordinary parameter names inside `FunctionTypeExpression` `domain` or `codomain` (runtime only binds generics there).
    - Pass `emptyChildScope` to non-block `body` expressions in `FunctionApplication (domain -> codomain) body` (runtime evaluates `body` in the enclosing scope; only `BlockCapture` arguments of a `DeclarationBranchApplication` enter the function body scope).
  - **`src/DatraTypes/FunctionType.hs` (`forwardGenericBoundReference`)**:
    - Eliminate the quadratic `null (genericBinders expr)` walk and fix `ChildScope` shadowing so nested generic binders shadow outer generics via hoisted `GenericNameFamily`s.
  - **`src/DatraTypes/Evaluation/FunctionArguments.hs`**:
    - Eliminate double evaluation of generic binder names/annotations, handle `CanonicalIdentifierExpression` via Phase 1's shared unwrapping helper, and fix union private-optional validation.
  - **`app/Evaluation/Function/Generics.hs` (`matchingDomainParameters`)**:
    - Return `Either InterpretingError` instead of dropping errors or collapsing `DecisionUndecidable`, preserving `^T` existential protection and rejecting ambiguous generic bindings cleanly.

### 2.2 Lean Closure Collection (`ClosureContext`) & Removal of `ClosureSelf`
- **Delete `ClosureSelf` and `selfRecursive :: Bool`**:
  - Delete `ClosureSelf` `_this 0` rewriting (rewriting self-calls to `_this 0` conflates the enclosing `NamedMap` with the function, corrupts qualified paths like `M.f`, multi-branch/template heads, and mutual recursion).
  - Delete `selfRecursive :: Bool` from `ClosedBlockFunctionSource` (`src/DatraTypes/FunctionSource.hs`) since it has no production consumer once `_this 0` rewriting is removed.
- **Replace 10-field `Resolver` with concrete `ClosureContext`**:
  - Replace the callback-heavy `Resolver` record (`app/Evaluation/Closure/Resolver.hs`) with a concrete `ClosureContext` holding `Scope` (and the evaluator/policy needed for lazy schema queries), eliminating single-implementation indirection.
- **Fix closure correctness & laziness bugs**:
  - **Branch schema scope**: Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (instead of `scopedDependentDeclarationScope` without provisional seeding); reuse cached per-branch schemas once Phase 3 lands.
  - **Self-recursive cycle seeding**: Seed `envActive` with the owning `DeclarationOccurrence` so self-recursive declarations terminate cleanly without double-closing, while preserving all references (single-name, multi-branch, template, qualified `M.f`, `DeclarationBranchApplication`) as written.
  - **Non-forcing `ContextualLevel`**: Store `Maybe DeclarationGroup` separately from the lazy value thunk on `ContextualLevel` (`src/DatraTypes/Evaluation/Value.hs`, `app/Evaluation/Scope/Contextual.hs`) so static provider walking never forces recursive `Fun` `this` thunks (`<<loop>>`).
  - **Live-scope degradation**: Mark `closureRequiresLiveScope = True` (producing `UnresolvedFunctionSource`) for dynamic `Lookup`, bare/dynamic `_this`/`_it` not statically proved within local depth, and dynamic `ScopedExpression` providers (including `PreferentialImport` fallthrough and compound branch captures). Keep finite static `Lookup`s self-contained when all keys resolve statically.
  - **Complete capture & shadowing handling**: Collect ambient `DeclarationBranchExpression` / `DeclarationBranchApplication` captures; resolve local template/dynamic block declarations against the block's own declaration occurrences so they are never misclassified as external captures; handle `EitherType` domain parameters in `closeFunctionSignature`.

### 2.3 Shared Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`
- **Shared AST & scope authorities**:
  - Reuse `AST.functionTypeSignature`, `AST.staticReferencePath`, `ContextualDeclaration.bareContextualPrivateRole` (stripping `SyntaxBoundary`), `Scoping.traverseScopedBlock*`, and `Scope.isExpressionBlockDeclarationBranch` across `Closure.hs`, `Inverse.hs`, `Recursion.hs`, and `Expression.hs`.
- **`app/Evaluation/Inverse.hs`**:
  - Fix capture-slot shadowing order: check `Map.lookup name slotByName` before `name == itName`.
  - Include `_it` references at `itDepth > 0`.
  - Respect `childScopeOpensProvider` during block traversal.
  - Use `isBlockCaptureTarget` instead of hardcoded `[blockCapture, yieldCapture]`.
  - Share scoped traversal helpers instead of duplicating `Closure.hs`.
  - Expose three-valued `decideCaptureReference :: ... -> Decision ()` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures, including dynamic `Lookup`, bare `_it`, dynamic `_it k`, and unqualified branch heads) for reuse by Phase 3 memoization.
- **`app/Evaluation/Expression/Recursion.hs`**:
  - Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), check `ContextualThis` occurrence identity on `withThis`'s layer, and strip `SyntaxBoundary`.
- **`app/Evaluation/Identifier.hs`**:
  - Resolve contextual `it` in `identifierNameRuleEvidence` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.

---

## Phase 3 — Unified `EvalM`, Acyclic `Declaration`/`Function` Splits & Lazy Memoization (Issue 3)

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

### 3.2 Issue 3: Per-Branch Lazy `DeclarationNameEvidence` & `DeclarationEvaluationMemo`
- **Per-branch lazy `DeclarationNameEvidence`** (`src/DatraTypes/Evaluation/Value.hs`):
  - Store `[Either InterpretingError PreparedDependentDeclaration]` (per-branch lazy thunks) with `declarationPreparedBranches = sequence`.
  - Reuse cached per-branch schemas in `prepareSelectedDeclarationBranch`, `Evaluation/Declaration/Projection.hs` (`sourceDeclarationProjections`, `declarationDescriptorProjection`, avoiding forcing sibling branches during descriptor/ordinal indexing), and Phase 2's `ClosureContext`.
- **`DeclarationEvaluationMemo` on `ScopedDependentDeclaration`** (`src/DatraTypes/Evaluation/Value.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `buildDeclarationScope` (`provisional` and `finalizedScoped`) and `tieFrameDeclarations`, and reset in `retainPreparedWrapper` (`app/Evaluation/Module.hs`).
  - Strictly gated on `null resolving` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `null resolving`.
    - Parameterized source declarations (`not (null captures)`): memoize pre-application `implementationValue` when `null resolving` and `decideCaptureReference ... == DecisionRefuted` holds (reusing Phase 2.3's analysis in `Evaluation/Inverse.hs`).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

### 3.3 Module Splits, Telescope Collapse & Local Monads
- **Break `Evaluation/Declaration.hs` into focused modules**:
  - `app/Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment (`buildDeclarationCanonicalEvidence` unifying `attachDeclarationCanonicalEvidence` & `requireDeclarationCanonicalEvidence`, plus shared `DeclarationCanonicalWitness` wrapper deduplicating `Declaration.hs` and `ValueImage.hs`).
  - `app/Evaluation/Declaration/Invoke.hs`: structural syntax capture, runtime branch invocation, family function construction, unified provisional seeding (`withDeclarationProvisionalSeed` + `seedCallableValue`), `evaluateDeclarationTarget` (unifying provisional-seeded schema-evaluation sites and fixing missing provisional seeding in `Projection.hs`), `materializeDeclarationBranch` (unifying `Declaration.hs` and `Projection.hs`), and unified evaluated-payload + slot-witness application (eliminating 3× duplication across `evaluateCanonicalWitnessPayload`, `selectEvaluatedDeclarationMember`, and `evaluateDependentDeclarationMember`). Replace `Either` + list-comprehension split with `partitionEithers`/local ADT.
  - `app/Evaluation/Scope/DependentDeclarations.hs`: owns `buildDeclarationScope`, `evaluateDeclarationScope*`, and `dependentDeclarationFamilyValueForBindings` (sits strictly above `Declaration/*`).
- **Decompose `Evaluation/Function.hs` & `Evaluation/Function/Generics.hs`**:
  - Move `validateExistentialPackage` and `genericReservationTarget` (simplifying the 4-level `Left _ -> Right Nothing` cascade) from `Function.hs` into `Function/Generics.hs`.
  - Collapse back-to-back `validateGenericArgumentsExcept` + `prepareProtectedDomain` into a single telescope walk in `Function/Generics.hs` so ordinary parameter annotations are evaluated once per call; **authorize `target` in `domainActivation` before calling `specifyValues`** (because `prepareProtectedDomain` evaluates annotations against existentially protected `^T` witnesses) while retaining `protectWithPoliciesOf domainActivation [target] value`.
  - Decompose `createFunctionWithEvaluatedTypes` into focused `EvalM` helpers, separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`, and replace the `O(n²)` duplicate parameter check with a `Set`-based check.
- **Local monad upgrades**:
  - `MaybeT (Either InterpretingError)` in `Evaluation/Inverse.hs` and `Evaluation/Scope/Lookup.hs` (`selectLexicalMember`, `selectFirstLayer`).
  - `StateT` + local `BlockSlot` ADT in `Evaluation/Expression/Block.hs` (`capturedBlockDeclarations`).
  - Replace bare `Bool` in `Projection.hs` (`sourceDeclarationProjections`).

---

## Phase 4 — Parser Bug Fixes, Unified Parse/Rewrite Pipeline, Outer Monads & Standalone Semantic Fixes

### 4.1 Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Concatenation & reverse-specification parsing (`app/Parsing.hs`)**:
   - Delete `templateConcatenation` so `$a, $b, 3`, `$a, $b[0]`, and `$a, $b : Nat` flow through `rangeExpression` and right-associative `mapOperatorTable`.
   - Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse` for right-associative chaining.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs`)**:
   - Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so identifiers starting with digits (e.g. `0abc`) are not split into `EllipsisNatural 0` + `abc`.
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs`)**:
   - Return `Right source` instead of `Right target` in `specifyExpressionBlock` (and share `specifyByDecision` with `DeclarationExpression.hs`).
5. **Canonical equality in `optionalAssignmentValue` (`src/DatraTypes/Evaluation/Value/Semantics.hs`)**:
   - Replace raw `sourceType == sourceMissing` with `canonicalResultsProveEqual sourceType sourceMissing`.
6. **Distinct child evaluation identities (`app/Evaluation/Expression.hs`)**:
   - Fix `checkedBinary` to evaluate with `interpretAt 0` / `interpretAt 1`.
   - Audit and fix remaining reused child-identity `0` sites (`interpretProtectedValues`/`interpretProtectedAtlasMap` indexed traversal, `Conditional`, `MapAccess` lazy prefix, `DependentArgument`).
7. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs`, `app/ModuleInputs.hs`, `app/cli/Main.hs`)**:
   - Replace lazy `readFile` inside `try` (and `Main.hs:readInput`) with strict reading (`System.IO.readFile'`).
   - In `resolveModuleInput`, check `resolveFileModule` before `bundledLibrary`, falling back to `bundledLibrary` **only** when the local path does not exist (`doesFileExist == False` / `isDoesNotExistError`), preserving permission errors (`chmod 000`) and missing-local-path diagnostics when no bundled library matches.
8. **CLI diagnostics & locale (`app/cli/Main.hs`)**:
   - Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` instead of `show`.
   - Wire `localeOption` into `GenerateAst` instead of hardcoding `English`.
9. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**:
   - `Romanian.hs`: translate `valueKind FunctionValueKind = "funcție"`.
   - `English.hs` & `Romanian.hs`: render `LookupRequiresString` using `valueKind kind` instead of raw `show kind`.

### 4.2 Unified Parse/Rewrite Pipeline, Outer Monads & Pure-Helper Relocation
- **Single parse+rewrite pipeline (`app/Interpreting/Rewrite.hs`)**: move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **Outer pipeline monads**:
  - `app/ModuleInputs.hs`: `ExceptT ModuleInputFailure IO` (`foldM`, eliminating O(n²) snoc `modules <> [loaded]`).
  - `app/LibraryFiles.hs`: `MaybeT IO`.
  - `app/Interpreting/Source.hs`: `ExceptT ParseFailure IO`.
  - `app/cli/Main.hs` (adding `transformers` to `exe:datra-haskell` in `datra-haskell.cabal`): factor `CommonOptions`, add `type CliM = ReaderT CliContext IO`, and extract `writeEvaluatedValue` shared by `Build`, `Evaluate`, and `InterpretAst`.
- **Pure-helper relocation**: move `liftMaybeResult`/`unconsList` out of `Expression.hs` to `Evaluation.Optional` (or a dedicated pure module) and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` out of `Declaration/Projection.hs` to their owning value module.

---

## Regression Tests (Ordinary Declarations, No `std.datra` Dependency)

- **Phase 1**:
  - `DomainWitness` returns exact `WitnessEmpty` / `WitnessSingleton` / `WitnessDistinct` / `WitnessUnknown` across `NeverForm`, literals, `EitherForm` unions, `Char`, `NaturalLiteral`, `StringTemplate`, and `ConcatenatedMapForm` (with non-vacuous positive controls alongside negative tests).
  - Integer-limit presentation and template matching (`Infinity` / `-Infinity`) agree with the single presentation authority across `Presentation.hs` and `TemplateNames.hs` without hardcoded duplicates.
  - Unified identifier-expression unwrapping and `StringTemplate` `ToString` coercion cover `Nat`, `Int`, `Bool`, `Char`, `IdentifierExpression`, optional names (`a? : T`), optional values (`T?`), specification (`~>`/`<~`), and subfederation (`of`).
- **Phase 2**:
  - Generic scoping without `domainGenericStaticNames`: dynamic and multi-branch/template generic binder names shadow outer generics in `Closure.hs`, `forwardGenericBoundReference`, and `FunctionArguments.hs`; ordinary parameter names do not shadow outer captures in `domain`/`codomain` (e.g. `foo %(T : Any) := (T : T -> T) (do yield T)`); non-block `body` expressions in `(x : Nat -> Nat) (makeBlock x)` do not shadow `x` or `it`; `matchingDomainParameters` propagates errors and `DecisionUndecidable` cleanly.
  - Lean closure without `ClosureSelf` or `selfRecursive`: self-recursive (direct, multi-branch, parameterized template, qualified `M.f`) and mutually recursive declarations preserve references intact, terminate without double-closing, and execute cleanly on closed-block replay; `let name := (person : Person -> Str) (do person.name)` remains valid; `Fun` `this` closure never `<<loop>>`s; ambient branch captures, local template block declarations, and `EitherType` domain parameters are captured/shadowed accurately; dynamic `Lookup`, bare/dynamic `_this`/`_it`, and dynamic `ScopedExpression` (`PreferentialImport` fallthrough / compound captures) degrade cleanly to `UnresolvedFunctionSource`.
  - `Inverse.hs`: capture slot named `"it"` takes precedence over contextual `it`; `_it` at `itDepth > 0` is recognized; `childScopeOpensProvider` and `isBlockCaptureTarget` are respected; `decideCaptureReference` distinguishes capture-independent expressions from dynamic `Lookup`, bare/dynamic `_it`, and unqualified branch heads.
  - `Recursion.hs`: `lazyRecursivePrefix` works through `this`, zero-capture aliases, multi-branch heads, and `SyntaxBoundary`.
- **Phase 3**:
  - Self-referential and mutually recursive cyclic `let` chains (zero-capture and parameterized capture-independent RHS, including the `from`/`range` pattern) evaluate in linear rather than multiplicative work.
  - Cyclic errors report cleanly without `<<loop>>`.
  - Per-branch lazy `DeclarationNameEvidence` avoids forcing sibling branches on branch-selected calls, descriptor/ordinal projections, and closure resolution.
  - Parameterized-declaration memoization gates on `decideCaptureReference == DecisionRefuted` (preserving memoization on capture-independent RHS while disabling it for capture-dependent `Lookup`, `_it`, or unqualified branch heads).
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

- [ ] **Phase 1 — String, Identifier, Presentation & Witness Pipeline Unification**
  - Add `DomainWitness`, `stringFederationWitness`, unified `domainWitness`/`templateDomainWitness`, and structural `naturalLiteralTypeValue`.
  - Unify `IdentifierExpressionForm`/`CanonicalIdentifierExpression`/`NothingForm` unwrapping and remove hardcoded `"Infinity"`/`"-Infinity"` literals from `TemplateNames.hs` and `Presentation.hs`.
  - Unify string-valued sets vs `StringTemplate` `ToString` coercion (`Nat`/`Int`/`Bool`) and union-aware `StringImage` composition on top of `StringInterpolation.Exact`.
  - Verify with targeted `-f-liquid` tests (`DatraTypesTests`, `ValInjectivityTests`, `ScopeTests`).
- [ ] **Phase 2 — Generics Scoping, Lean `ClosureContext`, `Inverse` & `Recursion`**
  - Delete `domainGenericStaticNames`, `domainParameterNames`, `staticDependentArgument`, `FunctionTypeIdentifier`; add hoisted `prepareGenericNameFamily` in `GenericNames.hs`; fix `Scoping.hs`, `FunctionType.hs`, `FunctionArguments.hs`, and `Function/Generics.hs:matchingDomainParameters`.
  - Delete `ClosureSelf` and `selfRecursive :: Bool`; replace 10-field `Resolver` with `ClosureContext`; add non-forcing `ContextualLevel` (`Maybe DeclarationGroup`); fix branch schema scope (`scopedDependentDeclarationFamilyScope` + provisional seed), `envActive` self-seeding, ambient branch captures, local template shadowing, `EitherType` domains, and `UnresolvedFunctionSource` degradation.
  - Fix `Inverse.hs` (`slotByName` before `itName`, `_it` at `itDepth > 0`, `childScopeOpensProvider`, `isBlockCaptureTarget`, `decideCaptureReference`), `Recursion.hs` (alias follower, `ContextualThis` occurrence, `SyntaxBoundary`), and `Identifier.hs` (`it` resolution).
  - Verify with targeted `-f-liquid` tests (`ClosureCollectorTests`, `ScopeTests`, `ValInjectivityTests`, `DatraInterpretingTests`).
- [ ] **Phase 3 — Unified `EvalM`, `Declaration`/`Function` Splits & Lazy Memoization (Issue 3)**
  - Introduce `EvalCapabilities`/`EvalEnv`/`EvalM`/`deferEval`/`captureEval` preserving all laziness and cyclic-knot invariants.
  - Split `Declaration/Canonical.hs` and `Declaration/Invoke.hs`; decompose `Function.hs`/`Function/Generics.hs` and collapse the generic telescope walk (authorizing `target` in `domainActivation`).
  - Upgrade `DeclarationNameEvidence` to per-branch lazy thunks and add `DeclarationEvaluationMemo` (strictly gated on `null resolving`, zero-capture + capture-independent parameterized RHS).
  - Apply local `MaybeT`/`StateT` upgrades in `Inverse.hs`, `Scope/Lookup.hs`, `Expression/Block.hs`.
  - Verify with targeted `-f-liquid` tests (stack + interpreter + perf check on cyclic `let` chain).
- [ ] **Phase 4 — Parser Fixes, Unified Parse/Rewrite Pipeline, Outer Monads & Cleanup**
  - Fix `Parsing.hs` (`assignmentEitherExpressionWith`, `templateConcatenation`, `reverseSpecificationAfter`), `CanonicalParsing.hs` (`0abc`), `ExpressionBlock.hs`, `Value/Semantics.hs`, `Expression.hs` child identities, strict IO + local-over-bundled precedence, CLI diagnostics/`--locale`, and localization fixes.
  - Unify parse+rewrite pipeline (`Interpreting/Rewrite.hs`); apply `ExceptT`/`MaybeT`/`CliM` upgrades; relocate pure helpers (`liftMaybeResult`, projection helpers).
  - Run one full `cabal test all -f-liquid` final cleanup verification.
