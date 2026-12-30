# Evaluation, Declaration, Closure, and Runtime Refactoring Plan

This document specifies the current architectural guardrails, open baseline test failures, and remaining PR-sized implementation plan across `src/`, `app/`, and `test/`:

- **Test Migration & PR 2B Verification PR**: Migrate the remaining test suites (`DatraTypesTests.hs`, `DatraParsingTests.hs`, `DatraRewriteStackTests.hs`, `DatraInterpretingTests.hs`, and `test/Datra/Interpreter/{StandardLibraryTests,FunctionTests,ValInjectivityTests,ClosureCollectorTests,ScopeTests}.hs`) onto the unified `DeclarationExpression` / `BlockEntry` / `EvaluatedDependentDeclarationValue` / `Datra.TestSyntax` / opaque `DatraTypes` APIs, add the PR 2B regression suite (bidirectional `it`, `declarationContainerSpec` / `LeafHeldScopeOpen` waking, `def`-guarded typed block admission & top-level optional-head rejection, subtype-based shadowing, optional names vs. optional values, and stratified declaration parsing), and verify the full `-f-liquid` test suite.
- **[Access and coalized maps](#access-and-coalized-maps)** — Unify explicit access under `@`, keep `a[b]` as a fallback when application to a coalized map is inapplicable, and move coalization into collection definitions. The [end goal](#coalized-captures-and-stdlib-hooks) is to express sibling scopes in declaration heads and run every rule in `libs/std.datra` through the shared declaration machinery.
- **[Argumentative maps in identifier expressions](#argumentative-maps-in-identifier-expressions)** — Let callers reorder whole clauses while the declaration fixes capture identity and scope. Build on the grouped templates in Maps D.
- **Part 3 (`PR 3A` – `PR 3C`)**: Generic scoping, hoisted `GenericNames`, `Map`-backed overload/binding tables & `^T` protection (`PR 3A`), lean `ClosureContext` removing `ClosureSelf`, `DefinitionReference`, and `selfRecursive` (`PR 3B`), and shared AST/scope authorities for `Inverse`, `Recursion`, and `Identifier` (`PR 3C`).
- **Part 4 (`PR 4A` – `PR 4C`)**: Acyclic `Declaration`/`Function`/`Scope` splits, `ScopeProtection` opacity & generic telescope collapse (`PR 4A`), per-scope lazy `DeclarationEvaluationMemo` (`PR 4B`), and unified parse/rewrite pipeline (`Interpreting/Rewrite.hs`) & outer IO/CLI monads (`PR 4C`).
- **Post-Part-4 Follow-Ups**: Bound parameter inhabitants for open typed expressions and lazy positional indexing/rendering of `this`.

---

## Design Guardrails & Current Architecture

Every PR must preserve the following invariants and boundaries:

1. **One sub-phase = one focused PR (with hard stop-checks)**:
   - Complete and verify each PR independently before starting the next. Never combine unrelated refactors across PRs.
   - Refactoring/cleanup PRs must stay small and net-neutral or shrinking in production code (explicitly justify any >400 net production LoC increase).
   - Confirm at least one live production consumer before adding any type, field, or callback record.
   - **Replace, do not layer**: When introducing a unified abstraction in `src/DatraTypes/`, delete the ad hoc implementations and stale parallel representations it replaces in the same PR so old and new paths cannot coexist or diverge.
2. **No static self-recursion analyzer or unagreed diagnostic errors**:
   - Never add a `SelfRecursion` classification or `UndecidableSelfRecursion` diagnostic. Self-recursive and mutually recursive declarations are tracked uniformly by `DeclarationOccurrence`.
   - Never add or alter a user-facing `InterpretingError` or `FunctionFailure` constructor without explicit user sign-off.
   - Valid Datra constructs involving dynamic member access, `Lookup`, `_this`/`_it`, or opened providers (such as `let name := (person : Person -> Str) (do person.name)`) must never be rejected by static closure analysis; unresolved dynamic dependencies degrade cleanly to `OpaqueBody`.
3. **Strict laziness across closure, declaration evidence & static analysis**:
   - Never invoke `evaluate` or force lazy contextual (`ContextualBinding`) value thunks during closure collection or static provider walking (preventing `<<loop>>` on self-referential `Fun` `this` and preventing dead-branch evaluation failures).
   - Keep `ScopedExpression` provider metadata (`Maybe DeclarationGroup`) separate from lazy contextual value thunks.
   - Selecting one declaration branch, inspecting a descriptor, or attaching a canonical witness must never force unrelated sibling branches or eager presentation formatting.
   - Enforce phase separation at the type level via `newtype LazyMember = LazyMember { demandNamedMember :: Either InterpretingError NamedMember }` so phase-1 membership/collision checks (`Either InterpretingError (Maybe LazyMember)` / `MaybeT (Either InterpretingError) LazyMember`) cannot accidentally bind and force phase-2 payloads.
4. **Single authority, type-level opacity, sum types & acyclic module ownership**:
   - **Sum types and opaque constructors**:
     - `EvaluatedFunction` is exported opaquely via role-specific smart constructors (`makeFunctionSignatureValue`, `makeCallableFunctionValue`, `makeTemplateCallableValue`, `attachPrimitiveBodyToSignature`, `makePrimitiveFunctionBody`) over a `FunctionKind` sum (`FunctionSignature` | `DeclarationTemplateCallable` | `CallableFunction` | `PrimitiveFunctionBody`), sharing `PrimitiveFunctionBodyKind` (`DeclarationModifierBody | ParseNaturalBody | IntegerRangeBody`) across `FunctionBodySemantics`, `FunctionBodyIdentity`, and `PrimitiveInsertionKey`.
     - **Opaque namespace & enumeration algebra (`Evaluation.Namespace`)**: `NamedNamespace`, `DeclarationFamilyEnumeration`, `DependentDeclarationFamily`, and `OrdinalAvailability` hide their constructors outside `Evaluation.Namespace` / `Evaluation.Value`, separating strictly phase-1 lazy `mapNamedNamespace`/`mapDependentDeclarationFamily` (via `mapLazyMember`) from explicit `filterMapNamedNamespace`/`filterMapDependentDeclarationFamily`. `OrdinalMemberProjection` aliases `OrdinalSequence (Either InterpretingError (Maybe NamedMember))`, and `OrdinalAvailability` (`OrdinalAvailable OrdinalMemberProjection | OrdinalUnavailable InterpretingError`) carries a `Semigroup`/`Monoid` instance.
     - **Opaque scope & unforgeable admission (`DatraTypes.Scope` / `DatraTypes.Scope.Internal` / `Evaluation.Scope`)**: Raw constructors for `Scope`, `ScopedDependentDeclaration`, `ScopedDependentDeclarationBranch`, `DependentDeclarationBinding`, `DependentDeclarationLayer`, and `DeclarationGroup` live exclusively in `DatraTypes.Scope.Internal`. Only `Evaluation.Scope.Frame.admitDeclarationFrame` constructs `AdmittedDeclarations`. Consumers use intent-named endomorphisms and semantic policy queries (`declarationRole`, `declarationIsShadowProtected`, `declarationIsCanonicalValue`).
     - **Single `Zipper`-driven lexical-policy & `Lookup` authority (`Evaluation.Scope.Lookup`)**: Drives `resolveIdentifierAccess`, non-forcing lexical selection, `~` candidate discovery & visibility, canonical-presentation visibility recovery, capture-parameter visibility, and group-level selection from one `Zipper DependentDeclarationLayer` model. `SelectMember` returns opaque `SelectedMember` (`selectedMemberValue :: !LazyMember` + `selectedMemberContract :: !(Maybe LazyMember)`) alongside `selectProtectionContract` (keeping `MemberDemand` private to `Evaluation.Declaration` and eliminating boolean `declarationIsShadowProtected` checks in `Lookup.hs`, while validating both inner value and inner `def` protection contract against every enclosing `def`).
     - **Opaque sum-typed `EvaluatedExpressionBlock` & `BlockScopes` (`Evaluation.Value`, `Evaluation.Expression.Block`, `Evaluation.Function`)**: `LiveExpressionBlock !EvaluatedExpressionBlockOrigin (Maybe EvaluatedExpressionBlockClosure) | ClosedExpressionBlock !EvaluatedExpressionBlockClosure` with `BlockScopes scope = SharedBlockScope !scope | SplitBlockScopes !scope !scope` keeps live multi-scope execution direct and reserves `replayClosedBlockScope` strictly for `ClosedExpressionBlock`.
     - **Domain-agnostic `Traversable`-indexed rewrite stack (`SyntaxRewriting/Stack/`, `SyntaxRewriting/Containers.hs`)**: `ContainerSpec f` / `ContainerFrame f` over `Traversable f` (`Identity`, `DependentDeclaration`, `MaybeThenSlots`, `RewriteHoles Expression`, and `[]` for spliceable/speculatable sequences) backed by `SlotCell` (`CellPending | CellActive | CellVisited`), single `FrameWake`, `SlotPublication`, `MissingDeclaration !Strings.NonEmptyDatraString`, and `LeafHeldScopeOpen` suspension for `ScopedSourceFrame`/`ProviderFrame`.
     - **Single unified evaluator (`observeSyntaxExpression = evaluateExpressionInScope`)**: Rewrite-time semantic observation uses `evaluateExpressionInScope` directly with no separate static type-checker or AST-sniffing shortcut.
     - **Opaque `newtype EvalM` & private `ResolutionStack` (`DatraTypes.Evaluation`)**: `EvalM` hides `EvalEnv`, `EvalCapabilities`, and `ResolutionStack` completely, exposing `evalExpression`, `evalPreservingOwner`, `withDeclarationOwner`, `admitBlockFrameM`, `installBlockThisM`, `deferEval`, `captureEval`, `captureInterpreter`, `tieEvalKnot`, `tieEvalKnot2`, `askDeclarationSeed`, `isResolvingHeadM`, `isUnseededEval`, `withDeclarationSeedM`, `withDeclarationHeadResolutionM`, `withFreshResolution`, and `runProtected*M`.
     - **Unified `DependentDeclaration`, opaque `BlockEntry`, regular bidirectional `it` & subtype-based shadowing**:
       - `DeclarationExpression (DependentDeclaration Expression)` (exported opaquely via `declareType`, `declareValue`, `declareTypedValue`, `declareWithBody`, `addDeclarationModifier`, `addDeclarationModifiers`, `stripOuterDeclarationModifier`, `traverseDependentDeclaration`, `unmodifiedDeclaration`) with `DependentDeclarationBody = DeclaredType expr | DeclaredValue expr | DeclaredTypedValue expr expr` and ordinary `Expression` optional identifier heads (`$"a"`, `$"a"?`, `LiteralTemplate`, dynamic expressions) is the sole declaration AST across expressions, maps, function domains, capture slots, and blocks. `GenericArgument` uses the same optional identifier-expression head.
       - Block admission (`admitBlockDeclaration` / `admitBlockExpression` -> `BlockAdmission` / opaque `BlockEntry`) requires canonical modifier ordering, a provided value (`DeclaredValue` or `DeclaredTypedValue`), `DeclarationDef` whenever a type annotation is present, and a non-optional top-level head (rejecting `a : T`, `def a : T`, non-`def` `a : T := v`, and top-level optional-head declarations like `a? := v` or `def a? : T := v` with `OperationHasNoEffect`).
       - `DependentDeclarationBinding` is a sum type (`SourceDeclarationBinding !(BlockEntry Expression)` | `EvaluatedDeclarationBinding` | `BoundParameterBinding` | `BoundSyntaxBinding` | `ContextualDeclarationBinding` | `CapturePlaceholderBinding`) carrying normalized `BlockDeclarationModifiers` (`DeclarationVisibility`, `DeclarationRole`, `ShadowingProtection annotation = UnprotectedDeclaration | ProtectedDeclaration (Maybe annotation)`).
       - Inner shadowing against any enclosing `def` checks `decideValueSubfederation selected originalAnnotation == DecisionProved ()` (demanding only `T` lazily for `def x : T := v` without forcing `v`, and `v` for unannotated `def x := v`), rejecting violations with `InconsistentShadowing`.
       - All standalone declaration forms (`a : T`, `a? : T`, `a := v`, `a? := v`, `a : T := v`, `a? : T := v`) evaluate uniformly into opaque `EvaluatedDependentDeclarationValue` (`DependentDeclarationValueForm`) over a single-constructor `DeclarationRule val arg res` (with `ruleDependence :: Maybe InterpretedValue` holding an `EvaluatedExpressionBlock` from `Evaluation.Closure.closeExpressionBlockWithRoles [ContextualIt]` only when `it`-dependent over a non-total counterpart, collapsing total counterparts directly to `ruleDependence = Nothing`, and with no separate RHS optional branch). `it`-dependence is checked via `DatraLanguage.Scoping.expressionReferencesScoped`, and mutual evaluation ties a pure lazy knot via `tieEvalKnot2`.
     - **Typed indexing, inhabitation & decisions**: Keep `SlotIndex tag` (`DatraLanguage.SlotIndex`: `ParameterSlotTag`, `GenericBinderTag`, `CaptureSlotTag`, `ContainerSlotTag`, `ContextualDepthTag`, `AtlasPageCountTag`, `FormulationLevelTag`, `BranchIndexTag`, `ProviderDepthTag`, `DigitTailTag`), `DatraOrdinal.Ordinal` / `OrdinalSequence` / `OrdinalFamily` / `OrdinalEnumeration`, `FederationInhabitation`, and Kleene-3 `Decision` strictly separated; avoid untyped `Natural`/`Int` domain indices and shape-inferred equality checks.
     - **Orthogonal `ValueSpecification`, explicit `ValueView`, total `DeclarationWrapper`, `Maybe`/`Just`/`Nothing` algebra & inductive public-contract proof**: `InterpretedValue` keeps `interpretedSpecification :: Maybe ValueSpecification` orthogonal to `interpretedStoredForm :: ValueForm` (with zero post-hoc semantics mutators) and exposes `valueView`, `exactValueForm`, `valueSourceForm`, `valueFederation`, and `valueFederationForm`. `DeclarationWrapper` (`UnnamedValue | PrivateDeclarationValue | PublicRequiredDeclarationValue | PublicOptionalDeclarationValue` via `classifyDeclarationWrapper` in `Evaluation.Identifier`) is the sole outer declaration-wrapper dispatch authority. Core optionality (`NothingForm` / `JustForm`, `NothingSemantics` / `JustSemantics`, `CanonicalNothing` / `CanonicalJust` in `Evaluation.Optional` & `Evaluation.Value`) matches `nothing := (Nothing? := ())`, `Just := T`, and `Maybe T := nothing | Just T` invariant-wise without hardcoding identifier strings in `DatraTypes`: `makeJustValue` enforces bottom annihilation (`Just Never === Never`, so `Never? === Nothing`), constructs clean exact values with `emptyValueAnnotations`, and maps `FederationInhabitation`; `stepMaybeInclusion` is the single directional authority across `Structural/Subfederation` and `Specification/Composition` (`()` subtypes `Nothing`, `Nothing` does not subtype `()`, `Just` is strictly required-tagged so bare `v of Just T` and `Just v of T` are refuted, and `Nothing | Just T` is unconditionally disjoint even for `()?`/`(List T)?`/`(T?)?`); `Evaluation.Specification` owns `contextuallySpecify`, `justUnderlying`/`isSpecifiedNothing` branch preservation, and unified contextual slot admission for unnamed/private/optional-payload slots without forging required public names; and `Evaluation.Optional` / `Evaluation.Access` own `liftMaybeResult` and `unconsList`. `decideClosedPublicResultContract` reads the inductively maintained `interpretedStructuralPublicContract :: Decision ()` in $O(1)$. `DatraTypes.hs` stays a pure re-export facade (with collections in `Evaluation.DependentSum` and integer ranges in `Evaluation.LimitRange`).
     - **Opaque `NamedSlotBinding` / `SlotBinding` / `BinderName` & single generic slot authority**: `NamedSlotBinding = PrivateNamedSlot !BinderName | PublicNamedSlot !BinderName !SlotNameRequirement` (enforcing `requirePublicOptionalBinder` in `makeNamedSlotBinding`) and `SlotBinding = UnnamedSlot | NamedSlot !NamedSlotBinding` unify declaration heads, parameter/capture slots, and `GenericBinder NamedSlotBinding`. Generic binding and slot-routing modules never inspect raw strings or compare names with `==`; `BinderName` has no `Eq` instance. `Evaluation.Overload` is the single authority for slot matching and `splitGenericPrefix`.
     - **Centralized concrete syntax & single opaque string-language fast path**: Concrete source characters live strictly in `DatraLanguage.ConcreteSyntax` and `DatraLanguage.AST.Operator`; 8-bit `DatraByte`/`CharSet` algebra lives in `DatraTypes.Strings.Internal.Byte`; decimal codecs/regular languages live in `DatraTypes.Strings.Internal.Decimal`; `SimpleIdentifierString` wraps `NonEmptyDatraString` directly in `DatraLanguage.Identifier`; `StringTemplate` is the sole quoted-string AST node; and `NonEmptyLangSingle` / `RawLiteral` inside `DatraTypes.Strings.Internal.Lang` is the sole opaque pure caching fast path for concrete strings and identifiers.
     - **Structural `LiteralTemplate` & level separation of `?`/`|`**: Template-level `?`/`|` outside `%(...)` expands branches (`literalTemplateBranches`), while expression-level `%(T?)`/`%(A | B)` are ordinary Datra types for one syntactically present capture slot.
   - Do not introduce single-implementation callback records when a concrete context holding `Scope` suffices.
   - Do not import cross-domain utilities across sibling evaluation domains (e.g., `Evaluation/Function/Generics.hs` must not import from `Evaluation/Declaration/Admission.hs`; `DatraHost`/`Module` must not depend on `Expression.hs`).
5. **Boundaries not to blur**:
   - **AST syntax matching vs. evaluated string/name matching**: Keep `StringInterpolation.hs` / `Matching/{Pattern,Layout}.hs` strictly separate from `StringLang` / `StringCodec`. Share only polymorphic `StringInterpolation/Exact.hs`.
   - **Three distinct value projections**: Keep **source presentation** (`Evaluation.Presentation` + `Evaluation.Scope.Presentation` + `Evaluation.ValueImage`), **interpolation/name text** (`DatraTypes.Strings.Internal.Codec`, module-graph isolated from `Evaluation.Presentation`), and **semantic identity** (`Value/Semantics.hs`) strictly separate; never silently fall back across them.
   - **Name membership (`StringLang`) vs. ordinal enumeration (`OrdinalFamily` / `DeclarationFamilyEnumeration`) vs. unevaluated admission skeletons (`Admission.skeletonLang`)**: Preserve $O(|k|)$ lazy refutation without forcing capture schemas and keep open/transfinite families working without ordinal indexing.
   - **Three orthogonal scope-opening operators**:
     - `source.body` (`ScopedExpression`): isolated namespace projection (public `DependentDeclarationFamily` only, no ambient lexical/contextual layers, preserves `scopeActivation`/`scopeHandoff`).
     - `provider@(body)` (`ProviderQualifiedExpression`): syntax-only qualification against `provider`'s `DeclarationGroup` while captures stay in caller scope.
     - `with [m1, m2] body` (`WithExpression`): ambient-extending `StrictImport` layers enforcing `AmbiguousStrictImport` and subtype-based `InconsistentShadowing`.
   - **Five-stage single-responsibility pipeline (`Parsing` -> `Matching` -> `SyntaxRewriting` -> `Evaluation` -> `Presentation`)**:
     - **Stage 1 (`Parsing.hs`)**: owns core grammar, stratified declaration precedence (`:` tighter than `+`/`-`/`->`/`|`/`~>`/`,`, `:=` looser than `:`/`+`/`-`/`->`, with one trailing declaration at the end of a horizontal phrase), delimiter ownership (`parenthesizedContent` vs. `groupSyntax`), and `;`/`\n` separation (`UnresolvedSequence`, `TerminatedSequence`, `SurfaceReverseInfix`).
     - **Stage 2 (`StringInterpolation/Matching/{Pattern,Layout}.hs`, `Matching.hs`)**: owns compiled pattern matching, separator rules, and single-pass `SyntaxNode` layout/projection (`LayoutM`/`NodeShape`/`SlotSpan` algebra, symmetric `PairNode` for all three unmodified `DeclarationExpression` bodies, `TerminatedSequence` projection on `SequenceNode`).
     - **Stage 3 (`SyntaxRewriting/*` + `Evaluation.SyntaxCapture`)**: owns scope-aware surface elimination (`GroupContainer`, `SpliceableContainer`, `declarationContainerSpec`, `LeafHeldScopeOpen`) and `TerminatedSequence` admission strictly for `Datra.Block` inside `Evaluation.SyntaxCapture.prepareSyntaxCapture` (keeping `libs/std.datra` and `app/DatraHost.hs` untouched). Zero `SurfaceSyntax` nodes survive Stage 3.
     - **Stage 4 (`Evaluation/*` + `src/DatraTypes/Evaluation/*`)**: evaluates pure core `Expression`s only (`SurfaceExpression _ -> Left OperationHasNoEffect`). All pure `DatraTypes.*` modules live in `src/DatraTypes/`; `app/` (`lib:datra-runtime`) owns parsing, syntax rewriting, evaluation, and runtime pipeline logic.
     - **Stage 5 (`Pretty.hs`, `AST/Source.hs`, `CanonicalParsing.hs`, `Evaluation/Presentation.hs`)**: pure output/serialization projections; never consumed semantically.
6. **Retained for future hookup**:
   - `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`.
   - `Fun` stays intact until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
7. **Test rigor & verification**:
   - Pair every static-refutation or negative/exclusion test with a non-vacuous positive control proving the active branch triggers.
   - Exercise ordinary declarations independently of `std.datra`, covering optional names (`a? : T`, `a? : T := v`), optional values (`T?`), non-singleton/template names (`($"a" | $"b") : T`, `$"a_{Nat}" : T`), specification (`~>`/`<~`), and subfederation (`of`).
   - Run focused `-f-liquid` tests after each PR, and one full `cabal test all -f-liquid` check at the end of `PR 4C`.

*(Separate low-priority dead-code audit: `DependentTypes.hs` (73 LoC), `MapOperators.hs` + `ExpansionOperator.hs` (186 LoC), and 6 `NumericalOperators/*.hs` modules (479 LoC) have 0 `app/` callers and are only imported by `test/DatraTypesTests.hs` — 738 LoC total; evaluate independently once algebraic law tests are reviewed.)*

---

## Open Baseline Test Failures

1. **Positional indexing and rendering of `this` (`this[i]` / `yield this`) — deferred post-Part-4 follow-up**:
   - **Symptom**: `StandardLibraryTests.hs:31–33` (`do x := 7; yield this` -> `"x : 7"`, `do def x := 7; yield this[0][2]` -> `"$def"`) and `ScopeTests.hs:228–236` (`this[y-x][1]` -> `"3"`, `this[y-x][0]` -> `"\"y\""`) fail independently of `WholeCaptureExtent`.
   - **Mechanism**: `dependentDeclarationFamilyValue` (`app/Evaluation/Scope.hs`) wraps `emptyAtlasMap` so constructing `this` stays lazy, `Declaration/Projection.hs` yields raw values rather than `(name : value)` / modifier tuples, and `Evaluation.Presentation` has no presentation for `this` / declaration-family map values. Track and restore separately after `PR 4C` without sacrificing lazy `this` construction.

---

## Upcoming PR Plan

### PR 2B-Tests — Full Test Suite Migration & PR 2B Regression Tests
- **Migrate remaining test suites onto the unified PR 2B APIs**:
  - `test/DatraTypesTests.hs`: pass `NonEmpty` to `Strings.nonEmptyLangUnion` in `testOpaqueIdentifierRules` (remaining 2-line fix).
  - `test/Datra/TestSupport.hs` & `test/Datra/TestSyntax.hs`: share test-only helpers (`contextualAccessAt`, `optionalDependentType`, `blockEntryBinding` / `valueBlockEntry` helpers) to eliminate per-file duplication across test modules.
  - `test/Datra/Interpreter/{StandardLibraryTests,FunctionTests,ValInjectivityTests,ClosureCollectorTests,ScopeTests}.hs`, `test/DatraInterpretingTests.hs`, `test/DatraParsingTests.hs`, and `test/DatraRewriteStackTests.hs`:
    - Migrate `DatraLanguage.AST.Syntax` -> `Datra.TestSyntax`, `SimpleIdentifierString "..."` -> `ident "..."`, `DependentArgument` / `constructDependentArgument` / `IdentifierExpressionBody` -> `DeclarationExpression` (`declareType`/`declareValue`/`declareTypedValue`) / `IdentifierExpression`, deleted `DatraTypes.Lookup` -> `"value"`, `sourceDependentDeclarationBinding` / `evaluatedDependentDeclarationBinding` -> `blockEntryBinding` / `evaluatedDeclarationBinding`, opaque `BlockEntry` / `EvaluatedFunction` / `PreparedDependentSlot` / `DatraTypes` exports, and semantic value comparisons replacing deleted `interpretedSpecificationSourceValue` / `CanonicalAssignment` / `CanonicalDependentArgumentType`.
    - Migrate `ValInjectivityTests.hs:61` from Cartesian `AtlasMap` head branching to `LiteralTemplate`.
    - Update the two obsolete optional-head block-entry tests in `StandardLibraryTests.hs` (`do rule x? := 7; yield x + 0` and `do def x? := 7; yield x + 0`) to assert rejection with `OperationHasNoEffect`.
    - Verify `DatraInterpretingTests.hs` presentation & subfederation expectations for `EvaluatedDependentDeclarationValue` (`a? : T`, `a? : T := v`, including `2 of (a? : Nat := 2) == true` and `3 of (a? : Nat := 2) == false`).
- **Add PR 2B regression tests (stdlib-free + stdlib integration)**:
  - **Bidirectional `it` & `declarationContainerSpec` / `LeafHeldScopeOpen` waking**:
    - Required & optional heads (`a := it`, `$"k_%(it)" := 1` collapsing to `k_1 := 1`, `$"k_%(it)"? : (0..4)`, `a : IdenStr := it`, `$"k_%(it)" : Nat := 5`).
    - Outer `it` isolation & `_it 1` inside declarations (`f := (Nat -> Any do yield ($"k_%(it)" : Str))`, `f := (Nat -> Any do yield ($a | $b) := (if it = $a then _it 1 else 0))`, local block `args := _it 1`).
    - Inner shadowing & isolation (`$"k_%((1; 2) !? it)" : Str`, `outer : ($"inner_%(it)" : Nat)`, `$"k_%(do it := 99; yield it)" : Str`, `source := (it := 42); $"k_%(source.it)" : Str`).
    - Rewrite-time two-slot waking (`$"k_%(if it = 0 then \"a\" else \"b\")" := 0`, `$"%(it.tag)" := (tag := "foo")`, forward `let m` in `m.a`, outer `"it"` shadowing by pending `ContextualIt`, mutual cycle settling without leaking outer `it`).
    - Lazy two-sided knot termination & specification/subfederation: dead branch (`$"k_%(it)" : (if true then Nat else it)`), deferred function (`$"k_%(it 0)" := (Nat -> Any do yield if it = 0 then 1 else _it 1)`), unreferenced `let $"k_%(it)" := it`, mutually dependent specification (`$"k_%(it)" : (if it = $"k_1" then 0..1 else 0..5)`), Cartesian vs. dependent fiber (`($p_0 | $p_1) : (0..1)` vs. `$"p_%(it)" : (0..1)`), and closed-rule vs. distinct-rule subfederation (`$"p_%(it)" : (0..2)` vs. `$("p_", "%(it)") : (0..4)`).
  - **`def`-guarded typed block admission & rejections**: `def a : Nat := 5`, `let def a : Nat := 5`, `def rule a : Nat := 5` admitted; `a : Nat`, `def a : Nat`, `a : Nat := 5`, `let a : Nat := 5`, `rule a : Nat := 5`, and top-level optional-head declarations (`a? := 5`, `def a? : Nat := 5`, `rule a? := 5`) rejected with `OperationHasNoEffect`; `def let a : Nat := 5` reports `InvalidDependentDeclarationModifiers`; `def a : Nat := -1` fails subfederation; `def a : (0..0) := 0` fails `SingletonTypeAnnotation`; modified declarations in expression position fail with `OperationHasNoEffect`.
  - **Uniform subtype-based shadowing**: `def x : Int := 1` -> `x := 2` vs `x := -1` (`InconsistentShadowing`), unannotated `def T := Int` -> `T := Nat` / `T := 5`, `def locked := 1` -> `locked := 1` vs `locked := 2`, lazy annotation-only demand (`def x : Nat := broken_undef` shadowed by `x := 2` without forcing `broken_undef`), parameterized `def $"slot_%(i : Nat)" : (0..i) := 0` -> `slot_3 := 2` vs `slot_3 := 5`, and nested `def` chain soundness (`def x : Nat := 1` -> `def x : Int := 2` -> `x := -5`).
  - **Optional names vs. optional values (`Maybe`/`Just`/`Nothing`) & stratified declaration parsing**: `a? : T`, `a? : T := v`, `T?` (`Never? === Nothing`, `() of Nothing`, `Nothing of () == false`, `() of T?` selecting `Nothing` unambiguously even for `()?`/`(List T)?`, `Just 3 of Nat == false`, `3 of Int? == false`, `Just 3 of Int? == true`, contextual lifting in function/capture slots without forging required public names, `!?` binding unwrapped `it`), `~>`, `<~`, `of`, `x : Nat := 5`, `d : from 20 to 40 := 28`, `x : 5 + y : 10 = 15`, `x : ...^2 + y : 1 = ...^2 + 1`.
- **Verification**: Full `cabal build all --enable-tests -f-liquid` (0 errors, 0 warnings) and full `-f-liquid` test suite run across all test executables.

---

## Access and coalized maps

**Proposed order** — Finish PR 2B-Tests so the old forms have a regression baseline. Land Maps A first and use explicit `@` wherever access must win. Switch bracket parsing in Maps B alongside the ordered rewrite below. If argument matching still discards hard errors, bring forward the relevant PR 3A fix before enabling fallback. After B, the capture work (D–E) can run without the recursive stdlib. Land C as soon as `Datra.fun_body` works, before testing `with` against `List Datra.Expr` in F. Keep the deferred `this` member shape and rendering decision separate.

### PR Maps A — One access operator, two receiver views

Parse one tight, left-associative `@` suffix in `Parsing.accessedTerm`. Give it one surface AST node and one rewrite decision. Keep the right operand as syntax until the receiver's view is known. Parentheses delimit a compound operand on either view. The spelling `@(...)` alone cannot tell us which one we have.

| Current source | Explicit access | What must survive |
| --- | --- | --- |
| `a[b][c]` | `a@b@c` | Select from the first result |
| `a[b[c]]` | `a@(b@c)` | Compute the selector first |
| `a[b].c` | `a@b.c` | Project from the selection. Use `a@(b.c)` to project inside the selector |
| `f a.b[i + 1]` | `f a.b@(i + 1)` | Projection and access bind inside application |
| `slots[0..n]` | `slots@(0..n)` | Select a range from the generic map in `Args` |
| `a[0; 1..]` | `a@(0; 1..)` | Retain the selected tail as one member |
| `a[0, 1..]` | `a@(0, 1..)` | Concatenate the selections |
| `Datra@(do …)` | `Datra@(do …)` | Select syntax from the provider while capturing in the caller |

- **Provider view.** Use the lexical `DeclarationGroup` exposed by `scopedDeclarationGroupForValue`. Reuse `HeldProviderOpen`, qualified candidate search and publication wake-up. Preserve contextual depths and rejected-candidate evidence. Never reinterpret a rejected provider phrase as a value lookup.
- **Map view.** Rewrite the selector in caller scope and lower to `MapAccess`. Preserve `lazyRecursivePrefix`, checked `accessValues`, clipping, specifications and mapped selectors. Ordinary access must work on an open parameter or a lazy recursive source without first evaluating it to try opening a provider. Keep `.` as isolated namespace projection.

**Check the boundary first.** A declaration family can carry enumeration evidence while `dependentDeclarationFamilyValue` still wraps `emptyAtlasMap`. Conversely, `coalizeDependentDeclarationFamily` can attach that same family to an actual ordinal map. Treat the lexical provider and its projected rows as distinct views. Record which view was exposed at construction or projection if the existing evidence cannot distinguish them lazily. Never dispatch on mere presence of a family or try both operations in order.

Test a plain map, a named map without a lexical group, the host provider, a pending provider and the projected rows of a group. Check which views aliases preserve and whether source can expose both at once. If a receiver genuinely offers both with no way to distinguish them, resolve that case before switching the grammar. Include the future `this@i` in that audit without forcing enumeration on scope creation.

**Exit check** — Route existing bracket access and explicit map access to the same `MapAccess` operation. Keep bracket fixtures as controls for Maps B. Render definite access with `@` and migrate access-sensitive examples, especially `slots@(0..n)` in `libs/std.datra` and the root README. Verify the table, grouped nested selectors and an invalid insertion. Test provider capture, suspension and rejection alongside ordinary access without the stdlib. Preserve separate round trips for source and canonical AST data (`Pretty` / `CanonicalParsing`).

### PR Maps B — Square brackets construct a coalized map

Give `()`, `{}` and `[]` a common sequence parser for atlas, argumentative and coalized maps. Represent the bracketed members alongside `AtlasMap` and `ArgumentativeMap` and preserve the delimiter through syntax matching. Assemble the ordinary atlas contents first, then apply `coalizeValue` once to the whole result. A coalized map occupies one outer position and retains access to its internal positions.

| Target source | Meaning or result |
| --- | --- |
| `[]` | Coalize the empty atlas `()` |
| `[x]` | Coalize `x` once, including when it is already a map |
| `[a; b]` | Coalize the sequence as a whole |
| `[a, b]` | Coalize the concatenation as a whole |
| `([10; 20]; 30)@0@1` | `20` |
| `([10; 20]; 30)@1` | `30` |
| `a[b]` | Prefer application to `[b]`. If no call applies, select from `a` using `b` |

Remove unary `><` from source operators, prefix and application parsing, matching and source output. Update AST traversal, inverse matching, canonical parsing and printing together. Keep one semantic coalization implementation. Replace `>< (List Char)` with `[List Char]` and likewise for `InhabitedStr` until Maps C. Migrate the integer definitions immediately.

```datra
let Int := [Nat; $Complement?]
let IntLimit := [NatLimit; $Complement?]
```

#### Preserve `a[b]` through ordered rewriting

Parse the brackets once. Replace the dedicated postfix access parser with a bracketed operand that retains its contents through matching. Keep ordinary declared syntax precedence. Give `a[b]` and `a [b]` the same ordered interpretations. Use `a@b` to force access or `a ([b])` to force application. Only a direct bracket group participates. Passing a variable whose value happens to be coalized is ordinary application.

1. **Application first.** Check whether `a` accepts the single coalized argument `[b]`. If a call applies, commit to it even when `a` also exposes a map view. A failure in the chosen body or its result contract stays a call failure.
2. **Access second.** Only a definite non-callable receiver or a definite mismatch of every call alternative advances the rewrite. Restore the incoming scope and submit the original bracket contents to the map view from Maps A. Thus `a[0; 1..]` selects with `(0; 1..)`, while `a[0, 1..]` uses concatenation. Remove only the outer bracket boundary, so `a[[b]]` selects with `[b]`. Empty `a[]` has no selector and remains application only.

Keep this choice in `SyntaxRewriting.Stack.Machine` before `ApplyArgFrame` commits a `FunctionApplication`. Share argument preparation and overload selection with `Evaluation.Function.applyFunction`. Preserve the reason for a mismatch before `selectFunctionCandidate` normalizes failures. Catching `NoApplicableFunctionAlternative` after invocation would also catch errors from inside the selected function.

Hold a publication-blocked call and retry it on wake. Ambiguity, undecidable applicability and hard errors give no permission to select. For an open receiver whose view is known only at invocation, retain the ordered choice over rewritten core operands and use the same applicability decision there. Keep surface syntax out of evaluation. Discard speculative call bindings and publications before rewriting the selector in its original scope. Share valid observations without forcing a lazy map or evaluating the receiver twice. If neither candidate succeeds, report the access failure with the rejected call evidence.

**Exit checks**

- Compare `(10; 20)[1]` with `(10; 20)@1`. Give a dual-view receiver distinguishable call and access results. Test a matching domain, a rejected domain and an accepted call whose body fails despite a valid selector.
- Exercise ambiguity, a forward call that wins after wake and the same open parameter supplied first a function and then a map. Check `a[b][c]`, `f a[b]` grouped as `f (a[b])`, both selector shapes above and round trips for explicit `a@b` and `a ([b])`.
- Parse, rewrite, evaluate and re-render the coalized map examples. Cover newline separators, grouped arrows, optional names and values, idempotence, overlapping positional operands, named rejection and preserved declaration views. Reject unary `><`.

### PR Maps C — Coalize collections at their definitions

Wrap each completed fixed point. This keeps the empty case, cons step and binding of `this` visible to `recursiveCollection` in `Evaluation.Expression.Recursion`. The nonempty list needs its own outer boundary because it constructs a fresh head/tail pair.

```datra
let List := (&T? -> Any) (do yield [fun (() | (T; this))])
InhabitedList := (&T? -> Any) (do yield [T; List T])
Stream := (&T? -> Any) (do yield [fun (T; this)])
Collection := (&T? -> Any) (do yield ((List T) | (Stream T)))

let Str := List Char
let InhabitedStr := InhabitedList Char
```

**Check the semantic boundary before changing the aliases.** `accessSingleValue` currently dispatches on `DependentSumForm`, while `coalizeValue` exposes `CoalizationForm`. Verify that collection projection and validation still reach the underlying dependent sum through that boundary. Preserve the outer slot when forwarding a collection operation. Reuse `Strings.Value.coalizedCharSequenceLang` for character lists and keep string recognition independent of alias names.

**Exit check** — Compare raw and bracketed fixed points for element access, finite prefixes of streams, membership, specification and invalid elements. Then exercise the actual stdlib definitions. Check empty, singleton and nested lists, split head/tail matching, adjacent collections as separate arguments, `Collection` alternatives, `Str = List Char`, `InhabitedStr = InhabitedList Char`, empty-string exclusion from `InhabitedStr`, and `List Str` preserving two strings. A finite observation of a stream must terminate without traversing its tail.

---

## Coalized captures and stdlib hooks

**End goal** — A declaration author can say which captures inherit from one another. The rewrite stack can then implement the same scoping rule for `if` and a user-defined phrase. Today `do … yield …` needs the second capture to see declarations from the first. The two arms of `if` need the same incoming scope. The current flat sequence of captures specifies only the first relationship.

The proposed `if` rule in `libs/std.datra` groups the arms in its identifier expression.

```datra
`if %Bool [(then %(Datra.Expr));(else %(Datra.Expr))?]`
```

Calls still read `if condition then a else b` or `if condition then a`. The brackets and semicolon describe the head. They consume no tokens at the call site. The group occupies one position in the outer sequence and keeps its members individually addressable. Each member starts with the continuation established by the condition.

```text
caller → condition → shared incoming scope
                       ├─ then → local effects
                       └─ else → local effects (if present)
```

Within a member, ordinary captures still advance left to right. Neither member can publish into its sibling or the next outer capture. Resume the outer sequence from the group entry. Only the enclosing rule's result contributes its usual outward effects. Grouping specifies scope. The hook decides which expressions to demand.

### PR Maps D — Preserve coalized groups through matching and rewriting

1. **Parse both levels.** Add a grouped member form to `LiteralTemplatePart` and `StringParsing`. Keep `%(…)` in expression grammar and the outer `?` on the whole `else` phrase. Handle nesting, nullability, escaped literal delimiters and source/canonical round trips. An absent arm contributes zero captures and zero effects. Reject malformed groups and retain the existing nullable-head check.
2. **Compile once per alternative.** `DependentDeclaration.templatePartBranches` currently flattens sequences during optional/either expansion. Derive the matching tokens and a nested grouping of `CaptureSlot`s together, before boundaries disappear. Preserve ordinary word spacing, branch ordinals, capture extents and name matching. For the two `if` alternatives the leaves are respectively `condition, [then; else]` and `condition, [then]`. Keep the singleton boundary. The selected declaration head and branch ordinal must recover the same grouping for `DeclarationBranchApplication` without inspecting keyword text.
3. **Share the continuation transition.** `evaluateCandidateCaptures` currently advances one `CandidateContinuation` after every capture. Save the entry continuation per nested group, run each member from that entry and retain its completed captures and diagnostics separately from its local publications and named bindings. Use the member's scope for target resolution, child and terminal rewrites, and block admission. Keep the existing linear transition for ungrouped captures, including `do`.
4. **Resume from the same boundary.** Carry the group position and entry effects through `CaptureFrame`, blocked targets, speculation and rollback. Rebase on new caller publications. Use the same transitions in `refreshSelectedCandidate` during wake and verification. A blocked member must never wake on its sibling's declaration. Avoid replaying proved observations or installing the prefix twice.

**Exit check** — In `DatraRewriteStackTests`, compare two otherwise identical user rules with grouped and sequential captures. Publish a local syntax rule in the first member and probe it in the second and after the group. Only the sequential control sees it. Repeat with named bindings, an omitted member, nested groups, a rejected candidate and a forward declaration that wakes the group. Confirm both arms see the caller's new declaration and `do … yield …` still forwards block declarations.

### PR Maps E — Invoke a mixed value and syntax rule with lazy arms

Use `if` as the first end-to-end consumer. `DatraHost` currently registers only `ExpressionBlockDeclarationHook` as a native syntax hook. In `Evaluation.Declaration`, the native path prepares structural captures and ordinary multi-argument application evaluates its supplied arguments. The grouped head needs a checked Boolean plus one group of unevaluated expressions with their caller origins. Preserve slot identity through the structural/semantic split, including unnamed arms. Use the same preparation for rewrite-time observation and runtime invocation.

- Derive the two input shapes from the expanded head. With `else` the hook receives `(Bool; [Datra.Expr; Datra.Expr])`. Without it the hook receives `(Bool; [Datra.Expr])`. Replace the flat three-argument adapter. An absent phrase supplies no `Datra.Expr?` value. Test selection through the original head and through a renamed rule.
- Evaluate the condition once per invocation. Carry its visible named bindings into both arms. In particular, reducing `1 >= (next : 2)` to `false` alone loses `next`. Preserve that evidence at the point the operands are observed, without re-running the comparison or walking source for names.
- Select one arm in `if_body`. A false condition with no `else` returns `()`. Structural matching may inspect both arms. Defer value-dependent checks in an unselected arm, including nested rule calls. Keep rewriting in Stage 3 and pass only prepared core expressions into evaluation. Do not construct the group by eagerly evaluating an atlas map.

**Exit check** — Restore the condition-local examples in `ScopeTests` and the lazy cases in `DatraInterpretingTests`. Require `if 1 >= (next : 2) then 1 else next` and `if (next : 2) = 2 then next else 0` to return `2`. Check that `next` stays local. Pair `if true then 7 else (1 and false)` with the selected failing arm once `and` is wired. Also test a non-Boolean condition, nested and missing `else`, qualified calls, forwarding and a counted single evaluation of the condition.

### Maps F — Complete the standard library hooks

Use focused PRs for each remaining hook family. The shared capture machinery supplies scope and demand information. Each hook still owns its operation.

| Hooks | Contract to verify |
| --- | --- |
| `fun_body` | Bind recursive `this` lazily. Check `fun 5` and productive prefix access, then run Maps C. |
| `with_body` | Open strict imports for the body only. Check ambiguity, shadowing and isolation with the coalized list of expressions. |
| `len_body`, `of_body` | Demand the operands their operations need. Check finite and infinite length, indeterminate length and both subfederation outcomes. |
| `not_body`, `and_body`, `or_body` | Preserve Boolean checks, precedence and operand demand. Exercise the nested calls in the conditional tests. |

**Completion check** — Load the real `libs/std.datra` from `datraHostScope`, invoke every hook through its declared rule and run the full `-f-liquid` suite against the baseline. Include the existing modifier, literal, range and `do` paths. Keep `Datra.ordinal` in `libs/ordinals.datra` and general evaluation of open typed expressions as separate work.

---

## Argumentative maps in identifier expressions

**Proposal** — In a backtick head, `{…}` specifies which clauses can change places. `[…]` specifies which clauses share an incoming scope. These are independent decisions. Start after Maps D preserves the structure of a head through matching and resumption. The first tests can use ordinary user declarations without waiting for the stdlib hooks.

```datra
`window {(start %(_lo : Nat)); (step %(_by : Nat))?; (stop %(_hi : Nat))}`
```

The braces and separating semicolons belong to the declaration. At a call site, each required clause occurs once and each optional clause occurs at most once. A whole clause moves together, including its literals and any number of captures.

| Call | Captures in the selected branch's declaration order |
| --- | --- |
| `window start 2 stop 8` | `_lo = 2`, `_hi = 8` |
| `window stop 8 start 2` | `_lo = 2`, `_hi = 8` |
| `window stop 8 step 3 start 2` | `_lo = 2`, `_by = 3`, `_hi = 8` |

There are eight call orders across two branches, two without `step` and six with it. Omitting `step` leaves no placeholder. In the last example the matcher encounters slots 2, 1, 0. The body receives 2, 3, 8 in slots 0, 1, 2. All three values satisfy `Nat`, so a type check alone would miss a swapped binding.

### PR Maps G1 — Compile and match whole clauses

- **Parse at the right level.** Extend `StringParsing.literalTemplateAtom` and `LiteralTemplatePart` alongside the Maps D group. Separate members at the current delimiter depth. Keep `%(…)` in expression grammar, including ordinary argumentative maps inside capture types. Preserve template-level choice, optionality and the nullable-head check. An all-optional group may disappear after a required prefix. Reject empty members and ensure every consumed member advances the cursor. Preserve literal brace and semicolon tokens via escaping and test source and canonical round trips.
- **Assign slots before matching.** `DependentDeclaration.templatePartBranches` expands alternatives and flattens sequences. `Matching.Pattern.compileDeclarationBranchMatcher` currently numbers the flattened captures from left to right. Give each surviving member its declaration position and its ordered `CaptureSlot`s in the selected branch. A permutation is a presentation of that branch. Keep the same `BranchIndex`, including when several members have identical targets or no capture names.
- **Match incrementally.** Extend `CompiledPattern` with a group step. In `matchCompiledPattern`, track the cursor, remaining members and enclosing suffix. Try eligible members by leading tokens where possible, project captures with `captureSpan`, remove the consumed member and continue. Backtrack over competing boundaries. Reserve room for the suffix and keep whole versus proper capture extent, soft newlines and hard semicolons intact. A keyword inside a grouped argument cannot start a sibling clause. Keep declaration priority, longest-first prefixes and `matcherProposesExtent` for operand matching.
- **Bound the work.** `Evaluation.Arguments` describes the value semantics using a union of permutations. Use exhaustive permutations as a small test oracle only. Never build one matcher or declaration per ordering. Cache failed structural suffixes only when the group, remaining members, cursor, prefix limit and continuation agree. Keep semantic decisions out of that cache. Ambiguous inputs can still require search.

**Exit check** — Compare matches and slot assignments with exhaustive expansion for small groups. Exercise all eight `window` calls, missing and repeated clauses, multi-capture members, an optional middle member, common prefixes, nested groups, a trailing literal and an enclosing application. Instrument ten distinct keyword clauses in reverse order to catch construction of 3,628,800 permutations before matching.

### PR Maps G2 — Resolve presentations and preserve scope

**Three orders matter.** Keep source spans in call order for diagnostics. Feed captures to `evaluateCandidateCaptures` in declaration order before any continuation advances. Assemble the invocation in that same slot order. `prepareSelectedDeclarationBranch` indexes targets by slot, `invokeSelectedDeclarationApplication` pairs slots and captures with `zipExact`, and closure resolution pairs them again. Verify all three paths agree for unnamed, named and mixed syntax/value captures. Preserve the original caller of forwarded syntax.

| Head fragment | Accepted order | Scope of the two members |
| --- | --- | --- |
| `(A B)` | A then B | B inherits A's effects |
| `{A; B}` | Either | B inherits A's effects even if B was written first |
| `[A; B]` | A then B | Both start from the group entry |
| `[{A; B}]` | Either | Both start from the group entry |

For the last row, define the composition explicitly in the head compiler. Each presentation of the sole argumentative group supplies its immediate members to the coalized scope boundary. Keep each member's internal sequence intact. Braces around two independently coalized subgroups instead permute those subgroups as units. This rule concerns capture scopes only. It makes no change to value-level coalization or to which lazy arm a hook demands.

Use a renamed conditional as a composition test. The head below admits both `choose false then 1 else 2` and `choose false else 2 then 1`. Both must select `2` with the same incoming scope. Keep the standard `if` head in Maps E ordered.

```datra
`choose %Bool [{(then %(Datra.Expr)); (else %(Datra.Expr))?}]`
```

**Resolve competing matches before committing.** Within the same declaration branch and prefix, follow the written-order preference in `Evaluation.Specification.ArgumentativeMap`. Prefer a valid declaration-order match, otherwise require one distinct valid reorder. Coalesce duplicate paths to the same slot assignment. Preserve existing precedence between unrelated declarations.

For example, consider the head below.

```datra
`route {(via %(_a : Nat)); (via %(_b : Nat)); (to %(_end : Nat))}`
```

`route via 1 via 2 to 3` has a valid written-order match. In `route to 3 via 1 via 2` both assignments of the two `via` clauses survive and neither is in written order. Report the ambiguity through the existing candidate diagnostics. The stack currently commits on the first accepted candidate. Resolve competing assignments after capture checks and before demanding the return observation in `selectCandidate`. Never run a body to break the tie.

Blocked targets retain their group position, slot assignment and continuation on wake. An undecidable competitor cannot establish uniqueness. Roll back rejected bindings and publications, then use the same ordering in `refreshSelectedCandidate`, speculative verification and block admission. Keep the existing rejection evidence at the offending source span.

**Exit check** — Use an earlier declared block that publishes syntax consumed by a later clause. Reverse their source order, then wrap the group in brackets and verify isolation in both orders. Repeat with a forward publication, a rejected match, a qualified provider and a closure. Cover a valid written order, a unique typed reorder, two equally valid reorders and a blocked competitor. Count body invocations to catch speculative execution. Check `choose` structurally first, then run it against the hook once Maps E lands.

### PR Maps G3 — Keep identifier lookup and declaration admission consistent

Backtick heads also feed `scopedIdentifierBranches`, name admission, lookup and projection. For heads with a string interpretation, recognize all legal spellings and return captures in declaration order. Share the grouped head and slot assignment with the syntax matcher. Keep AST span matching and `StringLang` membership separate. Preserve the existing treatment of syntax-only captures.

- Update `declarationBranchSkeletonLang` and `identifierHeadAcceptsName` so a reordered name survives cheap refutation without forcing a schema. Use the same remaining-member transitions over literal and capture languages for name recognition. Exact matching in `Evaluation.Declaration.Admission` and `Evaluation.Scope.Lookup` must still reject malformed names and detect collisions that exist only in a reordered spelling. For example, the value head `pair {red; blue}` overlaps `pair blue red`.
- Keep one prepared branch per genuine alternative. `Declaration.Projection` and lookup currently pair written branches with cached evidence positionally. Enumerate distinct names lazily when enumeration exists, preserving their owning branch. Never require enumeration for membership. Keep quoted string templates and ordinary data maps unchanged.

**Exit check** — Test a finite literal head in both orders, dynamic names with two same-typed captures, collisions, an unavailable ordinal projection, and an unrelated name that refutes without forcing a broken capture target. Verify a selected application survives canonical serialization and replay with the same bindings. Run the parser, rewrite-stack and interpreter suites, then `cabal test all -f-liquid`.

---

## Part 3 — Generics, Lean `ClosureContext`, `Inverse` & `Recursion`

### PR 3A — Generic Scoping, Hoisted `GenericNames`, `Map`-Backed Slot Tables & `^T` Existential Protection
- **Delete static-only generic name helpers & `FunctionType.hs` synthetic `representative` rewriting**:
  - Remove `domainGenericStaticNames` and `domainParameterNames` (`src/DatraLanguage/Scoping.hs`) and replace `FunctionType.prepareFunctionDomain`'s synthetic `IdentifierReference` rewriting.
- **Shared hoisted generic-name helper (`GenericNames.hs`)**: Add `prepareGenericNames` evaluating each `GenericArgument`'s `genericArgumentName` once in telescope order into `BinderName`, hoisting evaluation out of per-reference AST walks. Unify `EitherType` / `MapConcatenation` domain container unwrapping across `FunctionType.hs`, `FunctionArguments.hs`, `Function.hs`, and `Closure.hs`.
- **Eliminate association-list & error-swallowing bugs in `Evaluation.Overload` (`src/DatraTypes/Evaluation/Overload.hs`, `Value.hs`)**:
  - Replace association lists (`Replacements = [(ParameterSlotIndex, Maybe InterpretedValue)]`, `genericEvidence :: [(GenericBinderIndex, [InterpretedValue])]`, `MatchedArgumentBindings` lists) with `Map ParameterSlotIndex` / `Map GenericBinderIndex`, making duplicate bindings per slot/generic index unrepresentable at the type level and eliminating repeated `lookup`/`sortOn fst`/`filter ((/= binderId) . fst)` rebuilds.
  - Stop collapsing hard evaluation failures (`UnknownIdentifier`, `InconsistentShadowing`, `AtlasMapFederationOperationUndecidable`) into `Nothing` / `OverloadNoMatch` in `matchSlotValue`.
- **Fix remaining scoping, validation & `^T` protection bugs**:
  - `src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`): Never bind ordinary parameter names inside `FunctionTypeExpression` `domain`/`codomain` (runtime only binds generics there); pass `emptyChildScope` to non-block `body` expressions in `FunctionApplication (domain -> codomain) body`.
  - `src/DatraTypes/FunctionType.hs` (`forwardGenericBoundReference`) & `src/DatraTypes/Evaluation/FunctionArguments.hs` (`genericReferences`): Unify both walks onto hoisted `BinderName` / `Set GenericBinderIndex` traversal, eliminate quadratic `null (genericBinders expr)` walk, fix `ChildScope` shadowing, eliminate double evaluation of generic binder names/annotations, and use `Evaluation.Identifier`'s shared unwrapping helper.
  - `app/Evaluation/Function/Generics.hs` & `app/Evaluation/Function.hs`:
    - Extend `CompiledOrdinarySlot` coverage across `EitherType` / `MapConcatenation` domain containers so parameters inside `EitherType` domains also receive telescope validation and `^T` protection.
    - Fix **error & undecidability swallowing**: Stop dropping errors/undecidability in `inferGenericArgument` and `isSubfederation`, propagating `Either InterpretingError` / `Decision` cleanly and rejecting ambiguous generic bindings.
    - **Eliminate eager body/bound evaluation at function creation**: Move `reservationTarget` (`genericFamilyEnvelope`) and `coalizedMapView` (`genericFunctionCoalizedMapView`) out of eager `<-` bindings in `createFunctionWithEvaluatedTypes` into opaque lazy `FunctionDerivedViews` on `EvaluatedFunction` so constructing a function never eagerly executes its body or forces generic bounds.

### PR 3B — Lean `ClosureContext` & Removal of `ClosureSelf` / `DefinitionReference` / `selfRecursive`
- **Delete `ClosureSelf`, `DefinitionReference`, `selfRecursive :: Bool`, unused `DependencyPath` tail & string contextual matching**: Remove `ClosureSelf` `_this 0` rewriting (`app/Evaluation/Closure.hs`), dead/unsound `DefinitionReference` (`Closure/Resolver.hs`, `DatraTypes/Closure.hs`, `Closure.hs` — under subtype-based shadowing, outer `def`s can be narrowed in inner scopes and must be captured lexically), dead `selfRecursive :: Bool` (`ClosedBlockBody` in `src/DatraTypes/Evaluation/Value/Semantics.hs`), unused multi-segment `DependencyPath` tail, `functionClosureParameterNames :: [String]`, and `contextualRoleNames` string matching (resolving contextual roles structurally).
- **Delete `DatraTypes.Closure.Resolver` & replace with `EvalM`-backed `ClosureContext` & `Map`-backed collection**: Delete `app/Evaluation/Closure/Resolver.hs` and `Resolver` in `src/DatraTypes/Closure.hs`, running closure collection over a thin `ClosureContext` built directly inside `EvalM` (holding `Scope` plus captured schema/selection capabilities, zero 3-field callback indirection), replace `closureCollected :: [(DeclarationOccurrence, ...)]` with `Map DeclarationOccurrence (BlockEntry Expression)`, and remove eager `evaluate` calls on `CallerProvider` expressions.
- **Fix closure correctness & laziness bugs**:
  - **Branch schema scope**: Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (reusing cached per-branch schemas and fixing silent failure swallowing).
  - **Self-recursive cycle seeding**: Seed `envActive` with the owning `DeclarationOccurrence` so self-recursive declarations terminate cleanly while preserving all references (single-name, multi-branch, template, qualified `M.f`, `DeclarationBranchApplication`) as written.
  - **Non-forcing contextual provider metadata**: Keep `Maybe DeclarationGroup` separate from lazy contextual value thunks on `ContextualBinding` (`Value.hs`, `Scope/Contextual.hs`) so static provider walking never forces recursive `Fun` `this` thunks (`<<loop>>`).
  - **Live-scope degradation**: Mark `closureRequiresLiveScope = True` (`OpaqueBody`) for dynamic `Lookup`, bare/dynamic `_this`/`_it` not statically proved within local depth, and dynamic `WithExpression` / `ProviderQualifiedExpression` / compound branch captures (isolated `ScopedExpression` bodies cannot capture ambient bindings — only the `source` operand can). Keep finite static `Lookup`s self-contained when all keys resolve statically.
  - **Complete capture & shadowing handling**: Collect ambient `DeclarationBranchApplication` captures; resolve local template/dynamic block declarations against the block's own declaration occurrences (instead of `declarationStaticNames`); handle `EitherType` domain parameters in `closeFunctionSignature`.

### PR 3C — Shared AST/Scope Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`
- **Shared AST & scope authorities**: Reuse `AST.functionTypeSignature`, `AST.staticReferencePath`, `ContextualDeclaration.bareContextualPrivateRole`, `Scoping.traverseScopedBlockItems`, and `Scope.isExpressionBlockDeclarationBranch` across `Closure.hs`, `Inverse.hs`, `Recursion.hs`, and `Expression.hs`. Move `checkedConcatenation` redundancy detection out of `Evaluation/Expression.hs` into `src/DatraTypes/Evaluation/Concatenation.hs` so expression evaluation never constructs throwaway comparison maps.
- **`app/Evaluation/Inverse.hs`**:
  - Delete hardcoded `contextualSurfaceName`/`contextualRoleNames` string checks, resolving `it`/`_it` structurally via `ContextualRole` / scope (respecting lexical shadowing and `_it` at `itDepth > 0`).
  - Respect `childScopeOpensProvider` and `BlockCapture` scoping; use `isBlockCaptureTarget` instead of hardcoded `[blockCapture, yieldCapture]`.
  - Share scoped traversal helpers instead of duplicating `Closure.hs`.
  - Expose three-valued `decideCaptureReference :: ... -> Decision ()` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures, including dynamic `Lookup`, bare `_it`, dynamic `_it k`, and unqualified branch heads) for reuse by `PR 4B`.
- **`app/Evaluation/Expression/Recursion.hs`**: Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), derive `Ord` on `DeclarationOccurrence` to track visited cycles in `Set DeclarationOccurrence` instead of `notElem`, replace manual `repeatExpressions` recursion with `concat . replicate`, and check `ContextualThis` occurrence identity on `withThis`'s layer.
- **`app/Evaluation/Identifier.hs`**: Resolve contextual `it` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.

---

## Part 4 — Acyclic Splits, Lazy Memoization & Outer Pipeline Cleanup

### PR 4A — Acyclic `Declaration`/`Function`/`Scope` Splits, `ScopeProtection` & Telescope Collapse
- **Acyclic module splits & deduplication (zero knot-callback threading via `EvalM`)**:
  - `app/Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment directly over `EvalM` (`buildDeclarationCanonicalEvidence` + shared `DeclarationCanonicalWitness` wrapper deduplicating `Declaration.hs` and `ValueImage.hs`).
  - `app/Evaluation/Declaration/Invoke.hs`: structural syntax capture, branch invocation, family function construction, unified provisional seeding (`withDeclarationProvisionalSeedM` + `seedCallableValue`), `evaluateDeclarationTarget` (unifying all 6 sites and fixing missing seeding in `Projection.hs`), `materializeDeclarationBranch`, and unified evaluated-payload + slot-witness application (eliminating 3–4× duplication) directly over `EvalM`. Replace `Either` + list-comprehension split with `partitionEithers`/local ADT.
  - `app/Evaluation/Scope/DependentDeclarations.hs`: own `buildDeclarationScope`, `evaluateDeclarationScope*`, and `dependentDeclarationFamilyValueForBindings` (moved out of `Expression.hs` so `DatraHost`/`Module` do not depend on `Expression.hs`).
  - Clean up `Evaluation/Scope/Protection.hs` & opaque `ScopeActivation`/`DynamicScopeLabel`/`ScopeProtection`: hide raw constructors outside `DatraTypes.Scope.Protection` / `DatraTypes.Scope.Internal`, store policies in a `Set ScopeProtectionPolicy` behind an opaque `ScopeProtection` smart constructor (eliminating `sort . nub` / `normalizePolicies` deduplication), replace `activationLabels` intermediate list allocation with a direct `activationContains :: DynamicScopeLabel -> ScopeActivation -> Bool` walk, and delete the hand-rolled `Pair` functor (`Protection.hs`).
  - Decompose `Evaluation/Function.hs` & `Evaluation/Function/Generics.hs`: move `validateExistentialPackage` and `genericReservationTarget` into `Function/Generics.hs`; collapse the **3×** call-time re-evaluation of ordinary parameter annotations across `prepareWith` and `evaluatePreparedBodyWith` into a single telescope walk (calling `authorizeProtectedValue domainActivation target` before `specifyValues` while passing the protected `target` to `protectWithPoliciesOf domainActivation [target] value`); decompose `createFunctionWithEvaluatedTypes`; separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`; replace `O(n²)` duplicate checks with `Set`.
  - **Monadic `EvaluationIdentity` supply in `EvalM` & typed `DeclarationPhase`**: Upgrade `EvalM` to thread an `IdentityFork` supply (`StateT IdentityFork (ReaderT EvalEnv (Either InterpretingError))`) with `freshEvalIdentity` and `inFreshBranch` (applied automatically by `evalExpression`/`evalPreservingOwner`, and synchronously popping branch streams for `deferEval`, `tieEvalKnot`, and `tieEvalKnot2` so laziness and determinism are preserved), eliminating ~65 manual `askIdentity` / `forkIdentities` / `withEvalIdentity` sites. Replace the positional `declarationIdentities` 4-tuple (`(_, _, _, applyId)`) with a typed `DeclarationPhase` sum (`DeclarationSchemaPhase | DeclarationDefinitionPhase | DeclarationSeedPhase`) + `inDeclarationPhase` (shared with `Closure/Resolver.hs`), deleting static `applyId` so `applyDeclarationCallableToValues` / `applyDeclarationValue` pull fresh per-call identities from the caller's `EvalM` (preventing cross-call `DynamicScopeLabel` collisions on existential `^T` functions).
  - Local monad upgrades: `MaybeT (Either InterpretingError)` in `Inverse.hs`; `StateT` + local `BlockSlot` ADT in `Expression/Block.hs`; replace bare `Bool` in `Projection.hs`.

### PR 4B — Per-Scope Lazy `DeclarationEvaluationMemo`
- Add `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (`src/DatraTypes/Evaluation/Value.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` (consolidating `DeclarationNameEvidence.declarationPreparedBranches` so there is one per-branch cache, not two) and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `buildDeclarationScope` and `tieFrameDeclarations`, and reset cleanly in `retainPreparedWrapper`.
  - Strictly gated via `isUnseededEval` / `whenUnseededEval` inside opaque `EvalM` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `isUnseededEval`.
    - Parameterized source declarations (`not (null captures)`): memoize when `isUnseededEval` and `decideCaptureReference ... == DecisionRefuted` (`PR 3C`).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

### PR 4C — Unified Parse/Rewrite Pipeline, Outer Monads & Cleanup
- **Single parse+rewrite pipeline & opaque phase boundary (`app/Interpreting/Rewrite.hs`)**: Move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` behind opaque `ParsedExpression` -> `RewrittenExpression` phase wrappers so raw unrewritten ASTs cannot accidentally bypass `SyntaxRewriting` into `Evaluation`, and so `StandardLibrary.hs` (eliminating its duplicate `datraHostScope` construction), `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **Outer pipeline monads**: `ExceptT ModuleInputFailure IO` (`foldM`) in `ModuleInputs.hs`; `MaybeT IO` in `LibraryFiles.hs`; `ExceptT ParseFailure IO` in `Interpreting/Source.hs`; `CommonOptions`, `CliM = ReaderT CliContext IO`, and shared `writeEvaluatedValue` in `cli/Main.hs` (adding `transformers` to `exe:datra-haskell`).
- **Pure-helper relocation & remaining misplaced-field cleanup**: Extract value-level slot extraction (`Evaluation.Slot`) out of `Evaluation.Overload`; split `EvaluatedDependentSum` into `CollectionDependentSum` (`List`/`Stream` + `access`, no `reservationTarget`) vs. `ExistentialPackageView` (on existential `CallableFunction` + `reservationTarget`, no `access`), narrow `EvaluatedFunction` fields into `FunctionKind` variants so `FunctionSignature`/`PrimitiveFunctionBody` cannot carry invalid fields, and move `annotationIntegerRangeDescription` onto range forms and `annotationDeclarationApplication` onto a dedicated `DeclarationBranchForm` (eliminating the dummy `MapForm DecisionRefuted` for native hooks).

### Post-Part-4 Follow-Ups
- **Bound parameter inhabitants for open typed expressions (`if`, boolean ops, arithmetic, calls inside function bodies)**: Distinguish a bound parameter inhabitant (`x : Nat`, an unknown element of domain `D`) from a known federation constant (`let T := Nat`) inside `InterpretedValue` (analogous to `ScopeProtection`), so `evaluateExpressionInScope` evaluates concrete expressions concretely (`0 == 0` -> `true`, `Nat == 0` -> `false`) and open parameter expressions (`x == 0`, `x < 10`, `x + 1`, `a and b`, `f x`) to their codomain/image type without any separate static type-checker or AST shortcut in `Evaluation.Syntax`.
- **Positional indexing and rendering of `this` after Maps A** — Resolve Open Baseline Failure #1 (`StandardLibraryTests.hs:31–33` and `ScopeTests.hs:228–236`). Decide whether `this@i` returns a `name : value` tuple or a raw value and whether `this@0@2 == "$def"` remains part of the contract. Demand `DeclarationFamilyEnumeration` lazily in `accessValues` / `Evaluation.Presentation`. Keep construction of `this` lazy and restore `do x := 7; yield this` and `this@(y-x)` coverage.

---

## Remaining PR Checklist

- [ ] **PR 2B-Tests — Full Test Suite Migration & PR 2B Regression Tests**
  - Migrate all remaining test suites (`DatraTypesTests.hs`, `DatraParsingTests.hs`, `DatraRewriteStackTests.hs`, `DatraInterpretingTests.hs`, and `test/Datra/Interpreter/{StandardLibraryTests,FunctionTests,ValInjectivityTests,ClosureCollectorTests,ScopeTests}.hs`) onto PR 2B's unified `DeclarationExpression` / `BlockEntry` / `EvaluatedDependentDeclarationValue` / `Datra.TestSyntax` / opaque `DatraTypes` APIs; update obsolete optional-head block-entry tests in `StandardLibraryTests.hs`.
  - Add stdlib-free and stdlib regression suites for bidirectional `it` (required/optional heads, total-counterpart collapse, outer `it` isolation & `_it 1`, inner shadowing & `ScopedExpression` isolation, `declarationContainerSpec` / `LeafHeldScopeOpen` waking, lazy two-sided knot termination, mutually dependent specification & subfederation, Cartesian vs. dependent fibers), `def`-guarded typed block admission & rejections (including top-level optional-head rejection), uniform subtype-based shadowing (including lazy annotation-only demand, parameterized `def`, and nested `def` chain soundness), optional names vs. optional values (`a? : T`, `a? : T := v`, `T?`, `~>`, `<~`, `of`), and stratified declaration parsing.
  - Full `cabal build all --enable-tests -f-liquid` (0 errors, 0 warnings) and full `-f-liquid` test suite verification.
- [ ] **PR Maps A** — Unify explicit `@` by receiver view and verify provider scope and lazy selectors against bracket access.
- [ ] **PR Maps B** — Introduce coalized map brackets, retire unary `><` and preserve `a[b]` by trying application before map access.
- [ ] **PR Maps C** — Once recursive stdlib definitions run, coalize `List`, `InhabitedList` and `Stream`, then simplify both string aliases.
- [ ] **PR Maps D** — After B, preserve coalized capture groups through template expansion, matching, stack suspension and verification.
- [ ] **PR Maps E** — Run `if` through the shared capture machinery with one condition scope and lazy sibling arms.
- [ ] **Maps F** — Wire `fun_body`, unblock C, finish the remaining hook families and verify all of `libs/std.datra` end to end.
- [ ] **PR Maps G1** — After D, compile argumentative template members once and match whole clauses in any permitted order.
- [ ] **PR Maps G2** — Resolve competing presentations, bind in declaration order and compose reordering with sibling scopes.
- [ ] **PR Maps G3** — Verify reordered identifier membership, admission, projection and canonical replay.
- [ ] **PR 3A — Generic Scoping, `GenericNames`, `Map`-Backed Slot Tables & `^T` Protection**
  - Dynamic/multi-branch/template generic binders shadow outer generics without `domainGenericStaticNames`; `identifierIsPrivate` catches private members in multi-branch optional generic families; ordinary params do not shadow in `domain`/`codomain` or non-block bodies; `^T` protection holds on dynamic, nested-map, and `EitherType` parameters; `Map`-backed `Overload.hs`/`MatchedArgumentBindings` prevent duplicate slot bindings and stop swallowing hard errors in `matchSlotValue`, `inferGenericArgument`, and `isSubfederation`; lazy `FunctionDerivedViews` prevent eager body/bound evaluation at function creation.
- [ ] **PR 3B — Lean `ClosureContext` & Removal of `ClosureSelf` / `DefinitionReference` / `selfRecursive`**
  - Self-recursive (direct, multi-branch, template, qualified `M.f`) and mutually recursive declarations preserve references and terminate without `_this 0` rewriting; `let name := (person : Person -> Str) (do person.name)` remains valid; `Fun` `this` and `CallerProvider` never `<<loop>>` or eagerly evaluate; ambient branch captures, local template shadowing, `EitherType` domains, and `OpaqueBody` degradation verified.
- [ ] **PR 3C — Shared Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`**
  - Capture slot `"it"` shadows contextual `it`; `_it` at `itDepth > 0`, `childScopeOpensProvider`, `BlockCapture`, and `isBlockCaptureTarget` respected; `decideCaptureReference` distinguishes capture-independent vs. dynamic `Lookup`/`_it`/unqualified heads; `lazyRecursivePrefix` handles `this`, zero-capture aliases, multi-branch heads, and `Set DeclarationOccurrence` cycles.
- [ ] **PR 4A — Acyclic `Declaration`/`Function`/`Scope` Splits, `ScopeProtection` & Telescope Collapse**
  - Collapsed generic telescope walk evaluates parameter annotations once per call while preserving `^T` protection (`authorizeProtectedValue` before `specifyValues`); `DatraHost`/`Module` decoupled from `Expression.hs`; `Set`-backed `ScopeProtection` and direct `activationContains`.
- [ ] **PR 4B — Per-Scope Lazy `DeclarationEvaluationMemo`**
  - Cyclic `let` chains (zero-capture and capture-independent parameterized RHS, e.g. `from`/`range`) run in linear work; cyclic errors report without `<<loop>>`; memoization disabled when `decideCaptureReference /= DecisionRefuted`.
- [ ] **PR 4C — Unified Parse/Rewrite Pipeline, Outer Monads & Final Verification**
  - Single `Interpreting/Rewrite.hs`, `ExceptT`/`MaybeT`/`CliM`, pure helpers relocated out of `Expression.hs`, `CollectionDependentSum`/`ExistentialPackageView`/`DeclarationBranchForm` cleanup, final full `cabal test all -f-liquid` verification.
