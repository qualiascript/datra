# Evaluation, Declaration, Closure, and Runtime Refactoring Plan

This document specifies the current architectural guardrails, open baseline test failures, and remaining PR-sized implementation plan across `src/`, `app/`, and `test/`:

- **[Part 1 (`PR 1B` – `PR 1D`)](#part-1--lean-closurecontext-canonical-isolation-inverse--recursion)**: Lean `EvalM`-backed `ClosureContext` removing `ClosureSelf`, `DefinitionReference`, `selfRecursive`, and `declarationIsShadowProtected` (`PR 1B`); full canonical-form isolation from interpreting pipelines, opaque `PresentationOutcome`, and `ValueSemantics`/`CanonicalResult` unification (`PR 1C`); unified three-valued capture-reference analysis, structural `Inverse`, `Set`-backed `Recursion`, and `Evaluation.Concatenation` (`PR 1D`).
- **[Part 2 (`PR 2A` – `PR 2D`)](#part-2--acyclic-splits-monadic-evalm-identities-lazy-memoization--pipeline)**: Acyclic `Declaration`/`Function`/`Scope` splits, `Set`-backed `ScopeProtection`, collapsed parameter telescope, and monadic `StateT IdentityFork` supply + typed `DeclarationPhase` in `EvalM` (`PR 2A`); per-scope lazy `DeclarationEvaluationMemo` (`PR 2B`); unified opaque parse/rewrite pipeline (`Interpreting/Rewrite.hs`), outer IO/CLI monads, `Evaluation.Slot`, and `DeclarationBranchForm` (`PR 2C`); acyclic decomposition of `Evaluation.Value` into domain submodules (`PR 2D`).
- **[Part 3 (`PR 3A` – `PR 3F`)](#part-3--access-coalized-maps--stdlib-hooks)**: Unified `@` access with two distinct receiver views (`PR 3A`); square brackets `[…]` for coalized maps, retiring unary `><`, and ordered `a[b]` rewriting (`PR 3B`); coalized capture groups `[…]` in backtick heads (`PR 3C`); mixed value + lazy syntax rules via `if` (`PR 3D`); `fun_body` + coalized `List`/`InhabitedList`/`Stream` definitions (`PR 3E`); remaining `DatraHost` stdlib hooks (`with_body`, `len_body`/`of_body`, `not_body`/`and_body`/`or_body`) and full `libs/std.datra` validation (`PR 3F`).
- **[Part 4](#part-4--follow-ups)**: Bound parameter inhabitants for open typed expressions, lazy positional indexing and rendering of `this`, test-only dead-code audit, and future stdlib `?` → `Maybe` hookup.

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
   - Keep `ScopedExpression` provider metadata (`Maybe DeclarationGroup`) separate from lazy contextual value thunks, and keep function closure collection (`bodyIdentity` / `retainedInputs`) lazy rather than forcing closure walks eagerly during function construction.
   - Selecting one declaration branch, inspecting a descriptor, or attaching a canonical witness must never force unrelated sibling branches or eager presentation formatting.
   - Enforce phase separation at the type level via `newtype LazyMember = LazyMember { demandNamedMember :: Either InterpretingError NamedMember }` so phase-1 membership/collision checks (`Either InterpretingError (Maybe LazyMember)` / `MaybeT (Either InterpretingError) LazyMember`) cannot accidentally bind and force phase-2 payloads.
4. **Single authority, type-level opacity, sum types & acyclic module ownership**:
   - **Sum types and opaque constructors**:
     - `EvaluatedFunction` (`{ functionDomain, functionCodomain, functionKind }`) is exported opaquely via role-specific smart constructors (`makeFunctionSignatureValue`, `makeCallableFunctionValue`, `makeTemplateCallableValue`, `attachPrimitiveBodyToSignature`, `makePrimitiveFunctionBody`, `refineFunctionValue`) over a narrowed `FunctionKind` sum (`FunctionSignature` | `DeclarationTemplateCallable` | `CallableFunction` with `CodomainValidation` and `Maybe ExistentialPackageView` | `PrimitiveFunctionBody`), sharing `PrimitiveFunctionBodyKind` (`DeclarationModifierBody | ParseNaturalBody | IntegerRangeBody`) across `FunctionBodySemantics`, `FunctionBodyIdentity`, and `PrimitiveInsertionKey`. `CollectionDependentSum` (`DependentSumForm`, total `collectionAccess`) is strictly separated from `ExistentialPackageView` (lazy `existentialReservationTarget` on `CallableFunction`), and all coalized map views live in one 3-way `CoalizedViewState` (`NoCoalizedView | SelfCoalizedEnumeration !OrdinalEnumeration | ExternalCoalizedView (Either InterpretingError (Maybe CoalizedMapView))`) on `ValueAnnotations`.
     - **Opaque namespace & enumeration algebra (`Evaluation.Namespace`)**: `NamedNamespace`, `DeclarationFamilyEnumeration`, `DependentDeclarationFamily`, and `OrdinalAvailability` hide their constructors outside `Evaluation.Namespace` / `Evaluation.Value`, separating strictly phase-1 lazy `mapNamedNamespace`/`mapDependentDeclarationFamily` (via `mapLazyMember`) from explicit `filterMapNamedNamespace`/`filterMapDependentDeclarationFamily`. `OrdinalMemberProjection` aliases `OrdinalSequence (Either InterpretingError (Maybe NamedMember))`, and `OrdinalAvailability` (`OrdinalAvailable OrdinalMemberProjection | OrdinalUnavailable InterpretingError`) carries a `Semigroup`/`Monoid` instance.
     - **Opaque scope & unforgeable admission (`DatraTypes.Scope` / `DatraTypes.Scope.Internal` / `Evaluation.Scope`)**: Raw constructors for `Scope`, `ScopedDependentDeclaration`, `ScopedDependentDeclarationBranch`, `DependentDeclarationBinding`, `DependentDeclarationLayer`, and `DeclarationGroup` live exclusively in `DatraTypes.Scope.Internal`. Only `Evaluation.Scope.Frame.admitDeclarationFrame` constructs `AdmittedDeclarations`. Consumers use intent-named endomorphisms and semantic policy queries (`declarationRole`, `declarationIsCanonicalValue`).
     - **Centralized, deferred canonical presentation & strict pipeline isolation (`Evaluation.Presentation`, `Evaluation.Scope.Presentation`)**: Core interpreting pipelines (`Evaluation.Expression`, `Evaluation.Function`, `Evaluation.TypeFamily.Function`, `Evaluation.Numerical`, `Evaluation.Inverse`, `Evaluation.ValueImage`, `Evaluation.Declaration.Projection`, `Evaluation.Closure`) never depend on canonical source presentation. Core presentation queries (`presentValueWith`, `selectValuePresentation`, `presentValueInScope`) return opaque `PresentationOutcome` (`Presented !ValuePresentation | PresentationUnavailable !InterpretedValueKind`), keeping missing canonical forms out of internal `InterpretingError` paths. Only the single outer rendering boundary (`requireCanonicalValueText` / `canonicalValueText` / `canonicalValueTextInScope`) projects `PresentationUnavailable` into `TemporaryCanonicalPresentationUnavailable`. `ValueSemantics` derives `(Eq, Show)` directly as the sole semantic-identity representation (no mirror `CanonicalResult` ADT or `interpretedCanonicalResult` projection).
     - **Single `Zipper`-driven lexical-policy & `Lookup` authority (`Evaluation.Scope.Lookup`)**: Drives `resolveIdentifierAccess`, non-forcing lexical selection, `~` candidate discovery & visibility, canonical-presentation visibility recovery, capture-parameter visibility, and group-level selection from one `Zipper DependentDeclarationLayer` model. `SelectMember` returns opaque `SelectedMember` (`selectedMemberValue :: !LazyMember` + `selectedMemberContract :: !(Maybe LazyMember)`) alongside `selectProtectionContract` (keeping `MemberDemand` private to `Evaluation.Declaration` and validating both inner value and inner `def` protection contract against every enclosing `def`).
     - **Opaque sum-typed `EvaluatedExpressionBlock` & `BlockScopes` (`Evaluation.Value`, `Evaluation.Expression.Block`, `Evaluation.Function`)**: `LiveExpressionBlock !EvaluatedExpressionBlockOrigin (Maybe EvaluatedExpressionBlockClosure) | ClosedExpressionBlock !EvaluatedExpressionBlockClosure` with `BlockScopes scope = SharedBlockScope !scope | SplitBlockScopes !scope !scope` keeps live multi-scope execution direct and reserves `replayClosedBlockScope` strictly for `ClosedExpressionBlock`.
     - **Domain-agnostic `Traversable`-indexed rewrite stack (`SyntaxRewriting/Stack/`, `SyntaxRewriting/Containers.hs`)**: `ContainerSpec f` / `ContainerFrame f` over `Traversable f` (`Identity`, `DependentDeclaration`, `MaybeThenSlots`, `RewriteHoles Expression`, and `[]` for spliceable/speculatable sequences) backed by `SlotCell` (`CellPending | CellActive | CellVisited`), single `FrameWake`, `SlotPublication`, `MissingDeclaration !Strings.NonEmptyDatraString`, and `LeafHeldScopeOpen` suspension for `ScopedSourceFrame`/`ProviderFrame`.
     - **Single unified evaluator (`observeSyntaxExpression = evaluateExpressionInScope`)**: Rewrite-time semantic observation uses `evaluateExpressionInScope` directly with no separate static type-checker or AST-sniffing shortcut.
     - **Opaque `newtype EvalM`, private `ResolutionStack` & active domain generics (`DatraTypes.Evaluation`)**: `EvalM` hides `EvalEnv`, `EvalCapabilities`, `ResolutionStack`, and `evalActiveGenerics` completely, exposing `evalExpression`, `evalPreservingOwner`, `withDeclarationOwner`, `admitBlockFrameM`, `installBlockThisM`, `deferEval`, `captureEval`, `captureInterpreter`, `tieEvalKnot`, `tieEvalKnot2`, `askDeclarationSeed`, `isResolvingHeadM`, `isUnseededEval`, `withDeclarationSeedM`, `withDeclarationHeadResolutionM`, `withFreshResolution`, `withActiveGenericsM`, `withoutActiveGenericsM`, `lookupActiveGenericM`, and `runProtected*M`. Inline `GenericIntroductionExpression` nodes stay intact in `PreparedFunctionDomain` (including `PreparedConcatenatedFunctionDomain`) without synthetic AST rewriting.
     - **Unified `DependentDeclaration`, opaque `BlockEntry`, regular bidirectional `it` & subtype-based shadowing**:
       - `DeclarationExpression (DependentDeclaration Expression)` (exported opaquely via `declareType`, `declareValue`, `declareTypedValue`, `declareWithBody`, `addDeclarationModifier`, `addDeclarationModifiers`, `stripOuterDeclarationModifier`, `traverseDependentDeclaration`, `unmodifiedDeclaration`) with `DependentDeclarationBody = DeclaredType expr | DeclaredValue expr | DeclaredTypedValue expr expr` and ordinary `Expression` optional identifier heads (`$"a"`, `$"a"?`, `LiteralTemplate`, dynamic expressions) is the sole declaration AST across expressions, maps, function domains, capture slots, and blocks. `GenericArgument` uses the same optional identifier-expression head.
       - Block admission (`admitBlockDeclaration` / `admitBlockExpression` -> `BlockAdmission` / opaque `BlockEntry`) requires canonical modifier ordering, a provided value (`DeclaredValue` or `DeclaredTypedValue`), `DeclarationDef` whenever a type annotation is present, and a non-optional top-level head (rejecting `a : T`, `def a : T`, non-`def` `a : T := v`, and top-level optional-head declarations like `a? := v` or `def a? : T := v` with `OperationHasNoEffect`).
       - `DependentDeclarationBinding` is a sum type (`SourceDeclarationBinding !(BlockEntry Expression)` | `EvaluatedDeclarationBinding` | `BoundParameterBinding` | `BoundSyntaxBinding` | `ContextualDeclarationBinding` | `CapturePlaceholderBinding`) carrying normalized `BlockDeclarationModifiers` (`DeclarationVisibility`, `DeclarationRole`, `ShadowingProtection annotation = UnprotectedDeclaration | ProtectedDeclaration (Maybe annotation)`).
       - Inner shadowing against any enclosing `def` checks `decideValueSubfederation selected originalAnnotation == DecisionProved ()` (demanding only `T` lazily for `def x : T := v` without forcing `v`, and `v` for unannotated `def x := v`), rejecting violations with `InconsistentShadowing`.
       - All standalone declaration forms (`a : T`, `a? : T`, `a := v`, `a? := v`, `a : T := v`, `a? : T := v`) evaluate uniformly into opaque `EvaluatedDependentDeclarationValue` (`DependentDeclarationValueForm`) over a single-constructor `DeclarationRule val arg res` (with `ruleDependence :: Maybe InterpretedValue` holding an `EvaluatedExpressionBlock` from `Evaluation.Closure.closeExpressionBlockWithRoles [ContextualIt]` only when `it`-dependent over a non-total counterpart, collapsing total counterparts directly to `ruleDependence = Nothing`). Mutual evaluation ties a pure lazy knot via `tieEvalKnot2`.
     - **Typed indexing, inhabitation & decisions**: Keep `SlotIndex tag` (`DatraLanguage.SlotIndex`: `ParameterSlotTag`, `GenericBinderTag`, `CaptureSlotTag`, `ContainerSlotTag`, `ContextualDepthTag`, `AtlasPageCountTag`, `FormulationLevelTag`, `BranchIndexTag`, `ProviderDepthTag`, `DigitTailTag`), `DatraOrdinal.Ordinal` / `OrdinalSequence` / `OrdinalFamily` / `OrdinalEnumeration`, `FederationInhabitation`, and Kleene-3 `Decision` strictly separated; avoid untyped `Natural`/`Int` domain indices and shape-inferred equality checks.
     - **Orthogonal `ValueSpecification`, explicit `ValueView`, total `DeclarationWrapper`, `Maybe`/`Just`/`Nothing` algebra & inductive public-contract proof**: `InterpretedValue` keeps `interpretedSpecification :: Maybe ValueSpecification` orthogonal to `interpretedStoredForm :: ValueForm` (with zero post-hoc semantics mutators) and exposes `valueView`, `exactValueForm`, `valueSourceForm`, `valueFederation`, and `valueFederationForm`. `DeclarationWrapper` (`UnnamedValue | PrivateDeclarationValue | PublicRequiredDeclarationValue | PublicOptionalDeclarationValue` via `classifyDeclarationWrapper` in `Evaluation.Identifier`) is the sole outer declaration-wrapper dispatch authority. Core optionality (`NothingForm` / `JustForm`, `NothingSemantics` / `JustSemantics`, `CanonicalNothing` / `CanonicalJust` in `Evaluation.Optional` & `Evaluation.Value`) matches `nothing := (Nothing? := ())`, `Just := T`, and `Maybe T := nothing | Just T` invariant-wise without hardcoding identifier strings in `DatraTypes`: `makeJustValue` enforces bottom annihilation (`Just Never === Never`, so `Never? === Nothing`), constructs clean exact values with `emptyValueAnnotations`, and maps `FederationInhabitation`; `stepMaybeInclusion` is the single directional authority across `Structural/Subfederation` and `Specification/Composition` (`()` subtypes `Nothing`, `Nothing` does not subtype `()`, `Just` is strictly required-tagged so bare `v of Just T` and `Just v of T` are refuted, and `Nothing | Just T` is unconditionally disjoint even for `()?`/`(List T)?`/`(T?)?`); `Evaluation.Specification` owns `contextuallySpecify`, `justUnderlying`/`isSpecifiedNothing` branch preservation, and unified contextual slot admission for unnamed/private/optional-payload slots without forging required public names; and `Evaluation.Optional` / `Evaluation.Access` own `liftMaybeResult` and `unconsList`. `decideClosedPublicResultContract` reads the inductively maintained `interpretedStructuralPublicContract :: Decision ()` in $O(1)$. `DatraTypes.hs` stays a pure re-export facade (with collections in `Evaluation.DependentSum` and integer ranges in `Evaluation.LimitRange`).
     - **Opaque `NamedSlotBinding` / `SlotBinding` / `BinderName`, hoisted `GenericNames`, unified `Map`-backed slots & typed `CallPreparationFailure`**: `NamedSlotBinding = PrivateNamedSlot !BinderName | PublicNamedSlot !BinderName !SlotNameRequirement` (enforcing `requirePublicOptionalBinder` in `makeNamedSlotBinding`) and `SlotBinding = UnnamedSlot | NamedSlot !NamedSlotBinding` unify declaration heads, parameter/capture slots, and `GenericBinder NamedSlotBinding`. Generic binding and slot-routing modules never inspect raw strings or compare names with `==`; `BinderName` has no `Eq` instance. `Evaluation.GenericNames` (`prepareGenericBinders`, `foldGenericScoped`, `collectGenericReferences`, `checkForwardGenericBoundReference`) owns hoisted generic-name evaluation and evaluated nested-generic shadowing. `Evaluation.Overload` (`SlotReplacement`, `Map`-backed `Replacements`/`GenericEvidence`/`CompiledOrdinarySlot`, opaque `Map`-backed `MatchedArgumentBindings` unifying named and unnamed slots), `Evaluation.Function.Generics.walkDomainTelescope`, and `CallPreparationFailure` (`CallAlternativeMismatch | CallAlternativeAmbiguous | CallAlternativeIncomplete !OverloadFailure | CallHardFailure !InterpretingError`) enforce single-pass telescope validation/`^T` protection and immediate abort on hard failures.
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
     - **Stage 3 (`SyntaxRewriting/*` + `Evaluation.SyntaxCapture`)**: owns scope-aware surface elimination (`GroupContainer`, `SpliceableContainer`, `declarationContainerSpec`, `LeafHeldScopeOpen`) and `TerminatedSequence` admission strictly for `Datra.Block` inside `Evaluation.SyntaxCapture.prepareSyntaxCapture`. Zero `SurfaceSyntax` nodes survive Stage 3.
     - **Stage 4 (`Evaluation/*` + `src/DatraTypes/Evaluation/*`)**: evaluates pure core `Expression`s only (`SurfaceExpression _ -> Left OperationHasNoEffect`). All pure `DatraTypes.*` modules live in `src/DatraTypes/`; `app/` (`lib:datra-runtime`) owns parsing, syntax rewriting, evaluation, and runtime pipeline logic.
     - **Stage 5 (`Pretty.hs`, `AST/Source.hs`, `CanonicalParsing.hs`, `Evaluation/Presentation.hs`)**: pure output/serialization projections; never consumed semantically.
6. **Retained for future hookup**:
   - `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body` (`PR 3F`).
   - `Fun` stays intact until `DatraHost` rule hooks (`PR 3D` – `PR 3F`) are migrated.
7. **Test rigor & verification**:
   - Pair every static-refutation or negative/exclusion test with a non-vacuous positive control proving the active branch triggers.
   - Exercise ordinary declarations independently of `std.datra`, covering optional names (`a? : T`, `a? : T := v`), optional values (`T?`), non-singleton/template names (`($"a" | $"b") : T`, `$"a_{Nat}" : T`), specification (`~>`/`<~`), and subfederation (`of`).
   - Run focused `-f-liquid` tests after each PR, and one full `cabal test all -f-liquid` check at the end of `PR 2D` and `PR 3F`.

---

## Open Baseline Test Failures

1. **Positional indexing and rendering of `this` (`this[i]` / `yield this`) — tracked in Part 4**:
   - **Symptom**: `StandardLibraryTests.hs:31–33` (`do x := 7; yield this` -> `"x : 7"`, `do def x := 7; yield this[0][2]` -> `"$def"`) and `ScopeTests.hs:228–236` (`this[y-x][1]` -> `"3"`, `this[y-x][0]` -> `"\"y\""`) fail independently of `WholeCaptureExtent`.
   - **Mechanism**: `dependentDeclarationFamilyValue` (`app/Evaluation/Scope.hs`) wraps `emptyAtlasMap` so constructing `this` stays lazy, `Declaration/Projection.hs` yields raw values rather than `(name : value)` / modifier tuples, and `Evaluation.Presentation` has no presentation for `this` / declaration-family map values. Track and restore in Part 4 after `PR 3A` without sacrificing lazy `this` construction.

---

## Part 1 — Lean `ClosureContext`, Canonical Isolation, `Inverse` & `Recursion`

### PR 1B — Lean `ClosureContext`, `NonEmptyDatraString` Lookup Boundary & Removal of `ClosureSelf` / `DefinitionReference` / `selfRecursive` / `declarationIsShadowProtected`
- **Delete obsolete closure representations & helpers**:
  - Remove `src/DatraTypes/Closure.hs` and `app/Evaluation/Closure/Resolver.hs` from the repo and `datra-haskell.cabal`.
  - Remove `ClosureSelf` `_this ()` rewriting (`app/Evaluation/Closure.hs`), unsound `DefinitionReference` (under subtype-based shadowing, outer `def`s can be narrowed in inner scopes and must be captured lexically), dead `selfRecursive :: Bool` (`ClosedBlockBody Expression ExpressionBlock` in `src/DatraTypes/Evaluation/Value/Semantics.hs`), dead `declarationIsShadowProtected` (`app/Evaluation/Scope.hs`), unused `DependencyPath` / `referencePath`, redundant static parameter/generic fallback in `closeFunctionSignature`, and `contextualRoleNames` string matching (resolving contextual roles structurally via `contextualSurfaceIdentifier` / `contextualRoleForIdentifier` and `nonEmptyLangMember` over `NonEmptyDatraString`).
- **Concrete `ClosureContext` over `SimpleIdentifierString` & `Map`/`Set`-backed collection**:
  - Define non-polymorphic `ClosureContext` directly in `app/Evaluation/Closure.hs` (`closureSelectLexical :: Scope -> SimpleIdentifierString -> Either InterpretingError (Maybe ScopedDependentDeclaration)` and `closurePrepareBranch :: ScopedDependentDeclarationBranch -> Either InterpretingError PreparedDependentDeclaration`), upgrading `Evaluation.Scope.Lookup.selectLexicalDeclaration` to `SimpleIdentifierString` so zero raw `String` identifier names enter closure collection.
  - Construct `ClosureContext` once via `captureClosureContext :: EvalM ClosureContext` in `app/Evaluation/Declaration.hs` (reusing `prepareDependentDeclarationBranch` and `cachedPreparedDeclarationBranch` so branch schemas evaluate in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeedM`), passing it to `Function.hs`, `Identifier.hs`, and `Expression/Block.hs`.
  - Back `ClosureState` with `Map DeclarationOccurrence (BlockEntry Expression)` + reversed first-reference order list `[DeclarationOccurrence]` and `Set DeclarationOccurrence` for `closureEvaluatedInputs`, eliminating quadratic scans/rewrites while preserving deterministic first-reference order.
  - Replace `pairBranchCaptures`'s legacy `maybeUnderlying` omission fallback with exact `zipExact` slot alignment (degrading to `OpaqueBody` on mismatch or unresolvable branch).
  - Keep `closeFunctionBlock` lazy in `app/Evaluation/Function.hs` so creating a function never forces an eager AST walk or capture-schema demand until semantic equality inspects `FunctionBodyIdentity` / `retainedInputs`.
- **Non-forcing contextual provider metadata (`ContextualEntry`)**:
  - Upgrade `ContextualChain` (`Value.hs`, `Scope/Contextual.hs`) to `NonEmpty ContextualEntry` separating lazy `contextualEntryValue :: Either InterpretingError InterpretedValue` from `contextualEntryProvider :: !(Maybe DeclarationGroup)` (populated by `captureBlockThis` via `extendContextualProviderScope`; `Nothing` for `Fun` and value contextuals).
  - Resolve `CallerProvider` purely statically in `Closure.hs` (inspecting `EvaluatedDeclarationBinding`, `BoundParameterBinding`, `contextualEntryProvider`, and static qualified paths without ever calling `evaluate`), degrading dynamic/unevaluated providers cleanly to `OpaqueBody` and preventing `<<loop>>` on recursive `Fun` `this`.
- **Fix closure correctness & soundness bugs**:
  - **Self-recursive occurrence seeding**: Replace `envActive :: [(DeclarationOccurrence, ActiveReference)]` with `Set DeclarationOccurrence` seeded by `functionClosureSelf` so self-recursive and mutually recursive references terminate cleanly while preserving all written references (`ref "self"`, `M.f`, `DeclarationBranchApplication`, multi-branch heads) verbatim.
  - **Isolated `ScopedExpression source body`**: Close `source` only and leave isolated `body` intact (matching `openIsolatedProvider`), eliminating ambient leaks inside `person.name` / `(f x).y`.
  - **Ambient `DeclarationBranchApplication` & local dynamic/template heads**: Capture ambient non-local rule declarations when `declarationReferenceProvider == Nothing`; check local block entries first and degrade cleanly when a dynamic/template local head could shadow an outer reference.
  - **Live-scope degradation**: Static literal `Lookup (StringTemplate lit)` resolves its validated `NonEmptyDatraString` key; dynamic `Lookup`, bare `_this`/`_it`, and out-of-depth/dynamic `_this k`/`_it k` set `closureRequiresLiveScope = True` (`OpaqueBody`). Keep `closeFunctionSignature` binding only `genericNames` on `codomain` (matching runtime scoping) and `genericNames <> evaluatedParams` on the body (including `EitherType` domain parameters).

### PR 1C — Canonical-Form Isolation, Opaque `PresentationOutcome` & `ValueSemantics` Unification
- **Centralize & defer canonical presentation (`Evaluation.Presentation`, `Evaluation.Scope.Presentation`)**:
  - Introduce opaque `PresentationOutcome` (`Presented !ValuePresentation | PresentationUnavailable !InterpretedValueKind`) as the return type of `presentValueWith`, `selectValuePresentation`, and `presentValueInScope`, with `renderPresentationOutcome :: PresentationOutcome -> Maybe String`.
  - Confine `TemporaryCanonicalPresentationUnavailable` exclusively to the single outer rendering boundary (`requireCanonicalValueText` / `canonicalValueText` / `canonicalValueTextInScope`), eliminating internal `either (const Nothing) Just` swallowing and establishing one extension point for future closure / block / `this` canonical forms.
- **Remove canonical-presentation dependencies from core interpreting pipelines**:
  - **`Evaluation.Declaration.Projection` & `Evaluation.ValueImage`**: Delete `projectDeclarationBranchDescriptor` (use pure AST `renderSourceExpression written` in `declarationDescriptorProjection` so non-canonical schemas never crash family projection). Route `projectDeclarationSourceName` strictly through `DatraTypes.Strings.Internal.Codec.canonicalTemplateResultText` (deleting its duplicate implementation and removing the scope-free `canonicalValueText` fallback and `import Evaluation.Presentation` from `ValueImage.hs`). Remove redundant `canonicalWitnessName :: Either InterpretingError SimpleIdentifierString` from `DeclarationCanonicalWitness` so witness name projection happens lazily solely inside `Evaluation.Presentation` from `canonicalWitnessSource`.
  - **`Evaluation.Numerical`, `Evaluation.Expression`, `Evaluation.Inverse`**: Remove `type ValuePresenter` (`canonicalValueTextInScope`) from `addValues`, `subtractValues`, `multiplyValues`, and `numericalSlotInverter` completely so arithmetic and inverse derivation never accept scope-bound presentation callbacks and `TemporaryCanonicalPresentationUnavailable` can never swallow `NumericalOperationImpossible`.
  - **`Evaluation.TypeFamily.Function` (`specifyFunction`)**: Remove `import Evaluation.Presentation` and raw `show (interpretedSemanticResult value)` diagnostic fallback from core function subtyping.
  - **`Evaluation.Expression.Protected` (`identifierValueMismatch`) & `Evaluation.Expression.Template` (`requireTemplateOrdinalFamily`)**: Decouple mismatch selection and template-family failures from `canonicalValueTextInScope` success/failure so missing canonical forms never alter control flow or embed nested `TemporaryCanonicalPresentationUnavailable` errors.
- **Eliminate duplicate `CanonicalResult` ADT & zero-caller `interpretedCanonicalResult`**:
  - Derive `(Eq, Show)` directly on `ValueSemantics` in `Evaluation.Value.Semantics` and delete the 1-to-1 mirror `CanonicalResult` ADT, identity converter `canonicalResult`, and zero-production-caller `interpretedCanonicalResult` / `coalizedMapResult` in `Evaluation.Value` (~190 LoC removed).
  - Replace `canonicalResultsProveEqual` / `decideCanonicalEquality` with `semanticsProveEqual` / `decideSemanticEquality` over `ValueSemantics`, update `EvaluatedCanonicalTypeMember` / `EvaluatedSingletonAtlasMapMember` to carry `ValueSemantics`, simplify `Strings/Value.hs` (`interpretedInteger`), `Specification/Composition.hs`, and `Value.hs` (`isEmptyMap`), and migrate test comparisons to `valuesProveEqual` / `interpretedSemantics`.

### PR 1D — Unified Capture-Reference Analysis, `Inverse.hs`, `Recursion.hs` & `Evaluation.Concatenation`
- **Single three-valued capture/contextual reference authority (`DatraLanguage.Scoping`)**:
  - Upgrade `DatraLanguage.Scoping.expressionReferencesScoped` to a three-valued `decideScopedReference :: (SimpleIdentifierString -> Bool) -> Expression -> Decision ()` (`DecisionRefuted` = proved independent of `it` and matched binders; `DecisionProved ()` = definitely references one; `DecisionUndecidable` = may reference dynamically via `Lookup`, bare/dynamic `_it`, `GenericIntroductionExpression`, or dynamic branch captures/providers), fixing `DeclarationBranchApplication` and `BlockCapture` scoping in one place.
  - Consume this single authority across `Evaluation.Identifier`, `Evaluation.Inverse`, and `PR 2B`'s `DeclarationEvaluationMemo` (zero duplicated expression walkers).
- **Shared AST & concatenation authorities**:
  - Consolidate shared block-item scoping traversal between `Closure.hs` and `Scoping.hs`.
  - Move `checkedConcatenation` redundancy detection out of `app/Evaluation/Expression.hs` into `src/DatraTypes/Evaluation/Concatenation.hs` so expression evaluation never constructs throwaway comparison maps.
- **`app/Evaluation/Inverse.hs`**:
  - Fix shadowing precedence in `analyzeExpressionInverter`: check `findSlotFor refName` *before* `ContextualIt` so a capture slot named `it` shadows contextual `it`, and handle `_it` at `itDepth > 0` structurally.
  - Refactor `analyzeExpressionInverter` onto `MaybeT (Either InterpretingError)` to remove nested `case ... of Nothing -> Right Nothing; Just ...` boilerplate.
- **`app/Evaluation/Expression/Recursion.hs`**:
  - Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), derive `Ord` on `DeclarationOccurrence` to track visited cycles in `Set DeclarationOccurrence` instead of `notElem`, replace manual `repeatExpressions` recursion with `concat . replicate`, and check `ContextualThis` occurrence identity on `withThis`'s layer.

---

## Part 2 — Acyclic Splits, Monadic `EvalM` Identities, Lazy Memoization & Pipeline

### PR 2A — Acyclic `Declaration`/`Function`/`Scope` Splits, `ScopeProtection`, Telescope Collapse & Monadic `EvalM` Identities
- **Monadic `EvaluationIdentity` supply in `EvalM` & typed `DeclarationPhase`**:
  - Upgrade `EvalM` to thread an `IdentityFork` supply (`StateT IdentityFork (ReaderT EvalEnv (Either InterpretingError))`) with `freshEvalIdentity` and `inFreshBranch` (applied automatically by `evalExpression`/`evalPreservingOwner`, and synchronously popping branch streams for `deferEval`, `tieEvalKnot`, and `tieEvalKnot2` so laziness and determinism are preserved), eliminating ~65 manual `askIdentity` / `forkIdentities` / `withEvalIdentity` sites across `app/Evaluation/`.
  - Replace the positional `declarationIdentities` 4-tuple (`(_, _, _, applyId)`) with a typed `DeclarationPhase` sum (`DeclarationSchemaPhase | DeclarationDefinitionPhase | DeclarationSeedPhase`) + `inDeclarationPhase`, deleting static `applyId` so `applyDeclarationCallableToValues` / `applyDeclarationValue` draw fresh per-call identities from the caller's `EvalM` (preventing cross-call `DynamicScopeLabel` collisions on existential `^T` functions).
- **Acyclic module splits & deduplication (zero knot-callback threading via `EvalM`)**:
  - `app/Evaluation/Declaration/Canonical.hs`: `@val` canonical evidence & witness attachment directly over `EvalM` (`buildDeclarationCanonicalEvidence` + shared `DeclarationCanonicalWitness` wrapper deduplicating `Declaration.hs` and `ValueImage.hs`).
  - `app/Evaluation/Declaration/Invoke.hs`: structural syntax capture, branch invocation, family function construction, unified provisional seeding (`withDeclarationProvisionalSeedM` + `seedCallableValue`), `evaluateDeclarationTarget` (unifying all target-evaluation sites and fixing missing seeding in `Projection.hs`), `materializeDeclarationBranch`, and unified evaluated-payload + slot-witness application directly over `EvalM`.
  - `app/Evaluation/Scope/DependentDeclarations.hs`: move `dependentDeclarationFamilyValueForBindings` out of `Evaluation/Expression.hs` so `DatraHost`/`Module` do not depend on `Expression.hs`.
- **Opaque `Set`-backed `ScopeProtection` (`DatraTypes/Scope/Protection.hs`, `Evaluation/Scope/Protection.hs`)**:
  - Hide raw constructors of `ScopeActivation`, `DynamicScopeLabel`, and `ScopeProtection` outside `DatraTypes.Scope.Protection` / `DatraTypes.Scope.Internal`.
  - Store policies in a `Set ScopeProtectionPolicy` behind an opaque `ScopeProtection` smart constructor (eliminating `sort . nub` / `normalizePolicies`), replace `activationLabels` intermediate list allocation with a direct `activationContains :: DynamicScopeLabel -> ScopeActivation -> Bool` walk, and delete the hand-rolled `Pair` functor in `Protection.hs`.
- **Decompose `Evaluation/Function.hs`**:
  - Move `validateExistentialPackage` and `genericReservationTarget` into `Evaluation/Function/Generics.hs`.
  - Separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`, decompose `createFunctionWithEvaluatedTypes`, and replace remaining `O(n²)` duplicate checks with `Set`.
- **Local monad, `NonEmptyDatraString` lookup & opacity upgrades**:
  - Upgrade remaining raw `String` identifier lookup keys across `Evaluation.Scope.Lookup` (`SelectMember`, `resolveIdentifierAccess`, `scopeLookupNameVisible`) and `NamedMember` / `NamedNamespace` (`Evaluation.Namespace`) to `NonEmptyDatraString` (completing the transition started at `selectLexicalDeclaration` in `PR 1B`).
  - `StateT` + local `BlockSlot` ADT in `Evaluation/Expression/Block.hs` (`capturedBlockDeclarations`).
  - Replace bare `Bool` (`canonical`) in `Evaluation/Declaration/Projection.hs` (`sourceDeclarationProjections`) with an explicit projection-mode sum type.

### PR 2B — Per-Scope Lazy `DeclarationEvaluationMemo`
- Add `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (`src/DatraTypes/Evaluation/Value.hs` / `DatraTypes/Scope/Internal.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` (consolidating `DeclarationNameEvidence.declarationPreparedBranches` so there is one per-branch cache, not two) and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `Evaluation.Scope.Frame` (`tieFrameDeclarations`, `admitDeclarationFrame`, `installUncheckedDeclarationScope`).
  - Strictly gated via `isUnseededEval` inside opaque `EvalM` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `isUnseededEval`.
    - Parameterized source declarations (`not (null captures)`): memoize when `isUnseededEval` and `decideScopedReference ... == DecisionRefuted` (`PR 1D`).
  - Reused across `evaluateDeclarationPayload`, `prepareDependentDeclarationBranch`, `Declaration/Projection.hs`, and `Declaration/Canonical.hs`.

### PR 2C — Unified Parse/Rewrite Pipeline, Outer Monads & Cleanup
- **Single parse+rewrite pipeline & opaque phase boundary (`app/Interpreting/Rewrite.hs`)**:
  - Move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` behind opaque `ParsedExpression` -> `RewrittenExpression` phase wrappers so raw unrewritten ASTs cannot bypass `SyntaxRewriting` into `Evaluation`, and so `StandardLibrary.hs` (eliminating its duplicate `datraHostScope` construction), `ModuleInputs.hs`, `Interpreting/Source.hs`, and `app/cli/Main.hs` share one authority (preserving `app/cli/Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **Outer pipeline monads**:
  - `ExceptT ModuleInputFailure IO` (`foldM`) in `app/ModuleInputs.hs`; `MaybeT IO` in `app/LibraryFiles.hs`; `ExceptT ParseFailure IO` in `app/Interpreting/Source.hs`; `CommonOptions`, `CliM = ReaderT CliContext IO`, and shared `writeEvaluatedValue` in `app/cli/Main.hs` (adding `transformers` to `exe:datra-haskell`).
- **Pure-helper relocation & remaining misplaced annotations**:
  - Extract value-level slot extraction (`Evaluation.Slot`) out of `Evaluation.Overload` (unifying with `BinderName`, `NamedSlotBinding`, `SlotBinding`, `MatchedSlotBinding`, `MatchedArgumentBindings`).
  - Move `annotationIntegerRangeDescription` onto range forms and `annotationDeclarationApplication` onto a dedicated `DeclarationBranchForm` (eliminating the dummy `MapForm DecisionRefuted` for native hooks ahead of `PR 3D` – `PR 3F`).

### PR 2D — Decompose `Evaluation.Value` (~2,800 LoC) into Acyclic Domain Submodules
Split `src/DatraTypes/Evaluation/Value.hs` cleanly without `hs-boot` cycles while increasing opacity:
- **`Evaluation.Value.Types`** (internal to `DatraTypes`, hidden outside): mutually recursive core data declarations (`InterpretedValue`, `ValueForm`, `ValueCarrier`, `ValueAnnotations`, `ValueSpecification`, `ValueView`) with zero business logic.
- **`Evaluation.Value.Function`**: `PreparedFunctionArgument`, `FunctionKind`, `CodomainValidation`, `ExistentialPackageView`, `EvaluatedFunction`, role-specific smart constructors, `attachPrimitiveBodyToSignature`, `refineFunctionValue`, and `functionAlternatives`.
- **`Evaluation.Value.Block`**: `BlockScopes`, `EvaluatedExpressionBlockClosure`, `EvaluatedExpressionBlockOrigin`, `EvaluatedExpressionBlock`, and smart constructors.
- **`Evaluation.Value.Declaration`**: `DeclarationRule`, `DeclarationAssignment`, `EvaluatedDependentDeclarationValue`, `DeclarationSourceWitness`, `DeclarationNameEvidence`, `DeclarationCanonicalEvidence`, `DeclarationCanonicalWitness`, and canonical-witness attachment.
- **`Evaluation.Value.Range`**: `ExplicitOrigin`, `EvaluatedExplicit`, `RangeAccessPolicy`, `EvaluatedRange` family, `explicitOrdinal`, `valueRanges`, `interpretedInteger`, and `interpretedFormulationLevel`.
- **Merge optional algebra into `Evaluation.Optional`**: Move `isNothingValue`, `isSpecifiedNothing`, `makeJustValue`, `MaybeInclusionStep`, `stepMaybeInclusion`, `justUnderlying`, and `maybeUnderlying` out of `Value.hs` into `Evaluation.Optional` so optionality has one home.
- **Lean `Evaluation.Value`**: Retain core construction (`buildValue`, `formPublicContract`, `ValueView`, `effectiveCarrier`, `CoalizedMapView`, `CollectionDependentSum`, `interpretedValueKind`) and clean re-exports for internal `DatraTypes` consumers.
- **Full verification**: Run `cabal test all -f-liquid` as the Part 2 completion checkpoint.

---

## Part 3 — Access, Coalized Maps & Stdlib Hooks

**Order**: `PR 3A` → `PR 3B` → `PR 3C` → `PR 3D` → `PR 3E` → `PR 3F`. Because Part 1 & Part 2 land first, `PR 3B`'s ordered `a[b]` fallback directly uses `PR 1A`'s error-preserving overload diagnostics, and `PR 3D`–`3F`'s native hooks build directly on `PR 2A`'s monadic `EvalM` identities and `PR 2C`'s `DeclarationBranchForm`.

### PR 3A — One Access Operator (`@`), Two Receiver Views
Parse one tight, left-associative `@` suffix in `Parsing.accessedTerm`. Give it one surface AST node and one rewrite decision. Keep the right operand as syntax until the receiver's view is known. Parentheses delimit a compound operand on either view; the spelling `@(...)` alone does not decide the view.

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

- **Provider view**: Use the lexical `DeclarationGroup` exposed by `scopedDeclarationGroupForValue`. Reuse `HeldProviderOpen`, qualified candidate search, and publication wake-up. Preserve contextual depths and rejected-candidate evidence. Never reinterpret a rejected provider phrase as a value lookup.
- **Map view**: Rewrite the selector in caller scope and lower to `MapAccess`. Preserve `lazyRecursivePrefix`, checked `accessValues`, clipping, specifications, and mapped selectors. Ordinary access must work on an open parameter or a lazy recursive source without first evaluating it to try opening a provider. Keep `.` as isolated namespace projection.
- **Check the boundary first**: A declaration family can carry enumeration evidence while `dependentDeclarationFamilyValue` still wraps `emptyAtlasMap`, whereas `coalizeDependentDeclarationFamily` can attach that same family to an actual ordinal map. Treat the lexical provider and its projected rows as distinct views. Record which view was exposed at construction or projection if the existing evidence cannot distinguish them lazily. Never dispatch on mere presence of a family or try both operations in order. Audit `this@i` alongside this boundary without forcing enumeration on scope creation.
- **Exit check**: Route existing bracket access and explicit map access to the same `MapAccess` operation, keeping bracket fixtures as controls for `PR 3B`. Render definite access with `@` and migrate access-sensitive examples, especially `slots@(0..n)` in `libs/std.datra` and the root README. Verify the table above, grouped nested selectors, an invalid insertion, provider capture/suspension/rejection without stdlib, and separate `Pretty` / `CanonicalParsing` round trips.

### PR 3B — Square Brackets Construct a Coalized Map & Ordered `a[b]` Rewriting
Give `()`, `{}` and `[]` a common sequence parser for atlas, argumentative, and coalized maps. Represent the bracketed members alongside `AtlasMap` and `ArgumentativeMap` and preserve the delimiter through syntax matching. Assemble the ordinary atlas contents first, then apply `coalizeValue` once to the whole result.

| Target source | Meaning or result |
| --- | --- |
| `[]` | Coalize the empty atlas `()` |
| `[x]` | Coalize `x` once, including when it is already a map |
| `[a; b]` | Coalize the sequence as a whole |
| `[a, b]` | Coalize the concatenation as a whole |
| `([10; 20]; 30)@0@1` | `20` |
| `([10; 20]; 30)@1` | `30` |
| `a[b]` | Prefer application to `[b]`. If no call applies, select from `a` using `b` |

- Remove unary `><` from source operators, prefix and application parsing, matching, AST traversal, inverse matching, canonical parsing, and source output. Keep one semantic coalization implementation.
- Temporarily replace `>< (List Char)` with `[List Char]` (and likewise for `InhabitedStr`) until `PR 3E`, and migrate integer definitions immediately:
  ```datra
  let Int := [Nat; $Complement?]
  let IntLimit := [NatLimit; $Complement?]
  ```
- **Ordered rewriting for `a[b]`**: Parse the brackets once so `a[b]` and `a [b]` share the same ordered interpretations (only a direct bracket group participates; `a@b` forces access, `a ([b])` forces application, empty `a[]` is application only):
  1. **Application first**: Check whether `a` accepts the single coalized argument `[b]`. If a call applies, commit to it even when `a` also exposes a map view; a failure inside the chosen body or its result contract stays a call failure.
  2. **Access second**: Only a definite non-callable receiver or a definite mismatch of every call alternative advances the rewrite. Restore the incoming scope and submit the original bracket contents (with only the outer bracket boundary removed, so `a[[b]]` selects with `[b]`) to `PR 3A`'s map view.
  - Keep this choice in `SyntaxRewriting.Stack.Machine` before `ApplyArgFrame` commits a `FunctionApplication`, sharing argument preparation and overload selection with `Evaluation.Function.applyFunction` (relying on `PR 1A`'s preserved failure causes before `selectFunctionCandidate` normalizes them).
  - Hold a publication-blocked call and retry on wake. Ambiguity, undecidable applicability, and hard errors give no permission to fall back to access. For an open receiver whose view is known only at invocation, retain the ordered choice over rewritten core operands using the same applicability decision. Discard speculative call bindings/publications before rewriting the selector in its original scope.
- **Exit check**: Compare `(10; 20)[1]` vs. `(10; 20)@1`; test a dual-view receiver with distinguishable call and access results, matching/rejected domains, accepted call with failing body, ambiguity, forward wake, open receiver supplied a function vs. a map, `a[b][c]`, `f a[b]` grouped as `f (a[b])`, selector shapes `(0; 1..)` / `(0, 1..)`, coalized map round trips, and rejection of unary `><`.

### PR 3C — Coalized Capture Groups `[…]` in Backtick Heads
Allow a declaration author to specify sibling capture scopes directly in a declaration head so `if` and user-defined phrases share one scoping mechanism:

```datra
`if %Bool [(then %(Datra.Expr)); (else %(Datra.Expr))?]`
```

```text
caller → condition → shared incoming scope
                       ├─ then → local effects
                       └─ else → local effects (if present)
```

1. **Parse both levels**: Add a grouped member form to `LiteralTemplatePart` and `StringParsing`. Keep `%(…)` in expression grammar and the outer `?` on the whole `else` phrase. Handle nesting, nullability, escaped literal delimiters, source/canonical round trips, and the existing nullable-head check. An absent arm contributes zero captures and zero effects.
2. **Compile once per alternative**: Derive matching tokens and a nested grouping of `CaptureSlot`s together in `DependentDeclaration.templatePartBranches` before boundaries disappear. Preserve word spacing, branch ordinals, capture extents, and name matching. Recover the same grouping from `(head, branchOrdinal)` for `DeclarationBranchApplication` without inspecting keyword text.
3. **Share the continuation transition**: In `evaluateCandidateCaptures`, save the entry continuation per nested group, run each member from that entry, and retain completed captures/diagnostics separately from local publications and named bindings. Within a member, captures still advance left-to-right; neither member publishes into its sibling or into the next outer capture; the outer sequence resumes from the group entry. Keep the existing linear transition for ungrouped captures (`do … yield …`).
4. **Resume from the same boundary**: Carry group position and entry effects through `CaptureFrame`, blocked targets, speculation, rollback, rebasing on new caller publications, and `refreshSelectedCandidate`. A blocked member must never wake on its sibling's declaration.
- **Exit check**: In `DatraRewriteStackTests`, compare otherwise identical user rules with grouped vs. sequential captures for local syntax publication, named bindings, an omitted member, nested groups, a rejected candidate, a forward wake visible to both arms, and `do … yield …` forwarding.

### PR 3D — Mixed Value & Lazy Syntax Rule Invocation (`if`)
Use `if` as the first end-to-end consumer of mixed value + grouped lazy syntax captures across rewrite-time observation and runtime invocation:

- Derive the two input shapes from the expanded head: `(Bool; [Datra.Expr; Datra.Expr])` with `else`, `(Bool; [Datra.Expr])` without `else` (replacing the flat three-argument `Datra.Expr?` adapter). Preserve slot identity through the structural/semantic split, including unnamed arms, and test selection through both the original head and a renamed rule.
- Evaluate the condition once per invocation and carry its visible named bindings into both arms (so `1 >= (next : 2)` preserves `next` at the point operands are observed, without re-running the comparison or walking source for names).
- Select one arm in `if_body` (returning `()` on a false condition with no `else`). Structural matching may inspect both arms, while value-dependent checks in an unselected arm are deferred. Keep rewriting in Stage 3 and pass only prepared core expressions into evaluation.
- **Exit check**: Restore condition-local examples in `ScopeTests` (`if 1 >= (next : 2) then 1 else next` and `if (next : 2) = 2 then next else 0` both return `2` while keeping `next` local) and lazy cases in `DatraInterpretingTests`, plus non-Boolean condition, nested/missing `else`, qualified calls, forwarding, and counted single evaluation of the condition.

### PR 3E — `fun_body` & Coalized Stdlib Collections
1. **Wire `fun_body`**: Bind recursive `this` lazily through the shared declaration-hook machinery (`DeclarationBranchForm`), verifying `fun 5` (including the deferred `DatraParsingTests` `syntax regressions` case) and productive prefix access.
2. **Coalize collections at their definitions in `libs/std.datra`**: Wrap each completed fixed point so the empty case, cons step, and `this` binding remain visible to `recursiveCollection` in `Evaluation.Expression.Recursion`:
   ```datra
   let List := (&T? -> Any) (do yield [fun (() | (T; this))])
   InhabitedList := (&T? -> Any) (do yield [T; List T])
   Stream := (&T? -> Any) (do yield [fun (T; this)])
   Collection := (&T? -> Any) (do yield ((List T) | (Stream T)))

   let Str := List Char
   let InhabitedStr := InhabitedList Char
   ```
   - **Check the semantic boundary before changing aliases**: Verify `accessSingleValue` (`DependentSumForm` / `CollectionDependentSum`) and validation reach the underlying collection through `CoalizationForm` while preserving the outer slot. Reuse `Strings.Value.coalizedCharSequenceLang` for character lists and keep string recognition independent of alias names.
- **Exit check**: Compare raw vs. bracketed fixed points for element access, finite prefixes of streams (terminating without traversing the tail), membership, specification, and invalid elements; then test stdlib `List`, `InhabitedList`, `Stream`, `Collection`, `Str = List Char`, `InhabitedStr = InhabitedList Char`, empty-string exclusion from `InhabitedStr`, and `List Str` preserving two strings.

### PR 3F — Remaining Standard Library Hooks & Full `libs/std.datra` Validation
Wire the remaining `DatraHost` hook families in focused PRs:

| Hooks | Contract to verify |
| --- | --- |
| `with_body` | Open strict imports for the body only. Check ambiguity, shadowing, and isolation with coalized `List Datra.Expr`. |
| `len_body`, `of_body` | Demand only the operands their operations need. Check finite/infinite/indeterminate length and both subfederation outcomes. |
| `not_body`, `and_body`, `or_body` | Preserve Boolean checks, precedence, and operand demand. Pair `if true then 7 else (1 and false)` with the selected failing arm. |

- **Completion check**: Load the real `libs/std.datra` from `datraHostScope`, invoke every hook through its declared rule, and run the full `cabal test all -f-liquid` suite against the baseline (keeping `Datra.ordinal` in `libs/ordinals.datra` and Part 4 items separate).

---

## Part 4 — Follow-Ups

1. **Bound parameter inhabitants for open typed expressions (`if`, boolean ops, arithmetic, calls inside function bodies)**: Distinguish a bound parameter inhabitant (`x : Nat`, an unknown element of domain `D`) from a known federation constant (`let T := Nat`) inside `InterpretedValue` (analogous to `ScopeProtection`), so `evaluateExpressionInScope` evaluates concrete expressions concretely (`0 == 0` -> `true`, `Nat == 0` -> `false`) and open parameter expressions (`x == 0`, `x < 10`, `x + 1`, `a and b`, `f x`) to their codomain/image type without any separate static type-checker or AST shortcut in `Evaluation.Syntax`.
2. **Lazy positional indexing and rendering of `this` (`this@i` / `yield this`) & complete canonical presentation**: Resolve Open Baseline Failure #1 (`StandardLibraryTests.hs:31–33` and `ScopeTests.hs:228–236`). Decide whether `this@i` returns a `name : value` tuple or a raw value and whether `this@0@2 == "$def"` remains part of the contract. Demand `DeclarationFamilyEnumeration` lazily in `accessValues` / `Evaluation.Presentation` while keeping construction of `this` lazy. Once stdlib `do`/`fun` syntax is live (Part 3), add canonical source forms for closures (`ClosedBlockBody`), `EvaluatedExpressionBlock`, and remaining value forms in `Evaluation.Presentation.intrinsicPresentation` and retire `TemporaryCanonicalPresentationUnavailable`.
3. **Test-only dead-code audit**: Independently review `DependentTypes.hs` (73 LoC), `MapOperators.hs` + `ExpansionOperator.hs` (186 LoC), and 6 `NumericalOperators/*.hs` modules (479 LoC) — 738 LoC with 0 `app/` callers, imported only by `test/DatraTypesTests.hs`.
4. **Future deferred syntax/stdlib extensions**:
   - Surface/stdlib `?` → `Maybe` hookup once core optionality and `libs/std.datra` are ready to unify.
   - Argumentative maps `{…}` in backtick identifier heads (reordered whole clauses in declaration heads, building on `PR 3C`'s grouped head compiler and matching/resumption machinery).

---

## Remaining PR Checklist

- [ ] **PR 1B — Lean `ClosureContext`, `SimpleIdentifierString` Lookup, `PresentationOutcome` & Deletion of `ClosureSelf` / `DefinitionReference` / `selfRecursive` / `declarationIsShadowProtected`**
  - Delete `DatraTypes.Closure`, `Evaluation.Closure.Resolver`, `ClosureSelf`, `DefinitionReference`, `selfRecursive`, `declarationIsShadowProtected`, `DependencyPath`, and `contextualRoleNames` string matching; move to concrete `ClosureContext` over `SimpleIdentifierString` (`selectLexicalDeclaration` upgraded to `SimpleIdentifierString`) + `Map`/`Set`-backed collection; add non-forcing `ContextualEntry` provider metadata; fix isolated `ScopedExpression`, ambient `DeclarationBranchApplication` captures, exact `zipExact` capture alignment, dynamic `Lookup` / bare `_this`/`_it` / dynamic local-head `OpaqueBody` degradation, and `codomain` scoping; introduce opaque `PresentationOutcome` in `Evaluation.Presentation` deferring `TemporaryCanonicalPresentationUnavailable` solely to `requireCanonicalValueText`.
- [ ] **PR 1C — Unified Capture-Reference Analysis, `Inverse.hs`, `Recursion.hs` & `Evaluation.Concatenation`**
  - Upgrade `DatraLanguage.Scoping.expressionReferencesScoped` to three-valued `decideScopedReference` (shared by `Identifier`, `Inverse`, and `PR 2B` memoization); move `checkedConcatenation` to `Evaluation.Concatenation`; fix `it` shadowing precedence & `MaybeT` in `Inverse.hs`; unify zero-capture alias following with `Set DeclarationOccurrence` cycles in `Recursion.hs`.
- [ ] **PR 2A — Acyclic Splits, `ScopeProtection` & Monadic `EvalM` Identities**
  - Thread `StateT IdentityFork` in `EvalM` + typed `DeclarationPhase` (deleting `declarationIdentities` 4-tuple and static `applyId`); split `Declaration/{Canonical,Invoke}` and `Scope/DependentDeclarations`; switch `ScopeProtection` to opaque `Set` + direct `activationContains` + delete `Pair`; decompose `Function.hs` (`validateExistentialPackage` / `genericReservationTarget` into `Generics.hs`, separate `attachBodyToSignature`); upgrade `Expression/Block.hs` (`StateT` + `BlockSlot`) and `Declaration/Projection.hs` (typed projection mode).
- [ ] **PR 2B — Per-Scope Lazy `DeclarationEvaluationMemo`**
  - Consolidate `memoPreparedBranches` and add `memoClosedImplementation` on `ScopedDependentDeclaration` via `Evaluation.Scope.Frame`, strictly gated by `isUnseededEval` and `decideScopedReference == DecisionRefuted`; verify linear cyclic `let` chains and cycle error reporting without `<<loop>>`.
- [ ] **PR 2C — Unified Parse/Rewrite Pipeline, Outer Monads & Cleanup**
  - Add opaque `Interpreting/Rewrite.hs` (`ParsedExpression` -> `RewrittenExpression`); refactor `ModuleInputs.hs`, `LibraryFiles.hs`, `Interpreting/Source.hs`, and `app/cli/Main.hs` onto `ExceptT`/`MaybeT`/`CliM`; extract `Evaluation.Slot`; relocate `annotationIntegerRangeDescription` and introduce `DeclarationBranchForm`.
- [ ] **PR 2D — Decompose `Evaluation.Value` (~2,800 LoC) into Acyclic Domain Submodules**
  - Split `Evaluation.Value` into internal `Evaluation.Value.Types` + acyclic `Evaluation.Value.{Function,Block,Declaration,Range}`, merge optional algebra into `Evaluation.Optional`, keep `Evaluation.Value` lean, and verify full `cabal test all -f-liquid`.
- [ ] **PR 3A — One Access Operator (`@`), Two Receiver Views**
  - Audit `dependentDeclarationFamilyValue` / `coalizeDependentDeclarationFamily` boundary; unify explicit `@` by receiver view (lexical provider vs. map access); migrate `slots@(0..n)` in `libs/std.datra` and verify round trips.
- [ ] **PR 3B — Square Brackets Construct Coalized Maps & Ordered `a[b]` Rewriting**
  - Share `()`/`{}`/`[]` sequence parsing; retire unary `><`; migrate `Int`/`IntLimit`; preserve `a[b]` via ordered rewriting (application first, map access fallback on definite non-callable/mismatch).
- [ ] **PR 3C — Coalized Capture Groups `[…]` in Backtick Heads**
  - Preserve sibling-scope groups through `LiteralTemplatePart` parsing, `templatePartBranches`, matching, `evaluateCandidateCaptures`, `CaptureFrame` suspension, and `refreshSelectedCandidate`.
- [ ] **PR 3D — Mixed Value & Lazy Syntax Rule Invocation (`if`)**
  - Run `if %Bool [(then %(Datra.Expr)); (else %(Datra.Expr))?]` end-to-end with single condition evaluation, preserved condition-local bindings, and lazy arm demand.
- [ ] **PR 3E — `fun_body` & Coalized Stdlib Collections**
  - Wire `fun_body` with lazy recursive `this`; coalize `List`, `InhabitedList`, and `Stream` at their definitions so `Str = List Char` and `InhabitedStr = InhabitedList Char`.
- [ ] **PR 3F — Remaining Standard Library Hooks & Full `libs/std.datra` Validation**
  - Wire `with_body`, `len_body`/`of_body`, and `not_body`/`and_body`/`or_body`; validate all of `libs/std.datra` end-to-end with `cabal test all -f-liquid`.
