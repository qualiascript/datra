# Evaluation, Declaration, Closure, and Runtime Refactoring Plan

This document specifies the architectural guardrails, open baseline test failures, and upcoming PR-sized implementation plan across `src/`, `app/`, and `test/`:

- **Part 1 (`PR 1A` – `PR 1B`)**: Parser/canonical-parser & standalone semantic/IO/diagnostic fixes (`PR 1A`), and domain-agnostic rewrite stack (`ContainerSpec` / `SlotPublication`), `Stack/Machine.hs` split, and `WholeCaptureExtent` separation (`PR 1B`) — decoupling the stack machine from declarations before Part 2.
- **Part 2 (`PR 2A` – `PR 2B`)**: Singleton-RHS rule flip (`a : b` rejects singleton `b`; `a := b` for singletons, `PR 2A`, provisional), and **standalone declaration unification** (`DependentDeclaration` with expression-typed optional identifier heads, regular bidirectional `it`, `def`-guarded typed block declarations, uniform subtype-based shadowing consistency, and sum-typed scope/value cleanup, `PR 2B`).
- **Part 3 (`PR 3A` – `PR 3C`)**: Generic scoping, `Map`-backed overload/binding tables & `^T` protection (`PR 3A`), lean `ClosureContext` removing `ClosureSelf`, `DefinitionReference`, and `selfRecursive` (`PR 3B`), and shared AST/scope authorities for `Inverse` & `Recursion` (`PR 3C`).
- **Part 4 (`PR 4A` – `PR 4C`)**: Unified `EvalM`, acyclic `Declaration`/`Function`/`Scope` splits & `ScopeProtection` cleanup (`PR 4A`), per-scope lazy `DeclarationEvaluationMemo` (`PR 4B`, Issue 3), and unified parse/rewrite pipeline (`Interpreting/Rewrite.hs`) & outer IO/CLI monads (`PR 4C`).

---

## Design Guardrails & Established Architecture

Every PR must preserve the following invariants and boundaries:

1. **One sub-phase = one focused PR (with hard stop-checks)**:
   - Complete and verify each PR independently before starting the next. Never combine unrelated refactors across PRs.
   - Refactoring/cleanup PRs must stay small and net-neutral or shrinking in production code (explicitly justify any >400 net production LoC increase).
   - Confirm at least one live production consumer before adding any type, field, or callback record.
   - **Replace, do not layer**: When introducing a unified abstraction in `src/DatraTypes/`, delete the ad hoc implementations and stale parallel representations it replaces in the same PR so old and new paths cannot coexist or diverge.
2. **No static self-recursion analyzer or unagreed diagnostic errors**:
   - Do not retain `selfRecursive :: Bool` on `ClosedBlockBody` or add a `SelfRecursion` classification / `UndecidableSelfRecursion` diagnostic. Once `ClosureSelf` `_this 0` rewriting is removed, self-recursive and mutually recursive declarations are tracked uniformly by `DeclarationOccurrence`.
   - Never add or alter a user-facing `InterpretingError` or `FunctionFailure` constructor without explicit user sign-off.
   - Valid Datra constructs involving dynamic member access, `Lookup`, `_this`/`_it`, or opened providers (such as `let name := (person : Person -> Str) (do person.name)`) must never be rejected by static closure analysis; unresolved dynamic dependencies degrade cleanly to `OpaqueBody`.
3. **Strict laziness across closure, declaration evidence & static analysis**:
   - Never invoke `evaluate` or force lazy contextual (`ContextualBinding`) value thunks during closure collection or static provider walking (preventing `<<loop>>` on self-referential `Fun` `this` and preventing dead-branch evaluation failures).
   - Keep `ScopedExpression` provider metadata (`Maybe DeclarationGroup`) separate from lazy contextual value thunks.
   - Selecting one declaration branch, inspecting a descriptor, or attaching a canonical witness must never force unrelated sibling branches or eager presentation formatting.
   - Enforce phase separation at the type level via `newtype LazyMember = LazyMember { demandNamedMember :: Either InterpretingError NamedMember }` so phase-1 membership/collision checks (`Either InterpretingError (Maybe LazyMember)` / `MaybeT (Either InterpretingError) LazyMember`) cannot accidentally bind and force phase-2 payloads.
4. **Single authority, type-level opacity, sum types & acyclic module ownership**:
   - **Make illegal states, erroneous mutations, and duplicated policies unrepresentable at the type level**:
     - **Sum types over products of `Maybe`/`Bool`**: `EvaluatedFunction` replaces 6 loosely coupled fields (`functionSource`, `functionSourceInputs`, `functionSignatureSource`, `functionInvoke`, `functionValidatesResult`, `functionAttachBlock`) with one `FunctionKind` sum (`FunctionSignature` | `DeclarationTemplateCallable` | `CallableFunction`). Function types cannot carry invokers or closed-block inputs; callable functions are guaranteed to have an invoker and cannot carry `attachBlock`; `functionSourceInputs` exists only inside `ClosedBlockBody`. `PrimitiveFunctionBodyKind` (`DeclarationModifierBody | ParseNaturalBody | IntegerRangeBody`) is shared between `FunctionBodySemantics`, `FunctionBodyIdentity`, and `PrimitiveInsertionKey` (eliminating 3 duplicated primitive identity constructors). Both `DatraTypes.ClosedExpression` and `DatraTypes.FunctionSource` are deleted.
     - **Opaque namespace & enumeration algebra (`Evaluation.Namespace`)**: `NamedNamespace`, `DeclarationFamilyEnumeration`, `DependentDeclarationFamily`, and `OrdinalAvailability` hide their constructors outside `Evaluation.Namespace` / `Evaluation.Value`:
       - `LazyMember` separates phase-1 selection from phase-2 payload demand at compile time (`mapLazyMember`, `demandNamedMember`).
       - `OrdinalMemberProjection` is a type alias for `OrdinalSequence (Either InterpretingError (Maybe NamedMember))` (reusing `OrdinalSequence` directly). `OrdinalAvailability` (`OrdinalAvailable OrdinalMemberProjection | OrdinalUnavailable InterpretingError`) with a `Semigroup`/`Monoid` instance replaces nested `Either InterpretingError (Either InterpretingError _)` so preparation failures and ordinal unavailability cannot be conflated.
       - Every producer and transformer goes through smart combinators (`emptyNamedNamespace`, `singletonNamedNamespace`, `namedNamespaceFromSelector`, `mapNamedNamespace`, `combineNamedNamespaces` backing `appendNamedNamespaces`/`unionNamedNamespaces`, `valueDeclarationFamily`, `declarationGroupFamily`, `indexedDeclarationFamily`, `mapDependentDeclarationFamily`, `specifyDependentDeclarationFamily`, `coalizeDependentDeclarationFamily`, `selectNamedNamespaceMember`, `namedNamespaceMatchingKeys`). No consumer inspects `namedNamespaceKeyDomain` directly or hand-builds `DependentDeclarationFamily`/`OrdinalMemberProjection` structs.
     - **Opaque `Scope`, `DependentDeclarationLayer`, `DeclarationLayerImportPolicy`, `DependentDeclarationLayerContent`, and `DeclarationGroup`** outside the scope authority (`Evaluation.Scope` and its direct submodules `Scope.Frame`, `Scope.Contextual`, `Scope.Lookup`):
       - **Unforgeable admission**: only `Evaluation.Scope.Frame.admitDeclarationFrame` constructs `AdmittedDeclarations`; safe mutations on `DeclarationGroup` (`replaceLocalOccurrences`, `retainPreparedModuleWrapper`) always preserve admission invariants and clear stale `DeclarationCanonicalEvidence` when an implementation changes.
       - **Single scope-mutation, import-policy & declaration-policy authority (`Evaluation.Scope`)**: no external module mutates `Scope` record fields (`scopeDependentDeclarationLayers`, `scopeRetainedDeclarationProviders`, `scopeActivation`, `scopeHandoff`, `scopeNextDeclarationSlot`), names `PreferentialImport`/`StrictImport`/`LocalDeclarationLayer`/`OpenedProviderLayer`/`ImportedLayer`/`DeclarationGroupLayer`/`ValueNamespaceLayer`, or checks raw `[DeclarationModifier]` lists directly. Consumers use intent-named scope endomorphisms (`extendStrictImports`, `extendPreferentialGroup`, `extendClosedBlockInputs`, `openIsolatedProvider`, `declarationGroupScope`, `detachScopeHandoff`, `rebindScopeActivation`, `retainPreparedModuleWrapper`, `pushLocalDeclarationGroup`, `pushEmptyLocalLayer`, `replaceLocalOccurrences`, `isolateLocalBindings`) and semantic policy queries (`declarationParticipatesInPairwiseAdmission`, `declarationIsShadowProtected`, `declarationIsCanonicalValue`, `declarationVisibleToDynamicLookup`).
       - **Single `Zipper`-driven lexical-policy & `Lookup` authority (`Evaluation.Scope.Lookup`)**: uses `MaybeT (Either InterpretingError)` and a single `Zipper DependentDeclarationLayer` visibility/conflict/protection model (`layerExposesName`, inner-layer shadowing, `StrictImport` peer ambiguity, outer `def` subtype-based shadowing consistency against the original's type annotation, `DeclarationRule` lookup exclusion, and `DeclarationGroup` vs. `ValueNamespaceLayer` dispatch) to drive `resolveIdentifierAccess`, non-forcing lexical selection (`selectLexicalDeclaration`, `selectUnprotectedDeclaration`, `selectForwardedDeclarationSyntax`), `~` candidate discovery & visibility (`scopeLookupCandidateKeys`, `scopeLookupNameVisible`), canonical-presentation visibility recovery (`recoverVisibleDeclarationInScope`), capture-parameter visibility (`scopeNearestVisibleDeclaration`), and group-level selection (`selectDeclarationMemberInGroup`, sharing `declarationParticipatesInPairwiseAdmission` with `Evaluation.Declaration.Admission`). `Evaluation.Expression.Lookup` owns only `~query` preparation, `OrdinalEnumeration` ranking, and lazy `{key, value}` map construction; `Evaluation.Scope.Presentation` owns only canonical-witness recovery and unary negation.
     - **Domain-agnostic rewrite stack (`ContainerSpec` & `SlotPublication`)**:
       - `SyntaxRewriting/Stack/` (`Machine.hs`, `Container.hs`, `Suspend.hs`, `Speculate.hs`) is a pure CEK zipper and reactive slot-publication scheduler with **zero** direct knowledge of `DependentDeclaration`, `DeclarationExpression`, `DeclarationModifier`, or block-vs-plain AST distinctions.
       - Every multi-slot AST construct (blocks/sequences, declarations, named-binding-propagating maps/signatures, `MaybeThen`, plain AST nodes) supplies one `ContainerSpec` in `SyntaxRewriting/Containers.hs` defining per-slot scope projection, `SlotPublication` extraction (each publication carrying a `ScopedDependentDeclaration` and a sibling-slot visibility predicate `SlotIndex ContainerSlotTag -> Bool`), optional speculation hooks, optional line-splicing policy, and finalization.
       - Slots suspend on a uniform `RewriteBlocker` (`MissingDeclaration String | PendingContainerSlot DeclarationOccurrence`) woken strictly by matching visible `SlotPublication`s in the owning container; each slot transitions `Pending -> Ready` at most once.
     - **Unified `DependentDeclaration`, regular bidirectional `it` & block/shadowing invariants**:
       - One `DependentDeclaration` AST node (`DeclarationExpression`) with a total 3-case `DependentDeclarationBody` (`DeclaredType T | DeclaredValue v | DeclaredTypedValue T v`) and an ordinary `Expression` head (checked as an optional identifier expression: bare `a` lowers to `$"a"`, `a?` lowers to `$"a"?`, backtick templates remain `IdentifierExpression (LiteralTemplate part)`, and dynamic heads remain expressions) is the sole representation of `a : T`, `a := v`, `a : T := v`, and modifier-bearing declarations across expression, map, function-domain, capture-slot, and block positions. `GenericArgument` uses the same optional identifier-expression head and carries no separate optionality `Bool`.
       - **Regular bidirectional `it` (zero static `it` scanner)**: `it` (`_it 0`) is always an ordinary `ContextualIt` declaration in `Scope` with no special-case lookup or AST-usage classifier (`expressionContextualItUsage` is deleted). Every `DependentDeclaration` pushes a fresh `ContextualIt` layer on **both** its LHS (bound to its RHS) and its RHS (bound to its LHS — the identifier expression for capture-free heads, or the capture aggregate for parameterized heads), shifting any enclosing `ContextualIt` to `_it 1`. Self-referential and potentially non-terminating declarations are statically allowed; runtime evaluation ties a pure lazy two-sided knot (`lhsVal` / `rhsVal`), specification instantiates each side directly against the supplied counterpart (`instantiateHeadAt` / `instantiateBodyAt`), and independence checks use an internal non-user-facing demand probe rather than AST scanning.
       - **Block-expression validity (`dependentDeclarationIsValidInBlock`)**: Every block declaration must provide a value (`:= v`), carry canonical modifier ordering `[DeclarationRule, DeclarationDef, DeclarationLet]`, and—whenever it carries a type annotation (`DeclaredTypedValue T v`)—carry a `DeclarationDef` (`def`) marker. Bare typed declarations (`a : T`, `def a : T`) and non-`def` annotated assignments (`a : T := v`, `let a : T := v`, `rule a : T := v`) are rejected at block admission with `OperationHasNoEffect`. In expression position, non-empty modifier lists remain `OperationHasNoEffect`.
       - **Normalized runtime bindings (`BlockDeclarationModifiers` & sum-typed `DependentDeclarationBinding`)**: Block admission parses raw `[DeclarationModifier]` lists into canonical `BlockDeclarationModifiers` (`DeclarationVisibility`, `DeclarationRole`, `ShadowingProtection annotation = UnprotectedDeclaration | ProtectedDeclaration (Maybe annotation)`), making out-of-order/duplicate modifiers, value-less block declarations, non-`def` type annotations, and fake AST heads on parameter/contextual bindings unrepresentable in `Scope`.
       - **Uniform subtype-based shadowing consistency**: Inner scopes may only override an enclosing `def` declaration if the newly provided value subtypes the original's type annotation (`decideValueSubfederation selected originalAnnotation == DecisionProved ()`), rejecting violations with `InconsistentShadowing`. For `def x : T := v` (`ProtectedDeclaration (Just T)`), `originalAnnotation` is `T` (demanded lazily without forcing `v`, at the matched witness for parameterized heads); for unannotated `def x := v` (`ProtectedDeclaration Nothing`), `originalAnnotation` is `v` itself.
     - **Ban untyped `Natural`/`Int` for domain concepts and ban shape-inferred semantics**: Keep the four numeric/indexing domains strictly separated at the type level so callers can never pass an element count as a page rank, compare raw integers (`== 0`, `== 1`, `== 2`) to infer semantic meaning, perform manual `+ 1`/`- 1`/`take`/`drop` index arithmetic, double-traverse lists with `length xs == length ys`, or deep-compare ASTs with `==` just to detect change:
       1. **`SlotIndex tag`** (`DatraLanguage.SlotIndex`): all 0-based finite bounded `Int` indices, counts, depths, and levels (`ParameterSlotTag`, `GenericBinderTag` / `GenericBinderIndex`, `CaptureSlotTag`, `ContainerSlotTag`, `ContextualDepthTag`, `AtlasPageCountTag`, `FormulationLevelTag`, `BranchIndexTag`, `ProviderDepthTag`), paired with total single-pass combinators (`indexedSlots`, `listSlotAt`, `replaceSlotAt`, `zipExact`).
       2. **Uniform page-count & formulation-level slots**: `AtlasPageCount` (`SlotIndex AtlasPageCountTag`: `emptyAtlasPages = 0`, `singleAtlasPage = 1`, `flatAtlasPages = 2`, `nestAtlasPages`) replaces raw `interpretedMapPageCardinality :: Natural`; `FormulationLevel` (`SlotIndex FormulationLevelTag`: `dotFormulationLevel = 0` for `Dot`, `naturalFormulationLevel = 1` for `Ellipsis`) replaces raw `level == 1` checks.
       3. **`DatraOrdinal.Ordinal` & unified ordinal-indexing stack**: finite and transfinite counts/order types with semantic predicates (`isZeroOrdinal`, `isTransfiniteOrdinal`) instead of `== finiteOrdinal 0` or `naturalAtOrdinal _ == Nothing`; one forward sequence (`OrdinalSequence value` with `Functor`/`Semigroup`/`Monoid` and `ordinalSequenceFromList`); one bidirectional checked family (`OrdinalFamily value`, replacing `OrdinalIndexedFamily`/`OrdinalIndexedProductFamily`/`ComponentFamily`); and one fair countable bijection (`OrdinalEnumeration` with opaque `EnumerationRank` and lazy `ordinalEnumerationPositions`, replacing `FoliageMap`).
       4. **`CardinalityWitness` & `Decision`**: set-theoretic inhabitation (`CardEmpty | CardSingleton | CardMultiple | CardNonEmpty | CardUnknown`) and 3-valued decisions with Kleene-3 conjunction `Semigroup`/`Monoid` instances (`mempty = DecisionProved mempty`, `DecisionRefuted` annihilates, `DecisionUndecidable` absorbs `DecisionProved`) and `decisionProved` / `decisionNotRefuted` instead of raw `== DecisionProved ()` / `/= DecisionRefuted`.
     - **Orthogonal `ValueSpecification`, explicit `ValueView` accessors, total `IdentifierWrapper` dispatch & inductive public-contract proof**:
       - Specification wrappers (`ValueSpecification = DirectSpecification !EvaluatedSpecification | FederationSpecification !InterpretedValue !InterpretedValue ![InterpretedValue]`) live orthogonally on `InterpretedValue` (`interpretedSpecification :: Maybe ValueSpecification`, attached via `withValueSpecification`), while `interpretedStoredForm :: ValueForm` always holds a non-specification source form (with `CoalizationForm` retained as a real `ValueForm`, never silently stripped as a specification).
       - Every `src/DatraTypes/` consumer chooses its semantic lens explicitly through total accessors in `Evaluation.Value`: `valueView` (`ExactValue !ValueForm | SpecifiedValue !ValueSpecification !ValueForm`) for exhaustive dispatch, `exactValueForm` (only non-specified values), `valueSourceForm` (underlying source form across specifications), and `valueFederation` / `valueFederationForm` (resolved target federation).
       - Total 3-way `IdentifierWrapper` (`UnnamedValue | PrivateNamedValue | PublicNamedValue` + `classifyIdentifierWrapper` + `stripSourceIdentifierPayload` in `Evaluation.Identifier`) is the sole identifier-wrapper authority across `Subfederation`, `Structural/Subfederation`, `Composition`, `Either`, `Cardinality`, `Optional`, `ArgumentativeMap`, `Federation/Structure`, and `Strings/Value`.
       - Closed-public result contract eligibility (`decideClosedPublicResultContract`) is maintained inductively and lazily on `InterpretedValue` (`interpretedStructuralPublicContract :: Decision ()`, computed in `makeInterpretedValue` via exhaustive `formPublicContract :: ValueForm -> Decision ()` with `SequentialMapForm [InterpretedValue]` and `MapForm (Decision ())`, and updated in `withValueSpecification` via `specificationPublicContract`) — $O(1)$ read time, zero traversal, zero fuel bound, and zero lazy-map forcing.
     - **Opaque `SlotBinding`, 3-constructor `SlotKind` & `GenericBindingMode`**:
       - `SlotBinding = UnnamedSlot | PrivateSlot !BinderName | PublicSlot !BinderName !SlotNameRequirement` (constructed via `makeSlotBinding`, sole optional-private enforcement point for ordinary/capture slots), `GenericBindingMode = InferredPrivateGeneric | PositionalGeneric | RequiredNamedGeneric`, and `SlotKind = OrdinarySlot | DependentCaptureSlot | GenericSlot` share one `ArgumentSlotSchema ParameterSlotIndex SlotKind InterpretedValue` leaf in `Evaluation.Overload`.
       - `slotBindingDomain` (function signatures), `preparedDependentSlotExpectedType` (syntax capture holes), and `preparedDependentSlotRawValues` (raw value projection without wrap/unpack round-trips) are single authorities in `Evaluation.Overload`.
     - **Structural `LiteralTemplate` AST & strict level separation of `?`/`|`**:
       - `LiteralTemplatePart` (`LiteralTemplateLiteral | LiteralTemplateCapture | LiteralTemplateSequence | LiteralTemplateEither | LiteralTemplateOptional`) + `Expression.LiteralTemplate` in `DatraLanguage.AST` keep template-level grouping, alternation, optionality, and capture boundaries distinct from ordinary captured Datra expressions across parsing, canonical AST round-tripping, source rendering, scoping, branch expansion (`literalTemplateBranches`), and evaluation.
       - Template-level `?`/`|` (outside `%(...)`, e.g. `` `do %(_b : Block)? yield %(_e : Expr)` ``) is the sole syntactic optionality/alternation mechanism, expanding to branches; expression-level `%(T?)`/`%(A | B)` are ordinary Datra types for one syntactically present capture slot. `Evaluation.Declaration.absentBranchCaptureBindings` binds any named capture from another branch of the same declaration head to `()` (`BoundDeclarationSyntax ... (AtlasMap [])`), aligning static scoping (`declarationCaptureHeads`), syntax rewriting (`bindDeclarationCaptureParameters`), and runtime evaluation.
   - All string-language (`StringLang`, `NonEmptyStringLang`, `NonEmptyStringFederation`), cardinality-witness (`Evaluation.Cardinality.Witness` & `Evaluation.Cardinality`), interpolation-codec (`StringCodec`), ASCII-byte (`0..255`), identifier-unwrapping & name-rule comparison (`Evaluation.Identifier`), canonical-presentation (`Evaluation.Presentation`), and `DependentDeclarationFamily` (`Evaluation.Namespace`) rules belong in `src/DatraLanguage/` or `src/DatraTypes/`. `DatraTypes.Strings.Internal.*`, `DatraTypes.Strings.Value`, and `DatraTypes.Evaluation.Namespace` remain hidden in Cabal `other-modules` behind opaque facades.
   - Concrete strings (`NonEmptyDatraString`) are immutable, strictly nonempty (`""` == `()` == `emptyMapValue`), and indivisible outside `DatraTypes.Strings.Internal.Text`. Identifier expressions, identifier federations, literal declaration heads, and generic name sets are strictly non-empty at the type level (`NonEmptyDatraString` / `NonEmptyStringLang`), and generic witnesses are keyed strictly by position (`MatchedArgumentBindings`).
   - `StringTemplate (StringTemplateBody Expression)` guarantees $\ge 1$ interpolation and no adjacent literals, staying strictly disjoint from `AsciiStringLiteral` with its own structural canonical form.
   - Never scatter singleton-name parallel types or fast paths (`SimpleIdentifier*`, `LiteralIdentifierName`, `staticDependentArgument`, `Maybe String` slot names) across modules alongside general name families. Centralize the single-literal hot path in one place: an opaque `NonEmptyLangSingle !NonEmptyDatraString` representation inside `DatraTypes.Strings.Internal.Lang` (making every `NonEmptyStringLang` algebra operation $O(1)$/$O(|s|)$ on single literals, with extensional `Eq` and private internal `Ord`) paired with one AST name evaluator (`Evaluation.Identifier.evaluateStaticIdentifierName`, short-circuiting literal `$"a"` / `$"a"?` heads without invoking the expression evaluator) and `nonEmptyLangSingleLiteral` as the sole $O(1)$ single-literal projection.
   - **Isolate generic binding & slot logic from strings and ban raw name `==` checks**: Generic binding and slot-routing modules (`DatraTypes.FunctionType`, `Evaluation.Overload`, `Evaluation.FunctionArguments`, `app/Evaluation/Function/Generics.hs`, `app/Evaluation/Function.hs`) must not inspect raw strings, underscores, or `StringLang`/`NonEmptyStringLang` internals, nor compare names with `==`/`lookup`/`notElem`. Identify every generic binder and ordinary parameter slot by position (`SlotIndex` / `Int`), and represent its namespace behind an opaque `BinderName` (carrying precomputed `NamePrivacy = PublicName | PrivateName`, exposing only semantic capabilities — `binderNamePrivacy`, `requirePublicOptionalBinder`, `binderNamesOverlap`, `binderNameAdmitsSupplied`, `binderNameMatchesReference`, `binderNameTypeValue`, `binderNameDiagnosticLabel` — and **no `Eq` instance** so exact-equality bugs are rejected at compile time).
   - Retain concrete single-string types **only** for genuinely concrete already-selected runtime artifacts (`NamedMember`, `DeclarationCanonicalWitness`, and fixed contextual role names in `ContextualDeclaration.hs`).
   - Do not introduce single-implementation callback records (such as a multi-field `Resolver` dictionary) when a concrete context holding `Scope` suffices.
   - Do not import cross-domain utilities across sibling evaluation domains (e.g., `Evaluation/Function/Generics.hs` must not import from `Evaluation/Declaration/Admission.hs`; `DatraHost`/`Module` must not depend on `Expression.hs`).
5. **Boundaries not to blur**:
   - **AST syntax matching vs. evaluated string/name matching**: Keep `StringInterpolation.hs` / `Matching.hs` (uniform AST token/capture matching with `WholeCaptureExtent | ProperCaptureExtent` and layout) strictly separate from `StringLang` / `StringCodec`. Share only polymorphic `StringInterpolation/Exact.hs`.
   - **Three distinct value projections**: Keep **source presentation** (pure intrinsic syntax literals + attached witnesses in `src/DatraTypes/Evaluation/Presentation.hs`, composed with scope-indexed canonical recovery via `DeclarationCanonicalEvidence` / `presentCanonicalValue` in `app/Evaluation/Scope/Presentation.hs` and `projectDeclarationSourceName` in `src/DatraTypes/Evaluation/ValueImage.hs` — zero hardcoded `std.datra` fallbacks for `true`, `false`, `nothing`, `Bool`, or `Infinity`), **interpolation/name text** (`src/DatraTypes/Strings/Internal/Codec.hs`: module-graph isolated from `Evaluation.Presentation`; purely structural strings, identifier expressions, and finite integers — never hardcoding stdlib atoms or leaking canonical witnesses), and **semantic identity** (`Value/Semantics.hs`: `CanonicalNonEmptyString`, `CanonicalIdentifierExpression`) strictly separate; never silently fall back across them.
   - **Name membership (`StringLang`) vs. ordinal enumeration (`OrdinalFamily` / `DeclarationFamilyEnumeration`) vs. unevaluated admission skeletons (`Admission.skeletonLang`)**: Preserve $O(|k|)$ lazy refutation without forcing capture schemas and keep open/transfinite families working without ordinal indexing.
   - **Three orthogonal scope-opening operators**:
     - `source.body` (`ScopedExpression`, `a.b === a.(b)`): **isolated namespace projection** — opens only `source`'s public `DependentDeclarationFamily` (no ambient lexical layers, no ambient contextual `this`/`it`, no false `InconsistentShadowing` against unrelated outer `def`s; preserves `scopeActivation`/`scopeHandoff` for `^T` protection) identically in syntax rewriting and evaluation.
     - `provider@(body)` (`ProviderQualifiedExpression`): **syntax-only qualification** — matches `body`'s top-level syntax using only `provider`'s `DeclarationGroup`, keeping the caller's ambient scope for capture sub-expressions.
     - `with [m1, m2] body` (`WithExpression`): **ambient-extending import** — opens each operand's public `DependentDeclarationFamily` as a `StrictImport` layer on top of ambient scope (enforcing `AmbiguousStrictImport` across peers and subtype-based `InconsistentShadowing` against outer `def` type annotations).
   - **Lexical whole-capture non-match vs. committed syntax rejection**: Keep `WholeCaptureExtent` non-matches separate from `ProperCaptureExtent` committed candidate rejections, and keep fallback rejection policy separate from declaration admission.
6. **Retained for future hookup**:
   - `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`.
   - `Fun` stays intact until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
7. **Test rigor & verification**:
   - Pair every static-refutation or negative/exclusion test with a non-vacuous positive control proving the active branch triggers.
   - Exercise ordinary declarations independently of `std.datra`, covering optional names (`a? : T`), optional values (`T?`), non-singleton/template names (`($"a" | $"b") : T`, `$"a_{Nat}" : T`), specification (`~>`/`<~`), and subfederation (`of`).
   - Run focused `-f-liquid` tests after each PR, and one full `cabal test all -f-liquid` check at the end of `PR 4C`.

*(Separate low-priority dead-code audit: `DependentTypes.hs` (73 LoC), `MapOperators.hs` + `ExpansionOperator.hs` (186 LoC), and 6 `NumericalOperators/*.hs` modules (479 LoC) have 0 `app/` callers and are only imported by `test/DatraTypesTests.hs` — 738 LoC total; evaluate independently once algebraic law tests are reviewed.)*

---

## Open Baseline Test Failures

1. **`NaturalLiteral` `WholeCaptureExtent` rejection during `std.datra` syntax rewriting — resolved in `PR 1B`**:
   - **Symptom**: `std.datra`-parsed expressions fail with `RejectedSyntaxCandidates [CandidateRejectionReport { rejectedCandidateExpected = Just (Right "NaturalLiteral"), rejectedCandidateReason = RequiredChildExhausted, ... }]`. (Note: `std.datra` tests exercising unimplemented host rule hooks such as `if` remain separately blocked on those hooks.)
   - **Mechanism**: `libs/std.datra` defines `def $"%(Datra.NaturalLiteral)" := ...` (`WholeCaptureExtent`). `StringInterpolation/Matching.hs` matches it against every AST node, `SyntaxRewriting/Capture.hs` returns `CaptureRejected` for non-`IdentifierReference` nodes, and `SyntaxRewriting/Admission.hs` (`filterFallbackRejectionsAndBlocked`) only filters fallback rejections on `UnresolvedApplication` of length $\ge 2$ (while `enterSequence []` and `finalizeSequenceTree` bypass it). Single-node root expressions fail rewriting, and non-empty `rejections` forces `finalizeNodeEffects` to invoke `observeSemantic` eagerly on every non-numeral AST node.
2. **Positional indexing and rendering of `this` (`this[i]` / `yield this`) — deferred post-Part-4 follow-up**:
   - **Symptom**: `StandardLibraryTests.hs:31–33` (`do x := 7; yield this` -> `"x : 7"`, `do def x := 7; yield this[0][2]` -> `"$def"`) and `ScopeTests.hs:228–236` (`this[y-x][1]` -> `"3"`, `this[y-x][0]` -> `"\"y\""`) fail independently of `WholeCaptureExtent`.
   - **Mechanism**: `dependentDeclarationFamilyValue` (`app/Evaluation/Scope.hs`) wraps `emptyAtlasMap` so constructing `this` stays lazy, `Declaration/Projection.hs` yields raw values rather than `(name : value)` / modifier tuples, and `Evaluation.Presentation` has no presentation for `this` / declaration-family map values. Track and restore separately after `PR 4C` without sacrificing lazy `this` construction.

---

## Part 1 — Parser Fixes & Abstract Rewrite Stack (Foundation Before Declaration Unification)

### PR 1A — Parser, Canonical Parser & Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:424–434`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Reverse-specification parsing (`app/Parsing.hs:351–371`)**: Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse`.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:84–90`)**: Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so `0abc` is not split into `0` + `abc`.
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs`)**: Return `Right source` instead of `Right target` in `specifyExpressionBlock` (sharing `specifyByDecision` with `DeclarationExpression.hs`).
5. **Distinct child evaluation identities (`app/Evaluation/Expression.hs`, `Syntax.hs`, `Inverse.hs`, `Function/Generics.hs`, `With.hs`)**: Add a shared `childIdentities :: EvaluationIdentity -> [a] -> [(EvaluationIdentity, a)]` allocator (eliminating manual `fromIntegral (length ...)` child-ID arithmetic) and fix reused child-identity `0` sites (`interpretProtectedValues`/`interpretProtectedAtlasMap` indexed traversal, `MapAccess` lazy prefix, `withReferencedDeclarationBranch`, `Syntax.hs:80`, `Inverse.hs:96`).
6. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs`, `app/ModuleInputs.hs`, `app/cli/Main.hs`)**: Replace lazy `readFile` inside `try` (`LibraryFiles.hs:28`, `cli/Main.hs:378`) with `System.IO.readFile'`; in `resolveModuleInput` (`ModuleInputs.hs:75–84`), check `resolveFileModule` before `bundledLibrary`, falling back only when the local path does not exist (preserving permission errors and missing-local-path diagnostics).
7. **CLI diagnostics & locale (`app/cli/Main.hs`)**: Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` instead of `show`; wire `localeOption` into `GenerateAst`.
8. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**: Translate Romanian `valueKind FunctionValueKind = "funcție"`; render `LookupRequiresString` via `valueKind kind` in both English and Romanian.

### PR 1B — Abstract Rewrite Stack (`ContainerSpec` / `SlotPublication`), `Stack/Machine.hs` Split & `WholeCaptureExtent` Separation
- **Abstract the stack engine away from declarations (`SyntaxRewriting/Containers.hs`, `Stack/Types.hs`, `Stack/Container.hs`, `Stack/Machine.hs`, `Stack/Suspend.hs`, `Stack/Speculate.hs`)**:
  - Replace hard-coded `SequenceContainer` / `PlainContainer`, `ChildScopeRule`, `ContainerSlotKind`, `WakeVisibility`, `containerPublishes`, `slotCanPublish`, `containerPropagatesNamedBindings`, and `suspendedSlotDeclaration` with one domain-agnostic `ContainerSpec` + `SlotPublication` algebra:
    ```haskell
    data SlotPublication = SlotPublication
      { slotPublicationId :: !DeclarationOccurrence
      , slotPublicationBinding :: !ScopedDependentDeclaration
      , slotPublicationVisibleTo :: SlotIndex ContainerSlotTag -> Bool
      }

    data ContainerSpeculation = ContainerSpeculation
      { speculateProvisionalPublications
          :: DeclarationOccurrence -> SlotIndex ContainerSlotTag -> SuspendedNode -> [SlotPublication]
      , speculateVerifyOutcome
          :: DeclarationOccurrence -> SlotIndex ContainerSlotTag -> RewriteOutcome -> Maybe RewriteOutcome
      }

    data ContainerSpec = ContainerSpec
      { containerBuildSlotScope :: Scope -> [ContainerSlot] -> SlotIndex ContainerSlotTag -> Scope
      , containerSlotPublications :: Scope -> SlotIndex ContainerSlotTag -> RewriteOutcome -> [SlotPublication]
      , containerFinalize :: Scope -> [CandidateRejection] -> [ContainerSlot] -> StackM RewriteTree
      , containerSpeculation :: Maybe ContainerSpeculation
      , containerLineSplice :: Maybe LineSplicePolicy
      }
    ```
  - Move all AST-specific container rules (`sequenceContainerSpec`, `namedPropagatingContainerSpec`, `maybeThenContainerSpec`, `plainContainerSpec`, and later `declarationContainerSpec` in `PR 2B`) into one module `SyntaxRewriting/Containers.hs` so `Stack/Machine.hs`, `Stack/Container.hs`, `Stack/Suspend.hs`, and `Stack/Speculate.hs` have **zero** imports of `DependentDeclaration`, `dependentDeclarationIsLet`, or `DeclarationExpression`.
  - Generalize `RewriteBlocker = MissingDeclaration String | PendingContainerSlot DeclarationOccurrence` so both block-level forward publications and scoped sibling-slot contextual bindings share the exact same suspension, rebasing, and wake-routing machinery (outer publications cannot falsely wake a `PendingContainerSlot`, and each slot transitions `Pending -> Ready` at most once).
- **Split `Stack/Machine.hs` & fix `WholeCaptureExtent` (Baseline Failure #1)**:
  - Split `Stack/Machine.hs` (885 LoC) into candidate search vs. container engine; separate lexical `WholeCaptureExtent` non-match from committed `ProperCaptureExtent` rejection across `Capture.hs`, `Candidates.hs`, `Stack/Machine.hs`, and `Admission.hs`; separate fallback rejection policy from declaration admission in `SyntaxRewriting/Admission.hs`.
  - Remove the `UnadmittedSequenceDeclarations` side-channel, `askMode` hooks (4 sites — speculation wraps `containerFinalize` cleanly instead), and `reverse frames`; eliminate quadratic `tieContainerSlots` / `buildCursors` (`Stack/Container.hs:154–256`) and stale `cfCurrentScope` caching in `ContainerFrame`.
- **Eliminate post-hoc mutation hazards & coroutine boilerplate in `SyntaxRewriting`**:
  - Construct `SelectedCandidate` atomically via a smart constructor `selectCandidate` (removing the dummy `SemanticNotRequested` placeholder + post-hoc `observeCandidateReturn` mutation in `Stack/Machine.hs:233–241`).
  - Construct `CandidateRejectionDetails` with causes and blocked-publication attribution at creation instead of patching fields across 4 sites.
  - Make `CandidateContinuation` opaque with reversed/snoc effect accumulation (removing $O(n^2)$ `<>`), and factor `CandidateM` (`Candidates.hs:117–158`) onto `StateT CandidateState` over a small step coroutine.

---

## Part 2 — Singleton-RHS Rule Flip & Standalone Declaration Unification

### PR 2A — Singleton-RHS Rule Flip (`a : b` vs. `a := b`) *(Provisional)*
- Built directly on `Evaluation.Cardinality.Witness`:
  - `a : b` fails iff `b` is a singleton (`CardSingleton _`), requiring `a := b` for singleton RHS values (confirm exact diagnostic before coding).
  - `a := b` binds singleton values (kept as its own isolated PR before AST unification so stdlib and test updates stay easy to review).

### PR 2B — Standalone Declaration Unification (`DependentDeclaration`, Optional Identifier-Expression Heads, Regular Bidirectional `it`, `def`-Guarded Typed Blocks & Subtype Shadowing)
- **Unified AST (`src/DatraLanguage/AST.hs`, `DependentDeclaration.hs`, `Identifier.hs`)**:
  - Delete `src/DatraLanguage/IdentifierExpression.hs` (moving `SimpleIdentifierString` into `DatraLanguage.Identifier`). Declaration heads, generic binder names, branch references, and capture slot heads are all ordinary `Expression`s checked as optional identifier expressions:
    - Bare `a` lowers to `IdentifierExpression (AsciiStringLiteral "a")` (`$"a"`); optional `a?` lowers to `OptionalType (IdentifierExpression (AsciiStringLiteral "a"))` (`$"a"?`).
    - Backtick templates remain `IdentifierExpression (LiteralTemplate part)`; dynamic heads remain `$expr` / `($a | $b)` / `(expr)` / `(expr)?` (including dynamic optional heads like `opt := $a?; (opt) : Int`).
    - Delete `GenericArgument.genericArgumentOptional :: Bool` — `&T?` and `a? : T` share the exact same `OptionalType`-headed representation.
  - Make `(Nothing, Nothing)` unrepresentable with a total 3-case declaration body and unify `DependentArgument` into `DeclarationExpression (DependentDeclaration Expression)`:
    ```haskell
    data DependentDeclarationBody annotation implementation
      = DeclaredType annotation                      -- name : T
      | DeclaredValue implementation                 -- name := v
      | DeclaredTypedValue annotation implementation -- name : T := v
      deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

    data DependentDeclaration expr = DependentDeclaration
      { dependentDeclarationHead :: expr
      , dependentDeclarationModifierApplications :: [DeclarationModifier]
      , dependentDeclarationBody :: DependentDeclarationBody expr expr
      }
      deriving (Eq, Ord, Show, Functor, Foldable, Traversable)
    ```
  - Single parser (`app/Parsing.hs`), canonical parser (`app/CanonicalParsing.hs`), canonical pretty-printer (`src/DatraLanguage/Pretty.hs`), and source renderer (`src/DatraLanguage/AST/Source.hs`) for `DeclarationExpression` across `a : T`, `a := v`, `a : T := v`, and modifier-wrapped declarations. Preserve `Matching.hs` `SyntaxNode` decomposition for assignment-bearing `DeclarationExpression` so multi-line `x := do ... yield ...` rewriting stays intact.
- **Standalone stack integration (`SyntaxRewriting/Containers.hs` only — zero stack-engine changes)**:
  - Add `declarationContainerSpec` in `SyntaxRewriting/Containers.hs` over the abstract `ContainerSpec` / `SlotPublication` interface from `PR 1B`:
    - Registers `[head, annotation?, value?]` upfront.
    - Installs a fresh `ContextualIt` layer on each slot before rewriting begins (immediately shifting any outer `it` to `_it 1`), bound to `PendingContainerSlot` until its counterpart slot finalizes, and emitting a counterpart-visible `SlotPublication` (binding `ContextualIt` to the finalized counterpart, plus capture placeholders on RHS when LHS has captures) upon finalization.
- **`def`-guarded typed declarations in blocks (`DatraLanguage.DependentDeclaration`, `SyntaxRewriting.Admission`, `Evaluation.Expression.Block`, `Evaluation.Expression`)**:
  - Separate **AST recognition** from **block validity**:
    - `dependentDeclaration` / `dependentDeclarationCandidate` matches any `DeclarationExpression` (all 3 body shapes) so `let`/`def`/`rule` syntax rules (`Datra.DeclarationExpression`) can capture `a : T` and `a : T := v` and attach modifiers before block validation.
    - `dependentDeclarationIsValidInBlock` / `validateBlockDeclaration` is the single block-admission authority: requires canonical modifier order/uniqueness (`dependentDeclarationIsValid`), a provided value (`DeclaredValue` or `DeclaredTypedValue` — bare `a : T` and `def a : T` are rejected at block admission with `OperationHasNoEffect`), and `DeclarationDef` whenever a type annotation is present (`DeclaredTypedValue`).
  - In `SyntaxRewriting.Admission.declarationEffectsForOutcome` and `Evaluation.Expression.Block.capturedBlockDeclarations`:
    - `a : T`, `def a : T`, `a : T := v`, `let a : T := v`, and `rule a : T := v` are not published and fail block admission with `OperationHasNoEffect`.
    - `def a : T := v`, `let def a : T := v`, `def rule a : T := v`, and `let def rule a : T := v` are admitted into the block frame (reporting `InvalidDependentDeclarationModifiers` when modifier order/uniqueness is invalid, e.g. `def let a : T := v`).
  - In expression position (`Evaluation.Expression`):
    - Any `DeclarationExpression` with non-empty `dependentDeclarationModifierApplications` fails with `OperationHasNoEffect`.
    - Unmodified `DeclarationExpression` evaluates uniformly for `a : T`, `a := v`, and `a : T := v`: the head is evaluated as an identifier federation `I` (required) or `I?` (optional, enforcing `requireNonPrivateOptionalName` and forming `Either` of present and unnamed underlying), with an $O(1)$ fast path in `evaluateStaticIdentifierName` for literal `$"a"` / `$"a"?`.
- **Normalized runtime bindings & zero-illegal-state `Scope` (`Evaluation.Value`, `Evaluation.Scope`, `Evaluation.Declaration`, `Evaluation.Scope.Lookup`)**:
  - Parse validated block declarations at admission into canonical `BlockDeclarationModifiers` and a sum-typed `DependentDeclarationBinding` (eliminating raw `[DeclarationModifier]` queries, invalid non-`def` annotations, value-less block bindings, and fake `literalIdentifierExpression` heads on parameter/contextual bindings):
    ```haskell
    data DeclarationVisibility = SequentialDeclaration | BlockWideLet
    data DeclarationRole = ValueDeclaration | SyntaxRuleDeclaration
    data ShadowingProtection annotation
      = UnprotectedDeclaration
      | ProtectedDeclaration (Maybe annotation)

    data BlockDeclarationModifiers annotation = BlockDeclarationModifiers
      { declVisibility :: !DeclarationVisibility
      , declRole :: !DeclarationRole
      , declProtection :: !(ShadowingProtection annotation)
      }

    data DependentDeclarationBinding
      = SourceDeclarationBinding Expression (BlockDeclarationModifiers Expression) Expression
      | EvaluatedDeclarationBinding Expression (BlockDeclarationModifiers InterpretedValue) EvaluatedDependentDeclarationImplementation
      | BoundParameterBinding !BinderName !InterpretedValue
      | BoundSyntaxBinding !(Maybe Expression) !BinderName !Scope !Expression
      | ContextualDeclarationBinding !ContextualRole !ContextualTarget !ContextualChain
      | CapturePlaceholderBinding !Expression
    ```
  - Evaluating a `SourceDeclarationBinding`: `ProtectedDeclaration (Just ann)` evaluates `ann` (enforcing `PR 2A` non-singleton) and `impl`, validating `requireValueSubfederation implVal annVal` (uniform across total values and non-total federations); `UnprotectedDeclaration` and `ProtectedDeclaration Nothing` evaluate `impl`.
- **Uniform subtype-based shadowing consistency (`Evaluation.Scope.Lookup`, `Evaluation.Declaration`)**:
  - Replace equality checking in `Evaluation.Scope.Lookup.resolveIdentifierAccess` (`validateProtected`) with subtype checking against each enclosing `def` declaration's type annotation (`decideValueSubfederation selected originalAnnotation == DecisionProved ()`, else `Left (InconsistentShadowing name)`).
  - For `ProtectedDeclaration (Just ann)` (`def x : T := v`), a lazy annotation-demand path evaluates only `ann` (at the matched witness for parameterized heads, e.g. `def $"slot_%(i : Nat)" : (0..i) := 0`) without forcing `v`. For `ProtectedDeclaration Nothing` (`def x := v`), `originalAnnotation` is `v` itself (uniform subtyping).
  - Every enclosing `def` layer in `lexicalProtectedDeclarations` remains checked, preserving soundness across nested `def` chains (`def x : Nat := 1` -> `def x : Int := 2` -> `x := -5` fails against outer `Nat`).
- **Unified bidirectional `it` as a regular `ContextualIt` declaration (`Evaluation.Identifier`, `Evaluation.Expression`, `Value.hs`, `Value/Semantics.hs`, `Overload.hs`, `FunctionArguments.hs`)**:
  - Delete `DatraLanguage.Scoping.expressionContextualItUsage` and `IdentifierNameRule` (`FixedIdentifierNames` / `SourceIdentifierNames`) completely — `it` (`_it 0`) has zero special-case AST analysis or lookup handling and stays an ordinary `ContextualIt` declaration in `Scope` (`extendContextualScope ContextualIt`), so lexical shadowing (`do it := 99`), nested `!?`/`->`/declarations, `_it 1`, and isolated `ScopedExpression` (`source.it`) all behave identically by construction.
  - Replace `DependentArgumentTypeForm EvaluatedDependentArgumentType` with one unified `DependentDeclarationValueForm EvaluatedDependentDeclarationValue` (deleting `AssignmentSpecification` from `ValueSpecification` and representing `a : T := v` in expression/overload position via ordinary `specifyValues` / `DirectSpecification`):
    - **Lazy two-sided knot**: Evaluating `head` and `rhs` ties `lhsVal = eval (extendContextualScope ContextualIt rhsVal S) head` and `rhsVal = eval (extendContextualScope ContextualIt lhsVal S) rhs` (with an $O(1)$ fast path for literal `$"a"` / `$"a"?`), allowing self-referential and potentially non-terminating declarations while terminating cleanly on dead branches (`$"k_%(it)" : (if true then Nat else it)`), deferred functions/blocks (`$"k_%(it 0)" := (Nat -> Any do yield if it = 0 then 1 else _it 1)`), and unreferenced `let`s.
    - **Direct counterpart instantiation**: `instantiateHeadAt v` evaluates `head` in `extendContextualScope ContextualIt (Right v) S`, and `instantiateBodyAt k` evaluates `rhs` in `extendContextualScope ContextualIt (Right k) S` — making specification of mutually dependent types (`$"k_%(it)" : (if it = $"k_1" then 0..1 else 0..5)`) directly decidable without needing a knot.
    - **Pure on-demand independence probe**: When subfederation or binder extraction needs to know whether `head` is independent of `it` (e.g., to reject `($"a_0" : 0..1) of ($"a_%(it)" : Nat)`), lazily probe `head` in a scope whose depth-0 `ContextualIt` is an internal `ContextualProbe` signal (isolated from user-facing `InterpretingError`): returning a `NonEmptyStringLang` without hitting `ContextualProbe` proves independence soundly without any AST scan; otherwise structural identity delegates to `Evaluation.Closure` (replacing ad hoc `SourceIdentifierNameIdentity`).
  - Unify `Scoping.traverseScopedExpressionChildren` & `traverseScopedDeclaration` onto one `DeclarationExpression` branch pushing `ContextualIt` on both `dependentDeclarationHead` and `dependentDeclarationBody` (so `Closure.hs` and `Inverse.hs` automatically agree on `itDepth`).
- **Eliminate post-hoc `InterpretedValue` mutators & redundant failure paths**:
  - Pass `Maybe EvaluatedDependentSum` directly when constructing `EvaluatedFunction` in `app/Evaluation/Function.hs` and pass `access` directly to `makeListDependentSumValue`/`makeStreamDependentSumValue` in `DatraTypes.hs`, deleting `attachExistentialDependentSum`, `withDependentSumReservationTarget`, and construction-time `withDependentSumAccess` mutators (and removing `withInterpretedSemantics` where superseded by direct construction).
  - Fix `attachCoalizedMapView` (`Value.hs:2017–2027`) to keep `interpretedLengthable` synchronized with `interpretedMap`, and avoid setting redundant `interpretedSpecificationTargetEvidence` when `DirectSpecification` already carries the target.
  - Replace runtime `either (const underlying) ...` on compile-time `lookupKeyFieldName`/`lookupValueFieldName` constants in `Evaluation/Expression/Lookup.hs:90–100` with static `NonEmptyStringLang` constants.
- **Codebase cleanup (delete superseded types, paths & helpers in the same PR)**:
  - `src/DatraLanguage/`: delete `IdentifierExpression.hs`, `Expression.DependentArgument`, `GenericArgument.genericArgumentOptional`, `dependentArgumentExpression`, `constructDependentArgument`, `optionalIdentifierExpression`, `requiredIdentifierExpression`, `traverseIdentifierExpressionInterpolations` (34 LoC — `traverseExpressionWith` handles `Expression` heads directly), `expressionContextualItUsage` (`Scoping.hs:228–255`), 2-case `literalIdentifierName`, `dependentDeclarationBranchSimpleIdentifier`, `dependentArgumentParts`, duplicate Cartesian `AtlasMap`/`MapSequence` branching in `identifierExpressionBranches` (37 LoC; migrate `ValInjectivityTests.hs:58` to `LiteralTemplate`), `MapSpecification given (DependentArgument _ _)` hack in `infixExpressionParts`, and duplicated `Pretty`/`AST/Source`/`CanonicalParsing` dependent-argument renderers and parsers.
  - `src/DatraTypes/`: delete `IdentifierNameRule` (`FixedIdentifierNames`/`SourceIdentifierNames`), `dependentArgumentTemplateTypeValue`, `AssignmentSpecification`, `AssignmentSemantics`, `CanonicalAssignment`, `assignIdentifierValues`, `optionalAssignment` / `optionalAssignmentValue` (`Semantics.hs`), `EvaluatedDependentDeclaration` type alias (`Value.hs`, building `EvaluatedDeclarationBinding` directly in `DatraHost.hs`), and all `AssignmentSpecification` / `AssignmentSemantics` branches in `Structural/Specification.hs`, `Arguments.hs`, `Identifier.hs`, `Overload.hs`, `Strings/Value.hs`, `ValueImage.hs`, `Access/RangeSelection.hs`, and `Ordinal.hs`. Update `FunctionArguments.hs`, `FunctionType.hs`, `StringInterpolation.hs`, and `SyntaxCapture.hs` to match `DeclarationExpression` directly.
  - `app/`: collapse `Expression.hs`'s 5 fragmented argument/assignment/declaration branches into one `DeclarationExpression` handler; delete `Evaluation/Scope.hs:evaluatedDependentDeclarationBinding` and `Evaluation/Declaration.hs:resolveInferredEitherAlias`; remove `interpretedAssignmentValues` from `Evaluation/Expression/Protected.hs`; replace `assignIdentifierValues` in `Evaluation/Declaration.hs:118` (`contextualCapture`) with `specifyValues`.

---

## Part 3 — Generics, Lean `ClosureContext`, `Inverse` & `Recursion`

### PR 3A — Generic Scoping, Hoisted `GenericNames`, `Map`-Backed Slot Tables & `^T` Existential Protection
- **Delete static-only generic name helpers & `FunctionType.hs` synthetic `representative` rewriting**:
  - Remove `domainGenericStaticNames` and `domainParameterNames` (`src/DatraLanguage/Scoping.hs`) and replace `FunctionType.prepareFunctionDomain`'s synthetic `IdentifierReference` rewriting (`FunctionType.hs:104–139`).
- **Shared hoisted generic-name helper (`GenericNames.hs`)**: Add `prepareGenericNames` evaluating each `GenericArgument`'s `genericArgumentName` once in telescope order into `BinderName`, hoisting evaluation out of per-reference AST walks. Unify `EitherType` / `MapConcatenation` domain container unwrapping across `FunctionType.hs`, `FunctionArguments.hs`, `Function.hs`, and `Closure.hs`.
- **Eliminate association-list & error-swallowing bugs in `Evaluation.Overload` (`src/DatraTypes/Evaluation/Overload.hs`, `Value.hs`)**:
  - Replace association lists (`Replacements = [(ParameterSlotIndex, Maybe InterpretedValue)]`, `genericEvidence :: [(GenericBinderIndex, [InterpretedValue])]`, `MatchedArgumentBindings` lists) with `Map ParameterSlotIndex` / `Map GenericBinderIndex`, making duplicate bindings per slot/generic index unrepresentable at the type level and eliminating repeated `lookup`/`sortOn fst`/`filter ((/= binderId) . fst)` rebuilds.
  - Stop collapsing hard evaluation failures (`UnknownIdentifier`, `InconsistentShadowing`, `AtlasMapFederationOperationUndecidable`) into `Nothing` / `OverloadNoMatch` in `matchSlotValue`.
- **Fix remaining scoping, validation & `^T` protection bugs**:
  - `src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`): Never bind ordinary parameter names inside `FunctionTypeExpression` `domain`/`codomain` (runtime only binds generics there); pass `emptyChildScope` to non-block `body` expressions in `FunctionApplication (domain -> codomain) body`.
  - `src/DatraTypes/FunctionType.hs` (`forwardGenericBoundReference`): Eliminate quadratic `null (genericBinders expr)` walk and fix `ChildScope` shadowing via hoisted `BinderName` sets.
  - `src/DatraTypes/Evaluation/FunctionArguments.hs`: Eliminate double evaluation of generic binder names/annotations and use `Evaluation.Identifier`'s shared unwrapping helper.
  - `app/Evaluation/Function/Generics.hs` & `app/Evaluation/Function.hs`:
    - Extend `CompiledOrdinarySlot` coverage across `EitherType` / `MapConcatenation` domain containers so parameters inside `EitherType` domains also receive telescope validation and `^T` protection.
    - Fix **error & undecidability swallowing**: Stop dropping errors/undecidability in `inferGenericArgument` (`Generics.hs:238`) and `isSubfederation` (`Generics.hs:245–246`), propagating `Either InterpretingError` / `Decision` cleanly and rejecting ambiguous generic bindings.

### PR 3B — Lean `ClosureContext` & Removal of `ClosureSelf` / `DefinitionReference` / `selfRecursive`
- **Delete `ClosureSelf`, `DefinitionReference`, `selfRecursive :: Bool`, unused `DependencyPath` tail, stacked `envProviderDepth` arithmetic & string contextual matching**: Remove `ClosureSelf` `_this 0` rewriting (`app/Evaluation/Closure.hs:47, 346–363`), dead/unsound `DefinitionReference` (`Closure/Resolver.hs:69`, `DatraTypes/Closure.hs`, `Closure.hs` — under subtype-based shadowing, outer `def`s can be narrowed in inner scopes and must be captured lexically), dead `selfRecursive :: Bool` (`ClosedBlockBody` in `src/DatraTypes/Evaluation/Value/Semantics.hs`), unused multi-segment `DependencyPath` tail (`Closure.hs:405–409`, `DatraTypes/Closure.hs:18`, discarded at `Closure/Resolver.hs:53`), `functionClosureParameterNames :: [String]`, `Closure.hs:399–400` `contextualRoleNames` string matching (resolving contextual roles structurally), and unify branch & provider indices onto `BranchIndex = SlotIndex BranchIndexTag` (eliminating the `Int`/`Natural` mismatch between `dependentDeclarationBranchOrdinal` and `declarationReferenceBranch` in `Scope.hs`, `Declaration.hs`, `Projection.hs`, `Inverse.hs`, and `Diagnostics`) and `ProviderDepth = SlotIndex ProviderDepthTag` (simplifying `envProviderDepth` / `EnclosingProvider` depth arithmetic now that isolated `ScopedExpression` guarantees at most one live `OpenedProviderLayer`).
- **Replace 10-field `Resolver` with concrete `ClosureContext`**: Replace the callback record (`app/Evaluation/Closure/Resolver.hs`) with a concrete `ClosureContext` holding `Scope` (and the evaluator/policy for lazy schema queries), removing eager `evaluate` calls on `CallerProvider` expressions (`Closure/Resolver.hs:92–97`).
- **Fix closure correctness & laziness bugs**:
  - **Branch schema scope**: Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (reusing cached per-branch schemas and fixing silent failure swallowing in `Closure/Resolver.hs:76–87`).
  - **Self-recursive cycle seeding**: Seed `envActive` with the owning `DeclarationOccurrence` so self-recursive declarations terminate cleanly while preserving all references (single-name, multi-branch, template, qualified `M.f`, `DeclarationBranchApplication`) as written.
  - **Non-forcing contextual provider metadata**: Keep `Maybe DeclarationGroup` separate from lazy contextual value thunks on `ContextualBinding` (`Value.hs`, `Scope/Contextual.hs`) so static provider walking never forces recursive `Fun` `this` thunks (`<<loop>>`).
  - **Live-scope degradation**: Mark `closureRequiresLiveScope = True` (`OpaqueBody`) for dynamic `Lookup`, bare/dynamic `_this`/`_it` not statically proved within local depth, and dynamic `WithExpression` / `ProviderQualifiedExpression` / compound branch captures (isolated `ScopedExpression` bodies cannot capture ambient bindings — only the `source` operand can). Keep finite static `Lookup`s self-contained when all keys resolve statically.
  - **Complete capture & shadowing handling**: Collect ambient `DeclarationBranchExpression` / `DeclarationBranchApplication` captures; resolve local template/dynamic block declarations against the block's own declaration occurrences (instead of `declarationStaticNames` in `Closure.hs:279–280`); handle `EitherType` domain parameters in `closeFunctionSignature`.

### PR 3C — Shared AST/Scope Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`
- **Shared AST & scope authorities**: Reuse `AST.stripSyntaxBoundary`, `AST.functionTypeSignature`, `AST.staticReferencePath`, `ContextualDeclaration.bareContextualPrivateRole`, `Scoping.traverseScopedBlockItems`, and `Scope.isExpressionBlockDeclarationBranch` across `Closure.hs`, `Inverse.hs`, `Recursion.hs`, and `Expression.hs`.
- **`app/Evaluation/Inverse.hs`**:
  - Delete hardcoded `contextualSurfaceName`/`contextualRoleNames` string checks (`Inverse.hs`), resolving `it`/`_it` structurally via `ContextualRole` / scope (respecting lexical shadowing and `_it` at `itDepth > 0`).
  - Respect `childScopeOpensProvider` and `BlockCapture` scoping; use `isBlockCaptureTarget` instead of hardcoded `[blockCapture, yieldCapture]`.
  - Share scoped traversal helpers instead of duplicating `Closure.hs`.
  - Expose three-valued `decideCaptureReference :: ... -> Decision ()` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures, including dynamic `Lookup`, bare `_it`, dynamic `_it k`, and unqualified branch heads) for reuse by `PR 4B`.
- **`app/Evaluation/Expression/Recursion.hs`**: Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), derive `Ord` on `DeclarationOccurrence` to track visited cycles in `Set DeclarationOccurrence` instead of `notElem`, replace manual `repeatExpressions` recursion with `concat . replicate`, check `ContextualThis` occurrence identity on `withThis`'s layer, and strip `SyntaxBoundary`.
- **`app/Evaluation/Identifier.hs`**: Resolve contextual `it` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.

---

## Part 4 — Unified `EvalM`, Lazy Memoization & Outer Pipeline Cleanup

### PR 4A — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits, `ScopeProtection` & Telescope Collapse
- **Unified `EvalM` (`app/DatraTypes/Evaluation.hs`)** replacing manual 3–10 parameter threading (`DeclarationInterpreter`, `ScopedInterpreter`, `DeclarationScopeInstaller`, `evaluate`, `identity`, `scope`, `resolving`, `owner`):
  ```haskell
  data EvalCapabilities = EvalCapabilities
    { capEvalExpression          :: Expression -> EvalM InterpretedValue
    , capInstallDeclarationScope :: Scope -> [DependentDeclaration Expression] -> EvalM Scope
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
  - Clean up `Evaluation/Scope/Protection.hs` & `ScopeProtection`: store policies in a `Set ScopeProtectionPolicy` behind an opaque `ScopeProtection` smart constructor (eliminating `sort . nub` / `normalizePolicies` deduplication), replace `activationLabels` intermediate list allocation with a direct `activationContains :: DynamicScopeLabel -> ScopeActivation -> Bool` walk, and delete the hand-rolled `Pair` functor (`Protection.hs:28–38`).
  - Decompose `Evaluation/Function.hs` & `Evaluation/Function/Generics.hs`: move `validateExistentialPackage` and `genericReservationTarget` into `Function/Generics.hs`; collapse the **3×** call-time re-evaluation of ordinary parameter annotations across `prepareWith` and `evaluatePreparedBodyWith` into a single telescope walk (calling `authorizeProtectedValue domainActivation target` before `specifyValues` while passing the protected `target` to `protectWithPoliciesOf domainActivation [target] value`); decompose `createFunctionWithEvaluatedTypes`; separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`; replace `O(n²)` duplicate checks with `Set`.
  - Local monad upgrades: `MaybeT (Either InterpretingError)` in `Inverse.hs`; `StateT` + local `BlockSlot` ADT in `Expression/Block.hs`; replace bare `Bool` in `Projection.hs`.

### PR 4B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)
- Add `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (`src/DatraTypes/Evaluation/Value.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` (consolidating `DeclarationNameEvidence.declarationPreparedBranches` so there is one per-branch cache, not two) and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `buildDeclarationScope` and `tieFrameDeclarations`, and reset cleanly in `retainPreparedWrapper`.
  - Strictly gated on `null resolving` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `null resolving`.
    - Parameterized source declarations (`not (null captures)`): memoize when `null resolving` and `decideCaptureReference ... == DecisionRefuted` (`PR 3C`).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

### PR 4C — Unified Parse/Rewrite Pipeline, Outer Monads & Cleanup
- **Single parse+rewrite pipeline (`app/Interpreting/Rewrite.hs`)**: Move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **Outer pipeline monads**: `ExceptT ModuleInputFailure IO` (`foldM`) in `ModuleInputs.hs`; `MaybeT IO` in `LibraryFiles.hs`; `ExceptT ParseFailure IO` in `Interpreting/Source.hs`; `CommonOptions`, `CliM = ReaderT CliContext IO`, and shared `writeEvaluatedValue` in `cli/Main.hs` (adding `transformers` to `exe:datra-haskell`).
- **Pure-helper relocation**: Move `liftMaybeResult`/`unconsList` out of `Expression.hs` to their owning value modules.

### Post-Part-4 Follow-Up — Positional Indexing & Rendering of `this` (`this[i]` / `yield this`)
- Resolve Open Baseline Failure #2 (`StandardLibraryTests.hs:31–33` and `ScopeTests.hs:228–236`) without reintroducing eager enumeration when constructing `this`: decide the exact `this[i]` member shape (`name : value` tuple vs. raw value, and whether `this[0][2] == "$def"` remains part of the contract), demand `DeclarationFamilyEnumeration` lazily in `accessValues` / `Evaluation.Presentation` rather than inside `dependentDeclarationFamilyValue`, and restore `do x := 7; yield this` and `this[y-x]` coverage.

---

## Regression Tests & PR Checklist

- [ ] **PR 1A — Parser, Canonical Parser & Standalone Bug Fixes**
  - `False := 0 | True := 1`, right-associative `(a) <~ (b) <~ (c)`, `0abc` canonical lexing, `specifyExpressionBlock`, distinct child identities, local-over-bundled precedence with permission errors, localized `LookupRequiresString`/`FunctionValueKind`, CLI `canonicalValueText` diagnostics & `--locale`.
- [ ] **PR 1B — Abstract Rewrite Stack (`ContainerSpec` / `SlotPublication`), `Stack/Machine.hs` Split & `WholeCaptureExtent`**
  - Domain-agnostic `Stack/Machine.hs`, `Stack/Container.hs`, `Stack/Suspend.hs`, `Stack/Speculate.hs` driven solely by `ContainerSpec` / `SlotPublication` (`SyntaxRewriting/Containers.hs`); `WholeCaptureExtent` separation resolving Baseline Failure #1; non-quadratic `Stack/Container.hs`; atomic `SelectedCandidate` & `CandidateRejectionDetails`; `StateT`-factored `CandidateM`.
- [ ] **PR 2A — Singleton-RHS Rule Flip (`a : b` vs. `a := b`)** *(provisional)*
  - `a : b` rejects singleton `b` (`a : 1`, `a : "x"`, `a : 0..0`) and accepts non-singleton `b` (`a : Nat`, `a : 0..1`); `a := b` accepts singleton `b`.
- [ ] **PR 2B — Standalone Declaration Unification (`DependentDeclaration`, Optional Identifier-Expression Heads, Regular Bidirectional `it`, `def`-Guarded Typed Blocks & Subtype Shadowing)**
  - Unified `DeclarationExpression` (`DependentDeclarationBody`: `DeclaredType | DeclaredValue | DeclaredTypedValue`) with ordinary `Expression` optional identifier heads (`$"a"`, `$"a"?`, `LiteralTemplate`, dynamic `(opt) : T`); `IdentifierExpression.hs`, `GenericArgument.genericArgumentOptional`, `expressionContextualItUsage`, `IdentifierNameRule`, `AssignmentSpecification`/`AssignmentSemantics`/`CanonicalAssignment`/`assignIdentifierValues`, `EvaluatedDependentDeclaration`, and post-hoc `EvaluatedFunction`/`EvaluatedDependentSum` mutators deleted; `BlockDeclarationModifiers` & sum-typed `DependentDeclarationBinding` enforce modifier/annotation/binding invariants at compile time; `declarationContainerSpec` plugs into `SyntaxRewriting/Containers.hs` with zero stack-engine changes.
  - Regular bidirectional `it` & `declarationContainerSpec` regressions:
    - Outer `it` isolation (`f := (Nat -> Any do yield ($"k_%(it)" : Str))`, `f := (Nat -> Any do yield ($a | $b) := (if it = $a then _it 1 else 0))`, and `_it 1` inside local block declarations `args := _it 1` / `my_it := _it 1`).
    - Inner shadowing & isolation (`$"k_%((1; 2) !? it)" : Str`, `outer : ($"inner_%(it)" : Nat)`, `$"k_%(do it := 99; yield it)" : Str`, `source := (it := 42); $"k_%(source.it)" : Str`, `_it 1` treated as ambient, not immediate `it`).
    - Two-slot container waking via `SlotPublication` (LHS syntax rule demanding RHS `it`, e.g. `$"k_%(if it = 0 then \"a\" else \"b\")" := 0` and `$"%(it.tag)" := (tag := "foo")`; RHS demanding LHS `it`/captures; outer `"it"` publication never waking a `PendingContainerSlot`; mutual rewrite-time cycle settling without leaking outer `it`).
    - Terminating & non-terminating self-reference (dead branch `$"k_%(it)" : (if true then Nat else it)`, deferred function `$"k_%(it 0)" := (Nat -> Any do yield if it = 0 then 1 else _it 1)`, mutually dependent specification `$"k_%(it)" : (if it = $"k_1" then 0..1 else 0..5)` accepting `$"k_1" := 1` / `$"k_2" := 2` and rejecting `$"k_1" := 2` / `$"k_9" := 9`, and unreferenced `let $"k_%(it)" := it` succeeding lazily; `($"a_0" : 0..1) of ($"a_%(it)" : Nat)` refuted via independence probe).
  - Block validity: `a := v`, `def a := v`, `def a : T := v`, `let def a : T := v`, `def rule a : T := v` admitted; bare `a : T`, `def a : T`, `a : T := v`, `let a : T := v`, `rule a : T := v` rejected at block admission with `OperationHasNoEffect`; `def let a : T := v` reports `InvalidDependentDeclarationModifiers`; modified declarations in expression position fail with `OperationHasNoEffect`.
  - Uniform subtype-based shadowing: inner override accepted iff `decideValueSubfederation selected originalAnnotation == DecisionProved ()` (covering `def x : Int := 1` -> `x := 2`, unannotated `def T := Int` -> `T := Nat` / `T := 5`, `def locked := 1` -> `locked := 1` vs `locked := 2`, parameterized `def $"slot_%(i : Nat)" : (0..i) := 0` -> `slot_3 := 2` vs `slot_3 := 5`, nested `def` chain transitivity, and lazy check not forcing outer `v`); non-subtypes fail with `InconsistentShadowing`.
- [ ] **PR 3A — Generic Scoping, `GenericNames`, `Map`-Backed Slot Tables & `^T` Protection**
  - Dynamic/multi-branch/template generic binders shadow outer generics without `domainGenericStaticNames`; `identifierIsPrivate` catches private members in multi-branch optional generic families; ordinary params do not shadow in `domain`/`codomain` or non-block bodies; `^T` protection holds on dynamic, nested-map, and `EitherType` parameters; `Map`-backed `Overload.hs`/`MatchedArgumentBindings` prevent duplicate slot bindings and stop swallowing hard errors in `matchSlotValue`, `inferGenericArgument`, and `isSubfederation`.
- [ ] **PR 3B — Lean `ClosureContext` & Removal of `ClosureSelf` / `DefinitionReference` / `selfRecursive`**
  - Self-recursive (direct, multi-branch, template, qualified `M.f`) and mutually recursive declarations preserve references and terminate without `_this 0` rewriting; `let name := (person : Person -> Str) (do person.name)` remains valid; `Fun` `this` and `CallerProvider` never `<<loop>>` or eagerly evaluate; ambient branch captures, local template shadowing, `EitherType` domains, and `OpaqueBody` degradation verified.
- [ ] **PR 3C — Shared Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`**
  - Capture slot `"it"` shadows contextual `it`; `_it` at `itDepth > 0`, `childScopeOpensProvider`, `BlockCapture`, and `isBlockCaptureTarget` respected; `decideCaptureReference` distinguishes capture-independent vs. dynamic `Lookup`/`_it`/unqualified heads; `lazyRecursivePrefix` handles `this`, zero-capture aliases, multi-branch heads, `Set DeclarationOccurrence` cycles, and `SyntaxBoundary`.
- [ ] **PR 4A — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits, `ScopeProtection` & Telescope Collapse**
  - All laziness/cyclic-knot invariants preserved under `EvalM`; collapsed generic telescope walk evaluates parameter annotations once per call while preserving `^T` protection (`authorizeProtectedValue` before `specifyValues`); `DatraHost`/`Module` decoupled from `Expression.hs`; `Set`-backed `ScopeProtection` and direct `activationContains`.
- [ ] **PR 4B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)**
  - Cyclic `let` chains (zero-capture and capture-independent parameterized RHS, e.g. `from`/`range`) run in linear work; cyclic errors report without `<<loop>>`; memoization disabled when `decideCaptureReference /= DecisionRefuted`.
- [ ] **PR 4C — Unified Parse/Rewrite Pipeline, Outer Monads & Final Verification**
  - Single `Interpreting/Rewrite.hs`, `ExceptT`/`MaybeT`/`CliM`, pure helpers relocated out of `Expression.hs`, final full `cabal test all -f-liquid` verification.
