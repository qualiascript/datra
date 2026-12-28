# Evaluation, Declaration, Closure, and Runtime Refactoring Plan

This document specifies the architectural guardrails, open baseline test failures, and upcoming PR-sized implementation plan across `src/`, `app/`, and `test/`:

- **Part 2 (`PR 2A.1` – `PR 2D`)**: Singleton-RHS rule flip (`a : b` rejects singleton `b`; `a := b` for singletons, `PR 2A.1`, provisional), unified `DependentDeclaration` & structural `IdentifierExpression` sum incorporating `def`-guarded typed block declarations, subtype-based shadowing consistency, and bidirectional `it` (`PR 2A.2`), generic scoping & `^T` protection (`PR 2B`), lean `ClosureContext` removing `ClosureSelf`, `DefinitionReference`, and `selfRecursive` (`PR 2C`), and shared AST/scope authorities for `Inverse` & `Recursion` (`PR 2D`).
- **Part 3 (`PR 3A` – `PR 3B`)**: Unified `EvalM` + acyclic `Declaration`/`Function`/`Scope` splits (`PR 3A`), and per-scope lazy `DeclarationEvaluationMemo` (`PR 3B`, Issue 3).
- **Part 4 (`PR 4A` – `PR 4B`)**: Parser/canonical-parser & standalone semantic/IO/diagnostic fixes (`PR 4A`), and unified parse/rewrite pipeline, `Stack/Machine.hs` split (including `WholeCaptureExtent` separation), and outer monads (`PR 4B`).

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
     - **Unified `DependentDeclaration` & block/shadowing invariants**:
       - One `DependentDeclaration` AST node (`DeclarationExpression`) with a total 3-case `DependentDeclarationBody` (`DeclaredType T | DeclaredValue v | DeclaredTypedValue T v`) and structural `IdentifierExpression` (`SimpleIdentifierHead | LiteralTemplateHead | DynamicIdentifierHead` + `identifierExpressionOptional :: Bool`) is the sole representation of `a : T`, `a := v`, `a : T := v`, and modifier-bearing declarations across expression, map, function-domain, capture-slot, and block positions.
       - **Block-expression validity (`dependentDeclarationIsValidInBlock`)**: A dependent declaration carrying a type annotation (`DeclaredType` or `DeclaredTypedValue`) is only recognized as valid inside a block expression if it carries a `DeclarationDef` (`def`) marker (alongside canonical modifier ordering `[DeclarationRule, DeclarationDef, DeclarationLet]`). Unmodified or non-`def` typed declarations (`a : T`, `a : T := v`, `let a : T := v`, `rule a : T := v`) fail block admission with `OperationHasNoEffect`. In expression position, non-empty modifier lists remain `OperationHasNoEffect`.
       - **Subtype-based shadowing consistency**: Inner scopes may only override an enclosing `def` declaration if the newly provided value subtypes the original's type annotation (`decideValueSubfederation selected originalAnnotation == DecisionProved ()`), rejecting violations with `InconsistentShadowing`. Validating an override demands only the outer `def`'s type annotation (at the matched witness for parameterized heads) without forcing its value implementation.
     - **Ban untyped `Natural`/`Int` for domain concepts and ban shape-inferred semantics**: Keep the four numeric/indexing domains strictly separated at the type level so callers can never pass an element count as a page rank, compare raw integers (`== 0`, `== 1`, `== 2`) to infer semantic meaning, perform manual `+ 1`/`- 1`/`take`/`drop` index arithmetic, double-traverse lists with `length xs == length ys`, or deep-compare ASTs with `==` just to detect change:
       1. **`SlotIndex tag`** (`DatraLanguage.SlotIndex`): all 0-based finite bounded `Int` indices, counts, depths, and levels (`ParameterSlotTag`, `GenericBinderTag` / `GenericBinderIndex`, `CaptureSlotTag`, `ContextualDepthTag`, `AtlasPageCountTag`, `FormulationLevelTag`, `BranchIndexTag`, `ProviderDepthTag`), paired with total single-pass combinators (`indexedSlots`, `listSlotAt`, `replaceSlotAt`, `zipExact`).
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
   - Never scatter singleton-name parallel types or fast paths (`SimpleIdentifier*`, `LiteralIdentifierName`, `staticDependentArgument`, `Maybe String` slot names) across modules alongside general name families. Centralize the single-literal hot path in one place: an opaque `NonEmptyLangSingle !NonEmptyDatraString` representation inside `DatraTypes.Strings.Internal.Lang` (making every `NonEmptyStringLang` algebra operation $O(1)$/$O(|s|)$ on single literals, with extensional `Eq` and private internal `Ord`) paired with one AST name evaluator (`Evaluation.Identifier.evaluateStaticIdentifierName`, short-circuiting `SimpleIdentifierHead` without invoking the expression evaluator) and `nonEmptyLangSingleLiteral` as the sole $O(1)$ single-literal projection.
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
   - Run focused `-f-liquid` tests after each PR, and one full `cabal test all -f-liquid` check at the end of `PR 4B`.

*(Separate low-priority dead-code audit: `DependentTypes.hs` (73 LoC), `MapOperators.hs` + `ExpansionOperator.hs` (186 LoC), and 6 `NumericalOperators/*.hs` modules (479 LoC) have 0 `app/` callers and are only imported by `test/DatraTypesTests.hs` — 738 LoC total; evaluate independently once algebraic law tests are reviewed.)*

---

## Open Baseline Test Failures

1. **`NaturalLiteral` `WholeCaptureExtent` rejection during `std.datra` syntax rewriting — resolved in `PR 4B` (with `Stack/Machine.hs` split)**:
   - **Symptom**: `StandardLibraryTests`, `argumentative maps`, `string templates`, and `std.datra`-parsed `shared argument-schema matrix` cases fail with `RejectedSyntaxCandidates [CandidateRejectionReport { rejectedCandidateExpected = Just (Right "NaturalLiteral"), rejectedCandidateReason = RequiredChildExhausted, ... }]`.
   - **Mechanism**: `libs/std.datra` defines `def $"%(Datra.NaturalLiteral)" := ...` (`WholeCaptureExtent`). `StringInterpolation/Matching.hs` matches it against every AST node, `SyntaxRewriting/Capture.hs` returns `CaptureRejected` for non-`IdentifierReference` nodes, and `SyntaxRewriting/Admission.hs` (`filterFallbackRejectionsAndBlocked`) only filters fallback rejections on `UnresolvedApplication` of length $\ge 2$ (while `enterSequence []` and `finalizeSequenceTree` bypass it). Single-node root expressions fail rewriting, and non-empty `rejections` forces `finalizeNodeEffects` to invoke `observeSemantic` eagerly on every non-numeral AST node.
2. **Positional indexing and rendering of `this` (`this[i]` / `yield this`) — deferred post-Part-4 follow-up**:
   - **Symptom**: `StandardLibraryTests.hs:31–33` (`do x := 7; yield this` -> `"x : 7"`, `do def x := 7; yield this[0][2]` -> `"$def"`) and `ScopeTests.hs:228–236` (`this[y-x][1]` -> `"3"`, `this[y-x][0]` -> `"\"y\""`) fail independently once `std.datra` `WholeCaptureExtent` (`PR 4B`) is unblocked.
   - **Mechanism**: `dependentDeclarationFamilyValue` (`app/Evaluation/Scope.hs`) wraps `emptyAtlasMap` so constructing `this` stays lazy, `Declaration/Projection.hs` yields raw values rather than `(name : value)` / modifier tuples, and `Evaluation.Presentation` has no presentation for `this` / declaration-family map values. Track and restore separately after `PR 4B` without sacrificing lazy `this` construction.

---

## Part 2 — Singleton-RHS Rule Flip, `DependentDeclaration` Unification, Generic Scoping, `^T` Protection, Lean `ClosureContext`, `Inverse` & `Recursion`

### PR 2A.1 — Singleton-RHS Rule Flip (`a : b` vs. `a := b`) *(Provisional)*
- Built directly on `Evaluation.Cardinality.Witness`:
  - `a : b` fails iff `b` is a singleton (`CardSingleton _`), requiring `a := b` for singleton RHS values.
  - `a := b` binds singleton values (kept as its own isolated PR before AST unification so stdlib and test updates stay easy to review).

### PR 2A.2 — Unify `DependentDeclaration` & `IdentifierExpression`, `def`-Guarded Typed Block Declarations, and Subtype-Based Shadowing Consistency
- **Unified AST (`src/DatraLanguage/IdentifierExpression.hs`, `AST.hs`, `DependentDeclaration.hs`)**:
  - Replace `newtype IdentifierExpression expression` with a structural sum carrying optionality as a typed field (moving `LiteralTemplatePart` alongside it and deleting `GenericArgument.genericArgumentOptional`):
    ```haskell
    data IdentifierHead expression
      = SimpleIdentifierHead SimpleIdentifierString
      | LiteralTemplateHead (LiteralTemplatePart expression)
      | DynamicIdentifierHead expression
      deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

    data IdentifierExpression expression = IdentifierExpression
      { identifierExpressionHead :: IdentifierHead expression
      , identifierExpressionOptional :: Bool
      }
      deriving (Eq, Ord, Show, Functor, Foldable, Traversable)
    ```
  - Make `(Nothing, Nothing)` unrepresentable by introducing a total 3-case declaration body and unifying `DependentArgument` into `DeclarationExpression (DependentDeclaration Expression)`:
    ```haskell
    data DependentDeclarationBody annotation implementation
      = DeclaredType annotation                      -- name : T
      | DeclaredValue implementation                 -- name := v
      | DeclaredTypedValue annotation implementation -- name : T := v
      deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

    data DependentDeclaration expr = DependentDeclaration
      { dependentDeclarationHead :: IdentifierExpression expr
      , dependentDeclarationModifierApplications :: [DeclarationModifier]
      , dependentDeclarationBody :: DependentDeclarationBody expr expr
      }
      deriving (Eq, Ord, Show, Functor, Foldable, Traversable)
    ```
  - Single parser (`app/Parsing.hs`), canonical parser (`app/CanonicalParsing.hs`), canonical pretty-printer (`src/DatraLanguage/Pretty.hs`), and source renderer (`src/DatraLanguage/AST/Source.hs`) for `DeclarationExpression` across `a : T`, `a := v`, `a : T := v`, and modifier-wrapped declarations. Preserve `Matching.hs` `SyntaxNode` decomposition for assignment-bearing `DeclarationExpression` so multi-line `x := do ... yield ...` rewriting stays intact.
- **`def`-guarded typed declarations in blocks (`DatraLanguage.DependentDeclaration`, `SyntaxRewriting.Admission`, `Evaluation.Expression.Block`, `Evaluation.Expression`)**:
  - Separate **AST recognition** from **block validity**:
    - `dependentDeclaration` / `dependentDeclarationCandidate` matches any `DeclarationExpression` (all 3 body shapes) so `let`/`def`/`rule` syntax rules (`Datra.DeclarationExpression`) can capture `a : T` and `a : T := v` and attach modifiers before block validation.
    - `dependentDeclarationIsValidInBlock` is the single block-admission authority: requires canonical modifier order/uniqueness (`dependentDeclarationIsValid`) **and** `not (dependentDeclarationHasTypeAnnotation decl) || dependentDeclarationIsDefinition decl`.
  - In `SyntaxRewriting.Admission.declarationEffectsForOutcome` and `Evaluation.Expression.Block.capturedBlockDeclarations`:
    - Typed declarations without `def` (`a : T`, `a : T := v`, `let a : T := v`, `rule a : T := v`) are not published and fail block admission with `OperationHasNoEffect`.
    - Typed declarations with `def` (`def a : T`, `def a : T := v`, `let def a : T := v`, `def rule a : T := v`, `let def rule a : T := v`) are admitted into the block frame (reporting `InvalidDependentDeclarationModifiers` if modifier order/uniqueness is invalid, e.g. `def let a : T := v`).
  - In expression position (`Evaluation.Expression`):
    - Any `DeclarationExpression` with non-empty `dependentDeclarationModifierApplications` fails with `OperationHasNoEffect`.
    - Unmodified `DeclarationExpression` evaluates uniformly for `a : T`, `a := v`, `a : T := v`, and optional heads (`identifierExpressionOptional == True`, enforcing `requireNonPrivateOptionalName` and forming `Either` of present and unnamed underlying).
  - In block evaluation (`Evaluation.Declaration`):
    - `DependentDeclarationImplementation` stores `SourceDependentDeclarationImplementation (DependentDeclarationBody Expression Expression)`.
    - `DeclaredValue impl` evaluates `impl`; `DeclaredType ann` evaluates `ann` (enforcing `PR 2A.1` non-singleton rule, yielding the federation value `ann`); `DeclaredTypedValue ann impl` evaluates `ann` (non-singleton) and `impl`, validating `requireValueSubfederation implVal annVal` (uniform across total values and non-total federations).
- **Subtype-based shadowing consistency (`Evaluation.Scope.Lookup`, `Evaluation.Declaration`)**:
  - Replace equality checking in `Evaluation.Scope.Lookup.resolveIdentifierAccess` (`validateProtected`) with subtype checking against each enclosing `def` declaration's type annotation (`decideValueSubfederation selected originalAnnotation == DecisionProved ()`, else `Left (InconsistentShadowing name)`).
  - Add a lazy annotation-demand path alongside value demand (`selectDeclarationShadowingContract` / `LazyMember` contract projection) so checking an inner override against an outer `def x : T := v` evaluates only `T` without forcing `v`. For parameterized `def` heads (e.g. `def $"slot_%(i : Nat)" : (0..i) := 0`), evaluate `T` in the matched witness scope (`i = 3` -> `0..3`).
  - Every enclosing `def` layer in `lexicalProtectedDeclarations` remains checked, preserving soundness across nested `def` chains (`def x : Nat := 1` -> `def x : Int := 2` -> `x := -5` fails against outer `Nat`).
  - **Open semantic choices to confirm before coding `PR 2A.2`**:
    1. Unannotated `def x := v` shadowing: uniform subtyping against implicit annotation `v` (`decideValueSubfederation selected v`) vs. exact equality (`decideValueEquality selected v`) when no explicit `: T` annotation is written.
    2. Bare typed `def x : T` (no `:= v`) direct reference: evaluates to the federation `T` itself (matching `(x : T).x == T`, zero new errors) vs. rejecting direct evaluation without an inner override.
- **Bidirectional `it` & unified runtime declaration value (`src/DatraTypes/Evaluation/Identifier.hs`, `Value.hs`, `Value/Semantics.hs`, `Overload.hs`, `FunctionArguments.hs`)**:
  - Replace `DependentArgumentTypeForm EvaluatedDependentArgumentType` with unified `DependentDeclarationValueForm EvaluatedDependentDeclarationValue` backed by a symmetric `DependentDeclarationRule`: `FixedDependentDeclaration` (independent), `NameDependentOnValue` (LHS uses `it` = RHS value), and `ValueDependentOnName` (RHS uses `it` = LHS identifier/captures; reject mutual LHS/RHS `it` cycles).
  - Represent `a : T := v` in expression/overload position via ordinary `specifyValues` (`DirectSpecification` onto `DependentDeclarationValueForm`), deleting `AssignmentSpecification` from `ValueSpecification`.
  - Unify `Scoping.traverseScopedExpressionChildren` & `traverseScopedDeclaration` onto one `DeclarationExpression` branch carrying bidirectional `ContextualIt` scoping.
- **Codebase cleanup (delete superseded types, paths & helpers in the same PR)**:
  - `src/DatraLanguage/`: delete `Expression.DependentArgument`, `GenericArgument.genericArgumentOptional`, `dependentArgumentExpression`, `constructDependentArgument`, `optionalIdentifierExpression`, `requiredIdentifierExpression`, `traverseIdentifierExpressionInterpolations` (34 LoC), 2-case `literalIdentifierName`, `dependentDeclarationBranchSimpleIdentifier`, `dependentArgumentParts`, duplicate Cartesian `AtlasMap`/`MapSequence` branching in `identifierExpressionBranches` (37 LoC; migrate `ValInjectivityTests.hs:58` to `LiteralTemplateHead`), `MapSpecification given (DependentArgument _ _)` hack in `infixExpressionParts`, and duplicated `Pretty`/`AST/Source`/`CanonicalParsing` dependent-argument renderers and parsers.
  - `src/DatraTypes/`: delete `AssignmentSpecification`, `AssignmentSemantics`, `CanonicalAssignment`, `assignIdentifierValues`, `optionalAssignment` / `optionalAssignmentValue` (`Semantics.hs`), `EvaluatedDependentDeclaration` type alias (`Value.hs`, building `DependentDeclarationBinding` directly in `DatraHost.hs`), and all `AssignmentSpecification` / `AssignmentSemantics` branches in `Structural/Specification.hs`, `Arguments.hs`, `Identifier.hs`, `Overload.hs`, `Strings/Value.hs`, `ValueImage.hs`, `Access/RangeSelection.hs`, and `Ordinal.hs`. Update `FunctionArguments.hs`, `FunctionType.hs`, `StringInterpolation.hs`, and `SyntaxCapture.hs` to match `DeclarationExpression` directly.
  - `app/`: collapse `Expression.hs`'s 5 fragmented argument/assignment/declaration branches into one `DeclarationExpression` handler; delete `Stack/Container.hs`'s duplicate `MapSpecification` declaration branch; delete `Evaluation/Scope.hs:evaluatedDependentDeclarationBinding`; replace `assignIdentifierValues` in `Evaluation/Declaration.hs:118` (`contextualCapture`) with `specifyValues`.

### PR 2B — Generic Scoping, Hoisted `GenericNames` & `^T` Existential Protection
- **Delete static-only generic name helpers & `FunctionType.hs` synthetic `representative` rewriting**:
  - Remove `domainGenericStaticNames` and `domainParameterNames` (`src/DatraLanguage/Scoping.hs`) and replace `FunctionType.prepareFunctionDomain`'s synthetic `IdentifierReference` rewriting (`FunctionType.hs:104–139`).
- **Shared hoisted generic-name helper (`GenericNames.hs`)**: Add `prepareGenericNames` evaluating each `GenericArgument`'s `genericArgumentName` once in telescope order into `BinderName`, hoisting evaluation out of per-reference AST walks. Unify `EitherType` / `MapConcatenation` domain container unwrapping across `FunctionType.hs`, `FunctionArguments.hs`, `Function.hs`, and `Closure.hs`.
- **Fix remaining scoping, validation & `^T` protection bugs**:
  - `src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`): Never bind ordinary parameter names inside `FunctionTypeExpression` `domain`/`codomain` (runtime only binds generics there); pass `emptyChildScope` to non-block `body` expressions in `FunctionApplication (domain -> codomain) body`.
  - `src/DatraTypes/FunctionType.hs` (`forwardGenericBoundReference`): Eliminate quadratic `null (genericBinders expr)` walk and fix `ChildScope` shadowing via hoisted `BinderName` sets.
  - `src/DatraTypes/Evaluation/FunctionArguments.hs`: Eliminate double evaluation of generic binder names/annotations and use `Evaluation.Identifier`'s shared unwrapping helper.
  - `app/Evaluation/Function/Generics.hs` & `app/Evaluation/Function.hs`:
    - Extend `CompiledOrdinarySlot` coverage across `EitherType` / `MapConcatenation` domain containers so parameters inside `EitherType` domains also receive telescope validation and `^T` protection.
    - Fix **error & undecidability swallowing**: Stop dropping errors/undecidability in `inferGenericArgument` (`Generics.hs:238`) and `isSubfederation` (`Generics.hs:245–246`), propagating `Either InterpretingError` / `Decision` cleanly and rejecting ambiguous generic bindings.

### PR 2C — Lean `ClosureContext` & Removal of `ClosureSelf` / `DefinitionReference` / `selfRecursive`
- **Delete `ClosureSelf`, `DefinitionReference`, `selfRecursive :: Bool`, unused `DependencyPath` tail, stacked `envProviderDepth` arithmetic & string contextual matching**: Remove `ClosureSelf` `_this 0` rewriting (`app/Evaluation/Closure.hs:47, 346–363`), dead/unsound `DefinitionReference` (`Closure/Resolver.hs:69`, `DatraTypes/Closure.hs`, `Closure.hs` — under subtype-based shadowing, outer `def`s can be narrowed in inner scopes and must be captured lexically), dead `selfRecursive :: Bool` (`ClosedBlockBody` in `src/DatraTypes/Evaluation/Value/Semantics.hs`), unused multi-segment `DependencyPath` tail (`Closure.hs:405–409`, `DatraTypes/Closure.hs:18`, discarded at `Closure/Resolver.hs:53`), `functionClosureParameterNames :: [String]`, `Closure.hs:399–400` `contextualRoleNames` string matching (resolving contextual roles structurally), and unify branch & provider indices onto `BranchIndex = SlotIndex BranchIndexTag` (eliminating the `Int`/`Natural` mismatch between `dependentDeclarationBranchOrdinal` and `declarationReferenceBranch` in `Scope.hs`, `Declaration.hs`, `Projection.hs`, `Inverse.hs`, and `Diagnostics`) and `ProviderDepth = SlotIndex ProviderDepthTag` (simplifying `envProviderDepth` / `EnclosingProvider` depth arithmetic now that isolated `ScopedExpression` guarantees at most one live `OpenedProviderLayer`).
- **Replace 10-field `Resolver` with concrete `ClosureContext`**: Replace the callback record (`app/Evaluation/Closure/Resolver.hs`) with a concrete `ClosureContext` holding `Scope` (and the evaluator/policy for lazy schema queries), removing eager `evaluate` calls on `CallerProvider` expressions (`Closure/Resolver.hs:92–97`).
- **Fix closure correctness & laziness bugs**:
  - **Branch schema scope**: Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (reusing cached per-branch schemas and fixing silent failure swallowing in `Closure/Resolver.hs:76–87`).
  - **Self-recursive cycle seeding**: Seed `envActive` with the owning `DeclarationOccurrence` so self-recursive declarations terminate cleanly while preserving all references (single-name, multi-branch, template, qualified `M.f`, `DeclarationBranchApplication`) as written.
  - **Non-forcing contextual provider metadata**: Keep `Maybe DeclarationGroup` separate from lazy contextual value thunks on `ContextualBinding` (`Value.hs`, `Scope/Contextual.hs`) so static provider walking never forces recursive `Fun` `this` thunks (`<<loop>>`).
  - **Live-scope degradation**: Mark `closureRequiresLiveScope = True` (`OpaqueBody`) for dynamic `Lookup`, bare/dynamic `_this`/`_it` not statically proved within local depth, and dynamic `WithExpression` / `ProviderQualifiedExpression` / compound branch captures (isolated `ScopedExpression` bodies cannot capture ambient bindings — only the `source` operand can). Keep finite static `Lookup`s self-contained when all keys resolve statically.
  - **Complete capture & shadowing handling**: Collect ambient `DeclarationBranchExpression` / `DeclarationBranchApplication` captures; resolve local template/dynamic block declarations against the block's own declaration occurrences (instead of `declarationStaticNames` in `Closure.hs:279–280`); handle `EitherType` domain parameters in `closeFunctionSignature`.

### PR 2D — Shared AST/Scope Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`
- **Shared AST & scope authorities**: Reuse `AST.stripSyntaxBoundary`, `AST.functionTypeSignature`, `AST.staticReferencePath`, `ContextualDeclaration.bareContextualPrivateRole`, `Scoping.traverseScopedBlockItems`, and `Scope.isExpressionBlockDeclarationBranch` across `Closure.hs`, `Inverse.hs`, `Recursion.hs`, and `Expression.hs`.
- **`app/Evaluation/Inverse.hs`**:
  - Delete hardcoded `contextualSurfaceName`/`contextualRoleNames` string checks (`Inverse.hs`), resolving `it`/`_it` structurally via `ContextualRole` / scope (respecting lexical shadowing and `_it` at `itDepth > 0`).
  - Respect `childScopeOpensProvider` and `BlockCapture` scoping; use `isBlockCaptureTarget` instead of hardcoded `[blockCapture, yieldCapture]`.
  - Share scoped traversal helpers instead of duplicating `Closure.hs`.
  - Expose three-valued `decideCaptureReference :: ... -> Decision ()` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures, including dynamic `Lookup`, bare `_it`, dynamic `_it k`, and unqualified branch heads) for reuse by `PR 3B`.
- **`app/Evaluation/Expression/Recursion.hs`**: Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), check `ContextualThis` occurrence identity on `withThis`'s layer, and strip `SyntaxBoundary`.
- **`app/Evaluation/Identifier.hs`**: Resolve contextual `it` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.

---

## Part 3 — Unified `EvalM`, Acyclic Splits & Lazy Memoization (Issue 3)

### PR 3A — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits & Telescope Collapse
- **Unified `EvalM` (`app/DatraTypes/Evaluation.hs`)** replacing manual 3–10 parameter threading (`DeclarationInterpreter`, `ScopedInterpreter`, `DeclarationScopeInstaller`, `evaluate`, `identity`, `scope`, `resolving`, `owner`):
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
  - Clean up inconsistent `DependentDeclarationImplementation` predicates in `app/Evaluation/Scope.hs`.
  - Decompose `Evaluation/Function.hs` & `Evaluation/Function/Generics.hs`: move `validateExistentialPackage` and `genericReservationTarget` into `Function/Generics.hs`; collapse the **3×** call-time re-evaluation of ordinary parameter annotations across `prepareWith` and `evaluatePreparedBodyWith` into a single telescope walk (calling `authorizeProtectedValue domainActivation target` before `specifyValues` while passing the protected `target` to `protectWithPoliciesOf domainActivation [target] value`); decompose `createFunctionWithEvaluatedTypes`; separate `attachBodyToSignature` from overloaded call dispatch in `applyFunction`; replace `O(n²)` duplicate checks with `Set`.
  - Local monad upgrades: `MaybeT (Either InterpretingError)` in `Inverse.hs`; `StateT` + local `BlockSlot` ADT in `Expression/Block.hs`; replace bare `Bool` in `Projection.hs`.

### PR 3B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)
- Add `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (`src/DatraTypes/Evaluation/Value.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` (consolidating `DeclarationNameEvidence.declarationPreparedBranches` so there is one per-branch cache, not two) and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `buildDeclarationScope` and `tieFrameDeclarations`, and reset cleanly in `retainPreparedWrapper`.
  - Strictly gated on `null resolving` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `null resolving`.
    - Parameterized source declarations (`not (null captures)`): memoize when `null resolving` and `decideCaptureReference ... == DecisionRefuted` (`PR 2D`).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

---

## Part 4 — Parser Bug Fixes, Pipeline Unification, `Stack/Machine.hs` Split & Outer Monads

### PR 4A — Parser, Canonical Parser & Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:424–434`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Reverse-specification parsing (`app/Parsing.hs:351–371`)**: Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse`.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:84–90`)**: Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so `0abc` is not split into `0` + `abc`.
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs`)**: Return `Right source` instead of `Right target` in `specifyExpressionBlock` (sharing `specifyByDecision` with `DeclarationExpression.hs`).
5. **Distinct child evaluation identities (`app/Evaluation/Expression.hs`, `Syntax.hs`, `Inverse.hs`, `Function/Generics.hs`, `With.hs`)**: Add a shared `childIdentities :: EvaluationIdentity -> [a] -> [(EvaluationIdentity, a)]` allocator (eliminating manual `fromIntegral (length ...)` child-ID arithmetic) and fix reused child-identity `0` sites (`interpretProtectedValues`/`interpretProtectedAtlasMap` indexed traversal, `MapAccess` lazy prefix, `withReferencedDeclarationBranch`, `Syntax.hs:80`, `Inverse.hs:96`).
6. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs`, `app/ModuleInputs.hs`, `app/cli/Main.hs`)**: Replace lazy `readFile` inside `try` (`LibraryFiles.hs:28`, `cli/Main.hs:378`) with `System.IO.readFile'`; in `resolveModuleInput` (`ModuleInputs.hs:75–84`), check `resolveFileModule` before `bundledLibrary`, falling back only when the local path does not exist (preserving permission errors and missing-local-path diagnostics).
7. **CLI diagnostics & locale (`app/cli/Main.hs`)**: Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` instead of `show`; wire `localeOption` into `GenerateAst`.
8. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**: Translate Romanian `valueKind FunctionValueKind = "funcție"`; render `LookupRequiresString` via `valueKind kind` in both English and Romanian.

### PR 4B — Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split, Outer Monads & Cleanup
- **Single parse+rewrite pipeline (`app/Interpreting/Rewrite.hs`)**: Move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **`SyntaxRewriting/Stack/Machine.hs` & `Stack/Container.hs` cleanup**: Split `Stack/Machine.hs` (885 LoC) into candidate search vs. container engine; separate lexical `WholeCaptureExtent` non-match from committed `ProperCaptureExtent` rejection across `Capture.hs`, `Candidates.hs`, `Stack/Machine.hs`, and `Admission.hs` (resolving Baseline Failure #1); remove the `UnadmittedSequenceDeclarations` side-channel, `askMode` hooks (4 sites), and `reverse frames`; eliminate quadratic `tieContainerSlots` / `buildCursors` in `Stack/Container.hs:154–256`; separate fallback rejection policy from declaration admission in `SyntaxRewriting/Admission.hs`.
- **Outer pipeline monads**: `ExceptT ModuleInputFailure IO` (`foldM`) in `ModuleInputs.hs`; `MaybeT IO` in `LibraryFiles.hs`; `ExceptT ParseFailure IO` in `Interpreting/Source.hs`; `CommonOptions`, `CliM = ReaderT CliContext IO`, and shared `writeEvaluatedValue` in `cli/Main.hs` (adding `transformers` to `exe:datra-haskell`).
- **Pure-helper relocation**: Move `liftMaybeResult`/`unconsList` out of `Expression.hs` to their owning value modules.

### Post-Part-4 Follow-Up — Positional Indexing & Rendering of `this` (`this[i]` / `yield this`)
- Resolve Open Baseline Failure #2 (`StandardLibraryTests.hs:31–33` and `ScopeTests.hs:228–236`) without reintroducing eager enumeration when constructing `this`: decide the exact `this[i]` member shape (`name : value` tuple vs. raw value, and whether `this[0][2] == "$def"` remains part of the contract), demand `DeclarationFamilyEnumeration` lazily in `accessValues` / `Evaluation.Presentation` rather than inside `dependentDeclarationFamilyValue`, and restore `do x := 7; yield this` and `this[y-x]` coverage.

---

## Regression Tests & PR Checklist

- [ ] **PR 2A.1 — Singleton-RHS Rule Flip (`a : b` vs. `a := b`)** *(provisional)*
  - `a : b` rejects singleton `b` (`a : 1`, `a : "x"`, `a : 0..0`) and accepts non-singleton `b` (`a : Nat`, `a : 0..1`); `a := b` accepts singleton `b`.
- [ ] **PR 2A.2 — Unified `DependentDeclaration` & `IdentifierExpression`, `def`-Guarded Typed Block Declarations, and Subtype-Based Shadowing**
  - Unified `DeclarationExpression` (`DependentDeclarationBody`: `DeclaredType | DeclaredValue | DeclaredTypedValue`) and structural `IdentifierExpression` sum (`SimpleIdentifierHead | LiteralTemplateHead | DynamicIdentifierHead` + `identifierExpressionOptional`); `AssignmentSpecification`/`AssignmentSemantics`/`CanonicalAssignment`/`assignIdentifierValues` deleted; bidirectional `it` verified on LHS and RHS (rejecting mutual cycles).
  - Block validity: `def a : T`, `def a : T := v`, `let def a : T := v`, `def rule a : T := v` admitted; bare `a : T`, `a : T := v`, `let a : T := v`, `rule a : T := v` rejected with `OperationHasNoEffect`; `def let a : T := v` reports `InvalidDependentDeclarationModifiers`; modified declarations in expression position fail with `OperationHasNoEffect`.
  - Subtype-based shadowing: inner override accepted iff `decideValueSubfederation selected originalAnnotation == DecisionProved ()` (covering `def x : Int := 1` -> `x := 2`, `def x : Int` -> `x := 2` / `def x : Nat`, parameterized `def $"slot_%(i : Nat)" : (0..i) := 0` -> `slot_3 := 2` vs `slot_3 := 5`, nested `def` chain transitivity, and lazy check not forcing outer `v`); non-subtypes fail with `InconsistentShadowing`.
- [ ] **PR 2B — Generic Scoping, `GenericNames` & `^T` Protection**
  - Dynamic/multi-branch/template generic binders shadow outer generics without `domainGenericStaticNames`; `identifierIsPrivate` catches private members in multi-branch optional generic families; ordinary params do not shadow in `domain`/`codomain` or non-block bodies; `^T` protection holds on dynamic, nested-map, and `EitherType` parameters; `inferGenericArgument` and `isSubfederation` propagate errors and `DecisionUndecidable`.
- [ ] **PR 2C — Lean `ClosureContext` & Removal of `ClosureSelf` / `DefinitionReference` / `selfRecursive`**
  - Self-recursive (direct, multi-branch, template, qualified `M.f`) and mutually recursive declarations preserve references and terminate without `_this 0` rewriting; `let name := (person : Person -> Str) (do person.name)` remains valid; `Fun` `this` and `CallerProvider` never `<<loop>>` or eagerly evaluate; ambient branch captures, local template shadowing, `EitherType` domains, and `OpaqueBody` degradation verified.
- [ ] **PR 2D — Shared Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`**
  - Capture slot `"it"` shadows contextual `it`; `_it` at `itDepth > 0`, `childScopeOpensProvider`, `BlockCapture`, and `isBlockCaptureTarget` respected; `decideCaptureReference` distinguishes capture-independent vs. dynamic `Lookup`/`_it`/unqualified heads; `lazyRecursivePrefix` handles `this`, zero-capture aliases, multi-branch heads, and `SyntaxBoundary`.
- [ ] **PR 3A — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits & Telescope Collapse**
  - All laziness/cyclic-knot invariants preserved under `EvalM`; collapsed generic telescope walk evaluates parameter annotations once per call while preserving `^T` protection (`authorizeProtectedValue` before `specifyValues`); `DatraHost`/`Module` decoupled from `Expression.hs`.
- [ ] **PR 3B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)**
  - Cyclic `let` chains (zero-capture and capture-independent parameterized RHS, e.g. `from`/`range`) run in linear work; cyclic errors report without `<<loop>>`; memoization disabled when `decideCaptureReference /= DecisionRefuted`.
- [ ] **PR 4A — Parser, Canonical Parser & Standalone Bug Fixes**
  - `False := 0 | True := 1`, right-associative `(a) <~ (b) <~ (c)`, `0abc` canonical lexing, `specifyExpressionBlock`, distinct child identities, local-over-bundled precedence with permission errors, localized `LookupRequiresString`/`FunctionValueKind`, CLI `canonicalValueText` diagnostics & `--locale`.
- [ ] **PR 4B — Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split & Outer Monads**
  - Single `Interpreting/Rewrite.hs`, split `Stack/Machine.hs` + `WholeCaptureExtent` separation + non-quadratic `Stack/Container.hs`, `ExceptT`/`MaybeT`/`CliM`, final full `cabal test all -f-liquid` verification.
