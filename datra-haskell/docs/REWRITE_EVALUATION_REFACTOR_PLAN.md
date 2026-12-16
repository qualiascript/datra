# Evaluation, String Algebra, Declaration Unification, Closure, and Runtime Refactoring Plan

This document specifies the architectural guardrails, separation boundaries, baseline known test failures, and PR-sized implementation plan across `src/`, `app/`, and `test/`:

- **Phase 1A (`PR 1A.1` – `PR 1A.3`)**: Sealed `DatraTypes.Strings` architecture & assertive string-subsystem refactor — Cabal-hidden immutable/indivisible `DatraByte`/`NonEmptyDatraString` (with `"" == ()` by representation), dead/orphaned module + `Eval.hs`/`TemplateForm`/`CharacterDependentSum`/`NaturalLiteralDependentSum` removal, parameterized `DependentSumSemantics` & string subfederation/disjointness/collection soundness fixes, typed `StringTemplate` AST, unified `StringLang` + `CardinalityWitness` + `StringCodec` + `CompiledStringTemplate` authorities, host-hook/presentation/identifier/escape/parsing alignment, and `datra-types-test` compile fix (~1,800–1,990 net production LoC removed).
- **Phase 1B (`PR 1B`)**: Per-branch lazy `DeclarationNameEvidence`, structural AST phrase matching (deleting `SyntaxRegion.hs` & `Matching.hs` string unparsing), stale-knot fixes, `WholeCaptureExtent` lexical-skip vs. committed-rejection separation, and canonical/block policy (clearing all remaining baseline test failures before declaration unification).
- **Phase 1C–1E (`PR 1C` – `PR 1E`)** *(provisional, up for revision)*: Singleton-RHS rule flip (`a : b` fails iff `b` is singleton; `a := b` for singletons), unifying `DependentArgument` into `DependentDeclaration` (bidirectional `it` + eliminating all singleton-name assumptions), and uniform `StringLang`-keyed `NamedMapView`.
- **Phase 2 (`PR 2A` – `PR 2C`)**: Generic scoping & `^T` protection, lean `ClosureContext` (removing `ClosureSelf` and `selfRecursive`), `Inverse`, and `Recursion`.
- **Phase 3 (`PR 3A` – `PR 3B`)**: Unified `EvalM` + acyclic `Declaration`/`Function`/`Scope` splits, and per-scope lazy memoization (Issue 3).
- **Phase 4 (`PR 4A` – `PR 4B`)**: Parser/canonical-parser/escape-syntax & standalone semantic/IO/diagnostic fixes, unified parse/rewrite pipeline, `Stack/Machine.hs` split, and outer monads.

---

## Design Guardrails & Separation of Concerns

Every PR must preserve the following invariants and boundaries:

1. **One sub-phase = one focused PR (with hard stop-checks)**:
   - Complete and verify each PR independently before starting the next. Never combine unrelated refactors across PRs.
   - Refactoring/cleanup PRs must stay small and net-neutral or shrinking in production code (explicitly justify any >400 net production LoC increase).
   - Confirm at least one live production consumer before adding any type, field, or callback record.
   - **Replace, do not layer**: When introducing a unified abstraction in `src/DatraTypes/`, delete the ad hoc implementations and stale parallel representations it replaces in the same PR so old and new paths cannot coexist or diverge.
2. **No static self-recursion analyzer or unagreed diagnostic errors**:
   - Do not retain `selfRecursive :: Bool` on `ClosedBlockFunctionSource` or add a `SelfRecursion` classification / `UndecidableSelfRecursion` diagnostic. Once `ClosureSelf` `_this 0` rewriting is removed, self-recursive and mutually recursive declarations are tracked uniformly by `DeclarationOccurrence`.
   - Never add a new `InterpretingError` or `FunctionFailure` constructor without explicit user sign-off.
   - Valid Datra constructs involving dynamic member access, `Lookup`, `_this`/`_it`, or opened providers (such as `let name := (person : Person -> Str) (do person.name)`) must never be rejected by static closure analysis; unresolved dynamic dependencies degrade cleanly to `UnresolvedFunctionSource`.
3. **Strict laziness across closure & static analysis**:
   - Never invoke `evaluate` or force lazy `ContextualLevel` value thunks during closure collection or static provider walking (preventing `<<loop>>` on self-referential `Fun` `this` and preventing dead-branch evaluation failures).
   - Keep `ScopedExpression` provider metadata (`Maybe DeclarationGroup`) separate from the lazy evaluated value thunk on `ContextualLevel`.
4. **Single authority & acyclic module ownership**:
   - All string-language, cardinality-witness, interpolation-codec, ASCII-byte (`0..255`), reserved/builtin-name, identifier-unwrapping, canonical-presentation, and named-map-view rules belong in `src/DatraLanguage/` or `src/DatraTypes/`. Do not build parallel string-domain or split-matching engines in `app/`; reuse the core authorities and polymorphic `StringInterpolation.Exact` (preserving literal-guided `captureSplits` boundaries).
   - Never introduce singleton-name parallel fast paths (`SimpleIdentifier*`, `LiteralIdentifierName`, `staticDependentArgument`, `Maybe String` slot names) alongside general name families; represent singleton names as the `LangLiteral` / 1-element case of the general `StringLang` / `DependentDeclaration` machinery.
   - Retain concrete single-string types **only** for genuinely concrete already-selected runtime artifacts (`NamedMember`, `DeclarationPresentation SimpleIdentifierString`, and fixed contextual role names in `ContextualDeclaration.hs`).
   - Do not introduce single-implementation callback records (such as a multi-field `Resolver` dictionary) when a concrete context holding `Scope` suffices.
   - Do not import cross-domain utilities across sibling evaluation domains (e.g., `Evaluation/Function/Generics.hs` must not import from `Evaluation/Declaration/Admission.hs`; `DatraHost`/`Module` must not depend on `Expression.hs`).
5. **Boundaries not to blur**:
   - **AST syntax matching vs. evaluated string/name matching**: Keep `StringInterpolation.hs` / `Matching.hs` / `SyntaxRegion.hs` (layout, whitespace gaps, `OptionalType` omission) strictly separate from `StringLang` / `StringCodec`. Share only polymorphic `StringInterpolation/Exact.hs`.
   - **Three distinct value projections**: Keep **source presentation** (`Presentation.hs`: `"\"a\""`, `"$up"`, `DeclarationPresentation`), **interpolation/name text** (`StringCodec`: purely semantic `"a"`, `"up"`, `"5"` — never consulting `DeclarationPresentation`), and **semantic identity** (`Value/Semantics.hs`: `CanonicalAsciiString "a"`, `CanonicalIdentifierExpression (SimpleIdentifierString "up")`) strictly separate; never silently fall back across them.
   - **Name membership (`StringLang`) vs. ordinal enumeration (`OrdinalIndexedFamily`) vs. unevaluated admission skeletons (`Admission.skeletonImage`)**: Preserve O(1) lazy refutation without forcing capture schemas and keep open/transfinite families working without ordinal indexing.
   - **Lexical whole-capture non-match vs. committed syntax rejection**: Keep `WholeCaptureExtent` non-matches separate from `ProperCaptureExtent` committed candidate rejections, and keep fallback rejection policy separate from declaration admission.
6. **Retained for future hookup**:
   - `WithExpression` (`src/DatraTypes/WithExpression.hs`, `evaluateWithExpression*`, `StrictImport`, `AmbiguousStrictImport`) stays intact for `with_body`.
   - Canonical-only AST constructors (`Conditional`, `Fun`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`) remain until `DatraHost` rule hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`) are migrated.
7. **Test rigor & verification**:
   - Pair every static-refutation or negative/exclusion test with a non-vacuous positive control proving the active branch triggers.
   - Exercise ordinary declarations independently of `std.datra`, covering optional names (`a? : T`), optional values (`T?`), non-singleton/template names (`($"a" | $"b") : T`, `$"a_{Nat}" : T`), specification (`~>`/`<~`), and subfederation (`of`).
   - Run focused `-f-liquid` tests after each PR, and one full `cabal test all -f-liquid` check at the end of `PR 4B`.

---

## Baseline Known Test Failures (Owned by PR 1A.1, PR 1A.3 & PR 1B)

These test failures exist on the base branch and are resolved before Phase 1C begins:

1. **`datra-types-test` compile failure (`OwnedAtlasInsertion`) — owned by `PR 1A.1`**:
   - **Symptom**: Compile error at `test/DatraTypesTests.hs:1578–1594`.
   - **Mechanism**: Test passes a 2-arg lambda `(\targetCell component -> ...)` to `withAtlasMorphismImage`, which expects a 1-arg `OwnedAtlasInsertion` packet (`ownedInsertionTarget` / `ownedInsertionMapping`).
2. **`AST.stringType` (`Str`) and `AST.booleanType` (`Bool`) evaluated in bare `rootScope` — owned by `PR 1A.3` & `PR 1B`**:
   - **Symptom**: `Str type` (`test/DatraInterpretingTests.hs:807`) fails with `UnknownIdentifier "Str"` (with additional bare-`rootScope` `AST.stringType` sites at lines 815, 1683, 1735, 1742, 1791, 1799, 2705); `Boolean type` (`testBooleansAndEither` at line 2617) fails with `TemporaryCanonicalPresentationUnavailable EitherValueKind`.
   - **Mechanism**: `AST.stringType` (`IdentifierReference "Str"` in `AST/Syntax.hs:83`) is evaluated in empty `rootScope` without loading `libs/std.datra` or binding `Str`, and `BooleanType` evaluates to `makeBooleanType` (`EitherForm` without `ValuePresentation`) rather than `std.datra`'s `Bool`.
3. **`NaturalLiteral` `WholeCaptureExtent` rejection during `std.datra` syntax rewriting — owned by `PR 1B`**:
   - **Symptom**: `StandardLibraryTests`, `argumentative maps`, `string templates`, and `std.datra`-parsed `shared argument-schema matrix` cases fail with `RejectedSyntaxCandidates [CandidateRejectionReport { rejectedCandidateExpected = Just (Right "NaturalLiteral"), rejectedCandidateReason = RequiredChildExhausted, ... }]`.
   - **Mechanism**: `libs/std.datra` defines `def $"%(Datra.NaturalLiteral)" := ...` (`WholeCaptureExtent`). `StringInterpolation/Matching.hs` matches it against every AST node, `SyntaxRewriting/Capture.hs` returns `CaptureRejected` for non-`IdentifierReference` nodes, and `SyntaxRewriting/Admission.hs` (`filterFallbackRejectionsAndBlocked`) only filters fallback rejections on `UnresolvedApplication` of length $\ge 2$ (while `enterSequence []` and `finalizeSequenceTree` bypass it). Single-node root expressions fail rewriting, and non-empty `rejections` forces `finalizeNodeEffects` to invoke `observeSemantic` eagerly on every non-numeral AST node.
4. **Eager canonical value evidence across non-`rule` declarations — owned by `PR 1B`**:
   - **Symptom**:
     - `testDeclarationNameImage`: `Left (UnknownIdentifier "missing_schema")`
     - `testCallableBranchSyntax`: `Left AmbiguousStringTemplate`
     - `testDeclarationWitnessOrder` (`open numeric images use the same invocation`): `Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable ...))`
     - `modulePreparationTests` (`ordered module inputs retain their imported provider`): `expected Right "\"retained\""`, got `Right "member"`
   - **Mechanism**: `Evaluation.Scope.scopedDependentDeclarationIsCanonicalValue` returns `True` for every non-`rule` source/evaluated value declaration (not only `val`-marked declarations). `attachCanonicalWitness` demands `prepareDeclarationCanonicalEvidence`: `declarationPreparedBranches` eagerly traverses all branches (`traverse preparedNameBranch branches`), forcing unrelated `missing_schema`/`Expr` branches; non-`rule` open-domain numeric expressions (`10 * _first + second` on `[2..] × [8..]`) hit `ValueImageUndecided`; and `member := First.member` (`test/fixtures/modules/retained_second.datra`) wraps `"retained"` with canonical presentation `"member"`.
5. **Detached `makeExpressionBlockValue` isolation in `modulePreparationTests` — owned by `PR 1B`**:
   - **Symptom**: `modulePreparationTests` (`test/Datra/Interpreter/ScopeTests.hs`) using `outerBlock` fail with `UnknownIdentifier "module_exports"`.
   - **Mechanism**: `outerBlock = makeExpressionBlockValue (makeExpressionBlock [] [] (ref "module_exports"))` has `evaluatedExpressionBlockOrigin = Nothing` and empty captures `[]`, while `module_exports` lives in the ambient `moduleScope`. `prepareModule` -> `executeExpressionInScopeAt` -> `resolveExpressionBlock` -> `replayClosedBlockScope` runs `isolateContextualScope` whenever origin is `Nothing`, stripping all non-contextual layers from `moduleScope`.

---

## Phase 1A — Sealed `DatraTypes.Strings` Architecture & Complete String Refactor (`src/DatraLanguage/`, `src/DatraTypes/`, `app/`)

Phase 1A replaces all scattered string, character, template, and string-federation code across `src/DatraTypes/` and `app/` with a **single, Cabal-encapsulated `DatraTypes.Strings` subsystem**. Strings are immutable, validated by construction, and indivisible at runtime except through `DatraTypes.Strings` itself — turning escape hatches (raw `String`/`Char`/`ord`/`chr` access, unvalidated construction, ad hoc slicing/splitting, and presentation leakage) into compile-time errors.

### Sealed Functional Architecture & Ownership Model (`DatraTypes.Strings`)

#### Module Tree & Cabal Visibility Boundary
All internal representations live in Cabal `other-modules` (invisible to `app/` and `test/`). Only the facade `DatraTypes.Strings` is exposed (and re-exported by `DatraTypes.hs`):

```text
src/DatraTypes/
  Strings.hs                      -- [EXPOSED FACADE] Opaque types, smart constructors, total query/combinator
                                  -- APIs, and explicit named boundary projections (never raw constructors).
  Strings/
    Internal/
      Byte.hs                     -- [other-modules] DatraByte (newtype Word8), CharSet (256-bit 4xWord64 bitset).
      Text.hs                     -- [other-modules] NonEmptyDatraString (opaque immutable ShortByteString, len >= 1),
                                  -- DatraString (Empty | NonEmpty NonEmptyDatraString).
                                  -- SOLE module permitted to slice, index, split, or concatenate runtime strings.
      Lang.hs                     -- [other-modules] StringLang regular algebra + Brzozowski derivative engine
                                  -- (minterms, fuel-guarded membership/subset/overlap/cardinality/privacy/unambiguous-concat).
      Template.hs                 -- [other-modules] CompiledStringTemplate (opaque), compileStringTemplate catamorphism,
                                  -- exact match/decode, lazy skeleton federation, injectivity & ordinal family.
      Codec.hs                    -- [other-modules] Bidirectional StringCodec (semantic-only; NEVER imports Presentation.hs).
    Value.hs                      -- [other-modules] Bridges Strings.Internal.* <-> InterpretedValue:
                                  -- charTypeValue, naturalLiteralTypeValue, parseNaturalFunctionBody, stringValue,
                                  -- tryConcatStringValues, accessStringValue, stringFederationOf,
                                  -- compileExpressionTemplate, compileDeclarationTemplate, stringLookupMatcher,
                                  -- genericNameFamilyFromValue, declarationSkeletonFederation.
```

#### Seven Compile-Time FP Guarantees (Zero Escape Hatches)

1. **Parse, Don't Validate — Unrepresentable Invalid States**:
   - `newtype DatraByte = DatraByte Word8` encodes `0..255` by construction; invalid code points (`>= 256`) cannot be constructed.
   - `newtype NonEmptyDatraString = NonEmptyDatraString ShortByteString` (constructor private to `Strings.Internal.Text`) is immutable, $O(1)$-length, and **strictly nonempty (`len >= 1`)**.
   - **Empty string = empty list by representation**: `stringValue ""` returns canonical `emptyMapValue` (`SequentialMapForm`, `CanonicalMap 0 []`, `isEmptyMap == True`, optionally tagged with `ASTPresentation (AsciiStringLiteral "")` for surface rendering). `NonEmptyStringForm` cannot hold `""`, making `""` vs `()` divergence structurally impossible across `isEmptyMap`, `Map.hs`, `Access.hs`, `Overload.hs`, `Either.hs`, `Subfederation.hs`, and `listTypeValue`.
   - **Length-1 string = `Char` by representation**: A 1-byte `NonEmptyDatraString` IS a `Char` (`pageCardinality = 1`, `finalOrderType = 1`, disjoint from `Nat`). A length-$\ge 2$ `NonEmptyDatraString` has `InterpretedMap` elements that are 1-byte `Char`s (never `Natural` code points).
   - **Zero raw `String` in `ValueForm`, `ValueSemantics`, or `CanonicalResult`**: `ValueForm` holds only opaque `NonEmptyStringForm NonEmptyDatraString` and `StringTemplateForm CompiledStringTemplate`; `ValueSemantics`/`CanonicalResult` hold `NonEmptyStringSemantics NonEmptyDatraString` / `CanonicalNonEmptyString NonEmptyDatraString` and `StringTemplateSemantics` / `CanonicalStringTemplate` (with `CanonicalDependentSum` parameterized by `DependentSumStructure`). `AsciiStringForm`, `CanonicalAsciiString`, `ToStringForm`, `TemplateForm`, `makeAsciiString`, and `asciiStringFromInterpretedMap` are deleted completely.
2. **Immutable & Indivisible Outside `Strings.Internal.Text` (Capability-Based Ownership)**:
   - No module outside `Strings.Internal.Text` can unpack a `NonEmptyDatraString` into `[Char]`, slice it with `listSplits`/`splitAt`, call `ord`/`chr`, or rebuild strings from `InterpretedMap`.
   - Runtime division and composition are total capabilities owned exclusively by `DatraTypes.Strings`:
     - `indexStringValue`: returns length-1 `NonEmptyStringForm` (`Char`) or `AccessRejected` when out of bounds (including `""[0]`).
     - `sliceStringValue`: applies a `SuperEllipsisInsertion` directly on the immutable byte buffer, returning `emptyMapValue` when empty or `NonEmptyStringForm` otherwise — keeping `Access.hs`, `unconsList`, and `Recursion.hs` (`fun ("hi:", this)[0..7]`) closed on strings without `InterpretedMap` round-trips.
     - `tryConcatStringValues`: $O(n+m)$ byte-buffer append for concrete strings and `StringLang` concatenation for string federations.
   - Controlled, named boundary projections are the **only** way bytes leave `DatraTypes.Strings`:
     - `stringToSourceLiteral :: NonEmptyDatraString -> Expression` (used only by `Evaluation/Presentation.hs`)
     - `stringToLookupKey :: NonEmptyDatraString -> LookupKey` (typed key for `Scope`/`NamedMapView`/`Lookup`)
     - `stringToIdentifierName :: NonEmptyDatraString -> Maybe SimpleIdentifierString` (validated lexical identifier conversion)
3. **Acyclic Import Graph Enforcing Projection Separation**:
   - `Strings.Internal.Codec` **must not import `Evaluation.Presentation`**. `DeclarationPresentation` is strictly an output projection and cannot leak into evaluated string values, template keys, or error payloads at compile time.
   - `Evaluation.Presentation` imports only `stringToSourceLiteral` and `integerLimitPresentation` from `DatraTypes.Strings`.
4. **Opaque `StringFederation` Algebraic Core (Monoid + Regular Semiring + Derivatives)**:
   - `StringLang` normalizes via smart constructors (`LangEmpty` annihilates concat / identity of union; `LangLiteral ""` identity of concat; adjacent literals coalesce; `LangCharSet` unions fold via bitwise OR).
   - Opaque `StringFederation witness` replaces `StringImage (..)`, payloadless `StringTemplateAtlasMapFederation`, `Specification/String.hs`, and `TemplateNames.AtomicSpellingShape`. Its sole total decision surface:
     - `decideMember :: StringFederation w -> DatraString -> Decision w`
     - `decideSubset :: StringFederation a -> StringFederation b -> Decision ()`
     - `decideOverlap :: StringFederation a -> StringFederation b -> Decision DatraString`
     - `cardinality :: StringFederation w -> CardinalityWitness DatraString`
     - `isPrivate :: StringFederation w -> Decision ()`
     - `decideUnambiguousConcat :: [StringLang] -> Decision ()`
   - `app/Evaluation/Declaration/Admission.hs` and `app/Evaluation/Function/Generics.hs` cannot construct or mutate internal fields; they use `declarationSkeletonFederation` (preserving $O(1)$ lazy refutation without forcing capture schemas) and `eraseFederationWitness`.
5. **Catamorphism / Eliminator for Template Compilation (`compileStringTemplate`)**:
   - One parameterized fold `compileStringTemplate :: Monad m => (Expression -> m (TemplatePiece a)) -> NonEmpty (StringTemplateInterpolation Expression) -> m (CompiledTemplate a)` replaces all 4 duplicated segment walkers in `app/` (`Expression/StringTemplate.hs`, `Declaration/Branch.hs`, `Inverse.hs`, `Scope.hs`), guaranteeing uniform literal coalescing and constant folding across expressions, declaration branches, and inverses.
6. **Single-Authority Bidirectional `StringCodec` (Partial Prism + `StringLang` + Ordinal)**:
   - One record `(codecLanguage :: StringLang, codecEncode, codecDecode, codecOrdinal, codecInjective)` compiled by `codecForDomain :: InterpretedValue -> Maybe StringCodec` is the **sole** classifier for interpolatable domains.
   - `EitherForm` unions compose algebraically via `unionCodec` (taking `LangUnion`, proving disjointness via `decideOverlap`, dispatching decode by membership, and summing ordinals), unifying all 4 previously diverging capture classifiers into one projection.
7. **Pruned `DatraTypes.hs` Public Surface**:
   - Remove all raw/internal string re-exports from `DatraTypes.hs` (`asciiStringFromInterpretedMap`, `StringImage (..)`, `EvaluatedStringTemplateSegment (..)`, `CanonicalAsciiString`, `withStringTemplatePlan`, `toStringValue`, `templateValue`, `stringConversionIsIdentity`, `mapStringImage`, `StringFederationOverlap`, `finiteIdentifierFederationMembers`, `decideStringNameOverlap`, `evalValues`). `app/` communicates with strings strictly through `DatraTypes.Strings`.

### Decision Principles for the String Refactor

1. **One Algebraic Authority Per Responsibility**: `StringLang` owns string sets; `StringCodec` owns semantic interpolation/decoding; `DatraByte`/`NonEmptyDatraString` own concrete bytes/strings; `DatraLanguage` owns lexical/escape/reserved-name rules.
2. **Delete Old Paths in the Same PR (Zero Coexistence)**: Never preserve superseded constructors, heuristic helpers, compatibility branches, or orphaned modules alongside their replacements.
3. **Strict Projection Separation**: Keep semantic identity (`CanonicalResult`), semantic interpolation text (`StringCodec`), and surface/diagnostic rendering (`Presentation.hs` / `DeclarationPresentation`) strictly distinct and enforced by acyclic imports.
4. **Extensionality & Soundness Over Representation Artifacts**: Dispatch string-producing pairs to `StringLang` **before** `structuralSlotOrdinal`, `CoalizationForm`, `sequenceOperands`, or `ConcatenatedAtlasMapFederation` rules. Fuel exhaustion or `LangOpaque` degrades cleanly to `DecisionUndecidable`, never false proof or false refutation.
5. **Preserve Structural AST & Grouping Across Phases**: Preserve structured template syntax instead of exploding `|`/`?` into exponential Cartesian products at parse time.
6. **Net LoC Reduction as a Hard Quality Bar**: Phase 1A targets **~1,800–1,990 net production LoC removed** (~2,580–2,650 LoC deleted/replaced vs ~660–800 LoC added across `DatraTypes.Strings.*` and thin hooks), with an additional **~650–800 LoC** of structural string-decoupling removals across `PR 1B`–`PR 2C`.
7. **Lock Every Invariant With Positive & Negative Controls**: Test every invariant independently of `std.datra` (plus `std.datra` integration) with both positive admissions and negative refutations.

---

### Encoded Semantic Invariants

These 9 settled contracts are encoded directly in `DatraTypes.Strings` and verified by the Phase 1A regression matrix:

1. **Empty string `""` IS empty list/map `()`**: `stringValue ""` normalizes to `emptyMapValue` (`isEmptyMap "" == True`, `"" == ()`, `"" of List T` for all `T`, `"" of Str`, `not ("" of InhabitedStr)`, `"" , x == x` and `x , "" == x` universally, `len "" == 0`, `"" !? f == nothing`, `stringLanguageOf () = Just (LangLiteral "")`). Surface rendering of string literals retains `"\"\""` via `ValuePresentation` without altering canonical identity.
2. **`Char` is a distinct 1-byte character domain (length-1 `NonEmptyDatraString`, disjoint from `Nat`)**: `"a" of Char`, `not (97 of Char)`, `"abc"[0] == "a"` (`of Char`), `"abc" == >< ("a"; "b"; "c")`, `"abc" of List Char`, `"abc" of List Str`, `not ("abc" of List Nat)`, `not ("abc" of List Bool)`, `not ("abc" of List Never)`, and `"a" | 97` is disjoint. Byte-code conversion (`ord`/`chr`) is explicit rather than silent identity with `Nat`.
3. **Out-of-bounds singleton access rejects (`""[0]`, `()[0]` → `AccessRejected`)**: `Access.hs:495` validates singleton index selections on 0-length maps/strings instead of silently returning empty, while range slicing (`""[0..0]`, `""[0..+]`, `"abc"[2..2]`) clips cleanly to empty.
4. **String concatenation closure**: Concatenating any two string-producing federations (concrete strings, `Char`, templates, `NaturalLiteral`, `Str`, `InhabitedStr`, unions) stays closed in `StringLang` concatenation (admitting `"%Nat" , "%Nat"` and `NaturalLiteral , NaturalLiteral`); empty map/string is the universal neutral element; mixing strings with non-string maps yields ordinary map concatenation without silent coercion.
5. **Uniform `IdentifierExpression` interpolation**: Both `"%($up)"` and `"%($up | $down)"` interpolate via `StringCodec` to `"up"` / `("up" | "down")`, while `Presentation.hs` renders `$up` as `"$up"` (fixing the `"$(up)"` bug).
6. **Purely semantic interpolation (zero `DeclarationPresentation` leakage)**: `let five := 5; "%five"` evaluates to `"5"` (enforced by `Codec` never importing `Presentation.hs`).
7. **General 8-bit `IdentifierExpression` & uniform union captures**: `$("a b")` is valid for any 8-bit `NonEmptyDatraString` (dropping `decodeTemplateCapture`'s spurious `isIdentifierValue` guard while keeping `SimpleIdentifierString` strictly for validated bare identifiers); any finite union of `StringCodec`-supported total or federated domains (`"%(0 | true)"`, `"%(0 | 1)"`, `"%(nothing | 1)"`, `"%(Infinity | -Infinity)"`) is admitted uniformly.
8. **`evalValues` (`Evaluation/Eval.hs`) and `toStringValue` (`Evaluation/ToString.hs`) retired**: Zero production callers exist in `src/` or `app/`, and `testEval` relies on unsupported `ArgumentativeMapForm`/`IdenStr` string parsing. Delete `Evaluation/Eval.hs` (28 LoC), `ToString.toStringValue`, `ToString.templateValue`, `ToString.stringConversionIsIdentity`, `TemplateForm`, `Projection.templateHoles`, and `testEval`, migrating pointwise template decoding tests directly to `specifyValues` against `CompiledStringTemplate`.
9. **Structural ASTs for `StringTemplate`, `IdentifierExpression`, backtick templates, `SyntaxCapture`, and syntax matching**:
   - `StringTemplateInterpolation` becomes a typed sum (`TemplateLiteral String | TemplateInterpolation expr`), eliminating `AsciiStringLiteral` inspection across 6+ modules.
   - `SyntaxRegion.hs` (260 LoC, which calls `renderSourceExpression`/`renderIdentifierString` during semantic matching) and `Matching.hs` character-cursor/space-surgery (68 LoC) are replaced by direct structural AST phrase matching (`PR 1B`); `StringInterpolation/Exact.hs` moves into `DatraTypes.Strings` for runtime string templates only.
   - Backtick templates preserve structured grouping instead of parse-time Cartesian string flattening (`app/StringParsing.hs:82–180`); `DependentArgumentAST` requires genuine dependent arguments/assignments (removing `AsciiStringLiteral`/`StringTemplate` string-lowering artifacts and unwrapping `SyntaxBoundary`), and `IdentifierExpressionAST` matches structural `IdentifierExpression` consistently.
   - Core `DatraTypes`/`DatraLanguage` eliminate hardcoded stdlib strings (`AST.stringType = IdentifierReference "Str"` deleted; `integerRangeFunctionBody` parameterized on host-supplied direction tokens instead of `"up"`/`"down"`; `Presentation.hs` composes `Minus` over value presentation instead of fabricating `IdentifierReference "Infinity"`).

---

### Complete Removal, Absorption & Migration Manifest

All `src/DatraTypes/` modules have **zero** LiquidHaskell annotations or `datra-lean/` references, so every deletion below is safe w.r.t. Lean–LiquidHaskell alignment.

| Subsystem / File(s) | Stale / Superseded Code to Delete or Absorb | Est. LoC Removed | Target PR |
|---|---|---:|---|
| `src/DatraTypes/AtlasMapFederations/AtlasMapSubfederation.hs` (30), `SpecificationOperator.hs` (188), `Ellipses/EllipsisInsertion.hs` (9) (+ `.cabal`) | 100% unreachable modules (0 callers in `src/`, `app/`, `test/`) | 227 | `PR 1A.1` |
| `src/DatraTypes/Strings/AsciiMap.hs` (88), `AsciiString.hs` (270) (+ `.cabal` & dead tests) | Unused legacy string stack (0 production callers) | 358 (+104 test) | `PR 1A.1` |
| `src/DatraTypes/Identifiers/SimpleIdentifierType.hs` (34), `DependentArgumentType.hs` (64) (+ `.cabal`) | Orphaned identifier-type modules (0 production callers) | 98 | `PR 1A.1` |
| `Evaluation/Value.hs`, `Value/Semantics.hs`, `Construction.hs`, `Access/RangeSelection.hs`, `Specification/Projection.hs`, `Evaluation/Identifier.hs`, `Evaluation/Eval.hs`, `DatraTypes.hs`, `Map.hs`, `ResultContract.hs`, `Federation/Structure.hs`, `Composition.hs` | Dead `Eval.hs` (28), `TemplateForm`/`templateValue`/`toStringValue`/`stringConversionIsIdentity`/`templateHoles`/`combineHoles`/`TemplateSemantics`/`CanonicalTemplate` + 16 dead arms; `CharacterDependentSum`/`NaturalLiteralDependentSum`/`finiteDependentSumElementType`/`finiteDependentSumView` (59); dead `HostIdentifierNames`/`dependentArgumentTypeValue`; unvalidated `makeAsciiString`; `asciiStringFromInterpretedMap`; `RangeSelection` `ord` mapping; `EvaluatedStringTemplate` & `StringTemplateAtlasMapFederation` escape hatches; raw `DatraTypes.hs` string re-exports | ~360 | `PR 1A.1` |
| `Evaluation/Specification/String.hs` (422) + `Specification/Decision.hs` (`StringImage`, 17) | Entire ad hoc string-federation/image module (10 recursive traversals, dead `federationProducesStrings`, dead `isNaturalLiteralType`, dead `selectCharacters`, exponential `listSplits`) | 439 | `PR 1A.1` |
| `Evaluation/ValueImage.hs`, `Evaluation/Either.hs`, `DatraTypes.hs` | `domainDistinctRepresentatives`, `templateDistinctRepresentatives`, `federationRepresentative`, manual `EitherForm` string-overlap distribution, `naturalLiteralTypeValue` & `charTypeValue` `DependentSumForm` hacks | ~112 | `PR 1A.1` |
| `Evaluation/TemplateNames.hs` (573 → ~75 structural), `Evaluation/ToString.hs` (108), `Evaluation/Numerical.hs` (38), `DatraLanguage/Identifier.hs` (40), `StringInterpolation/Exact.hs` (80 relocated) | Retain ~75 LoC of purely structural ordinal-product/tuple recovery; delete ~315 LoC of `captureSpellingShapes`/`AtomicSpellingShape`/`verifySpellingDisjoint`/`decimalBoundary`/`templateStringImage`/`captureAllowed`/hardcoded `"Infinity"` ×4, `ToString.hs` (108), duplicate `domainIncludes*Infinity`, dead `splitDecimalIntegerPrefix`; relocate decimal codecs & `Exact.hs` into `Strings.Internal.*` | ~530 | `PR 1A.2` |
| `app/Evaluation/Expression/StringTemplate.hs`, `Declaration/Branch.hs`, `Inverse.hs`, `Scope.hs`, `Expression/Template.hs`, `Function/Generics.hs`, `Expression/Lookup.hs`, `Declaration/Admission.hs` | 4-way duplicated template-segment walking, `canonicalDeclarationDescriptorText`, direct `StringImage` construction/mutation (`skeletonImage`, `prepareGenericBinders`), raw `CanonicalAsciiString` matching | ~150 | `PR 1A.2` |
| `DatraLanguage/AST/Syntax.hs`, `Evaluation/IdentifierErasure.hs`, `Pretty.hs`, `AST/Source.hs`, `Diagnostics/Locales/*`, `Evaluation/SyntaxCapture.hs`, `app/Parsing.hs`, `app/StringParsing.hs`, `app/Evaluation/Scope.hs`, `app/Evaluation/Module.hs`, `app/Evaluation/Declaration/Projection.hs` | Delete `AST.stringType` (`"Str"`), redundant `IdentifierErasure.hs`, `dependentDeclarationSingletonName` string re-lookup (`Scope.hs:300–306`/`Module.hs:46–48`), `Projection.hs:99,168` fake `IdentifierReference (SimpleIdentifierString ...)` synthesis, `Parsing.hs` `templateConcatenation`, `StringParsing.hs` `\?` escape & parse-time backtick Cartesian flattening (~100 LoC), duplicate rendering/hardcoded `"up"`/`"down"`/`"Infinity"`, `SyntaxCapture` `EitherForm` list heuristic & `AtlasMap []` probe & string-lowering arms | ~310–380 | `PR 1A.3` |
| **Phase 1A Totals** | **~2,580–2,650 LoC removed/replaced vs. ~660–800 LoC added (`DatraTypes.Strings.*` + `CardinalityWitness` + hooks)** | **Net: −1,800 to −1,990 LoC** | **Phase 1A** |
| **Follow-on structural decouplings (`PR 1B`–`PR 2C`)** | Delete `SyntaxRegion.hs` (260) + `Matching.hs` char-cursor/space-surgery (68), `scopedIdentifierMatchingBranches`/`identifierExpressionMatchingBranches`/`nameCandidates`, eager `canonicalWitnessPresentation`, `AST.hs` `traverseIdentifierExpressionInterpolations`/`literalIdentifierName`/`requiredIdentifierExpression` + `DependentDeclaration.hs` `identifierExpressionBranches`, generic `Int <-> genericNameRepresentative :: String` round-trips, 7× `isPrivateIdentifier` runtime re-checks, unused `DependencyPath` tail, `Inverse.hs` `canonicalRecoverValue` string round-trip, hardcoded `contextualSurfaceName`/`contextualRoleNames` checks | **Additional −650 to −800 LoC** | **`PR 1B`–`PR 2C`** |

*(Out-of-scope follow-up audit note: `DependentTypes.hs` (73 LoC), `MapOperators.hs` + `ExpansionOperator.hs` (186 LoC), and 6 `NumericalOperators/*.hs` modules (479 LoC) also have 0 `app/` callers and are only imported by `test/DatraTypesTests.hs` — 738 LoC total; keep separate from Phase 1A and evaluate in a dedicated post-Phase-1A cleanup if their algebraic law tests are superseded.)*

#### `src/` & `app/` Migration Boundary Map
Every remaining consumer migrates to the opaque `DatraTypes.Strings` facade:
- **`src/DatraTypes/`**: `Evaluation/Map.hs` (`tryConcatStringValues`), `Evaluation/Access.hs` (`accessStringValue` / `indexStringValue` / `sliceStringValue`), `Evaluation/Access/RangeSelection.hs` (`ordinarySource []` for strings), `Evaluation/Either.hs` (dispatch `stringFederationOf` before `structuralSlotOrdinal` + `decideOverlap` + `functionSyntaxEquivalent`), `Evaluation/Specification/{Composition,Subfederation,Federation,Projection}.hs` & `TypeFamily/Structural/Subfederation.hs` (dispatch `stringFederationOf` via `decideSubset`/`decideMember`), `Evaluation/Identifier.hs` (opaque string/identifier helpers), `Evaluation/Overload.hs` (`isPrivate` + `cardinality`), `Evaluation/ResultContract.hs` (`StringFederation`), `Evaluation/ValueImage.hs` (`CardinalityWitness` + `stringTemplateSlotInverter`), `Evaluation/Presentation.hs` (`stringToSourceLiteral`), `DatraTypes.hs` (`listTypeValue` validates `Char` / `StringLang` elements; host `Char`/`NaturalLiteral`/`parse_natural_body` re-exported from `DatraTypes.Strings`).
- **`app/`**: `DatraHost.hs` (wire host builtins from `DatraTypes.Strings`), `Evaluation/Expression.hs` (`stringValue`; `unconsList` uses `accessValues` closed on strings), `Evaluation/Expression/Recursion.hs` (`fun ("hi:", this)` relies only on `interpretedMapFinalOrderType`, `concatenateValues`, and `accessValues` staying closed on `NonEmptyDatraString`), `Evaluation/Expression/StringTemplate.hs` & `Declaration/Branch.hs` & `Inverse.hs` & `Scope.hs` (`compileStringTemplate`), `Evaluation/Expression/Lookup.hs` (`matchStringQuery`), `Evaluation/Identifier.hs` (`extractIdentifierString`), `Evaluation/Declaration/Admission.hs` (`declarationSkeletonFederation`), `Evaluation/Function/Generics.hs` (`genericNameFamilyFromValue`), `SyntaxRewriting/Capture.hs` (`stringFederationOf` / `stringValue`).

---

### PR 1A.1 — Sealed `DatraTypes.Strings` Core, Dead-Code/Orphan Deletion, `StringLang`, `CardinalityWitness` & Soundness Fixes

- **Restore `datra-types-test` (`test/DatraTypesTests.hs:1578–1594`)**: Update `withAtlasMorphismImage` call site to 1-arg `OwnedAtlasInsertion` (`ownedInsertionTarget` / `ownedInsertionMapping`) so `datra-types-test` compiles and verifies this PR.
- **Assertive dead-code & orphan deletion**:
  - Delete 7 dead modules + `.cabal` entries: `Strings/AsciiMap.hs`, `Strings/AsciiString.hs`, `Identifiers/SimpleIdentifierType.hs`, `Identifiers/DependentArgumentType.hs`, `AtlasMapFederations/AtlasMapSubfederation.hs`, `AtlasMapFederations/SpecificationOperator.hs`, `Ellipses/EllipsisInsertion.hs` (and dead `AsciiMap`/`AsciiString` tests in `test/DatraTypesTests.hs:966–980, 1802–1894`).
  - Delete `Evaluation/Eval.hs` (28 LoC, 0 production callers), `ToString.toStringValue`, `ToString.templateValue`, `ToString.stringConversionIsIdentity`, `TemplateForm` (`Value.hs:957`), `TemplateSemantics`, `CanonicalTemplate`, `Projection.templateHoles`/`combineHoles`, all 16 dead branches across 9 modules, dead `HostIdentifierNames` (`Value.hs:394`) and `dependentArgumentTypeValue` (`Evaluation/Identifier.hs:93–101`), and obsolete `testEval` (`DatraInterpretingTests.hs:1052–1127`, migrating line 2045 and `DatraTypesTests.hs:562` to `CompiledStringTemplate`).
- **Introduce Cabal-hidden `Strings.Internal.{Byte,Text,Lang}` + `Strings.Value` + exposed `DatraTypes.Strings` facade**:
  - `DatraByte` (`Word8`), 256-bit `CharSet` (4 × `Word64`), opaque immutable `NonEmptyDatraString` (`ShortByteString`, len ≥ 1), and `DatraString` (`Empty | NonEmpty NonEmptyDatraString`).
  - Remove `AsciiStringForm String`, `CanonicalAsciiString String`, `makeAsciiString`, `asciiStringFromInterpretedMap`, and `RangeSelection.hs`'s `ord` mapping.
  - Encode Invariants #1–#4: `""` → `emptyMapValue` (with `ASTPresentation (AsciiStringLiteral "")`), length-1 `NonEmptyDatraString` = `Char` (disjoint from `Nat`), `indexStringValue` / `sliceStringValue` (rejecting `""[0]`, returning `"a" of Char` for `"abc"[0]`, keeping `fun ("hi:", this)` closed), and `tryConcatStringValues`. Update `test/DatraInterpretingTests.hs:786–800` (`testLiteralsAndArithmetic`) for `Char` elements.
- **Remove `Char`/`NaturalLiteral` `DependentSumForm` hacks & fix nullary `DependentSumSemantics` / `CanonicalDependentSum` (`Value/Semantics.hs:145, 204, 259`; `Value.hs:427–432, 1804–1926`)**:
  - Delete `CharacterDependentSum` and `NaturalLiteralDependentSum` from `DependentSumStructure`, moving `Char` and `NaturalLiteral` into first-class `DatraTypes.Strings` federations (deleting `charTypeValue`'s `DependentSum` wrapper, `naturalLiteralTypeValue`'s fake `ToStringForm`/`DependentSumSemantics` `staticTarget` + validator, unused `finiteDependentSumElementType`, and collapsing the 59-LoC `finiteDependentSumView`).
  - Parameterize `DependentSumSemantics` / `CanonicalDependentSum` strictly over genuine dependent sums (`ListDependentSumSemantics`, `StreamDependentSumSemantics`, and non-comparable `OpaqueDependentSumSemantics` for generic existentials), unblocking covariant `List`/`Stream` subfederation (`Specification/Subfederation.hs:80–93`) and fixing `Char /= NaturalLiteral`, `List Char /= List Nat`, `Str /= >< (List Nat)`.
- **Unified Regular/Template String Language IR (`StringLang`) & Opaque `StringFederation`**:
  ```haskell
  data StringLang
    = LangEmpty
    | LangLiteral NonEmptyDatraString
    | LangEmptyString                     -- {""} (identity of concat; represents () / "")
    | LangCharSet CharSet                 -- 256-bit (4 x Word64) Datra byte bitset
    | LangConcat [StringLang]
    | LangUnion [StringLang]
    | LangRepeat Natural StringLang       -- L^{\ge k} (e.g. Str = LangRepeat 0 allBytes, InhabitedStr = LangRepeat 1 allBytes)
    | LangOpaque (DatraString -> Decision ())
  ```
  - Single compiler `stringFederationOf :: InterpretedValue -> Maybe (StringFederation EvaluatedAtlasMapFederationMember)` covering `Never`, `()`/`""`, `NonEmptyDatraString`, `Char`, `Str`, `InhabitedStr`, `List>=k Char`, `NaturalLiteral` (`"0" | [1-9][0-9]*`), `Nat`, `Int`, `IntLimit`, `IdentifierExpression`, `Bool`, `EitherForm`, `ConcatenatedMapForm`, `CoalizationForm`, `SpecificationForm`, `FederationSpecificationForm`, `StringTemplateForm`, and finite/half-infinite integer intervals ($O(\log_{10} |N|)$ nodes).
  - Replace payloadless `StringTemplateAtlasMapFederation` (`Value.hs:1600`) with typed `StringFederationAtlasMapFederation` carrying its compiled `StringLang` (giving `naturalLiteralTypeValue` its real `StringLang` and fixing `ResultContract.hs:28–29, 61–64`).
  - Brzozowski-derivative decision engine over minterms (with fuel guard → `DecisionUndecidable`) deciding $O(|s|)$ membership, intersection/disjointness with shortest witness, inclusion (`of`), extensional equality (`==`), exact deduplicated cardinality/witnesses, privacy (`L ⊆ "_" · Σ*`), and unambiguous concatenation.
- **String, collection, disjointness & subfederation soundness fixes**:
  - Dispatch `stringFederationOf` pairs **first** in `Either.hs:167–169` (before `structuralSlotOrdinal`), `TypeFamily/Structural/Subfederation.hs` (before `CoalizationForm`, `sequenceOperands`, `ConcatenatedAtlasMapFederation`), and `Evaluation/Federation.hs:166–228` (replacing `missingMember` fallback).
  - Handle source `EitherForm` before `eitherContainsDependentSum` in `Specification/Subfederation.hs:100–105` (using `dependentSumView` consistently); admit string-federation concatenation in `Federation.hs:41–164` (`"%Nat" , "%Nat"`, `NaturalLiteral , NaturalLiteral`); stop accepting strings against uncoalized `(Char; List Char)` without `CoalizationForm`.
  - Fix `listTypeValue` (`DatraTypes.hs:1094`): remove blind `AsciiStringValueKind -> pure ()`; validate `NonEmptyDatraString` / `StringFederation` elements against `elementType` (rejecting `"abc" ~> List Bool`/`List Int`/`List Never` and `$"x%Nat" ~> List Bool`, accepting `"" ~> List T`, `"abc" ~> List Char`, `"abc" ~> List Str`).
- **Unified Federation Cardinality & Witnesses (`CardinalityWitness`)**:
  ```haskell
  data CardinalityWitness a
    = CardEmpty          -- proved |S| = 0
    | CardSingleton a    -- proved |S| = 1
    | CardMultiple a a   -- proved |S| >= 2 (provably distinct a1 /= a2)
    | CardNonEmpty a     -- proved |S| >= 1, cardinality unknown
    | CardUnknown
  ```
  - Total non-strict `EitherForm` union and product/concatenation combinators; sound `OrdinalIndexedFamily` cardinality (finite $n \ge 2$ scans for distinct element; transfinite $\ge \omega$ never returns `CardSingleton`); wired to `StringLang`, `CoalizationForm`, `Char`, and `NaturalLiteral` (unblocking `^$"_T%Nat"`).
- **Delete in the same PR**: `Evaluation/Specification/String.hs` (422 LoC), `StringImage` (`Decision.hs`), `domainDistinctRepresentatives` & `templateDistinctRepresentatives` (`ValueImage.hs:1092–1153`), `federationRepresentative` & manual `EitherForm` string-overlap distribution (`Either.hs:192–199, 291–314`), `naturalLiteralTypeValue`'s hand-rolled validator (`DatraTypes.hs:982–1017`), the 7 dead modules, and the dead `TemplateForm` stack.

### PR 1A.2 — Typed `StringTemplate` AST, Unified `StringCodec`, Opaque `CompiledStringTemplate`, `TemplateNames`/`ToString` Absorption & `app/` Consolidation

- **Typed `StringTemplateInterpolation` sum (`src/DatraLanguage/StringTemplate.hs`)**:
  - Replace `newtype StringTemplateInterpolation expr` with a typed sum (`TemplateLiteral String | TemplateInterpolation expr`), eliminating `AsciiStringLiteral` inspection across `AST.hs` (`traverseExpressionWith`), `Pretty.hs`, `AST/Source.hs`, `StringInterpolation.hs`, `Declaration/Branch.hs`, and `Inverse.hs`.
- **Single `StringCodec` (`Strings.Internal.Codec`) & Opaque `CompiledStringTemplate` (`Strings.Internal.Template`)**:
  - One codec table (`codecForDomain`) mapping `Str`, `Char`, `NaturalLiteral`, `Nat`, `Int`, `IntLimit`, `Bool`, `IdentifierExpression`, `Nothing`, concrete singletons, nested templates, and `EitherForm` unions (via algebraic `unionCodec`) to `(codecLanguage, codecEncode, codecDecode, codecOrdinal, codecInjective)`.
  - Enforces acyclic isolation from `Evaluation/Presentation.hs` (Invariant #6: `let five := 5; "%five" == "5"`), uniform `IdentifierExpression` interpolation (Invariant #5: `"%($up)" == "up"`), general 8-bit `$("a b")` decoding and singleton-in-union captures (Invariant #7: `"%(0 | true)"`, `"%(0 | 1)"`, `"%(nothing | 1)"`, `"%(Infinity | -Infinity)"`).
  - Relocate decimal codecs (`canonicalNaturalValue`, `canonicalIntegerValue`, `identifierNaturalValue`) out of `DatraLanguage/Identifier.hs:43–70` into `Strings.Internal.Codec` (deleting dead `splitDecimalIntegerPrefix` at `L74–82`), relocate `StringInterpolation/Exact.hs` (80 LoC) into `Strings.Internal.Template`, and unify `integerLimitNameImage` (`Numerical.hs:291–304`) with `domainIncludesPositiveInfinity` / `domainIncludesNegativeInfinity` (`Numerical.hs:673–710`).
  - Retain ONLY the ~75 LoC of purely structural ordinal-product / capture-tuple / position-recovery machinery from `TemplateNames.hs` (`templateOrdinalFamily`, `recoverPosition`, `sameCaptureTuple`, `naturalListAt`), replacing all ~315 LoC of string-specific spelling-shape heuristics (`captureSpellingShapes`, `AtomicSpellingShape`, `verifySpellingDisjoint`, `decimalBoundary`, `templateStringImage`, `captureAllowed`, hardcoded `"Infinity"` ×4) with `StringCodec` + `StringLang` `decideUnambiguousConcat` (fixing false `AmbiguousStringTemplate` rejections on `$"x%(\$"a%Nat" | \$"b%Nat")y"`, `$"%(\$"a%Nat" | Nat)"`, `-5..-1 | NaturalLiteral`, and `LiteralSpelling "-Infinity"`).
- **Collapse `ToStringForm` + `interpretedStringTemplate` into `StringTemplateForm CompiledStringTemplate`**:
  - Delete `ToStringForm`, `ToStringSemantics`, `CanonicalToString`, and the auxiliary `interpretedStringTemplate` field on `InterpretedValue`; assign `StringTemplateValueKind` so non-total templates are never conflated with concrete strings.
- **Consolidate `app/` onto `DatraTypes.Strings` & `compileStringTemplate`**:
  - Replace all 4 duplicated template-segment walkers (`Expression/StringTemplate.hs`, `Declaration/Branch.hs`, `Inverse.hs:259–268`, `Scope.hs:302–317`) with `compileStringTemplate` (folding constant segments like `$"arg%(2+2)"` consistently).
  - Delete `canonicalDeclarationDescriptorText` (`app/Evaluation/Expression/Template.hs:39–48`) and fake `IdentifierReference (SimpleIdentifierString name)` AST synthesis (`app/Evaluation/Declaration/Projection.hs:99, 168`), preserving the actual branch AST instead of rendering schemas to strings.
  - Migrate `Expression/Lookup.hs` (`matchStringQuery` accepting general `StringFederation`s), `Declaration/Admission.hs` (`declarationSkeletonFederation`), `Function/Generics.hs` (`genericNameFamilyFromValue`), and `app/Evaluation/Identifier.hs` (`extractIdentifierString`).
  - Consolidate the 5 ad hoc deduplication helpers (`distinctStrings`, `stableUnique`, `nubBy`, `nub`, `allDifferent`).
- **Delete in the same PR**: `Evaluation/ToString.hs` (108 LoC), string-specific engine of `Evaluation/TemplateNames.hs` (~315 LoC), `ToStringForm`/`ToStringSemantics`/`CanonicalToString`, and raw template/string re-exports in `DatraTypes.hs`.

### PR 1A.3 — Presentation/Identifier Hygiene, Host Hook Decoupling, Backtick Templates, `SyntaxCapture` & Test Cleanup

- **Presentation, builtin-hook & identifier hygiene**:
  - Fix `$up` rendering in `Presentation.hs:52–53` (wrap `AsciiStringLiteral` instead of `IdentifierReference` so `$up` renders as `"$up"`, not `"$(up)"`).
  - Remove hardcoded `IdentifierReference "Infinity"` in `Presentation.hs:49, 61` (compose `Minus` over the host/stdlib value presentation) and recurse into `EitherForm` for `IntLimit | "none"` presentation.
  - Parameterize `integerRangeFunctionBody` (`DatraTypes.hs:1057–1061`) on host-supplied direction values (`RangeDirectionTokens` from `DatraHost`) instead of hardcoding `"up"`/`"down"` inside `src/DatraTypes/`.
  - Delete `AST.stringType = IdentifierReference "Str"` (`src/DatraLanguage/AST/Syntax.hs:82–83`) and migrate bare-`rootScope` test sites in `test/DatraInterpretingTests.hs` (lines 807, 815, 1683, 1735, 1742, 1791, 1799, 2705) to construct string types structurally via `DatraTypes.Strings` or evaluate with `std.datra`.
  - Delete `dependentDeclarationSingletonName` (`app/Evaluation/Scope.hs:300–306`) string extraction + re-lookup (`app/Evaluation/Module.hs:46–48`), evaluating 0-capture singleton module declarations directly.
  - Separate `DeclarationPresentation` from `SimpleIdentifierString`, tighten genuine identifier fields in `Evaluation/Value/Semantics.hs` and `Evaluation/Value.hs` onto `SimpleIdentifierString`, and resolve the duplicate `IdentifierNameRule` name between `src/` and `app/`.
  - Fold `Evaluation/IdentifierErasure.hs` (33 LoC) into `Evaluation/Identifier.hs` and share one helper for unwrapping `IdentifierExpressionForm`, `CanonicalIdentifierExpression`, and `NothingForm`.
  - Stop baking pre-rendered strings into `IdentifierStringMismatch` (`TypeFamily/Structural/Specification.hs:150–163`), replace raw `show (interpretedSemanticResult ...)` in `Evaluation/TypeFamily/Function.hs:50–51` with `canonicalValueText`, and reuse `renderValuePresentation` in `Diagnostics/Locales/{English,Romanian}.hs`.
- **Single lexical, escape, canonical-template & rendering authority**:
  - Align `Pretty.hs`, `AST/Source.hs`, `CanonicalParsing.hs`, and `app/StringParsing.hs`:
    - Give `StringTemplate` a structural canonical form in `Pretty.hs` / `CanonicalParsing.hs` (decoupling canonical AST round-trips from `renderStringTemplate` / `StringParsing.stringTemplateToken`).
    - Use `ConcreteSyntax` constants (`sourceLineFeedCharacter`, `lineFeedEscapeCharacter`) and `Identifier.isAsciiCharacter`/`isIdentifierValue` everywhere (deleting render-and-compare `renderIdentifierString name == name` in `AST/Source.hs:183, 187`).
    - Share `expressionStringLiteral` and align compact `%x` interpolation between `Pretty.hs` and `AST/Source.hs`.
    - Delete stale `\?` escape (`StringParsing.hs:493–494`), reconcile 1-digit vs 2-digit hex escapes so render/parse round-trips agree across all 256 bytes, handle `\r` in `standardStringComment` (`StringParsing.hs:461–469`), align `interpolationLayoutParser` in `Parsing.hs:696` with `stringTemplateToken`, and delete stale `templateConcatenation` (`app/Parsing.hs:336–350`).
    - Delete parse-time backtick Cartesian-product string flattening (`app/StringParsing.hs:82–180`, ~99 LoC, plus duplicated `join` / `isTemplateSymbolCharacter`) so backtick templates preserve structured grouping (`|`, `?`, identifier vs symbol literals, captures).
  - Align `finishAccess`/`finishStaticAccess` (`Evaluation/Access.hs:257–262, 350–356, 430–434`).
- **`SyntaxCapture.hs` & `StringInterpolation.hs` cleanup**:
  - Remove `AsciiStringLiteral` and `StringTemplate` string-lowering arms from `DependentArgumentAST` (`SyntaxCapture.hs:113–114`, requiring genuine `DependentArgument`/defaulted form with `SyntaxBoundary` unwrapping), fix `IdentifierExpressionAST` (`107–109`) to match structural `IdentifierExpression`, deduplicate `syntaxCategoryTarget`, replace `syntaxListElement`'s `EitherForm` + `finiteOrdinal 0` reverse-engineering (`157–182`) with `dependentSumElementType` (`ListDependentSum`), handle `DeclarationExpressionTypeForm`, remove the dummy `NothingLiteral -> AtlasMap []` probe (`52–59`), route `app/SyntaxRewriting/Capture.hs:53–72` through `DatraTypes.Strings` hooks, and remove the double `captureDescriptor` call in `StringInterpolation.hs:141–145`.
- **Test suite alignment**:
  - Clean up stale `IdenStr` assertions (~25 sites across `DatraInterpretingTests.hs`, `DatraParsingTests.hs`, `DatraTypeLawTests.hs`) and outdated `$ident` rendering expectations for `AsciiStringLiteral`.

---

## Phase 1B — Per-Branch Lazy `DeclarationNameEvidence`, `WholeCaptureExtent` & Stale-Knot Fixes

Clears all remaining `app/` baseline test failures and ensures `DependentDeclaration` is clean and lazy before `DependentArgument` unifies into it.

### PR 1B — Per-Branch Lazy Evidence, `WholeCaptureExtent`, Stale-Knot Fixes & Canonical/Block Policy
- **Fix `NaturalLiteral` `WholeCaptureExtent` rejection cascade & eager observation (`app/SyntaxRewriting/`)**:
  - In `Capture.hs`, `Candidates.hs`, `Stack/Machine.hs`, and `Admission.hs`, separate lexical whole-capture non-match (`CaptureNotApplicable` / `CandidateSkipped` on `WholeCaptureExtent`) from committed syntax candidate rejection (`CaptureRejected` / `CandidateRejected` on `ProperCaptureExtent`).
  - Route `enterSequence []` and `finalizeSequenceTree` consistently with `finalizeNodeEffects` so non-numeral root non-applications (`(...)`, `true`, `1 == 1`, `x`) are skipped cleanly without triggering eager `observeSemantic`.
- **Per-branch lazy `DeclarationNameEvidence`** (`src/DatraTypes/Evaluation/Value.hs:1143–1147`):
  - Store `[Either InterpretingError PreparedDependentDeclaration]` (per-branch lazy thunks) with `declarationPreparedBranches = sequence` so selecting one branch or projecting descriptors/ordinals never forces sibling branches.
  - Reuse cached per-branch schemas in `prepareSelectedDeclarationBranch`, `Evaluation/Declaration/Projection.hs` (`sourceDeclarationProjections`, `declarationDescriptorProjection`), and `Closure/Resolver.hs`.
- **Fix stale provisional/pre-rewrite knots**:
  - Fix `buildDeclarationScope` (`Scope/DependentDeclarations.hs:20–58`) tying `provisional` (`UncheckedDeclarations`) and `completed` (`AdmittedDeclarations`) separately so admitted `evidence` selectors/branches do not permanently close over unchecked `provisional` scopes.
  - Fix `Module.retainPreparedWrapper` (`Module.hs:66–81`) leaving stale `evidence` (closing over pre-rewrite `SourceDependentDeclarationImplementation`) attached when replacing the implementation with `EvaluatedDependentDeclarationImplementation`.
- **Delete string-unparsing AST matcher & duplicated syntactic skeleton matching**:
  - Delete `src/DatraTypes/StringInterpolation/SyntaxRegion.hs` (260 LoC, which calls `renderSourceExpression` and `renderIdentifierString` during semantic matching) and `Matching.hs`'s character-cursor/space-surgery (`literalExpressionCaptures`, `shareGap`, `dropWhileEnd`, `mergeLiterals`, 68 LoC), matching parsed AST phrases structurally with original grouping and layout.
  - Delete duplicated syntactic string-skeleton matching (`Scope.hs:238–248` `scopedIdentifierMatchingBranches`, `StringInterpolation.hs:151–160` `identifierExpressionMatchingBranches`, `Scope/Lookup.hs:205–207` `nameCandidates`); skip `StringFederation` skeleton construction for `RuleDeclarationAdmission` (matched by `DeclarationBranchReference`) and plain singleton identifiers in `Declaration/Admission.hs`.
  - Delete eager `projectDeclarationSourceName` in `attachCanonicalWitness` (`Declaration.hs:372–376`, `Value.hs:1134` `canonicalWitnessPresentation`), computing presentation lazily from `DeclarationSourceWitness` inside `Evaluation/Presentation.hs`.
- **Clear remaining baseline test failures (#2–#5)**:
  - Tighten `scopedDependentDeclarationIsCanonicalValue` (`Scope.hs`) so non-`rule` declarations do not eagerly force open-domain injectivity proofs or attach unintended canonical presentations.
  - Fix detached `makeExpressionBlockValue` replay isolation (`replayClosedBlockScope` when `evaluatedExpressionBlockOrigin == Nothing`) in `modulePreparationTests`.
  - Resolve `testBooleansAndEither:2617` (`AST.booleanType` presentation in bare `rootScope`).

---

## Phase 1C–1E — Singleton Rule Flip, `DependentArgument` Unification & Uniform `NamedMapView`

> **Status: Provisional design, open to revision.** Both the `a : b` / `a := b` singleton rule flip (`PR 1C`), the unification of `DependentArgument` into `DependentDeclaration` with bidirectional `it` (`PR 1D`), and the `StringLang`-keyed `NamedMapView` (`PR 1E`) are provisional architectural targets and open to revision before implementation.

### PR 1C — Singleton-RHS Rule Flip (`a : b` vs. `a := b`) (Provisional)
- Built directly on `PR 1A.1`'s sound `CardinalityWitness`:
  - `a : b` fails iff `b` is a singleton (`CardSingleton _`), requiring `a := b` for singleton RHS values.
  - `a := b` binds singleton values (flipping the current polarity cleanly in one isolated PR before AST unification so stdlib and test updates are easy to review on their own).

### PR 1D — Unify `DependentArgument` into `DependentDeclaration` (Bidirectional `it` & Eliminate All Singleton-Name Assumptions) (Provisional)
- **Unified declaration/argument & structural `IdentifierExpression` representation**:
  - Remove `DependentArgument` / `DependentArgumentTypeForm` / `AssignmentForm` as separate parallel constructs by unifying them with `DependentDeclaration`, allowing `it` on **both** LHS and RHS.
  - Replace `newtype IdentifierExpression expr` (which lowers bare names to `AsciiStringLiteral` and optional names to `OptionalType`) with a structural sum (simple identifier vs structural syntax pattern vs dynamic identifier expression, with optionality as a typed field), deleting `traverseIdentifierExpressionInterpolations` (`AST.hs:134–167`, 34 LoC), 2-case `literalIdentifierName` (`AST.hs:455–464`), `requiredIdentifierExpression` (`AST.hs:498–504`), and duplicate Cartesian `identifierExpressionBranches` (`DependentDeclaration.hs:79–115`, 37 LoC).
- **Delete all stale singleton-name parallel representations in the same PR**:
  - Delete `SimpleIdentifierDependency`, `LiteralIdentifierName`, `CanonicalSimpleIdentifierType`, `AssignmentSemantics`, `CanonicalAssignment`, `simpleIdentifierName`, `interpretedSimpleIdentifierName`, `FunctionTypeIdentifier`, `staticDependentArgument`, `namedDomainParameter`, `inferredIdentifierAssignmentValue`, `assignIdentifierValues`, `dependentDeclarationBranchSimpleIdentifier`, `isIdentifierValue` gating in `app/Evaluation/Identifier.hs:107`, and `scopeLookupKeys` static-string harvesting (`app/Evaluation/Expression/Lookup.hs:109–125`).
- **Eliminate every singleton-name bug across `src/` and `app/`**:
  1. **`app/Evaluation/Identifier.hs`**: Fix `readsWitness` (`:27–57, 96–114`) so non-`"it"` references (`Nat`, `Str`, local bindings) inside `$"a_{Nat}" : T` do not degrade to `OpaqueIdentifierNameIdentity`; generalize `interpretIdentifierExpression` (`:59–71`) beyond `CanonicalAsciiString` to accept non-singleton families like `$("a" | "b")` and `$"a_{Nat}"`.
  2. **Privacy on general name families**: Replace `privateSimpleIdentifier` / `privateIdentifierUnderlying` (`Evaluation/Identifier.hs:80–91`, `Composition.hs:173–186`, `Structural/Subfederation.hs:68–73`) and `hasPrivateStaticIdentifier` (`Scoping.hs:77–79`, `Parsing.hs`, `CanonicalParsing.hs`) with `StringLang`-level privacy checks (fixing `1 ~> ($"_a" | $"_b") : Nat`, `($"_a" | $"_b") : Nat of Nat`, `$"_a_{Nat}"? : Nat`).
  3. **Overload, Function Arguments & Generics (`Overload.hs`, `FunctionArguments.hs`, `Function.hs`, `Function/Generics.hs`)**:
     - Replace `slotName :: Maybe String` / `RequiredNamedSlot String` / `OptionalNamedSlot String` and `namedParts` (`Overload.hs`) with `StringLang`-based slot matching so `($"a" | $"b")? : Nat`, `$"a_{Nat}"? : Nat`, and `<~` defaults retain named routing and optionality.
     - Stop collapsing multi-name generic binders to `genericNameRepresentative` (`Overload.hs` ×6, `FunctionArguments.hs:114` -> `genericNameIsPrivate`, `FunctionType.hs:104–139`).
     - Validate duplicate/overlapping parameter names via `StringLang` disjointness (`Function.hs:157–164`), fixing `(a : Nat, ($"a" | $"b") : Nat)`; remove singleton restriction from `inverseParameters` (`Function.hs:335–339`).
  4. **Specification, Subfederation, Concatenation, Either, ResultContract & Ordinal Indexing**:
     - `ArgumentativeMap.selectPositionalSlot` (`:295–303`): unwrap general named entries, fixing `(1, 2) ~> (($"a" | $"b") : Nat, c : Nat)`.
     - `Specification.contextuallySpecifyValues` (`:135–144`): infer dynamic single-valued dependent names (`$"a_{it}" : Nat`).
     - `Structural/Subfederation.hs:125–131, 208–226`: compare total vs. non-total named families uniformly (fixing `($"a" | $"b") : 1 of a : 1` returning `DecisionUndecidable` instead of `DecisionRefuted`).
     - `Value/Semantics.hs:78–90, 374–413`: unify dependency compatibility and `optionalAssignment` across singleton and general names.
     - `Federation.decideFederationConcatenation` (`:77–82`) & `Either.identifierAlternativesDisjointness` (`:429–465`): decide name disjointness/overlap via `StringLang` (fixing `(($"a" | $"b") : Nat), (($"c" | $"d") : Nat)` and `(a : Nat) | (($"a" | $"b") : Nat)`).
     - `ResultContract.hs:69–73`: admit general named families instead of unconditionally returning `ineligible`.
     - `OrdinalIndexedFamily.hs:63–74`: compute product order `|names| × |underlying|` for multi-name families (fixing `($"a" | $"b") : (0 to 2)`).
  5. **Lookup, Capture Slots, Syntax Observation & Inversion**:
     - `app/Evaluation/Expression/Lookup.hs:45–52, 109–119`: support non-singleton `~("a" | "b")` and dynamic/template declarations in `scopeLookupKeys`.
     - Capture slots (`StringInterpolation.hs:63–66`, `PreparedDependentSlot`, `Declaration.hs:115, 450, 548`, `Observe.hs:159–164` `expectedCaptureType`, `SyntaxRegion.hs:69–73`, `Admission.hs:252` `precedingCauses`): replace `Maybe String` slot names with general name families (fixing `%(($"a" | $"b") : Nat)`).
     - `Inverse.hs` (`:211–245, 377–381`) & `ValueImage.hs` (`:350–361, 750, 1006–1022`): support non-singleton tagged inversion.

### PR 1E — Uniform `StringLang`-Keyed `NamedMapView` (Provisional)
- **Lift `NamedMapView` uniformly across map constructors**:
  - Pair `NamedMapView`'s lazy `selectMember :: String -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))` with its key domain (`StringLang`).
  - Compose `NamedMapView` uniformly across single/template/multi-branch declarations, `ArgumentativeMap`, `AtlasMap`, `ConcatenatedMap`, `EitherForm` (combining matching branches with `makeDistinctUnion`), and `SpecificationForm` (projecting `source.k ~> target.k` directly by key); unnamed/positional maps have `keyDomain = LangEmpty` and return `NamedFieldNotFound`.
- **Delete/replace in the same PR**:
  - Delete `namedAccessValue`'s positional page-scanner fallback (`pages`, `positionalSpecificationCandidates`, `argumentEvidenceCandidates` in `Evaluation/Access.hs:537–631`).
  - Audit existing tests/diagnostics and retire `NamedFieldMapNotInspectable` and `NamedAccessRequiresFiniteMap` from `NamedAccessFailure` (retaining `NamedFieldNotFound` and `OverlappingNames`).

---

## Phase 2 — Generic Scoping, `^T` Protection, Lean `ClosureContext`, `Inverse` & `Recursion`

### PR 2A — Generic Scoping, Hoisted `GenericNames` & `^T` Existential Protection
- **Delete static-only generic name helpers, `Int <-> genericNameRepresentative` round-trips & runtime `isPrivateIdentifier` re-checks**:
  - Remove `domainGenericStaticNames` and `domainParameterNames` (`src/DatraLanguage/Scoping.hs`).
  - Key generic witnesses strictly by `genericBinderPosition :: Int` throughout `Overload.hs`, `Function.hs`, and `Function/Generics.hs`, deleting `argumentSchemaInferredGenericNames` (`Overload.hs:1350–1356`), `genericDomainBindings` string reverse-lookup & `genericBinderParts` (`Generics.hs:137–154`), `trusted :: [String]` (`Function.hs:174–182`, `Generics.hs:171–215`), representative-string lookup tables (`Function.hs:204–227`, `Generics.hs:404–474`), and `FunctionType.prepareFunctionDomain`'s synthetic `representative` rewriting (`FunctionType.hs:104–139`).
  - Carry a structural privacy attribute on slots/binders instead of re-checking `isPrivateIdentifier` (`head == '_'`) across 7 runtime sites (`Overload.hs:178, 1496`, `FunctionArguments.hs:107, 112, 121`, `Evaluation/Identifier.hs:83`, `Value.hs:1168–1169`).
- **Shared hoisted generic-name helper (`GenericNames.hs`)**: Add `prepareGenericNameFamily` evaluating each `GenericArgument`'s `genericArgumentName` once in telescope order, hoisting evaluation out of per-reference AST walks. Unify `EitherType` / `MapConcatenation` domain container unwrapping across `FunctionType.hs`, `FunctionArguments.hs`, `Function.hs`, and `Closure.hs`.
- **Fix scoping, validation & `^T` protection bugs**:
  - `src/DatraLanguage/Scoping.hs` (`traverseScopedExpressionChildren`): Never bind ordinary parameter names inside `FunctionTypeExpression` `domain`/`codomain` (runtime only binds generics there); pass `emptyChildScope` to non-block `body` expressions in `FunctionApplication (domain -> codomain) body`.
  - `src/DatraTypes/FunctionType.hs` (`forwardGenericBoundReference`): Eliminate quadratic `null (genericBinders expr)` walk and fix `ChildScope` shadowing via hoisted `GenericNameFamily`s.
  - `src/DatraTypes/Evaluation/FunctionArguments.hs`: Eliminate double evaluation of generic binder names/annotations and use Phase 1A's shared identifier unwrapping helper.
  - `app/Evaluation/Function/Generics.hs` & `app/Evaluation/Function.hs`:
    - Fix **`^T` protection leak 1 (dynamic/multi-branch parameter names)**: ensure `validateGenericArgumentsExcept` and `protectEntries` (`Generics.hs:201–204, 450–467`) cover all selected parameter bindings (including non-singleton/template names), never letting `selectedBindings` enter `bodyImported` (`Function.hs:218–222`) unprotected.
    - Fix **`^T` protection leak 2 (nested sub-maps & `EitherType`)**: `ordinaryDomain` (`Function.hs:99–112`) flattens only one level of `ArgumentativeMap`/`AtlasMap`/`MapSequence`, letting parameters inside nested maps or `EitherType` bypass both `validateEntries` and `protectEntries`.
    - Fix **error & undecidability swallowing**: Stop dropping errors/undecidability in `inferGenericArgument` (`Generics.hs:238`) and `isSubfederation` (`Generics.hs:245–246`), propagating `Either InterpretingError` / `Decision` cleanly and rejecting ambiguous generic bindings.

### PR 2B — Lean `ClosureContext` & Removal of `ClosureSelf` / `selfRecursive`
- **Delete `ClosureSelf`, `selfRecursive :: Bool`, unused `DependencyPath` tail & string contextual matching**: Remove `ClosureSelf` `_this 0` rewriting (`app/Evaluation/Closure.hs:47, 346–363`), dead `selfRecursive :: Bool` (`src/DatraTypes/FunctionSource.hs:32`), unused multi-segment `DependencyPath` tail (`Closure.hs:405–409`, `DatraTypes/Closure.hs:18`, discarded at `Closure/Resolver.hs:53`), `functionClosureParameterNames :: [String]`, and `Closure.hs:399–400` `contextualRoleNames` string matching (resolving contextual roles structurally).
- **Replace 10-field `Resolver` with concrete `ClosureContext`**: Replace the callback record (`app/Evaluation/Closure/Resolver.hs`) with a concrete `ClosureContext` holding `Scope` (and the evaluator/policy for lazy schema queries), removing eager `evaluate` calls on `CallerProvider` expressions (`Closure/Resolver.hs:92–97`).
- **Fix closure correctness & laziness bugs**:
  - **Branch schema scope**: Evaluate branch capture schemas in `scopedDependentDeclarationFamilyScope` with `withDeclarationProvisionalSeed` (reusing `PR 1B`'s cached per-branch schemas and fixing silent failure swallowing in `Closure/Resolver.hs:76–87`).
  - **Self-recursive cycle seeding**: Seed `envActive` with the owning `DeclarationOccurrence` so self-recursive declarations terminate cleanly while preserving all references (single-name, multi-branch, template, qualified `M.f`, `DeclarationBranchApplication`) as written.
  - **Non-forcing `ContextualLevel`**: Store `Maybe DeclarationGroup` separately from the lazy value thunk on `ContextualLevel` (`Value.hs:1211–1214`, `Scope/Contextual.hs`) so static provider walking never forces recursive `Fun` `this` thunks (`<<loop>>`).
  - **Live-scope degradation**: Mark `closureRequiresLiveScope = True` (`UnresolvedFunctionSource`) for dynamic `Lookup`, bare/dynamic `_this`/`_it` not statically proved within local depth, and dynamic `ScopedExpression` providers (including `PreferentialImport` fallthrough and compound branch captures). Keep finite static `Lookup`s self-contained when all keys resolve statically.
  - **Complete capture & shadowing handling**: Collect ambient `DeclarationBranchExpression` / `DeclarationBranchApplication` captures; resolve local template/dynamic block declarations against the block's own declaration occurrences (instead of `declarationStaticNames` in `Closure.hs:279–280`); handle `EitherType` domain parameters in `closeFunctionSignature`.

### PR 2C — Shared AST/Scope Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`
- **Shared AST & scope authorities**: Reuse `AST.stripSyntaxBoundary`, `AST.functionTypeSignature`, `AST.staticReferencePath`, `ContextualDeclaration.bareContextualPrivateRole`, `Scoping.traverseScopedBlockItems`, and `Scope.isExpressionBlockDeclarationBranch` across `Closure.hs`, `Inverse.hs`, `Recursion.hs`, and `Expression.hs`.
- **`app/Evaluation/Inverse.hs`**:
  - Delete the `DeclarationSourceWitness` → `projectDeclarationSourceName` → `canonicalRecoverValue` string round-trip (`Inverse.hs:367–372`, `Value.hs:1124–1126`, `ValueImage.hs:144–160`), exposing direct witness evaluation on `DeclarationCanonicalEvidence`.
  - Delete hardcoded `contextualSurfaceName`/`contextualRoleNames` string checks (`Inverse.hs:217, 227, 380, 389, 398`), resolving `it`/`_it` structurally via `ContextualRole` / scope (respecting lexical shadowing and `_it` at `itDepth > 0`).
  - Respect `childScopeOpensProvider` and `BlockCapture` scoping; use `isBlockCaptureTarget` instead of hardcoded `[blockCapture, yieldCapture]`.
  - Share scoped traversal helpers instead of duplicating `Closure.hs`.
  - Expose three-valued `decideCaptureReference :: ... -> Decision ()` (`DecisionRefuted` = proved capture-independent; `DecisionProved ()` / `DecisionUndecidable` = may reference captures, including dynamic `Lookup`, bare `_it`, dynamic `_it k`, and unqualified branch heads) for reuse by `PR 3B`.
- **`app/Evaluation/Expression/Recursion.hs`**: Unify zero-capture alias following by `DeclarationOccurrence` (supporting multi-branch heads and `def self := this`), check `ContextualThis` occurrence identity on `withThis`'s layer, and strip `SyntaxBoundary`.
- **`app/Evaluation/Identifier.hs`**: Resolve contextual `it` through the scope/contextual layer rather than raw string comparison against `contextualSurfaceName ContextualIt`.

---

## Phase 3 — Unified `EvalM`, Acyclic Splits & Lazy Memoization (Issue 3)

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
  - Local monad upgrades: `MaybeT (Either InterpretingError)` in `Inverse.hs` and `Scope/Lookup.hs` (`selectLexicalMember`, `selectFirstLayer`); `StateT` + local `BlockSlot` ADT in `Expression/Block.hs`; replace bare `Bool` in `Projection.hs`.

### PR 3B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)
- Add `DeclarationEvaluationMemo` on `ScopedDependentDeclaration` (`src/DatraTypes/Evaluation/Value.hs`):
  - Holds lazy `memoPreparedBranches :: [Either InterpretingError PreparedDependentDeclaration]` and `memoClosedImplementation :: Maybe (Either InterpretingError InterpretedValue)`.
  - Populated uniformly in `buildDeclarationScope` and `tieFrameDeclarations`, and reset cleanly in `retainPreparedWrapper`.
  - Strictly gated on `null resolving` for both memo reads and memo installations (never caches provisionally-seeded evaluations; prevents `<<loop>>` on cyclic definitions).
  - Caches pre-application `implementationValue` (before `applyDeclarationCallableToValues` and `withFunctionSyntax`):
    - Zero-capture source declarations (`null captures`): memoize unconditionally when `null resolving`.
    - Parameterized source declarations (`not (null captures)`): memoize when `null resolving` and `decideCaptureReference ... == DecisionRefuted` (`PR 2C`).
  - Reused across `evaluateDependentDeclarationPayload`, `prepareSelectedDeclarationBranch`, and canonical evidence preparation.

---

## Phase 4 — Parser Bug Fixes, Pipeline Unification, `Stack/Machine.hs` Split & Outer Monads

### PR 4A — Parser, Canonical Parser & Standalone Bug Fixes
1. **Critical parser regression (`app/Parsing.hs:424–434`)**: Restore `notFollowedBy (try dependentArgumentStart)` in `assignmentEitherExpressionWith` so `False := 0 | True := 1` parses as `(False := 0) | (True := 1)` instead of `False := (0 | (True := 1))` (retaining `eitherExpressionWithOperator`).
2. **Reverse-specification parsing (`app/Parsing.hs:351–371`)**: Fix `reverseSpecificationAfter` to emit `ReverseMapSpecification target source` and parse `source <- parenthesizedOrReverse`.
3. **Canonical parser digit-prefixed identifier lexing (`app/CanonicalParsing.hs:84–90`)**: Add `notFollowedBy (satisfy isIdentifierCharacter)` after `Lexer.decimal` in `astAtomicExpressionToken` so `0abc` is not split into `0` + `abc`.
4. **Block specification preservation (`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs`)**: Return `Right source` instead of `Right target` in `specifyExpressionBlock` (sharing `specifyByDecision` with `DeclarationExpression.hs`).
5. **Canonical equality in `optionalAssignmentValue` (`src/DatraTypes/Evaluation/Value/Semantics.hs`)**: Replace raw `sourceType == sourceMissing` with `canonicalResultsProveEqual sourceType sourceMissing`.
6. **Distinct child evaluation identities (`app/Evaluation/Expression.hs`, `Syntax.hs`, `Inverse.hs`)**: Fix reused child-identity `0` sites (`interpretProtectedValues`/`interpretProtectedAtlasMap` indexed traversal, `Conditional`, `MapAccess` lazy prefix, `withReferencedDeclarationBranch`, `Syntax.hs:80`, `Inverse.hs:96`).
7. **Strict file IO & local-over-bundled module precedence (`app/LibraryFiles.hs`, `app/ModuleInputs.hs`, `app/cli/Main.hs`)**: Replace lazy `readFile` inside `try` (`LibraryFiles.hs:28`, `cli/Main.hs:378`) with `System.IO.readFile'`; in `resolveModuleInput` (`ModuleInputs.hs:75–84`), check `resolveFileModule` before `bundledLibrary`, falling back only when the local path does not exist (preserving permission errors and missing-local-path diagnostics).
8. **CLI diagnostics & locale (`app/cli/Main.hs`)**: Route all 3 `canonicalValueText` failures (`Build`, `Evaluate`, `InterpretAst`) through `diagnosticOrFail` instead of `show`; wire `localeOption` into `GenerateAst`.
9. **Localization fixes (`src/DatraLanguage/Diagnostics/Locales/`)**: Translate Romanian `valueKind FunctionValueKind = "funcție"`; render `LookupRequiresString` via `valueKind kind` in both English and Romanian.

### PR 4B — Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split, Outer Monads & Cleanup
- **Single parse+rewrite pipeline (`app/Interpreting/Rewrite.hs`)**: Move `rewriteDatraSourceInScope` & `parseAndRewriteDatraSourceInScope` below `StandardLibrary.hs` so `StandardLibrary.hs`, `ModuleInputs.hs`, `Interpreting/Source.hs`, and `cli/Main.hs` share one authority (preserving `Main.hs`'s intentional module-vs-raw-source error ordering when `--module` is supplied).
- **`SyntaxRewriting/Stack/Machine.hs` & `Stack/Container.hs` cleanup**: Split `Stack/Machine.hs` (885 LoC) into candidate search vs. container engine; remove the `UnadmittedSequenceDeclarations` side-channel, `askMode` hooks (4 sites), and `reverse frames`; eliminate quadratic `tieContainerSlots` / `buildCursors` in `Stack/Container.hs:154–256`; separate fallback rejection policy from declaration admission in `SyntaxRewriting/Admission.hs`.
- **Outer pipeline monads**: `ExceptT ModuleInputFailure IO` (`foldM`) in `ModuleInputs.hs`; `MaybeT IO` in `LibraryFiles.hs`; `ExceptT ParseFailure IO` in `Interpreting/Source.hs`; `CommonOptions`, `CliM = ReaderT CliContext IO`, and shared `writeEvaluatedValue` in `cli/Main.hs` (adding `transformers` to `exe:datra-haskell`).
- **Pure-helper relocation & bootstrap cleanup**: Move `liftMaybeResult`/`unconsList` out of `Expression.hs` and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` out of `Declaration/Projection.hs` to their owning value modules; retire `DatraLanguage/AST/Reserved/Bootstrap.hs` (36 LoC) once canonical AST forms finish migrating to `DatraHost` hooks.

---

## Regression Tests & PR Checklist

- [ ] **PR 1A.1 — Sealed `DatraTypes.Strings` Core, Dead-Code/Orphan Deletion, `StringLang`, `CardinalityWitness` & Soundness Fixes**
  - `datra-types-test` compiles and passes (`OwnedAtlasInsertion`).
  - **Ownership & encapsulation guards**: `Strings.Internal.*` live in Cabal `other-modules` (inaccessible to `app/`/`test/`); 7 dead modules (`AsciiMap`, `AsciiString`, `SimpleIdentifierType`, `DependentArgumentType`, `AtlasMapSubfederation`, `SpecificationOperator`, `EllipsisInsertion`), `Evaluation/Eval.hs` + `testEval`, `ToString.toStringValue`/`templateValue`/`stringConversionIsIdentity`, `TemplateForm`/`templateHoles`, `HostIdentifierNames`/`dependentArgumentTypeValue`, `CharacterDependentSum`/`NaturalLiteralDependentSum`/`finiteDependentSumElementType`/`finiteDependentSumView`, `Evaluation/Specification/String.hs`, `StringImage`, `makeAsciiString`, `asciiStringFromInterpretedMap`, and `RangeSelection.hs` `ord` mapping deleted; zero `ord`/`chr`/`AsciiStringForm`/`CanonicalAsciiString` escape hatches outside `Strings.Internal.*`.
  - **Representation & algebraic laws (stdlib-independent + `std.datra`)**:
    - Empty string = empty list: `"" == ()`, `isEmptyMap "" == True`, `"" , "a" == "a"`, `"a" , "" == "a"`, `"" , (1; 2) == (1; 2)`, `"" of List Bool`, `"" of List Never`, `"" of List Char`, `"" of Str`, `not ("" of InhabitedStr)`, `len "" == 0`, `"" !? f == nothing`, `() | Str` rejected, `() | InhabitedStr` accepted.
    - `Char` & indexing (`x of List T => x[0] of T`): `"a" of Char`, `not (97 of Char)`, `"a" | 97` disjoint, `"abc"[0] == "a"`, `"abc"[0] of Char`, `"abc"[1..3] == "bc"`, `"abc"[2..2] == ""`, `"abc" == >< ("a"; "b"; "c")`, `"abc" !? f == Just ("a"; "bc")`, `""[0]` -> `AccessRejected`, `""[0..0] == ""`, `""[0..+] == ""`, `fun ("hi:", this)[0..7] == "hi:hi:hi"`.
    - Byte bounds (`0..255`): `"\0"` and `"\255"` accepted; `"\x100"` rejected across literals, `$("...")`, templates, and `Char`.
    - `listTypeValue`: `"abc" ~> List Bool`, `"abc" ~> List Int`, `"abc" ~> List Never`, and `$"x%Nat" ~> List Bool` fail while `"abc" ~> List Char`, `"abc" ~> List Str`, and `"" ~> List Bool` succeed.
  - **Parameterized `DependentSumSemantics`/`CanonicalDependentSum`**: `Char /= NaturalLiteral`, `List Char /= List Nat`, `List Char /= Stream Char`, `Str /= >< (List Nat)`, `Char | NaturalLiteral` disjoint, `List (0..5) of List Nat` proves, `List Nat of List (0..5)` refutes.
  - **`StringLang` soundness, extensionality & performance**:
    - `("a", NaturalLiteral) | "a0"`, `("a", ("b" | "c")) | "ab"`, `("a", NaturalLiteral) | Str`, and `("a", NaturalLiteral) | $"a%Nat"` rejected as overlapping.
    - `NaturalLiteral of ("a", NaturalLiteral)`, `$"%Nat" of ("a", $"%Nat")`, and `Str of ("a", Str)` refuted.
    - `("a" | "b") of InhabitedStr`, `NaturalLiteral of InhabitedStr`, `$"a%Nat" of InhabitedStr`, `("a", ("b", Str)) == ("ab", Str)`, `("a", $"b%Nat") == ("ab", $"%Nat")`, `$"%(0 | 1)" == ("0" | "1")`, `$"%Nat" == NaturalLiteral`, `("1", NaturalLiteral) of NaturalLiteral`, `$"x%(0..5)" of $"x%Nat"` (proves), `$"x%Nat" of $"x%(0..5)"` (refutes), `$"a%Nat" of NaturalLiteral` (refutes), `("0" | false) of (NaturalLiteral | Bool)` (proves), and `("%Nat" , "%Nat")` / `NaturalLiteral , NaturalLiteral` all decide cleanly.
    - `("a" | "ab"), ("bc" | "c")` has exact deduplicated cardinality 3; `genericNameIsPrivate` returns `True` on `$"_a%Nat" | $"_b%Nat"` and `False` on `$"_a%Nat" | $"b%Nat"`; depth-20 nested string concatenation matches in linear time (no exponential `listSplits` blowup).
  - **`CardinalityWitness`**: never falsely certifies a length $\ge 3$ family with `v0 == v1 /= v2` as `CardSingleton`; `^$"_T%Nat"` succeeds; `ResultContract` consistent.
- [ ] **PR 1A.2 — Typed `StringTemplate` AST, Unified `StringCodec`, Opaque `CompiledStringTemplate`, `TemplateNames`/`ToString` Absorption & `app/` Consolidation**
  - **Import-graph & structural isolation**: `StringTemplateInterpolation` is a typed literal-vs-interpolation sum; `Strings.Internal.Codec` does not import `Evaluation/Presentation.hs`; `Evaluation/ToString.hs` and all ~315 LoC of `TemplateNames.hs` spelling-shape heuristics deleted (~75 LoC structural ordinal-product retained); `Exact.hs` and decimal codecs relocated into `Strings.Internal.*`; `canonicalDeclarationDescriptorText` and `Projection.hs:99,168` fake `IdentifierReference` synthesis deleted.
  - **Semantic interpolation & codecs**: `let five := 5; "%five" == "5"` and `let five := 5; "%(five | true)"` yields `"5" | "true"` (no `DeclarationPresentation` leak); `"%($up)" == "up"` agrees with `"%($up | $down)"`; singleton-in-union captures (`"%(0 | true)"`, `"%(0 | 1)"`, `"%(nothing | 1)"`, `"%(Infinity | -Infinity)"`) and `$("a b")` admitted and round-trip decoded consistently.
  - **Unambiguous concatenation**: `$"x%(\$"a%Nat" | \$"b%Nat")y"`, `$"%(\$"a%Nat" | Nat)"`, and `-5..-1 | NaturalLiteral` accepted; genuinely ambiguous `$"%Str%Str"` and `$"%Nat%Nat"` rejected with `AmbiguousStringTemplate`.
  - **Single `StringTemplateForm CompiledStringTemplate` (`StringTemplateValueKind`)**; `compileStringTemplate` unifies all 4 `app/` walkers (`$"arg%(2+2)"` folds consistently in expressions and declaration branches); `Lookup` accepts `~("a" | "b")` and `~$"arg%Nat"`; `Numerical.hs` infinity/decimal predicates deduplicated.
- [ ] **PR 1A.3 — Presentation/Identifier Hygiene, Host Hook Decoupling, Backtick Templates, `SyntaxCapture` & Test Cleanup**
  - `$up` renders as `"$up"` (not `"$(up)"`); `IntLimit | "none"` renders cleanly; hardcoded `"Infinity"` (`Presentation.hs:49,61`), `"up"`/`"down"` (`DatraTypes.hs:1057–1061`), and `AST.stringType = IdentifierReference "Str"` (`AST/Syntax.hs:82–83`) removed/parameterized; `dependentDeclarationSingletonName` string re-lookup (`Scope.hs:300–306`/`Module.hs:46–48`) deleted; `DeclarationPresentation` separated from `SimpleIdentifierString`; `IdentifierErasure.hs` folded; `IdentifierStringMismatch` carries raw names and `FunctionSpecificationUndecidable` uses `canonicalValueText`; locales share `renderValuePresentation`.
  - `splitDecimalIntegerPrefix`, `Parsing.hs` `templateConcatenation`, `\?` escape, and parse-time backtick Cartesian flattening (`StringParsing.hs:82–180`) deleted; `StringTemplate` uses a structural canonical AST form; 256-byte escape round-trip property passes; `\r\n` terminates string `#` comments; `"a", "b"[0]` and `$a, $b, 3` parse via `mapOperatorTable`; backtick templates preserve structure and `%( x )` spacing; `SyntaxCapture` removes `AsciiStringLiteral`/`StringTemplate` arms from `DependentArgumentAST`, accepts structural `IdentifierExpression` in `IdentifierExpressionAST`, and deletes `EitherForm` list heuristics & `AtlasMap []` probing; stale `IdenStr`/`$ident` tests migrated.
- [ ] **PR 1B — Per-Branch Lazy `DeclarationNameEvidence`, Structural AST Matching, `WholeCaptureExtent`, Stale-Knot Fixes & Canonical/Block Policy**
  - `SyntaxRegion.hs` (260 LoC) and `Matching.hs` char-cursor/space-surgery (68 LoC) deleted (zero `renderSourceExpression`/`renderIdentifierString` calls during syntax matching); `scopedIdentifierMatchingBranches`/`identifierExpressionMatchingBranches`/`nameCandidates` deleted; `RuleDeclarationAdmission` and literal singletons skip `StringFederation` skeletons; `attachCanonicalWitness` stops eagerly calling `projectDeclarationSourceName`.
  - `WholeCaptureExtent` skips non-matching root non-applications without failing or triggering eager `observeSemantic`, while committed `ProperCaptureExtent` rejections fail.
  - Sibling branches remain unevaluated on branch selection, projection, and closure resolution; admitted declarations close over completed scopes; `retainPreparedWrapper` never leaks stale evidence; all remaining baseline test failures (#2–#5, including `AST.booleanType` presentation) resolved (**full suite green**).
- [ ] **PR 1C — Singleton-RHS Rule Flip (`a : b` vs. `a := b`)** *(provisional)*
  - `a : b` rejects singleton `b` (`a : 1`, `a : "x"`, `a : 0..0`) and accepts non-singleton `b` (`a : Nat`, `a : 0..1`); `a := b` accepts singleton `b`.
- [ ] **PR 1D — Unify `DependentArgument` into `DependentDeclaration` (Bidirectional `it` + General Names)** *(provisional)*
  - Bidirectional `it` on LHS and RHS verified; all stale singleton-name representations deleted.
  - Non-singleton/template named entries work across: `$"a_{Nat}" : Nat == $"a_{Nat}" : Nat`, `$("a" | "b")`, `1 ~> ($"_a" | $"_b") : Nat`, `($"_a" | $"_b") : Nat of Nat`, `($"a" | $"b")? : Nat`, `(1, 2) ~> (($"a" | $"b") : Nat, c : Nat)`, `($"a" | $"b") : 1 of a : 1` refutation, `(($"a" | $"b") : Nat), (($"c" | $"d") : Nat)`, `(a : Nat) | (($"a" | $"b") : Nat)` overlap, `ResultContract`, `OrdinalIndexedFamily` product order on `($"a" | $"b") : (0 to 2)`, `~("a" | "b")` & dynamic `scopeLookupKeys`, multi-name capture slots `%(($"a" | $"b") : Nat)`, and tagged inversion.
- [ ] **PR 1E — Uniform `StringLang`-Keyed `NamedMapView`** *(provisional)*
  - `.field` works uniformly across finite and transfinite named maps (`x := v`, `($"a" | $"b") : Nat`, `$"a_{Nat}" : T`, `ArgumentativeMap`, `AtlasMap`, `ConcatenatedMap`, `Either`, `Specification`, blocks); unnamed maps return `NamedFieldNotFound`; `NamedFieldMapNotInspectable` and `NamedAccessRequiresFiniteMap` retired.
- [ ] **PR 2A — Generic Scoping, `GenericNames` & `^T` Protection**
  - Dynamic/multi-branch/template generic binders shadow outer generics without `domainGenericStaticNames`; `genericNameIsPrivate` catches private members in multi-branch optional generic families; ordinary params do not shadow in `domain`/`codomain` or non-block bodies; `^T` protection holds on dynamic, nested-map, and `EitherType` parameters; `inferGenericArgument` and `isSubfederation` propagate errors and `DecisionUndecidable`.
- [ ] **PR 2B — Lean `ClosureContext` & Removal of `ClosureSelf` / `selfRecursive`**
  - Self-recursive (direct, multi-branch, template, qualified `M.f`) and mutually recursive declarations preserve references and terminate without `_this 0` rewriting; `let name := (person : Person -> Str) (do person.name)` remains valid; `Fun` `this` and `CallerProvider` never `<<loop>>` or eagerly evaluate; ambient branch captures, local template shadowing, `EitherType` domains, and `UnresolvedFunctionSource` degradation verified.
- [ ] **PR 2C — Shared Authorities, `Inverse.hs`, `Recursion.hs` & `Identifier.hs`**
  - Capture slot `"it"` shadows contextual `it`; `_it` at `itDepth > 0`, `childScopeOpensProvider`, `BlockCapture`, and `isBlockCaptureTarget` respected; `decideCaptureReference` distinguishes capture-independent vs. dynamic `Lookup`/`_it`/unqualified heads; `lazyRecursivePrefix` handles `this`, zero-capture aliases, multi-branch heads, and `SyntaxBoundary`.
- [ ] **PR 3A — Unified `EvalM`, Acyclic `Declaration`/`Function`/`Scope` Splits & Telescope Collapse**
  - All laziness/cyclic-knot invariants preserved under `EvalM`; collapsed generic telescope walk evaluates parameter annotations once per call while preserving `^T` protection (`authorizeProtectedValue` before `specifyValues`); `DatraHost`/`Module` decoupled from `Expression.hs`.
- [ ] **PR 3B — Per-Scope Lazy `DeclarationEvaluationMemo` (Issue 3)**
  - Cyclic `let` chains (zero-capture and capture-independent parameterized RHS, e.g. `from`/`range`) run in linear work; cyclic errors report without `<<loop>>`; memoization disabled when `decideCaptureReference /= DecisionRefuted`.
- [ ] **PR 4A — Parser, Canonical Parser & Standalone Bug Fixes**
  - `False := 0 | True := 1`, right-associative `(a) <~ (b) <~ (c)`, `0abc` canonical lexing, `specifyExpressionBlock`, distinct child identities, local-over-bundled precedence with permission errors, localized `LookupRequiresString`/`FunctionValueKind`, CLI `canonicalValueText` diagnostics & `--locale`.
- [ ] **PR 4B — Unified Parse/Rewrite Pipeline, `Stack/Machine.hs` Split & Outer Monads**
  - Single `Interpreting/Rewrite.hs`, split `Stack/Machine.hs` + non-quadratic `Stack/Container.hs`, `ExceptT`/`MaybeT`/`CliM`, final full `cabal test all -f-liquid` verification.
