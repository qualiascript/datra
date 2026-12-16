# Evaluation, String Algebra, Declaration Unification, Closure, and Runtime Refactoring Plan

This document specifies the architectural guardrails, separation boundaries, baseline known test failures, and PR-sized implementation plan across `src/`, `app/`, and `test/`:

- **Phase 1A (`PR 1A.1` – `PR 1A.3`)**: Assertive string-subsystem refactor — dead/orphaned string & `TemplateForm` removal, nullary `DependentSumSemantics` & string subfederation/disjointness/collection soundness fixes, unified 256-bit `StringLang` + `CardinalityWitness` + `StringCodec` authorities, `StringTemplateForm` unification, presentation/identifier/escape/parsing alignment, and `datra-types-test` compile fix (~1,100–1,350 net production LoC removed).
- **Phase 1B (`PR 1B`)**: Per-branch lazy `DeclarationNameEvidence`, stale-knot fixes, `WholeCaptureExtent` lexical-skip vs. committed-rejection separation, and canonical/block policy (clearing all remaining baseline test failures before declaration unification).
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

## Phase 1A — Complete String Subsystem Refactor (`src/DatraLanguage/`, `src/DatraTypes/`, `app/`)

The string subsystem is currently fragmented across 4 value forms (`AsciiStringForm`, `IdentifierExpressionForm`, `ToStringForm`, `TemplateForm`), 2 dead core modules (`AsciiMap`, `AsciiString`), 10+ ad hoc recursive traversals in `Evaluation/Specification/String.hs`, 4 disagreeing capture classifiers across `ToString.hs` and `TemplateNames.hs`, 209 LoC of ad hoc spelling-shape/image heuristics in `TemplateNames.hs`, and 4-way duplicated template-segment walking in `app/`. Phase 1A replaces all of these with three composable authorities (`StringLang`, `CardinalityWitness`, `StringCodec`), fixes every string soundness bug discovered in the codebase audit, and deletes all superseded pathways in place.

### Decision Principles for the String Refactor

Every design and implementation choice in Phase 1A must satisfy these rules:

1. **One Algebraic Authority Per Responsibility**:
   - **String set algebra (`StringLang`)**: Membership, emptiness, inclusion (`of`), extensional equality (`==`), disjointness with shortest witness (`|`, `OverlappingNames`), exact deduplicated cardinality/witnesses, privacy (`_`-prefix), and unambiguous concatenation all flow through one `StringLang` engine. No caller may inspect prefix/suffix/allowed-character heuristics or manually recurse over string `InterpretedValue` shapes.
   - **Interpolation & capture decoding (`StringCodec`)**: Forward interpolation text, inverse capture decoding, domain `StringLang`, and ordinal family all come from one codec table. Expression templates, declaration branch templates, lookup queries, and `evalValues` must agree on every domain.
   - **Validated byte boundary (`0..255`)**: Every concrete string enters through one validated construction boundary. No internal bypass constructor (`makeAsciiString`) may remain exported.
   - **Single lexical & rendering authority**: Character predicates (`isAsciiCharacter`, `isIdentifierValue`), escape sequences (`ConcreteSyntax`), hardcoded builtin/limit names (`AST/Reserved`), and `renderValuePresentation` each live in one place in `src/DatraLanguage/` or `src/DatraTypes/`.
2. **Delete Old Paths in the Same PR (Zero Coexistence)**:
   - Never keep an old constructor, fallback branch, heuristic helper, or orphaned module alongside its replacement. When `StringLang` lands, `Specification/String.hs`, `StringImage`, and `TemplateForm` are deleted in the same PR; when `StringCodec` lands, `AtomicSpellingShape`, `verifySpellingDisjoint`, `decimalBoundary`, `templateStringImage`, and `supportedCapture` are deleted in the same PR.
3. **Strict Projection Separation**:
   - **Semantic identity** (`ValueSemantics`/`CanonicalResult`), **semantic interpolation text** (`StringCodec`), and **surface/diagnostic presentation** (`Presentation.hs` / `DeclarationPresentation`) must never bleed into one another. `DeclarationPresentation` is strictly an output projection and must never alter evaluated string values, template keys, or error payloads.
4. **Extensionality & Law Preservation Over Representation Artifacts**:
   - Two string federations denoting the same set of strings (e.g. `("a", ("b", Str))` vs `("ab", Str)`, `$"%(0 | 1)"` vs `"0" | "1"`, `$"%Nat"` vs `NaturalLiteral`, `""` vs empty list once settled) must agree under `of`, `==`, `|`, and concatenation. Subfederation and disjointness must dispatch string-producing pairs to `StringLang` **before** structural slot-count (`structuralSlotOrdinal`), `CoalizationForm`, `sequenceOperands`, or `ConcatenatedAtlasMapFederation` rules.
   - Soundness over optimism: every positive proof (`CardSingleton`, `DisjointnessProved`, `DecisionProved`, unambiguous concatenation) must be sound across finite and transfinite domains; fuel exhaustion or `LangOpaque` degrades cleanly to `DecisionUndecidable`, never to false refutation or false proof.
5. **Preserve Structural AST & Grouping Across Phases**:
   - Do not eagerly explode template syntax into exponential Cartesian products at parse time or erase lexical grouping; preserve structured template ASTs and evaluate/expand lazily at semantic demand.
6. **Net LoC Reduction as a Hard Quality Bar**:
   - Phase 1A targets **~1,100–1,350 net production LoC removed** (~1,885–2,035 LoC deleted/replaced vs ~640–780 LoC added across `StringLang`, `CardinalityWitness`, `StringCodec`, and thin hooks). Any helper or type that does not eliminate more duplicated/ad hoc code than it introduces requires explicit justification.
7. **Settle Genuine Semantic Invariants Explicitly & Lock Them With Laws**:
   - Whenever two plausible semantic contracts produce different observable outcomes on a small input, settle the contract explicitly before coding, encode the law directly in the core types/decision procedures, and pair positive and negative regression tests independently of `std.datra`.

---

### Open Semantic Invariants to Settle Before Implementing Phase 1A

The audit surfaced 9 genuine semantic choices where current code is internally contradictory or under-specified. Each choice should be locked down (and encoded as a law in Phase 1A tests) before the corresponding PR:

1. **Empty string `""` vs. empty list/map `()`** *(Critical — impacts `PR 1A.1`)*:
   - **Current contradiction**: `Str := >< (List Char)` where `List T := fun (() | (T; this))`, so logically `""` is the empty list `()`. Today both `"" of Str` and `() of Str` are `true`, `len "" = len () = 0`, `"" !? f = () !? f = nothing`, and `"a" , () = "a"`; yet `"" = ()` is `false`, `isEmptyMap "" == False`, `"" , (1; 2)` fails to reduce to `(1; 2)` (corrupting `MapSemantics` components), and `() + 3 = 3` (`Numerical.hs:368, 421`) while `"" + 3` fails.
   - **Small distinguishing examples**: `"" = ()`, `"" of List Bool`, `"" , (1; 2)`, `"" + 3`, `canonicalValueText ""`.
   - **Options**:
     - **(A — Recommended) Semantic unity (`""` IS `()`)**: `""` has canonical empty-map semantics (`isEmptyMap "" == True`, `"" = ()` is `true`, `"" of List T` is `true` for all `T`, `"" , x = x` and `x , "" = x` universally). Keep `""` surface presentation via `ValuePresentation` only if `"\"\""` rendering is desired when constructed from a string literal; decide separately whether `() + 3 = 3` (empty map as ordinal `0`) applies to `""` or whether `0` and `()` are distinct in arithmetic.
     - **(B) Nominal/distinct empty string**: `""` is strictly a string (distinct from `()`), in which case `() of Str` must become `false` and `"" , ()` / `() , ""` must not silently coerce. (Breaks `Str := >< (List Char)` unless `List` is not the carrier of `Str`.)
2. **`Char` (`0..255`) vs. 1-character string (`"a"`) vs. string indexing (`"abc"[0]`)** *(Critical — impacts `PR 1A.1`)*:
   - **Current contradiction**: `Char := Datra.Char` (`0..255` `Natural`), so `97 of Char = true` and `"a" of Char = false`; `makeAsciiString "abc"` stores `[Natural 97, 98, 99]` in `InterpretedMap` and `orderedAtlasMapView`; YET `finishAccess` (`Access.hs:430–434`) wraps any finite slice of `AsciiStringForm` back into `AsciiStringForm`, so `"abc"[0] = "a"` (`"abc"[0] of Char = false`, violating `x of List T => x[0] of T`!), while `(97; 98; 99) of Str = true` yet `"abc" = (97; 98; 99)` is `false`.
   - **Small distinguishing examples**: `"abc"[0]`, `"abc"[0] of Char`, `"a" of Char`, `97 of Char`, `"a" = 97`, `Str | Nat` disjointness.
   - **Options**:
     - **(A — Recommended) `Char` is a distinct 1-byte character domain (1-char string = `Char`, disjoint from `Nat`)**: `"a" of Char = true`, `97 of Char = false`, `"abc"[0] = "a"` (`of Char = true`), `"abc" = >< ("a"; "b"; "c")`, `Str := >< (List Char)` holds extensionally, `"abc" of List Nat = false`, and `Str | Nat` is disjoint on all nonempty strings. Byte-code conversion (`ord`/`chr`) becomes an explicit operation rather than silent identity with `Nat`.
     - **(B) `Char` remains `0..255` (`Natural`) and `"abc"[0] = 97`**: Fix `finishAccess` so singleton index access on `AsciiStringForm` yields `Char` (`97`), while range access `"abc"[0..1]` yields `"a"`. Note: under Atlas singleton-sequence erasure (`T; () = T`), if `"a" = 97`, `Str` and `Nat` overlap on `0..255`, breaking `Str | Nat` unions unless strings carry a distinct semantic tag (which breaks extensional `Str := >< (List Char)`).
     - **(C) `Str` is a primitive byte-sequence carrier distinct from `List Char`**: `"abc"[0] = "a"`, `97 of Char = true`, `(97; 98; 99) of Str = false`, `"abc" of List T = false` (except 1-element `List Str`). Requires redefining `Str` in `std.datra` rather than `>< (List Char)`.
3. **Out-of-bounds singleton access on empty strings/maps (`""[0]`, `()[0]`)** *(impacts `PR 1A.1`)*:
   - **Current behavior**: `Access.hs:495` short-circuits `sourceOrderType == 0 -> Right emptyInterpretedMap` before `validateAccessSelection`, so `""[0]` returns `""` instead of `AccessRejected`.
   - **Recommendation**: Reject out-of-bounds singleton index access (`""[0]` -> `AccessRejected`) while keeping range slicing (`""[0..0]`, `""[0..+]`) clipping cleanly to empty.
4. **String concatenation with `Char`, empty maps, other maps, and non-total templates** *(impacts `PR 1A.1`)*:
   - **Small distinguishing examples**: `"a" , "b"`, `"a" , ()`, `"" , (1; 2)`, `"a" , 98`, `"%Nat" , "%Nat"`, `NaturalLiteral , NaturalLiteral`.
   - **Recommendation**: Concatenation of any two string-producing federations (concrete strings, templates, `NaturalLiteral`, `Str`, `InhabitedStr`, `Char` under Option 2A) produces a string federation governed by `StringLang` concatenation (fixing `"%Nat" , "%Nat"` and `NaturalLiteral , NaturalLiteral`); empty map/string is the universal neutral element under Option 1A; mixing strings with non-string maps produces ordinary map concatenation without silent coercion.
5. **Interpolation of `IdentifierExpression` (`"%($up)"` vs. `"%($up | $down)"`)** *(impacts `PR 1A.2`)*:
   - **Current contradiction**: `"%($up)"` evaluates to `"$(up)"` (singleton via `constantStringText` -> broken `Presentation.hs:52–53`), while `"%($up | $down)"` evaluates to `"up" | "down"` (via `captureNameText`).
   - **Recommendation**: Both singleton and union `IdentifierExpression` interpolation use `StringCodec` and project to the identifier's underlying text (`"up"`), keeping `$up` strictly for surface source presentation (`Presentation.hs`).
6. **`DeclarationPresentation` vs. semantic interpolation (`let five := 5; "%five"`)** *(impacts `PR 1A.2`)*:
   - **Current contradiction**: `constantStringText` calls `canonicalValueText`, which prefers `DeclarationPresentation`, so `"%five"` evaluates to `"five"` while inside `"%Int"` it evaluates to `"5"`.
   - **Recommendation**: String interpolation ALWAYS projects semantic value via `StringCodec` (`"%five"` == `"5"`). `DeclarationPresentation` is strictly for user-facing / diagnostic / `@val` presentation.
7. **Lexical scope of `IdentifierExpression` (`$("a b")` and `"%(0 | true)"`)** *(impacts `PR 1A.2`)*:
   - **Current contradictions**:
     - `interpretIdentifierExpression` admits `$("a b")` (arbitrary ASCII string), `captureSpellingShapes` admits it, yet `decodeTemplateCapture` rejects `"a b"` via `isIdentifierValue`.
     - `ToString.supportedCapture` rejects singleton-in-union captures like `"%(0 | true)"`, `"%(0 | 1)"`, `"%(nothing | 1)"`, `"%(Infinity | -Infinity)"`, whereas `TemplateNames.hs` already handles them.
   - **Recommendation**: Allow any valid 8-bit ASCII string in `$("...")` (matching Datra's general string-keyed identifiers such as `$"a b" := 1` and removing the spurious `isIdentifierValue` guard in `decodeTemplateCapture` while keeping `SimpleIdentifierString` strictly for validated bare identifiers); admit any finite union of `StringCodec`-supported total or federated domains uniformly.
8. **Fate of `Evaluation/Eval.hs` (`evalValues`)** *(impacts `PR 1A.2`)*:
   - **Current state**: Zero production callers in `src/` or `app/` (only 3 test callers in `DatraInterpretingTests.hs`); broken on total non-string targets (indexes char 1 of `"7"` / `"77"`).
   - **Recommendation**: If `evalValues` is a planned host primitive for typed string decoding, rewrite it in ~10 LoC directly on `StringCodec` + `CardinalityWitness` (removing `templateValue` and char-1 indexing); if it is superseded by `specifyValues` against string templates, delete `Eval.hs` and migrate its 3 tests to template specification.
9. **Backtick literal template representation (`app/StringParsing.hs`) & `SyntaxCapture` AST shapes** *(impacts `PR 1A.3`)*:
   - **Current state**: `StringParsing.hs` expands backtick `|`/`?` templates into an exponential Cartesian product at parse time (269 LoC), erasing grouping/round-trip structure and duplicating `DependentDeclaration.hs:86–115`; `SyntaxCapture.hs:111–112` accepts bare `IdentifierReference` for `DependentArgumentAST` (contradicting `DatraTypesTests.hs:547–549`) and rejects `$x` for `IdentifierExpressionAST`.
   - **Recommendation**: Represent backtick templates structurally (preserving `|` and `?` grouping without parse-time Cartesian blowup) or unify on a single branch-expansion utility shared with `DependentDeclaration.hs` if eager branch lists remain required; fix `SyntaxCapture` so `DependentArgumentAST` requires an actual dependent argument / assignment (unwrapping `SyntaxBoundary`) and `IdentifierExpressionAST` accepts `IdentifierExpression` / `AsciiStringLiteral` / `StringTemplate` / `IdentifierReference` consistently.

---

### Stale-Pathway Removal Manifest & LoC Budget

Every item below is deleted or replaced in place during Phase 1A (never left behind as a fallback):

| Subsystem / File(s) | Stale / Duplicated Symbols & Pathways to Remove | Est. LoC Removed | Target PR |
|---|---|---:|---|
| `src/DatraTypes/Strings/AsciiMap.hs`, `AsciiString.hs` (+ `.cabal` & dead tests) | Entire unused core `AsciiMap`/`AsciiString` stack (0 production callers, 0 Lean-alignment refs) | 358 (+104 test) | `PR 1A.1` |
| `src/DatraTypes/Identifiers/SimpleIdentifierType.hs`, `DependentArgumentType.hs` (+ `.cabal`) | Orphaned identifier-type modules (0 production callers) | 98 | `PR 1A.1` |
| `Evaluation/ToString.hs`, `Value.hs`, `Value/Semantics.hs`, `Specification/Projection.hs`, `String.hs`, `Composition.hs`, `Federation/Structure.hs`, `Map.hs`, `ResultContract.hs`, `RangeSelection.hs`, `DatraTypes.hs` | Dead `TemplateForm`, `templateValue`, `templateHoles`, `combineHoles`, `TemplateSemantics`, `CanonicalTemplate`, and 11 dead arms | ~110 | `PR 1A.1` |
| `Evaluation/Specification/String.hs` (422) + `Specification/Decision.hs` (`StringImage`, 17) | All 10 ad hoc recursive string traversals, dead `federationProducesStrings`, dead `isNaturalLiteralType` arm, dead `selectCharacters`/`selectConcatenatedCharacters`, exponential `listSplits`, heuristic `decideStringImageOverlap` | 439 | `PR 1A.1` |
| `Evaluation/ValueImage.hs`, `Evaluation/Either.hs`, `DatraTypes.hs` | `domainDistinctRepresentatives`, `templateDistinctRepresentatives`, `federationRepresentative`, manual `EitherForm` string-overlap distribution, `naturalLiteralTypeValue` hand-rolled `validate` + fake `ToStringForm` `staticTarget` | ~104 | `PR 1A.1` |
| `Evaluation/TemplateNames.hs`, `Evaluation/ToString.hs`, `Evaluation/Numerical.hs`, `Evaluation/Eval.hs` | `AtomicSpellingShape`, `proveStructuralInjectivity`, `verifySpellingDisjoint`, `decimalBoundary`, `templateStringImage`, `captureAllowed`, `supportedCapture`, duplicate `decodeTemplateCapture`/`captureOrdinalFamily` dispatch, duplicate `domainIncludes*Infinity` vs `integerLimitNameImage`, `ToStringForm`/`ToStringSemantics` split, broken `evalValues` plumbing | ~450 | `PR 1A.2` |
| `app/Evaluation/Expression/StringTemplate.hs`, `Declaration/Branch.hs`, `Inverse.hs`, `Scope.hs`, `Expression/Template.hs`, `Function/Generics.hs`, `Expression/Lookup.hs` | 4-way duplicated template-segment walking, `canonicalDeclarationDescriptorText`, ad hoc `prepareGenericBinders` string normalization, narrow `Lookup` string dispatch | ~120 | `PR 1A.2` |
| `DatraLanguage/Identifier.hs`, `Evaluation/IdentifierErasure.hs`, `Pretty.hs`, `AST/Source.hs`, `Diagnostics/Locales/*`, `Evaluation/SyntaxCapture.hs`, `app/Parsing.hs`, `app/StringParsing.hs` | Dead `splitDecimalIntegerPrefix`, redundant `IdentifierErasure.hs` alias, `Parsing.hs` `templateConcatenation`, `StringParsing.hs` `\?` escape & duplicated `join`/parse-time Cartesian expansion, duplicate `expressionStringLiteral` / `renderValuePresentation` / `isAsciiCharacter` / hardcoded `"Infinity"`/`"-Infinity"`/`"up"`/`"down"`/`"Str"`, `SyntaxCapture` `EitherForm` list heuristic & dummy `AtlasMap []` probe | ~250–355 | `PR 1A.3` |
| **Totals** | **~1,885–2,035 LoC removed/replaced vs. ~640–780 LoC added (`StringLang` ~320, `CardinalityWitness` ~90, `StringCodec` ~160, hooks ~140)** | **Net: −1,100 to −1,350 LoC** | **Phase 1A** |

---

### PR 1A.1 — Core Soundness Fixes, Dead-Code/Orphan Deletion, 256-Bit `StringLang` & `CardinalityWitness`

- **Restore `datra-types-test` (`test/DatraTypesTests.hs:1578–1594`)**: Update `withAtlasMorphismImage` call site to 1-arg `OwnedAtlasInsertion` (`ownedInsertionTarget` / `ownedInsertionMapping`) so `datra-types-test` compiles and verifies this PR.
- **Assertive dead-code & orphan deletion**:
  - Delete `src/DatraTypes/Strings/AsciiMap.hs`, `src/DatraTypes/Strings/AsciiString.hs`, `src/DatraTypes/Identifiers/SimpleIdentifierType.hs`, and `src/DatraTypes/Identifiers/DependentArgumentType.hs` (remove from `datra-haskell.cabal` and delete their unused unit tests in `test/DatraTypesTests.hs:966–980, 1802–1894`).
  - Delete unreachable `TemplateForm` (`Value.hs:957`), `TemplateSemantics`, `CanonicalTemplate`, `ToString.templateValue`, `Projection.templateHoles`/`combineHoles`, and all 11 dead branches across 10 modules (migrating `test/DatraTypesTests.hs:562` to test `provedStringTemplateValue`).
- **Single 8-bit byte authority (`0..255`) & sealed string construction**:
  - Export one `asciiCardinality = 256` / `maxAsciiCode = 255` / `isAsciiByte` authority used across all sites (`DatraLanguage/Identifier.hs`, `Pretty.hs`, `DatraTypes.hs`, `Evaluation/Construction.hs`, `Evaluation/Value.hs`, `Evaluation/StringLang.hs`).
  - Remove the exported unvalidated `makeAsciiString` bypass (`Evaluation/Construction.hs:60–85`, currently bypassed at 14 sites across 8 modules) so every concrete `AsciiString` is validated (`< 256`) at construction.
- **Fix critical nullary `DependentSumSemantics` / `CanonicalDependentSum` soundness bug (`Value/Semantics.hs:145, 204, 259`; `Value.hs:1804–1815`)**:
  - Parameterize `DependentSumSemantics` / `CanonicalDependentSum` by `DependentSumStructure` (carrying distinct tags for `CharacterDependentSum`, `NaturalLiteralDependentSum`, element semantics for `ListDependentSum` / `StreamDependentSum`, and non-comparable `OpaqueDependentSum` for generic existentials).
  - Unblocks previously dead covariant `ListDependentSum` / `StreamDependentSum` subfederation (`Specification/Subfederation.hs:80–93`) and stops `valuesProveEqual`, `==`, `|`, `~>`, and `finiteDependentSumView` from collapsing `Char`, `NaturalLiteral`, `List T`, `Stream T`, and `Str` vs `>< (List Nat)`.
- **Unified Regular/Template String Language IR (`StringLang` + 256-bit `CharSet`)**:
  ```haskell
  data StringLang
    = LangEmpty
    | LangLiteral String
    | LangCharSet CharSet                 -- 256-bit (4 x Word64) Datra byte bitset
    | LangConcat [StringLang]
    | LangUnion [StringLang]
    | LangRepeat Natural StringLang       -- L^{\ge k} (e.g. Str = LangRepeat 0 allAscii, InhabitedStr = LangRepeat 1 allAscii)
    | LangOpaque (String -> Decision ())  -- fallback for arbitrary DependentSum predicates
  ```
  - Single compiler `stringLanguageOf :: InterpretedValue -> Maybe StringLang` compiling `Never`, concrete strings, `Char`, `Str`, `InhabitedStr`, `List>=k Char`, `NaturalLiteral` (`"0" | [1-9][0-9]*`), `Nat`, `Int`, `IntLimit`, `IdentifierExpression`, `Bool`, `EitherForm`, `ConcatenatedMapForm`, `CoalizationForm`, `SpecificationForm`, `FederationSpecificationForm`, `StringTemplate`, and finite/half-infinite integer intervals (in $O(\log_{10} |N|)$ nodes, without enumeration) into `StringLang`.
  - Replace payloadless `StringTemplateAtlasMapFederation` (`Value.hs:1600`) with a typed `StringFederationAtlasMapFederation` carrying its compiled `StringLang` (giving `naturalLiteralTypeValue` its real `StringLang` instead of a fake `ToStringForm` `staticTarget` and fixing `ResultContract.hs:28–29, 61–64`).
  - Provide one Brzozowski-derivative engine over character equivalence classes (minterms, with a fuel guard returning `DecisionUndecidable`) deciding:
    1. **Membership (`s ∈ L`)** in $O(|s|)$ (eliminating exponential $O(n^k)$ `listSplits` and `selectCharacters`; polymorphic `StringInterpolation/Exact.hs` continues to extract concrete template capture tuples).
    2. **Intersection / Disjointness (`L1 ∩ L2 = ∅?`)** returning the shortest concrete overlap witness `String`.
    3. **Inclusion (`L1 ⊆ L2`, i.e., `of`)** and **Extensional Equality (`L1 == L2`)** via $L_1 \cap \overline{L_2} = \emptyset$.
    4. **Exact Deduplicated Cardinality & Witnesses** (`CardEmpty | CardFinite Natural [String] | CardInfinite String String`) — fixing duplicate concatenation members (`("a" | "ab"), ("bc" | "c")`) corrupting `captureOrdinalFamily` order types and giving guaranteed 2 distinct witnesses for infinite templates (`^$"_T%Nat"`).
    5. **Privacy (`isPrivateLanguage`)**: `L ⊆ "_" · Σ*`, fixing `genericNameIsPrivate` on `$"_a%Nat" | $"_b%Nat"` and `Overload.hs:130–133`.
    6. **Unambiguous concatenation**: product-automaton check on `L_0 · ... · L_k` (ready for `PR 1A.2`).
    7. Fast conservative prefix/suffix/alphabet/length bounds when `LangOpaque` is present.
- **String, collection, disjointness & subfederation soundness fixes wired directly to `StringLang`**:
  - **Dispatch string-producing pairs to `StringLang` first**:
    - In `Either.hs:167–169`: check `stringLanguageOf` **before** `structuralSlotOrdinal` (fixing `("a", NaturalLiteral) | "a0"`, `("a", ("b" | "c")) | "ab"`, `("a", NaturalLiteral) | Str`, and `("a", NaturalLiteral) | $"a%Nat"` falsely returning `DisjointnessProved`).
    - In `TypeFamily/Structural/Subfederation.hs` & `Evaluation/Federation.hs:166–228`: dispatch `stringLanguageOf` pairs via `L1 ⊆ L2` **before** `CoalizationForm`, `sequenceOperands`, `ConcatenatedAtlasMapFederation`, and `decidePrimitiveSubfederation`. Fixes:
      - `NaturalLiteral of ("a", NaturalLiteral)`, `$"%Nat" of ("a", $"%Nat")`, `Str of ("a", Str)` false proofs (`Structural/Subfederation.hs:115–122` treating concat as union).
      - `$"x%(0..5)" of $"x%Nat"`, `$"%Nat" of $"%Int"`, `NaturalLiteral of $"%Nat"`, `$"a%(0 | 1)" == $"a%(1 | 0)"` false refutations (`Federation.hs:228`).
      - `("a" | "b") of InhabitedStr`, `NaturalLiteral of InhabitedStr`, `$"a%Nat" of InhabitedStr` false refutations (`CoalizationForm`/`sequenceOperands` preceding source `EitherForm`).
      - `("a", ("b", Str)) of ("ab", Str)` and `("a", $"b%Nat") of ("ab", $"%Nat")` false refutations (pointwise operand-count mismatch).
      - `$"%(0 | 1)" of ("0" | "1")`, `$"%Nat" == NaturalLiteral`, `$"a%Nat" of NaturalLiteral`, `("1", NaturalLiteral) of NaturalLiteral` false undecidability.
    - In `Specification/Subfederation.hs:100–105`: handle source `EitherForm` **before** `eitherContainsDependentSum` (fixing `("0" | false) of (NaturalLiteral | Bool)`) and use `dependentSumView` consistently.
    - In `Federation.hs:41–164` (`decideFederationConcatenation`): admit string-federation concatenation (fixing `"%Nat" , "%Nat"` and `NaturalLiteral , NaturalLiteral`).
    - Stop accepting strings against uncoalized `(Char; List Char)` without `CoalizationForm` (`Specification/String.hs:306–313` removed).
  - **Fix `listTypeValue` ignoring `elementType` on strings (`src/DatraTypes/DatraTypes.hs:1094`)**: Delete the blind `AsciiStringValueKind -> pure ()` bypass; validate characters / `StringLang` alphabets against `elementType` per the settled Invariants #1 and #2 (rejecting `"abc" ~> List Bool`, `"abc" ~> List Int`, `"abc" ~> List Never`, and `$"x%Nat" ~> List Bool`, while preserving 1-element list fibre `"abc" ~> List Str` and valid `List Char` / `Str`).
  - **Encode settled Invariants #1–#4**: Align `""` vs `()` (`isEmptyMap`, `Value/Semantics.hs`, `Map.hs`, `Overload.hs`, `ArgumentativeMap.hs`, `Function/Generics.hs`), `Char` vs `"abc"[0]` (`Access.hs:429–434`, `DatraTypes.hs:966–973`, `OrdinalIndexedFamily.hs`), `""[0]` out-of-bounds validation (`Access.hs:495`), and `Map.hs:269–273` string concatenation (eliminating `AsciiStringForm` -> `Natural` -> `InterpretedMap` -> `Char` round-trips).
- **Unified Federation Cardinality & Witnesses (`CardinalityWitness`)**:
  ```haskell
  data CardinalityWitness a
    = CardEmpty          -- proved |S| = 0
    | CardSingleton a    -- proved |S| = 1
    | CardMultiple a a   -- proved |S| >= 2 (provably distinct a1 /= a2)
    | CardNonEmpty a     -- proved |S| >= 1, cardinality unknown
    | CardUnknown
  ```
  - Total monoidal union (`EitherForm`, non-strict across branches so one branch with 2+ members succeeds even if the sibling is unknown) and product/concatenation combinators.
  - Sound `OrdinalIndexedFamily` cardinality: order `0` -> `CardEmpty`; order `1` -> `CardSingleton v0`; finite order `n >= 2` scans for any `vi /= v0` (only certifying `CardSingleton` if all `n` elements prove equal); transfinite order ($\ge \omega$) returns `CardMultiple` when proved injective or `v0 /= v1`, and otherwise `CardNonEmpty` (**never** `CardSingleton`).
  - Covers `StringLang` (via exact cardinality/witnesses, unblocking `^$"_T%Nat"` in `Generics.prepareGenericBinders`), `CoalizationForm` (`Int`/`IntLimit`), `Char`, and `NaturalLiteral`.
- **Delete in the same PR**:
  - `Evaluation/Specification/String.hs` (422 LoC), `StringImage` (`Specification/Decision.hs`), `domainDistinctRepresentatives` & `templateDistinctRepresentatives` (`ValueImage.hs:1092–1153`), `federationRepresentative` & manual `EitherForm` string-overlap distribution (`Either.hs:192–199, 291–314`), `naturalLiteralTypeValue`'s hand-rolled validator (`DatraTypes.hs:982–1017`), plus the 4 orphaned modules and dead `TemplateForm` stack above.

### PR 1A.2 — Unified `StringCodec`, `StringTemplateForm`, `TemplateNames`/`ToString` Unification & `app/` Template-Walker Consolidation

- **Single `StringCodec` authority (`src/DatraTypes/Evaluation/StringCodec.hs`)**:
  - One codec table mapping any interpolatable Datra domain (`Str`, `Char`, `NaturalLiteral`, `Nat`, `Int`, `IntLimit`, `Bool`, `IdentifierExpression`, `Nothing`, concrete singletons, nested string templates, and `EitherForm` unions thereof) to `(toText, fromText, textLanguage :: StringLang, ordinalFamily)`.
  - Strictly semantic: `toText` NEVER consults `ValuePresentation` / `DeclarationPresentation` (fixing `let five := 5; "%five"` returning `"five"` instead of `"5"` and fixing `"%($up)"` vs `"%($up | $down)"`).
  - Single decimal-natural / integer-limit parser & formatter shared across `DatraTypes.hs` (`parseNaturalFunctionBody`), `StringCodec.hs`, `Presentation.hs`, and `Numerical.hs`; unify `integerLimitNameImage` (`Numerical.hs:291–304`) with `domainIncludesPositiveInfinity` / `domainIncludesNegativeInfinity` (`Numerical.hs:673–710`).
  - Unify all 4 previously disagreeing capture classifiers (`ToString.supportedCapture`, `TemplateNames.captureSpellingShapes`, `TemplateNames.decodeTemplateCapture`, `TemplateNames.captureOrdinalFamily`) onto `StringCodec`:
    - Admits singleton-in-union captures (`"%(0 | true)"`, `"%(0 | 1)"`, `"%(nothing | 1)"`, `"%(Infinity | -Infinity)"`).
    - Aligns `$("a b")` handling between `interpretIdentifierExpression` and `decodeTemplateCapture` (settled Invariant #7).
    - Proves template injectivity directly via slot-codec injectivity + `StringLang` unambiguous concatenation (fixing false `AmbiguousStringTemplate` rejections on `$"x%(\$"a%Nat" | \$"b%Nat")y"`, `$"%(\$"a%Nat" | Nat)"`, `-5..-1 | NaturalLiteral`, and `LiteralSpelling "-Infinity"`).
- **Collapse `ToStringForm` + `interpretedStringTemplate` into one `StringTemplateForm EvaluatedStringTemplate`**:
  - Eliminate the split between `ValueForm.ToStringForm`, `ToStringSemantics`, `CanonicalToString`, and the auxiliary `interpretedStringTemplate :: Maybe EvaluatedStringTemplate` field (and give string templates a distinct `InterpretedValueKind`, e.g. `StringTemplateValueKind`, so diagnostics and validators never conflate non-total templates with concrete strings).
- **Resolve `evalValues` (`src/DatraTypes/Evaluation/Eval.hs:16–28`)**:
  - Per settled Invariant #8, either rewrite in ~10 LoC directly on `StringCodec` + `CardinalityWitness` (handling constant non-string targets `5`, `12`, `true`, `$up` cleanly without char-1 indexing or `canonicalValueText`) or delete `Eval.hs` and migrate its 3 test cases.
- **Consolidate `app/` template & string-query pathways**:
  - Replace the 4 duplicated template-segment walkers (`app/Evaluation/Expression/StringTemplate.hs`, `app/Evaluation/Declaration/Branch.hs`, `app/Evaluation/Inverse.hs:259–268`, `app/Evaluation/Scope.hs:302–317`) and `canonicalDeclarationDescriptorText` (`app/Evaluation/Expression/Template.hs:39–48`) with one shared template-compilation/folding helper so constant folding (e.g. `$"arg%(2+2)"`) and segment handling agree across expressions, declaration branches, and inverses.
  - Generalize `app/Evaluation/Expression/Lookup.hs` (`evaluateLookup`) to accept any `StringLang`-producing query federation (not only `CanonicalAsciiString` and `EvaluatedStringTemplate`) and consolidate `app/Evaluation/Function/Generics.hs:51–81` (`prepareGenericBinders`) onto `StringLang` + `CardinalityWitness`.
  - Consolidate the 5 ad hoc deduplication helpers (`distinctStrings`, `stableUnique`, `nubBy`, `nub`, `allDifferent`).
- **Delete in the same PR**:
  - `AtomicSpellingShape`, `proveStructuralInjectivity`, `captureSpellingShapes`, `verifySpellingDisjoint`, `decimalBoundary`, `templateStringImage`, `captureAllowed`, and duplicate `captureOrdinalFamily` branches in `TemplateNames.hs`; `supportedCapture` in `ToString.hs`; `ToStringForm`/`ToStringSemantics`/`CanonicalToString`.

### PR 1A.3 — Presentation/Identifier Hygiene, Lexical/Escape Alignment, Backtick Templates, `SyntaxCapture` & Test Cleanup

- **Presentation & identifier hygiene**:
  - Fix `$up` rendering in `Presentation.hs:52–53` (wrap `AsciiStringLiteral` instead of `IdentifierReference` so `$up` renders as `"$up"`, not `"$(up)"`).
  - Make `Numerical.integerLimitNameImage` (or its `StringCodec` replacement) recurse into `EitherForm` so `IntLimit | "none"` renders without `TemporaryCanonicalPresentationUnavailable`.
  - Separate `DeclarationPresentation` from `SimpleIdentifierString` (use a dedicated presentation carrier instead of stuffing rendered template strings like `"let def x := 1"` into `SimpleIdentifierString`), tighten genuine identifier fields in `Evaluation/Value/Semantics.hs` and `Evaluation/Value.hs` onto `SimpleIdentifierString`, and resolve the duplicate `IdentifierNameRule` type name between `src/` and `app/`.
  - Fold `src/DatraTypes/Evaluation/IdentifierErasure.hs` (33 LoC, pure alias) into `Evaluation/Identifier.hs` and share one helper for unwrapping `IdentifierExpressionForm`, `CanonicalIdentifierExpression`, and `NothingForm`.
  - Stop baking pre-rendered strings into `IdentifierStringMismatch` (`TypeFamily/Structural/Specification.hs:150–163`) and replace raw `show (interpretedSemanticResult ...)` in `Evaluation/TypeFamily/Function.hs:50–51` (`FunctionSpecificationUndecidable`) with `canonicalValueText`; reuse `renderValuePresentation` in `Diagnostics/Locales/{English,Romanian}.hs`.
- **Single lexical, reserved-name, escape & rendering authority**:
  - Centralize hardcoded names & operators (`"Infinity"`, `"-Infinity"`, `"up"`, `"down"`, `"Str"`, `"0"`, duplicate `"Any"`, `'-'`/`minusSign`) into `DatraLanguage/AST/Reserved.hs` / one builtin-names authority.
  - Delete dead `splitDecimalIntegerPrefix` (`DatraLanguage/Identifier.hs:74–79`).
  - Align `Pretty.hs`, `AST/Source.hs`, `CanonicalParsing.hs`, and `app/StringParsing.hs`:
    - Use `ConcreteSyntax` constants (`sourceLineFeedCharacter`, `lineFeedEscapeCharacter`) and `Identifier.isAsciiCharacter`/`isIdentifierValue` everywhere (deleting render-and-compare `renderIdentifierString name == name` in `AST/Source.hs:183, 187`).
    - Share `expressionStringLiteral` and align compact `%x` interpolation between `Pretty.hs` and `AST/Source.hs`.
    - Delete stale `\?` escape (`StringParsing.hs:493–494`), reconcile 1-digit vs 2-digit hex escapes so render/parse round-trips agree, handle `\r` in `standardStringComment` (`StringParsing.hs:461–469`), align `interpolationLayoutParser` in `Parsing.hs:696` with `stringTemplateToken`, and delete stale `templateConcatenation` (`app/Parsing.hs:336–350`) so `$a, $b, 3`, `$a, $b[0]`, and `$a, $b : Nat` flow through `rangeExpression` and right-associative `mapOperatorTable`.
    - Replace `StringParsing.hs`'s 269-LoC ad hoc parse-time backtick Cartesian-product expansion (and duplicated `join` / `isTemplateSymbolCharacter`) per settled Invariant #9.
  - Align `finishAccess`/`finishStaticAccess` (`Evaluation/Access.hs:257–262, 350–356, 430–434`) and deduplicate `ord` mapping in `RangeSelection.hs:109–113, 211–215`.
- **`SyntaxCapture.hs` & `StringInterpolation.hs` cleanup**:
  - Deduplicate `syntaxCategoryTarget`, replace the fragile `EitherForm` list heuristic in `syntaxListElement` with `dependentSumElementType` (`ListDependentSum`), handle `DeclarationExpressionTypeForm`, remove the dummy `AtlasMap []` probe in `prepareSyntaxCapture`, fix `DependentArgumentAST`/`IdentifierExpressionAST` capture shapes per settled Invariant #9, and remove the double `captureDescriptor` call in `StringInterpolation.hs:141–145`.
- **Test suite alignment**:
  - Migrate bare-`rootScope` `AST.stringType` sites in `test/DatraInterpretingTests.hs` (lines 807, 815, 1683, 1735, 1742, 1791, 1799, 2705) to load `std.datra` or bind `Str` explicitly.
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
- **Unified declaration/argument representation**:
  - Remove `DependentArgument` / `DependentArgumentTypeForm` / `AssignmentForm` as separate parallel constructs by unifying them with `DependentDeclaration`, allowing `it` on **both** LHS and RHS.
- **Delete all stale singleton-name parallel representations in the same PR**:
  - Delete `SimpleIdentifierDependency`, `LiteralIdentifierName`, `CanonicalSimpleIdentifierType`, `AssignmentSemantics`, `CanonicalAssignment`, `simpleIdentifierName`, `interpretedSimpleIdentifierName`, `FunctionTypeIdentifier`, `staticDependentArgument`, `namedDomainParameter`, `inferredIdentifierAssignmentValue`, `assignIdentifierValues`, and `dependentDeclarationBranchSimpleIdentifier`.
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
- **Delete static-only generic name helpers**: Remove `domainGenericStaticNames` and `domainParameterNames` (`src/DatraLanguage/Scoping.hs`).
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
- **Delete `ClosureSelf` and `selfRecursive :: Bool`**: Remove `ClosureSelf` `_this 0` rewriting (`app/Evaluation/Closure.hs:47, 346–363`) and dead `selfRecursive :: Bool` on `ClosedBlockFunctionSource` (`src/DatraTypes/FunctionSource.hs:32`).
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
  - Check `Map.lookup name slotByName` before `name == itName`.
  - Include `_it` references at `itDepth > 0`.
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
- **Pure-helper relocation**: Move `liftMaybeResult`/`unconsList` out of `Expression.hs` and `appendProjections`/`appendOrdinalProjections`/`emptyProjection` out of `Declaration/Projection.hs` to their owning value modules.

---

## Regression Tests & PR Checklist

- [ ] **PR 1A.1 — Core Soundness Fixes, Dead-Code/Orphan Deletion, 256-Bit `StringLang` & `CardinalityWitness`**
  - `datra-types-test` compiles and passes (`OwnedAtlasInsertion`).
  - Orphaned modules (`AsciiMap`, `AsciiString`, `SimpleIdentifierType`, `DependentArgumentType`), dead `TemplateForm`/`templateValue`/`templateHoles`, `Evaluation/Specification/String.hs`, and `StringImage` deleted; single 8-bit (`0..255`) authority & sealed validated string constructor enforced.
  - Parameterized `DependentSumSemantics`/`CanonicalDependentSum`: `Char /= NaturalLiteral`, `List Char /= List Nat`, `Str /= >< (List Nat)`, `Char | NaturalLiteral` disjoint, and covariant `List`/`Stream` subfederation active.
  - `StringLang` decides membership ($O(|s|)$), overlap (with shortest witness), inclusion (`of`), extensional equality (`==`), deduplicated exact cardinality/witnesses, privacy (`isPrivateLanguage`), and unambiguous concatenation across `Never`, literals, `Char`, `Str`, `InhabitedStr`, `NaturalLiteral`, `Nat`, `Int`, `IntLimit`, integer intervals, `Either`, concatenation, templates, and `LangOpaque`.
  - Disjointness & subfederation soundness: `("a", NaturalLiteral) | "a0"` and `("a", NaturalLiteral) | Str` rejected as overlapping; `NaturalLiteral of ("a", NaturalLiteral)` and `Str of ("a", Str)` refuted; `("a" | "b") of InhabitedStr`, `NaturalLiteral of InhabitedStr`, `("a", ("b", Str)) of ("ab", Str)`, `$"%(0 | 1)" == ("0" | "1")`, `$"%Nat" == NaturalLiteral`, `("1", NaturalLiteral) of NaturalLiteral`, `$"x%(0..5)" of $"x%Nat"`, and `("%Nat" , "%Nat")` all decide cleanly; `("0" | false) of (NaturalLiteral | Bool)` proves; `("a" | "ab"), ("bc" | "c")` has exact deduplicated cardinality 3; `genericNameIsPrivate` holds on `$"_a%Nat" | $"_b%Nat"`.
  - Collection & settled string invariants: `"abc" ~> List Bool`, `"abc" ~> List Int`, `"abc" ~> List Never`, and `$"x%Nat" ~> List Bool` fail while `"abc" ~> List Str` and valid `List Char`/`Str` succeed; settled `""` vs `()`, `Char` vs `"abc"[0]`, and `""[0]` laws verified with positive and negative controls.
  - `CardinalityWitness` never falsely certifies a length $\ge 3$ family with `v0 == v1 /= v2` as `CardSingleton`; `^$"_T%Nat"` succeeds; `$"abc%Nat" of NaturalLiteral` refutes; `ResultContract` consistent.
- [ ] **PR 1A.2 — Unified `StringCodec`, `StringTemplateForm`, `TemplateNames`/`ToString` Unification & `app/` Template-Walker Consolidation**
  - Single `StringCodec` drives both expression and declaration templates; `DeclarationPresentation` never leaks into interpolation (`let five := 5; "%five" == "5"`); `"%($up)" == "up"` agrees with `"%($up | $down)"`; singleton-in-union captures (`"%(0 | true)"`, `"%(0 | 1)"`, `"%(nothing | 1)"`, `"%(Infinity | -Infinity)"`) and `$("a b")` behave consistently across admission and decoding.
  - Unambiguous concatenation replaces `AtomicSpellingShape`/`verifySpellingDisjoint`/`decimalBoundary`/`templateStringImage`/`captureAllowed`, accepting `$"x%(\$"a%Nat" | \$"b%Nat")y"`, `$"%(\$"a%Nat" | Nat)"`, and `-5..-1 | NaturalLiteral`.
  - Single `StringTemplateForm EvaluatedStringTemplate` (with distinct `ValueKind`); `evalValues` resolved per Invariant #8; `app/` 4-way template-segment walking unified (`$"arg%(2+2)"` folds consistently); `Lookup` accepts general string-producing federations; `Numerical.hs` infinity/decimal predicates deduplicated.
- [ ] **PR 1A.3 — Presentation/Identifier Hygiene, Lexical/Escape Alignment, Backtick Templates, `SyntaxCapture` & Test Cleanup**
  - `$up` renders as `"$up"` (not `"$(up)"`); `IntLimit | "none"` renders cleanly; `DeclarationPresentation` separated from `SimpleIdentifierString`; `IdentifierErasure.hs` folded; `IdentifierStringMismatch` carries raw names and `FunctionSpecificationUndecidable` uses `canonicalValueText`; locales share `renderValuePresentation`.
  - Zero hardcoded `"Infinity"`/`"-Infinity"`/`"up"`/`"down"`/`"Str"` duplicates; `splitDecimalIntegerPrefix`, `Parsing.hs` `templateConcatenation`, and `\?` escape deleted; hex escapes, `\r` string comments, compact `%x` interpolation, and backtick templates round-trip cleanly; `SyntaxCapture` cleaned up; bare-`rootScope` `AST.stringType` and stale `IdenStr`/`$ident` tests migrated.
- [ ] **PR 1B — Per-Branch Lazy `DeclarationNameEvidence`, `WholeCaptureExtent`, Stale-Knot Fixes & Canonical/Block Policy**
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
