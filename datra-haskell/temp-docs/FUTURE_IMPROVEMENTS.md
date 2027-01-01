# Future Improvements

Deferred follow-up items and remaining interpreter/stdlib debugging tracked outside the completed rewrite/evaluation refactor.

## 1. Ordered `a[b]` Application-Before-Access Rewriting
Allow `a[b]` and `a [b]` (for a direct non-empty bracket group; `a@b` forces access, `a ([b])` forces application, empty `a[]` is application only) to prefer function application to `[b]` first and fall back to `@` map view (`a@b`, with only the outer bracket boundary removed so `a[[b]]` selects with `[b]`) strictly on a definite non-callable receiver or definite mismatch of every call alternative:
- Build on `CallPreparationFailure`'s preserved failure causes in `SyntaxRewriting.Stack.Machine` before `ApplyArgFrame` commits a `FunctionApplication`.
- Hold publication-blocked calls for wake; never fall back on ambiguity, undecidability, or hard errors.
- Retain the ordered choice at invocation for open receivers whose view is known only at runtime, and discard speculative call bindings/publications before rewriting the selector in its original scope.

## 2. Complete Canonical Presentation for Remaining Value Forms
- Add canonical source forms in `Evaluation.Presentation.intrinsicPresentation` for closures (`ClosedBlockBody`), `EvaluatedExpressionBlock`, `CoalizationForm`, `SpecificationValueKind`, and remaining value forms.
- Replace flat `DeclarationPresentation SimpleIdentifierString` flattening of syntax-template witnesses (e.g., `wrap_mod let x := 7 end_mod`) with a structured template-presentation node in `ValuePresentation`.
- Retire `TemporaryCanonicalPresentationUnavailable`.

## 3. Test-Only Dead-Code Audit
Independently review 738 LoC with 0 `app/` callers currently imported only by `test/DatraTypesTests.hs`:
- `DependentTypes.hs` (73 LoC)
- `MapOperators.hs` + `ExpansionOperator.hs` (186 LoC)
- 6 `NumericalOperators/*.hs` modules (479 LoC)

## 4. Deferred Syntax & Standard Library Extensions
- **Surface/stdlib `?` → `Maybe` and `Bool` unification**: Unify surface optional type syntax (`?` / `!?`) and core comparisons with stdlib `Maybe`/`Bool` declarations and remove the temporary `Datra.false`/`Datra.true`/`Datra.nothing`/`Datra.just_body` host aliases in `libs/std.datra`.
- **Argumentative maps `{…}` in backtick identifier heads**: Support reordered whole clauses in declaration heads, building on `LiteralTemplateCoalizedGroup` and `DependentDeclaration`'s grouped head compiler and matching/resumption machinery.
- **`Datra.ordinal` (`libs/ordinals.datra`)**: Wire remaining ordinal library hooks separately.

## 5. Interpreter & Standard Library Test Suite Follow-ups (`datra-interpreting-test` / CLI)
Finish migrating and debugging the remaining legacy interpreter and CLI test suites against the native-hooks stdlib:
- **`StandardLibraryTests` migrations & bugs**:
  - Resolve `programCase` double-`do` inputs (tests starting with `"do ...; yield ..."` under `runProgramIn`'s `"(do\n...\n)"`) and unparenthesized `;` in inline `yield do ...; yield ...`.
  - Migrate `fun ... do ... this` tests to Option A (`_this 1` inside `do`) and inspect why `recursive Nat function` / `fun and let factorials agree` failed with `UnknownIdentifier "then"`.
  - Audit `SingletonTypeAnnotation` failures (e.g. `measure (value : (1; 2; 3))`), legacy `'len` / `'if` / `'do` / `'from` / `'range` adapter tests, `Std.true` vs `true` presentation under `AllStandardLibrary`, and remaining `NoApplicableFunctionAlternative` / `OverlappingNames` cases.
- **Full `datra-interpreting-test` & `DatraCliTests` verification**: Audit `OverloadTests`, `IntegrationTests`, `DatraTypeLawTests`, `ValInjectivityTests`, `FunctionTests`, `ScopeTests`, `DatraInterpretingTests`, and `DatraCliTests` (including `libs/numbers.datra` `Numbers.max` / `Numbers.min`) until `cabal test all -f-liquid` passes cleanly.
