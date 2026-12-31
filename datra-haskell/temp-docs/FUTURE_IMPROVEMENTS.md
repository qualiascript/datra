# Future Improvements

Deferred follow-up items tracked separately from the active refactoring plan in [REWRITE_EVALUATION_REFACTOR_PLAN.md](REWRITE_EVALUATION_REFACTOR_PLAN.md).

## 1. Ordered `a[b]` Application-Before-Access Rewriting
Allow `a[b]` and `a [b]` (for a direct non-empty bracket group; `a@b` forces access, `a ([b])` forces application, empty `a[]` is application only) to prefer function application to `[b]` first and fall back to `@` map view (`a@b`, with only the outer bracket boundary removed so `a[[b]]` selects with `[b]`) strictly on a definite non-callable receiver or definite mismatch of every call alternative:
- Build on `CallPreparationFailure`'s preserved failure causes in `SyntaxRewriting.Stack.Machine` before `ApplyArgFrame` commits a `FunctionApplication`.
- Hold publication-blocked calls for wake; never fall back on ambiguity, undecidability, or hard errors.
- Retain the ordered choice at invocation for open receivers whose view is known only at runtime, and discard speculative call bindings/publications before rewriting the selector in its original scope.

## 2. Complete Canonical Presentation for Remaining Value Forms
Once stdlib `do`/`fun` syntax is live:
- Add canonical source forms in `Evaluation.Presentation.intrinsicPresentation` for closures (`ClosedBlockBody`), `EvaluatedExpressionBlock`, `CoalizationForm` / non-empty `SequentialMapForm`, and remaining value forms.
- Replace flat `DeclarationPresentation SimpleIdentifierString` flattening of syntax-template witnesses (e.g., `wrap_mod let x := 7 end_mod`) with a structured template-presentation node in `ValuePresentation`.
- Retire `TemporaryCanonicalPresentationUnavailable`.

## 3. Test-Only Dead-Code Audit
Independently review 738 LoC with 0 `app/` callers currently imported only by `test/DatraTypesTests.hs`:
- `DependentTypes.hs` (73 LoC)
- `MapOperators.hs` + `ExpansionOperator.hs` (186 LoC)
- 6 `NumericalOperators/*.hs` modules (479 LoC)

## 4. Deferred Syntax & Standard Library Extensions
- **Surface/stdlib `?` → `Maybe` hookup**: Unify surface optional type syntax with stdlib `Maybe` once core optionality and `libs/std.datra` are ready.
- **Argumentative maps `{…}` in backtick identifier heads**: Support reordered whole clauses in declaration heads, building on `LiteralTemplateCoalizedGroup` and `DependentDeclaration`'s grouped head compiler and matching/resumption machinery.
