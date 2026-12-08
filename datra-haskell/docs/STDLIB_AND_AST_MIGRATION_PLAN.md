# Remaining AST, Test, and Declaration Cleanup Plan

This document tracks the remaining work to finish the current `Datra` host, `rule` / canonical declaration, and stale-AST cleanup scope.

Implementing the remaining native `DatraHost` function-body hooks (`fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`, `do_body`, `from_body`, `range_body`, `Datra.ordinal.*`, `Datra.number.*`) and removing the legacy stdlib AST constructors that depend on them (`AnyType`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`, `Conditional`, `Fun`, and `Bootstrap.hs`) are out of scope for this plan.

---

## 1. Test Migration & Regression Coverage

### 1.1 Migrate Legacy Syntax References in Tests

Replace remaining `datra.`, `_Expr`, `_Block`, `_Argument`, `_Declaration`, `_FunctionBody`, `_NaturalLiteral`, `_IdentifierExpr`, and `val` references in:

- `test/DatraParsingTests.hs`
- `test/DatraRewriteStackTests.hs`
- `test/Datra/Interpreter/StandardLibraryTests.hs`
- `test/DatraInterpretingTests.hs`
- `test/Datra/Interpreter/DatraTypeLawTests.hs`
- `test/Datra/Interpreter/FunctionTests.hs`
- `test/Datra/Interpreter/ScopeTests.hs`

### 1.2 Add Remaining Rewrite-Stack Regression Tests

Add targeted tests in `test/DatraRewriteStackTests.hs` covering:

1. **Custom / circumfix modifier invalid-order diagnostic**: composing a user-defined circumfix modifier (e.g. `` `[ %(Datra.DeclarationExpression) ]` ``) with `let` reports `"[ let x := 7 ]"` vs `"let [ x := 7 ]"`.
2. **Witness-unwinding fallback diagnostic**: modifier application through a wrapper without 1-to-1 `DeclarationCanonicalWitness` unwinding falls back cleanly to `Left [DeclarationModifier]`.
3. **Whole-capture vs capture-parameter shadowing**: `WholeCaptureExtent` (e.g. `$"%(Datra.NaturalLiteral)"`) does not steal local `DeclarationCaptureParameter` references.

---

## 2. Stale Range AST & `ASTPresentation` Cleanup

1. **Remove unused legacy range AST constructors**:
   - Delete `NaturalRange`, `NaturalRangeUpwards`, `ValuedNaturalRange`, `ValuedNaturalRangeUpwards`, `IntegerRange`, `IntegerRangeUpwards`, `IntegerRangeDownwards`, `ValuedIntegerRange`, `ValuedIntegerRangeUpwards`, and `ValuedIntegerRangeDownwards` from `src/DatraLanguage/AST.hs`.
   - Delete their `OperatorExpression` wrappers (`Inclusive*`), lowering clauses, `AST/Syntax.hs` helpers, `Pretty.hs` / `AST/Source.hs` rendering branches, and the `ValuedNaturalRange` `ASTPresentation` wrapper in `app/Evaluation/Expression.hs`.
2. **Replace contextual range AST construction**:
   - Replace `ValuedNaturalRange 0 maximumDepth` in `app/Evaluation/Scope/Contextual.hs` with a `DatraTypes`-native `ContextualFunctionSource ContextualRole Natural` constructor.
3. **Migrate range-AST unit tests**:
   - Update unit tests that construct legacy range AST nodes directly (such as `test/Datra/Interpreter/ValInjectivityTests.hs`) to bind `DatraTypes` range values in scope.
4. **Remove stale `ASTPresentation` wrappers on runtime values**:
   - Remove unnecessary `ASTPresentation` wrappers in `src/DatraTypes/Evaluation/Boolean.hs` and `src/DatraTypes/Evaluation/Construction.hs`, keeping rendering as an output projection.

---

## 3. Dependent-Declaration Modifier & Syntax-Category Simplification Audit

1. **Remove `DeclarationAST` dual-path handling**:
   - Audit and remove remaining dual-path checks between `SyntaxPrimitive DeclarationAST` and `DeclarationExpressionTypeForm` in `src/DatraTypes/Evaluation/SyntaxCapture.hs` and `app/SyntaxRewriting.hs` once no callers require `DeclarationAST` separately.
2. **Simplify modifier and declaration machinery**:
   - Audit `DeclarationModifier`, `DeclarationExpression`, `invalidDependentDeclarationModifiers`, `declarationEffectsForResult`, `modifierPresentations`, `prepareSyntaxCapture`, `invokeSelectedDeclarationApplication`, `captureDeclarationArgument`, `app/SyntaxRewriting/Stack.hs`, `app/SyntaxRewriting/Capture.hs`, `app/Evaluation/Scope/DependentDeclarations.hs`, and `app/Evaluation/Declaration.hs` for redundant branches, duplicate checks, or leftover compatibility helpers.
   - Review `capturedBlockDeclarations` (`app/Evaluation/Declaration.hs`) so runtime block collection stays aligned with the lazy declaration-frame model.

---

## 4. Final Verification & Cleanup

- Run targeted test suites with `-f-liquid` during each step above.
- Run `cabal test all -f-liquid` once as the final cleanup check (0 failures, 0 warnings).
- Delete `docs/STDLIB_AND_AST_MIGRATION_PLAN.md` once all remaining items are complete and verified.
