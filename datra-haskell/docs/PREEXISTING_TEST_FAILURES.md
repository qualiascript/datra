# Pre-existing Test Failures

This document catalogs test failures already present on the base branch (`master`, commit `57ae6e91`), together with their exact triggering mechanisms and code locations.

---

## 1. `NaturalLiteral` Whole-Capture Rejection During `std.datra` Syntax Rewriting

### Symptom
Tests that parse expressions with `libs/std.datra` loaded fail with:

```text
RejectedSyntaxCandidates
  [ CandidateRejectionReport
      { rejectedCandidateExpected = Just (Right "NaturalLiteral")
      , rejectedCandidateReason = RequiredChildExhausted
      , ...
      }
  ]
```

Affected test areas include `StandardLibraryTests`, `argumentative maps`, and `std.datra`-parsed cases in `shared argument-schema matrix`.

### Triggering Mechanism
1. `libs/std.datra` defines `def $"%(Datra.NaturalLiteral)" := ...`, whose template consists of a single capture spanning the entire expression (`WholeCaptureExtent`).
2. `StringInterpolation/Matching.hs` matches a `WholeCaptureExtent` template against every candidate expression, including non-identifier forms such as `SyntaxBoundary (Equality ...)` and `do\n yield ...`.
3. `SyntaxRewriting/Capture.hs` rejects non-`IdentifierReference` expressions with `CaptureRejected`, recording a `RequiredChildExhausted` candidate rejection for `NaturalLiteral`.
4. `SyntaxRewriting/Admission.hs` (`filterFallbackRejectionsAndBlocked`) only filters fallback rejections when the original expression is an `UnresolvedApplication` of length at least 2. Rejections attached to single-node expressions (such as `SyntaxBoundary (Equality ...)` or line-split block expressions) survive and reach `SyntaxRewriting.runRewriteExpression`, which fails syntax rewriting.

---

## 2. Eager Canonical Value Evidence Across Non-`rule` Declarations

### Symptom
Several non-`rule` declaration tests fail either with eager schema/injectivity errors or with canonical identifier presentation where raw payload rendering is asserted:

- `testDeclarationNameImage`: `Left (UnknownIdentifier "missing_schema")`
- `testCallableBranchSyntax`: `Left AmbiguousStringTemplate`
- `testDeclarationWitnessOrder` (`open numeric images use the same invocation`): `Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable ...))`
- `modulePreparationTests` (`ordered module inputs retain their imported provider`): `expected Right "\"retained\""` but got `Right "member"`

### Triggering Mechanism
1. `Evaluation.Scope.scopedDependentDeclarationIsCanonicalValue` returns `True` for every non-`rule` source or evaluated value declaration (not only `val`-marked declarations).
2. `Evaluation.Declaration.attachCanonicalWitness` demands `requireDeclarationCanonicalEvidence` -> `prepareDeclarationCanonicalEvidence` whenever `(branches, captures, values) /= ([_], [], [])`:
   - In `testDeclarationNameImage` and `testCallableBranchSyntax`, `declarationPreparedBranches` eagerly traverses all branches (`traverse preparedNameBranch branches`), forcing an unrelated branch's `missing_schema` or non-stringifiable `Expr` schema. (Per-branch lazy `DeclarationNameEvidence` is tracked in Phase 3 of `docs/REWRITE_EVALUATION_REFACTOR_PLAN.md`.)
   - In `testDeclarationWitnessOrder`, `declaration (vnru 2) (vnru 8) (10 * _first + second)` is a non-`rule` 2-capture declaration over open numeric ranges `[2..] × [8..]`. Because `10 * _first + second` is not injective on `[2..] × [8..]` (e.g. `(2, 18)` and `(3, 8)` both yield `38`) and the domain is infinite, `proveBranch` returns `ValueImageUndecided`, raising `DeclarationInjectivityUndecidable`.
3. In `test/fixtures/modules/retained_second.datra`, `member := First.member` is a non-`rule` 0-capture declaration. `attachCanonicalWitness` wraps `"retained"` with canonical witness `"member"`, so `renderInterpretedValue` renders `"member"` rather than `"\"retained\""`.

---

## 3. Detached `makeExpressionBlockValue` Isolation in `modulePreparationTests`

### Symptom
Tests in `modulePreparationTests` (`test/Datra/Interpreter/ScopeTests.hs`) using `outerBlock` fail with:

```text
UnknownIdentifier "module_exports"
```

### Triggering Mechanism
1. `modulePreparationTests` constructs `outerBlock = makeExpressionBlockValue (makeExpressionBlock [] [] (ref "module_exports"))`, which has `evaluatedExpressionBlockOrigin = Nothing` and an empty closed-block capture list (`[]`), then places `module_exports` in the ambient `moduleScope`.
2. `Evaluation.Module.prepareModule` invokes `executeExpressionInScopeAt`, which calls `Evaluation.Expression.Block.resolveExpressionBlock` -> `replayClosedBlockScope`.
3. Because `evaluatedExpressionBlockOrigin` is `Nothing`, `replayClosedBlockScope` runs `isolateContextualScope`, stripping all non-contextual layers from `moduleScope` before evaluating `ref "module_exports"`. Since `outerBlock` did not capture `module_exports`, lookup fails with `UnknownIdentifier "module_exports"`.

---

## 4. `Str type` Evaluated in Empty `rootScope`

### Symptom
`Str type` (`test/DatraInterpretingTests.hs`) fails with:

```text
UnknownIdentifier "Str"
```

### Triggering Mechanism
`test/DatraInterpretingTests.hs` evaluates `AST.stringType` (`IdentifierReference "Str"`) directly in empty `rootScope` without loading `libs/std.datra`, where `Str` is defined.
