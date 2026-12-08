# Standard Library, Declaration Modifiers, and AST Migration Plan

This document specifies the current target architecture and separates the remaining work into two stages:

- **Phase 1** — Completing the initial migration scope: `Datra` host exports, `rule` opt-out canonical defaults, `Datra.DeclarationExpression` modifier hooks, lazy block-wide `let` visibility during syntax rewriting, Option B stale range AST cleanup, test migration, and a final simplification audit of dependent-declaration modifier handling.
- **Phase 2** — Broader refactoring and cleanup: remaining `DatraHost` hooks, removal of legacy stdlib AST constructors and bootstrap tables, remaining `ASTPresentation` cleanup, and unification of syntax-rewriting and runtime block machinery.

---

## Phase 1 — Initial Migration Scope

### 1.1 Host Surface, `rule` Opt-Out, and `Datra.DeclarationExpression` Hooks (In Progress)

The core types and host wiring are in place and compile with `-f-liquid`:

- **Host bindings (`app/DatraHost.hs`)**:
  - Capitalized root `Datra` family exporting `Expr`, `Argument`, `DeclarationExpression`, `Block`, `FunctionBody`, `IdentifierExpr`, `ExpressionBlock`, `NaturalLiteral`, `let_body`, `def_body`, `rule_body`, `parse_natural_body`, and native `begin`.
  - `let_body`, `def_body`, `rule_body` (`src/DatraTypes/Evaluation/TypeFamily/DeclarationExpression.hs`) carry proved `FunctionInverseEvidence` via `DeclarationModifierInsertionKey` (`src/DatraTypes/Evaluation/Value.hs`).
- **Canonical modifier declarations (`libs/std.datra`)**:
  - `` `let %(Datra.DeclarationExpression)` ``, `` `def %(Datra.DeclarationExpression)` ``, and `` `rule %(Datra.DeclarationExpression)` `` are ordinary non-`rule` (canonical) declarations.
  - `makeDeclarationExpressionValue` (`src/DatraTypes/Evaluation/Value.hs`) carries `ASTPresentation (DeclarationExpression decl)` so canonical templates render composed declarations generically.
  - `libs/std.datra` uses `Datra@` qualification; `libs/numbers.datra` and `libs/ordinals.datra` use `Std.` directly.
- **Shape-agnostic modifier diagnostics (`app/SyntaxRewriting.hs`, `src/DatraLanguage/Diagnostics/`)**:
  - `InvalidDependentDeclarationModifiers` / `DeclarationInvalidModifiers` carry `Either [DeclarationModifier] ValuePresentation` for both written and expected canonical forms.
  - `modifierPresentations` unwinds `DeclarationCanonicalWitness` chains via `interpretedCanonicalValueWitness`, `canonicalWitnessSource`, and `canonicalTemplateText` for any declaration template shape (prefix, postfix, circumfix, user-defined), falling back to role lists (`Left [DeclarationModifier]`) when the witness chain does not match 1-to-1.
- **Capture-parameter shadowing (`app/SyntaxRewriting/Capture.hs`)**:
  - `prepareCapture` rejects `WholeCaptureExtent` when `isDeclarationCaptureParameter scope captured` holds so catch-all whole-name templates (such as `$"%(Datra.NaturalLiteral)"`) do not steal local capture parameters (`_b`, `_e`).

---

### 1.2 Lazy Block-Wide `let` Visibility in `SyntaxRewriting` (Blocking `std.datra`)

#### Architectural Problem

During runtime evaluation, [`buildDeclarationScope`](../app/Evaluation/Scope/DependentDeclarations.hs) already establishes block-wide `let` visibility lazily by tying a single knot over the block's finalized declarations: position `i` sees all declarations with `declaredAt < i || dependentDeclarationIsLet d`, without forcing any schema or body until demanded.

During syntax rewriting, a block's declarations are not known up front because earlier statements can define or alias syntax declarations (such as `` `let %(Datra.DeclarationExpression)` `` or user-defined modifiers) that later statements use to produce `DeclarationLet`. Relying on static pre-scanning (`predeclareDependentDeclarationLets` on pre-built `DeclarationExpression` nodes) misses every surface-syntax `let`, and any eager per-publication layer reconstruction would violate laziness, incur quadratic allocation per block, and leave stale scope snapshots inside previously selected branches and held `CandidateBlocker`s.

Four concrete defects currently break lazy forward `let` visibility in `SyntaxRewriting`:

1. **Per-line frames from right-nested line splitting (`app/SyntaxRewriting/Stack.hs`)**
   - `Parsing.elementsUntil` produces a flat `UnresolvedApplication` with `LineBreak` tokens, and `splitApplicationLine` lazily peels off one line at a time into right-nested binary `MapSequence [line_i, rest]`.
   - `traversalEnvironment` calls `enterDependentDeclarationFrame` on every nested `MapSequence`, even when `sharesSequenceAdmission` considers it part of its parent's frame.
   - `nearestDeclarationFrame` stops at the immediate binary `MapSequence` node instead of the owning sequence frame root. A `let` finalized on a later line publishes into an inner per-line frame and fails to wake held candidates in earlier lines of the same block.
2. **Premature publication of unmodified declaration captures (`app/SyntaxRewriting/Candidates.hs`)**
   - When a modifier template (e.g. `let`) captures a `Datra.DeclarationExpression`, the inner `MapSpecification` emits a bare `DeclarationPublished` effect (without `DeclarationLet`), which `acceptPreparedCapture` publishes into `candidateFrameContinuation` before the enclosing modifier finishes. Only the finalized statement occupying a declaration slot should publish into the block frame.
3. **Frozen captured scopes and stale branch snapshots across wakeups (`app/Evaluation/Scope/DependentDeclarations.hs`, `app/SyntaxRewriting/Stack.hs`, `app/SyntaxRewriting.hs`)**
   - A declaration published at position `i` (such as `let \`from %Int (to %IntLimit | %_Direction)\` := ...`) captures a scope that does not yet contain a `let` published at position `j > i` (such as `let Int := ...`).
   - When a blocked candidate (`from 0 up`) suspends on `ObserveCaptureTarget branch index target`, `wakeResolved` re-evaluates `target` using the stale `branch` stored inside `CandidateBlocker`, whose `scopedDependentDeclarationFamilyScope` never sees later `let` publications in the same frame.
   - Similarly, `admitRewrittenDeclarations` evaluates each declaration's head schemas in its stored `scopedDependentDeclarationFamilyScope`, which still lacks later `let`s unless the frame shares them lazily.
4. **Mutual dependency check in `libs/std.datra` (must be verified during implementation)**
   - In `libs/std.datra`, `from %Int (to %IntLimit | %_Direction)` (line 48) has head schema `%Int`; `let Nat := from 0 up` (line 62) uses `from` on `0`; `let Int := >< (Nat; $Complement?)` (line 64) defines `Int` in terms of `Nat`.
   - Even once `from` sees `Int` lazily, rewriting `from 0 up` inside `Nat` while checking `0 <: Int` will demand `Int`, which demands `Nat` before `Nat` has finished rewriting. Verify whether `Nat`/`Int` forms an actual rewrite-time evaluation cycle and resolve it cleanly (either via well-founded `std.datra` definitions or lazy schema observation without special-casing `let`).

#### Target Lazy Refactor Design

The solution must stay **lazy**, **pure**, and **completely independent of the surface `let` syntax** (driven solely by `DeclarationLet` on the finalized `DependentDeclaration`):

1. **Unify the owning declaration frame for ungrouped sequences (`app/SyntaxRewriting/Stack.hs`)**
   - Only a `FunctionBody` or the outermost ungrouped sequence node (where `not (sharesSequenceAdmission node machine)`) enters a new `LocalDeclarationLayer` and owns a declaration frame.
   - Nested ungrouped `MapSequence` / `AtlasMap` continuation nodes inherit their parent's environment directly (no extra `enterDependentDeclarationFrame`).
   - Replace `nearestDeclarationFrame` with `owningDeclarationFrame`, ascending past `sharesSequenceAdmission` nodes to the single owning frame root.
   - Publish finalized declarations from any slot in the ungrouped sequence directly into that owning frame root and run `wakeResolved` against that owning frame root immediately (without waiting for right-nested sequence nodes to unwind).
2. **Gate capture publication on declaration-slot ownership (`app/SyntaxRewriting/Candidates.hs`, `app/SyntaxRewriting/Stack.hs`)**
   - Do not publish a `DeclarationExpression` capture's inner bare `DeclarationPublished` effect into the enclosing block's `CandidateContinuation` when a candidate consumes a declaration expression as an operand (only block captures such as `begin _b yield _e` publish declarations into the continuation for subsequent captures like `_e`).
   - Keep `admitCandidateBlockCaptures` scoped strictly to block captures that were not already admitted by their own owning sequence frame.
3. **Lazy frame-level `let` visibility (`app/Evaluation/Scope/DependentDeclarations.hs`, `app/SyntaxRewriting/Stack.hs`, `app/SyntaxRewriting.hs`)**
   - Decompose visibility at position `k` in an owning frame `F` into two parts kept in one logical frame (preserving single-layer `OverlappingNames` semantics so `let` and non-`let` in the same frame cannot shadow each other):
     - **Positional prefix**: declarations at `j < k` (immutable once position `k` is reached).
     - **Frame-wide `let` set**: all finalized `DeclarationLet` bindings in `F`, supplied lazily from `F`'s current frame state rather than copied eagerly into every earlier declaration on every step.
   - Concretely, during `SyntaxRewriting`:
     - Store per-frame declaration entries on the owning frame node (in source order, retaining each entry's occurrence and binding without cloning prior scopes on each `publishDeclaration`).
     - Construct the lazy frame scope on demand (via the same knot-tying structure as `buildDeclarationScope`) at the exact boundaries that need frame-wide `let` visibility:
       - **Frame admission (`admitRewrittenDeclarations`)**: admit the frame's finalized declarations using a single lazily tied `Scope` over all finalized entries in the owning frame (`declaredAt < position || isLet`), matching `buildDeclarationScope` exactly.
       - **Blocked capture-target observation and wakeup (`ObserveCaptureTarget` / `wakeResolved`)**: refresh/resolve the candidate's branch against the owning frame's current lazy view (keyed by `DeclarationOccurrence` when the branch belongs to the woken frame) so `ObserveCaptureTarget` sees newly published `let`s in that frame without mutating or rebuilding previous layers on every publication.
     - Outside the owning frame (e.g. a branch imported from an outer scope or opened provider), `scopedDependentDeclarationFamilyScope` is unchanged and never touched.

---

### 1.3 Test Migration & New Regression Tests

1. **Verify `std.datra` loading and `canonical value declarations` tests**:
   - `cabal test datra-interpreting-test -f-liquid --test-show-details=direct --test-option="-p" --test-option="canonical value declarations"`.
2. **Migrate remaining legacy `datra.` / `_Expr` / `_Block` / `_Argument` / `_Declaration` test references**:
   - `test/DatraParsingTests.hs`
   - `test/Datra/Interpreter/StandardLibraryTests.hs`
   - `test/Datra/Interpreter/DatraTypeLawTests.hs`
   - `test/Datra/Interpreter/FunctionTests.hs`
   - `test/Datra/Interpreter/ScopeTests.hs`
   - `test/DatraInterpretingTests.hs`
3. **Add targeted regression tests**:
   - Custom / circumfix declaration modifier invalid-order diagnostic (e.g. `` `[ %(Datra.DeclarationExpression) ]` `` composed with `let` reporting `"[ let x := 7 ]"` vs `"let [ x := 7 ]"`).
   - Witness-unwinding fallback diagnostic (`Left [DeclarationModifier]`) when modifiers are applied through a wrapper that does not yield 1-to-1 witnesses.
   - `WholeCaptureExtent` vs `DeclarationCaptureParameter` shadowing.
   - Lazy forward `let` visibility in multi-line blocks (both value/type `let` and template `let`), covering optional names (`a? : T`), specification (`~>` and `<~`), subfederation (`of`), and confirming unreferenced `let` bodies remain unevaluated.
   - Same-frame `OverlappingNames` between a non-`let` and a later `let` (verifying no silent shadowing).

---

### 1.4 Option B Stale AST Cleanup & Dependent-Declaration Modifier Simplification Audit

1. **Option B stale range AST & `ASTPresentation` cleanup**:
   - Remove the 10 legacy range AST constructors never produced by `Parsing.hs` (`NaturalRange`, `NaturalRangeUpwards`, `ValuedNaturalRange`, `ValuedNaturalRangeUpwards`, `IntegerRange`, `IntegerRangeUpwards`, `IntegerRangeDownwards`, `ValuedIntegerRange`, `ValuedIntegerRangeUpwards`, `ValuedIntegerRangeDownwards`), their unused `OperatorExpression` wrappers, and the `ValuedNaturalRange` `ASTPresentation` hack in `app/Evaluation/Expression.hs`.
   - Replace `ValuedNaturalRange 0 maximumDepth` in `app/Evaluation/Scope/Contextual.hs` with a `DatraTypes`-native `ContextualFunctionSource ContextualRole Natural` constructor.
   - Migrate unit tests constructing legacy range AST nodes directly (e.g. `test/Datra/Interpreter/ValInjectivityTests.hs`) to bind `DatraTypes` range values in scope.
   - Remove stale `ASTPresentation` wrappers on runtime values in `src/DatraTypes/Evaluation/Boolean.hs` and `src/DatraTypes/Evaluation/Construction.hs`.
2. **Final simplification audit of dependent-declaration modifier handling**:
   - Audit every module touching `DeclarationModifier`, `DeclarationExpression`, `invalidDependentDeclarationModifiers`, `declarationEffectsForResult`, `modifierPresentations`, `prepareSyntaxCapture`, `invokeSelectedDeclarationApplication`, `captureDeclarationArgument`, `SyntaxRewriting/Stack.hs`, `SyntaxRewriting/Capture.hs`, `Evaluation/Scope/DependentDeclarations.hs`, and `Evaluation/Declaration.hs`.
   - Strip any ad-hoc branches, duplicate checks, or leftover compatibility helpers that are no longer necessary now that `let`, `def`, and `rule` are ordinary canonical declarations.
3. **Phase 1 verification (`-f-liquid`)**:
   - Targeted test runs during implementation, followed by a single final `cabal test all -f-liquid` cleanup run.

---

## Phase 2 — Broader Refactor & Cleanup Stage

Work deferred until Phase 1 is complete and verified:

### 2.1 Remaining `DatraHost` Function-Body Hooks & End-to-End Standard Libraries
- Implement and export the remaining native `Datra.FunctionBody` hooks referenced by `libs/std.datra`, `libs/numbers.datra`, and `libs/ordinals.datra`:
  - Core syntax/control bodies: `fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`, `do_body`, `from_body`, `range_body`.
  - Library hooks: `Datra.ordinal.*` and `Datra.number.*` families.
- Verify `libs/std.datra`, `libs/numbers.datra`, and `libs/ordinals.datra` parse, rewrite, admit, and execute end-to-end with zero placeholder hooks.

### 2.2 Remove Remaining Legacy Stdlib AST Constructors & Bootstrap Tables
- Delete remaining legacy stdlib AST constructors once all stdlib constructs execute through ordinary Datra declarations: `AnyType`, `NaturalType`, `IntegerType`, `BooleanType`, `BooleanLiteral`, `NothingLiteral`, `Conditional`, `Fun`.
- Remove `src/DatraLanguage/AST/Reserved/Bootstrap.hs` and any remaining legacy parser/evaluator dispatch branches for those constructors.
- Audit and eliminate remaining non-source `ASTPresentation` wrappers across `DatraTypes` (`FunctionSource` and literal presentations), keeping rendering strictly as an output projection.

### 2.3 Unify Block Declaration Collection and Syntax-Category Boundaries
- Remove dual-path handling between `SyntaxPrimitive DeclarationAST` and `DeclarationExpressionTypeForm` (e.g. in `expectsDeclarationResult` and `SyntaxCapture.hs`) once `DeclarationAST` is no longer needed separately.
- Review `capturedBlockDeclarations` (`app/Evaluation/Declaration.hs`) for block-wide lazy evaluation of user-defined declaration modifiers inside `begin` blocks so runtime block construction shares the same single-authority lazy frame model as `buildDeclarationScope`.
- Re-audit `SyntaxRewriting/Stack.hs` and `Evaluation/Scope/DependentDeclarations.hs` to remove any remaining single-use scaffolding left over from pre-migration AST forms (such as `predeclareDependentDeclarationLets` if superseded by the lazy frame model).
