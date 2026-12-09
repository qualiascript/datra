# Rule Declaration Admission and Speculation Diagnostics

This note documents two interacting issues observed while loading `libs/std.datra`, together with minimal reproductions and the exact code boundaries involved.

## Summary

Loading `libs/std.datra` currently fails with:

```text
StandardLibraryParseFailure "std.datra"
  (SyntaxRewriteParseFailure (DeclarationAdmissionFailure (UnknownIdentifier "from")))
```

Neither `from` nor the cyclic `Nat` / `NatLimit` / `Int` / `IntLimit` definitions are the underlying failure: the cyclic range declarations rewrite and evaluate cleanly in isolation (`CanonicalValuedNaturalRange 0 UpwardsTarget`). Once `rule` admission and speculation diagnostics are fixed, the expected failure for the current `libs/std.datra` is `UnknownIdentifier "fun_body"` (since `Datra.fun_body` and the remaining `rule` host hooks are not yet implemented in `app/DatraHost.hs`).

Two distinct defects produce the observed failure and misleading diagnostic:

1. **`rule` declarations are validated by canonical name-table admission (`admitDeclarationNames`)**, which requires string-name injectivity over syntax categories (`Datra.Expr`) and non-stringifiable value types (`Bool`).
2. **`trySpeculateContainer` / `verifyDeferredSlots` runs whole-frame admission inside `tryTransaction`**, rolling back a valid cycle speculation on an unrelated admission error and causing a secondary `UnknownIdentifier "from"` failure during final admission.

---

## Issue 1: `rule` declarations fail canonical name-table admission

### Code path

- `app/SyntaxRewriting.hs`: `admitRewrittenDeclarations`
- `app/Evaluation/Scope/DependentDeclarations.hs`: `admitDeclarationNames`
- `app/Evaluation/Declaration.hs`: `admitDeclarationNameAlternatives`, `requireDisjointAlternatives`, `checkNameAlternatives`
- `src/DatraTypes/Evaluation/TemplateNames.hs`: `prepareTemplateNameImage`, `captureSpellingShapes`, `captureNameText`

### Observed behavior

Every `DeclarationPublished` effect in a block — including `rule` declarations (`DeclarationRule`) — is passed to `admitDeclarationNames`. `checkNameAlternatives` compares every pair of declaration branches in the frame:

- When `decideStringImageOverlap` over literal skeletons returns `DecisionRefuted`, neither branch's `preparedNameImage` is forced.
- When the skeleton check returns `DecisionUndecidable`, `checkNameAlternatives` forces `preparedNameImage`, which calls `captureSpellingShapes` on every capture target.

This rejects three classes of `rule` declarations in `libs/std.datra` (all reproduced without cycles or `from`):

#### 1a. Syntax-category rules without a distinguishing prefix (`of`)

Minimal reproduction:

```datra
Datra@(begin
  `rule %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.rule_body
  rule `%(Datra.Expr) of %(Datra.Expr)` := (Datra.Expr; Datra.Expr -> Datra.Expr) Datra.of_body
  yield 0
)
```

Result:

```text
DeclarationAdmissionFailure (OverlappingNames (`rule %(Datra.DeclarationExpression)`, `%(Datra.Expr) of %(Datra.Expr)`))
```

Because `%(Datra.Expr) of %(Datra.Expr)` has no literal prefix, its skeleton overlaps `rule %(Datra.DeclarationExpression)` (and `let %(Datra.DeclarationExpression)`). Both `Datra.Expr` and `Datra.DeclarationExpression` return `Left AmbiguousStringTemplate` from `captureSpellingShapes`, which `checkNameAlternatives` maps to `OverlappingNames`.

#### 1b. Optional-clause rules whose branches share a prefix (`if ... then ... (else ...)?`)

Minimal reproduction:

```datra
Datra@(begin
  `def %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.def_body
  `rule %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.rule_body
  def $"%(Datra.NaturalLiteral)" := Datra.parse_natural_body
  false := (False : 0)
  true := (True : 1)
  Bool := false | true
  rule `if %Bool then %(Datra.Expr) (else %(Datra.Expr))?` := (Bool; Datra.Expr; Datra.Expr? -> Datra.Expr) Datra.if_body
  yield Bool
)
```

Result:

```text
DeclarationAdmissionFailure (OverlappingNames (
  `if %Bool then %(Datra.Expr) else %(Datra.Expr)`,
  `if %Bool then %(Datra.Expr)`
))
```

Expanding `(else %(Datra.Expr))?` creates two branches that share the `"if "` prefix and `" then "` literal. Pairwise admission forces `preparedNameImage`, hits `AmbiguousStringTemplate` on `Datra.Expr`, and rejects the declaration as overlapping with itself.

#### 1c. Prefix-free rules capturing non-stringifiable value types (`or`, `and`)

Minimal reproduction:

```datra
Datra@(begin
  `let %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.let_body
  `def %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.def_body
  `rule %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.rule_body
  def $"%(Datra.NaturalLiteral)" := Datra.parse_natural_body
  false := (False : 0)
  true := (True : 1)
  Bool := false | true
  rule `%Bool or %Bool` := (Bool; Bool -> Bool) Datra.or_body
  yield Bool
)
```

Result:

```text
DeclarationAdmissionFailure (TemporaryCanonicalPresentationUnavailable DependentArgumentTypeValueKind)
```

Because `%Bool or %Bool` has no literal prefix, its skeleton overlaps `let %(Datra.DeclarationExpression)`. Forcing `preparedNameImage` evaluates `Bool` (`(False : 0) | (True : 1)`) and attempts to stringify its `DependentArgumentTypeForm` members via `captureNameText`. By contrast, `rule \`not %Bool\`` only passes because its `"not "` prefix avoids forcing `preparedNameImage` during admission.

### Root cause

`rule` declarations define syntax-rewriting rules ordered by precedence rather than canonical name-table entries (`scopedDependentDeclarationIsCanonicalValue` in `app/Evaluation/Scope.hs` already excludes `DeclarationRule`), yet `admitDeclarationNames` runs the same string-name disjointness proof on them as on value/field declarations.

---

## Issue 2: Speculation rollback turns unrelated admission failures into `UnknownIdentifier "from"`

### Code path

- `app/SyntaxRewriting/Stack/Speculate.hs`: `settleBlocked`, `trySpeculateContainer`, `verifyDeferredSlots`
- `app/SyntaxRewriting/Stack/Container.hs`: `admitBlockEffects`, `finalizePublishingContainer`

### Exact causal chain

Minimal reproduction (`minIf`):

```datra
Datra@(begin
  `let %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.let_body
  `def %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.def_body
  `rule %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.rule_body
  def $"%(Datra.NaturalLiteral)" := (Datra.NaturalLiteral -> Nat) Datra.parse_natural_body
  Infinity := Datra.Infinity
  false := (False : 0)
  true := (True : 1)
  Bool := false | true
  _Direction := $up | $down
  ValuedRange := Datra.ValuedRange
  let `from %Int (to %IntLimit | %_Direction)` := ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> ValuedRange) Datra.from_body
  rule `if %Bool then %(Datra.Expr) (else %(Datra.Expr))?` := (Bool; Datra.Expr; Datra.Expr? -> Datra.Expr) Datra.if_body
  let Nat := from 0 up
  let NatLimit := from 0 to Infinity
  let Int := >< (Nat; $Complement?)
  let IntLimit := >< (NatLimit; $Complement?)
  yield Nat
)
```

Even though `rule \`if %Bool then ...\`` does not mention `from`, `minIf` fails with:

```text
DeclarationAdmissionFailure (UnknownIdentifier "from")
```

Step-by-step trace:

1. `let Nat := from 0 up` and `let NatLimit := from 0 to Infinity` suspend waiting for `Int` / `IntLimit` and enter `trySpeculateContainer`.
2. Inside `tryTransaction` (`Speculate.hs`), `speculateLoop` defers the `from` candidates and settles the cycle. `verifyDeferredSlots` refreshes every deferred candidate and confirms `CandidateAccepted`.
3. `verifyDeferredSlots` then calls `admitBlockEffects baseScope (collectSlotEffects finalSlots)` *inside* `tryTransaction`.
4. `admitBlockEffects` fails with Issue 1 (`OverlappingNames` on `if` / `of`, or `TemporaryCanonicalPresentationUnavailable` on `or` / `and`).
5. `tryTransaction` catches any `Left` error and converts it to `Nothing`, silently rolling back the entire valid speculation.
6. `settleBlocked` falls back to leftmost-leaf rejection (`unzipLeftmostLeaf (matchCandidate True)`), rejecting `from 0 up` and leaving `let Nat := from 0 up` unrewritten as an `UnresolvedApplication` beginning with `IdentifierReference "from"`.
7. When the container reaches finalization (`finalizePublishingContainer` -> `admitBlockEffects`), `checkNameAlternatives` forces `preparedNameImage` on `if` / `or` / `and`, which evaluates `Bool` -> `false` (`0`) -> `def $"%(Datra.NaturalLiteral)"` -> `Nat` -> the unrewritten `from 0 up`, surfacing `UnknownIdentifier "from"`.

### Root cause

`trySpeculateContainer` conflates two distinct outcomes inside `tryTransaction`:

- A deferred candidate failed verification (`verifyCursor` returned `False`), which legitimately requires rolling back the speculation and trying fallback rejection.
- All deferred candidates passed verification, and whole-frame `admitBlockEffects` failed for the frame itself — which should be surfaced as the frame's admission error rather than rolled back to reject unrelated valid candidates.

## Issue 3: Multiplicative re-evaluation of cyclic `let` declarations

### Observed timings

Profiling `testRangeHooksAndCyclicStdBlock` (`test/DatraRewriteStackTests.hs`, which runs 6 `rewriteHostFixture` calls and evaluates 17 fields in a cyclic `from`/`range`/`Nat`/`NatLimit`/`Int`/`IntLimit` block) in GHCi shows why the compiled test takes ~2.1 s (and why repeated `std.datra` loads take ~1.2 s each):

| Operation (GHCi, interpreted) | Measured time |
|---|---|
| `rewrite` preamble (`from`, `range`, `Nat`, `NatLimit`, `Int`, `IntLimit`) | 204 ms |
| `rewrite` preamble + 2 signatured aliases (`from_fn`, `range_fn`) | 396 ms |
| `field f_bounded` (`from 2 to 5`) | 15.7 ms (repeat: 15.7 ms) |
| `field f_up` (`from 0 up`) | 9.4 ms |
| `field f_named` (`from_fn {origin : 2; target : 5}`) | 93.9 ms (repeat: 93.6 ms) |
| `field r_bounded` (`range 2 to 5`) | 269.6 ms (repeat: 132.1 ms) |
| `field r_up` (`range 0 up`) | 99.2 ms |

### Code path

- `app/Evaluation/Scope/DependentDeclarations.hs`: `buildDeclarationScope`
- `app/Evaluation/Scope.hs`: `tieFrameDeclarations`
- `app/Evaluation/Declaration.hs`: `evaluateDeclarationPayload`, `evaluateDependentDeclarationMember`, `requireDeclarationCanonicalEvidence`

### Root cause

`buildDeclarationScope` and `tieFrameDeclarations` retain every declaration as a `SourceDependentDeclaration` and only cache `DeclarationNameEvidence` and `DeclarationCanonicalEvidence` in `AdmittedDeclarations`. Neither 0-capture non-`rule` declarations (`Nat`, `NatLimit`, `Int`, `IntLimit`, `from_fn`, `range_fn`) nor the capture-free implementation expression of template declarations (`from`, `range`) are memoized per scope activation.

Because `Nat := from 0 up`, `NatLimit := from 0 to Infinity`, `Int := >< (Nat; $Complement?)`, and `IntLimit := >< (NatLimit; $Complement?)` are now source-defined cyclic `let` declarations rather than O(1) primitives, every reference to `Int` or `IntLimit` re-evaluates the cyclic subgraph from scratch until `ResolutionStack` cuts off the cycle via `declarationOccurrenceSeed`:

- **`from 2 to 5` (~15 ms)**: `from` is immediately on `ResolutionStack`, so recursive references `Int -> Nat -> from 0 up` and `IntLimit -> NatLimit -> from 0 to Infinity` hit `from`'s seed at depth 1.
- **`from_fn {origin : 2; target : 5}` (~94 ms, ~6× slower)**: `from_fn` (not `from`) is on `ResolutionStack`, so both `Int` and `IntLimit` in `from_fn`'s signature independently evaluate `from`'s full signature (`Int` and `IntLimit` again) before `from` enters `ResolutionStack`.
- **`range 2 to 5` (~132 ms steady-state, ~270 ms on first call)**: `range` is not `from`, so `range`'s capture schemas (`Int`, `IntLimit`) and its function signature (`Int`, `IntLimit`) each independently expand the full `Int`/`IntLimit`/`from` subgraph on every call; the first call additionally pays ~138 ms to force `DeclarationCanonicalEvidence`.
- **Rewriting (`204 ms` -> `396 ms`)**: adding `from_fn` and `range_fn` nearly doubles rewrite time because each signature referencing `Int`/`IntLimit` repeats the same unmemoized traversal.

---

## Directions for follow-up

1. **Separate `rule` admission from canonical name-table admission**: skip `DeclarationRule` entries in `admitDeclarationNames` (or define rule-specific admission that does not require string-name spelling injectivity over syntax categories and non-stringifiable value types).
2. **Preserve admission errors out of `trySpeculateContainer`**: once `verifyCursor` accepts all deferred candidates, run `admitBlockEffects` outside the rollback boundary (after committing the settled container, e.g. in `finalizePublishingContainer`), or distinguish candidate-verification failure from frame-admission failure so unrelated admission errors cannot roll back valid rewrites and fabricate `UnknownIdentifier` diagnostics.
3. **Memoize closed non-`rule` declaration evaluations per scope**: lazily cache the evaluated `InterpretedValue` of non-`rule` 0-capture declarations (and capture-free template implementation expressions when evaluated with an empty `ResolutionStack`, keeping cycle-seeded evaluations uncached) so `Nat`, `NatLimit`, `Int`, `IntLimit`, and `from`/`range` signatures are evaluated once per lexical frame rather than multiplicatively on every use.
4. **Complete `DatraHost` migration for `libs/std.datra` `rule` hooks**: once (1) and (2) are in place, `libs/std.datra` should surface `UnknownIdentifier "fun_body"` until `fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`, and `do_body` are migrated.
