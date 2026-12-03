# Datra Hook and Module Cutover

## Goal

Run `libs/std.datra` through the ordinary production path until module
preparation stops at the intentionally unresolved native declaration
`let_body`.

The rewriter must remain structural unless a declared semantic contract
explicitly requests a value. It must not execute blocks, enumerate contextual
`this`, or infer capture behavior from private identifier spellings.

## Current boundary

The host declaration

```datra
begin %_Block? yield %_Expr
```

now rewrites a block ending in `yield this` without evaluating either capture.
A focused poison-evaluator regression covers that boundary.

Capture classification is schema-driven:

1. the matcher returns an occurrence slot and parsed AST;
2. the declaration branch supplies the slot's source target expression;
3. the target evaluates in the candidate continuation;
4. its canonical semantic form determines whether the contract is structural
   or semantic; and
5. structural acceptance validates and normalizes the AST without evaluating
   it.

No production path recognizes `_Expr`, `_Block`, or another identifier literal
as a capture mode. Source target expressions no longer travel through
`StringExpression`. The remaining evaluated string-federation constructor is
named `FederationString`, so it cannot be confused with a source schema.

The complete standard-library rewrite has not reached `let_body`. Prefixes
through the range declarations complete, while adding the recursive `List`
declaration on line 49 causes repeated `begin` candidate work. This is the next
diagnostic boundary. Its exact cause is intentionally not fixed in this
cutover.

## Enforced invariants

### Capture representation

- A matcher owns literal text, parsing extent, and stable capture slots.
- A declaration branch owns ordered capture descriptors.
- A descriptor contains the optional source name and target expression.
- Matcher slots and descriptors are aligned once during candidate enumeration.
- Evaluated callable presentation is not read back to recover a source target.
- Syntax categories are recognized from `InterpretedValue` forms after ordinary
  identifier erasure and optional/list normalization.
- Rejected syntax contracts never fall back to semantic evaluation.

### Candidate continuations

- The continuation is an opaque completed checkpoint, not an arbitrary raw
  scope stored by callers.
- A fully finalized proper capture may contribute its completed child
  environment to later captures.
- A proven semantic capture may additionally contribute named bindings.
- A structural capture contributes no semantic named-binding effect.
- Publication remains restricted to the nearest declaration frame.

### Values and execution

- `ClosedExpression`, `ExpressionBlock`, `WithExpression`, and
  `FunctionSource` remain structural values.
- `executeExpressionBlock` remains the sole block executor.
- Ordinary evaluation, lookup, application, closure, rendering, and syntax
  matching preserve block values.
- Only resource execution, direct `WithExpression` operand consumption, and
  module preparation may execute a block.
- A block exports its yielded value, not its completed scope.

### Declarations and local effects

- `DependentDeclarationFamily` is the authority for complete declaration
  enumeration.
- Constructing contextual `this` must not enumerate declarations, evaluate
  capture schemas, or execute implementations.
- Capture definitions do not publish names.
- Only finalized children publish declarations or open scoped sources.
- Structural capture evidence never produces named arguments.
- Semantic named bindings are candidate-local until ordinary child commit.

### Modules and `with`

- `Evaluation.Module` owns module preparation and installation.
- Unqualified import selects exactly one complete declaration with one literal
  name, evaluates it in its captured environment, consumes at most one block,
  and opens the resulting declaration family.
- Qualified import preserves all complete selected declarations and the outer
  binding.
- Direct `WithExpression` uses strict peer layers and remains distinct from
  module import.
- `with_body`, `public`, and `let_body` remain unimplemented in this gate.

## Remaining stale paths

### Mixed rewrite results

`RewriteResult` still combines finalized syntax, a speculative semantic value,
named-binding derivation, and selected-candidate provenance. Its `Maybe` value
cannot distinguish:

- semantic observation not requested;
- observation proven;
- observation deferred on publication; and
- observation permanently refuted.

Prepared captures are also still split across result and prepared-expression
maps. Normalizing the AST can therefore leave semantic fields describing the
pre-normalized expression.

### Ordinary child observation

An ordinary non-final child still exposes named bindings through speculative
evaluation. Structural declaration publication and scoped-source opening do
not require that observation, but the current commit path does not encode the
difference. This boundary must be audited before attributing the recursive
`List` repetition to candidate matching alone.

### Held dependencies

Blockers are still keyed only by expression. Schema resolution, semantic
capture evaluation, candidate return evaluation, and scoped-source opening do
not have distinct dependency identities. `UnknownIdentifier` is not separated
from permanent semantic errors at this boundary.

Wake-up currently adopts the publishing frame's environment and restarts the
candidate. Retaining the frame without rebasing its completed checkpoint is
incorrect: it misses the publication that caused the wake. Exact retry must
land together with checkpoint rebasing, not as an isolated scheduler tweak.

### Expansion provenance

Accepted capture reuse still uses expression equality and closure counts.
Equal AST occurrences can consume one another's reuse entries, and repeated
captures do not have explicit occurrence identity. This is especially suspect
for declarations with repeated targets such as `%Bool or %Bool` and recursive
expansions containing equal `this` or `begin` subtrees.

### Candidate-attempt ownership

Nested rejection diagnostics are collected from all direct child nodes owned
by the rewrite node, not from the current candidate attempt. A later rejection
can therefore inherit stale child diagnostics from an earlier candidate.

## Next refactor

### 1. Introduce explicit semantic observations

Replace speculative `Maybe InterpretedValue` fields with an observation type:

```text
NotRequested
Proven value
Deferred dependency
Refuted error
```

Use role-specific operations for target-schema resolution, semantic capture
evaluation, candidate return evaluation, ordinary named-effect discovery, and
scoped-source opening. Only an evaluator error that identifies a
publication-resolvable dependency may become `Deferred`.

### 2. Replace parallel frame maps with completed captures

Represent every completed slot with one record containing:

- slot and extent identity;
- original and prepared AST;
- resolved syntax or semantic contract;
- structural or semantic evidence;
- semantic observation state; and
- proven candidate-local bindings.

Derive the cursor from the completed prefix. Project diagnostics from those
records and remove the parallel result, prepared-expression, typing-input, and
expected-hole maps.

### 3. Finish the continuation cutover

Keep the candidate continuation constructor private. Its only transitions are:

1. initialize from the stable node environment;
2. adopt a fully finalized proper-capture child environment; and
3. append bindings from a proven semantic capture.

Terminal and proper captures use the same transition. A deferred contract must
retain the completed child checkpoint and retry that exact slot after
publication; it must not advance as if semantic evidence existed.

### 4. Retry exact dependencies

Give each deferred observation an identity containing candidate attempt, slot,
role, and missing declaration dependency. Wake only matching observations in
their retained continuation. Preserve completed structural and semantic slots,
and recompute the candidate return only when the return observation itself was
deferred.

Track allocated child roots per candidate attempt so rejection drops its
continuation and diagnostic tree together.

### 5. Preserve occurrence provenance

Have `PreparedExpansion` retain exact insertion paths for prepared captures.
Propagate those paths through post-rewrite application construction and into
ordinary traversal. Reuse the finalized result only at the marked occurrence.

Delete expression-closure scans and equality-count reuse. Add regressions for:

- one finalized capture equal to an unrelated expansion node;
- two equal captures with distinct histories; and
- repeated target expressions in one declaration head.

### 6. Separate ordinary effects

Keep one ordinary child commit boundary with this order:

1. completed child environment;
2. explicitly requested semantic named bindings;
3. finalized-source opening;
4. declaration publication; and
5. nearest-frame wake-up.

Structural publication/opening must not request a semantic value. A final
child requests no unobserved named effect. Remove lazy named bindings from
`RewriteResult` after both candidate-local and ordinary consumers use the same
pure `namedBindingsFromValue` operation.

### 7. Share dependent binding preparation

Dependent declarations and dependent arguments share slot preparation but not
AST or runtime ownership. Build one prepared-slot protocol over the existing
`ArgumentSchema` algebra for:

- evaluated target schema and positional bound;
- optional resolved name;
- slot construction;
- supplied-value preparation and matching; and
- named-binding extraction.

Keep two explicit contextual directions:

- dependent-argument name evaluation sees the right-hand target or supplied
  value as `it`;
- declaration implementation evaluation sees the left-hand prepared capture
  tuple as `it`.

Do not encode direction as a Boolean and do not merge declaration alternatives,
modifiers, implementation, publication, or provenance into argument values.
Keep declaration ordinary/family captured scopes distinct.

### 8. Shrink the legacy renderer

`Rendering.LegacyCanonical` remains private to `Rendering`. It must never be
used to recover capture schemas, semantic identity, or canonical types by
rendering and reparsing.

The next renderer cleanup should:

- migrate remaining renderable semantic forms to owned `ValuePresentation`;
- shrink the recursive legacy allowlist as ownership moves;
- keep one fallible `CanonicalResult -> presentation` boundary;
- remove exported selection wrappers used only by tests once callers assert on
  the fallible render result; and
- retain diagnostic rendering as diagnostic text, never Datra source.

The private validated legacy wrapper is useful while the allowlist exists; do
not replace it with an unchecked fallback string.

## Test gates

Before resuming the production trace:

1. add DatraTypes tests for every syntax category, singleton/sequence/empty and
   `SyntaxBoundary` block normalization, optional targets, and syntax lists;
2. keep the host poison-evaluator regression;
3. run the complete parser and rewrite-stack suite;
4. run dependent-argument/declaration direction tests;
5. run closure, `WithExpression`, module, integration, and CLI gates with
   `-f-liquid`; and
6. run the unchanged standard-library production path.

No test should assert that stdlib bootstrap fails. Tests needing no standard
library must request `NoStandardLibrary` and assert their own positive or
domain-specific contract.

The final production trace must parse and rewrite `libs/std.datra`, resolve
generic function types, enter module preparation, execute the outer declared
block, select exactly `Std`, execute its returned inner block at the module
boundary, and stop causally at unresolved `let_body`.
