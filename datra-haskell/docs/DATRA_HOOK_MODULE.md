# Datra Hook and Module Cutover: Remaining Work

## Objective

Finish the declaration-driven block and module cutover, then run
`libs/std.datra` far enough that its first causal missing declaration is
`let_body`.

The structural values, root-based closure collector, explicit evaluation and
execution entry points, direct `WithExpression` semantics, and rewrite-stack
environment model have landed. This document now describes only the remaining
work:

1. finish retained-source module preparation behind the existing minimal
   module boundary;
2. integrate the explicit `datra` declaration without privileged scope logic;
3. run the focused non-stdlib gate; and
4. trace the real standard library to unresolved `let_body`.

Delete stale paths while making each change. Do not preserve forwarding
wrappers or parallel implementations for hypothetical callers.

## Current checkpoint

Treat the following as fixed constraints, not work to reimplement:

- `ClosedExpression`, `ExpressionBlock`, `WithExpression`, and
  `FunctionSource` are structural DatraTypes values with private constructors.
- Core `Begin` and `WithScopes` AST/value paths are gone.
- Raw source is one ordinary expression. Parentheses only group expressions.
- `eval` evaluates once. `build` and canonical-AST `interpret` require and
  execute one `ExpressionBlock`.
- `executeExpressionBlock` is the single block executor.
- `closeExpression` and `closeExpressionBlock` share one structural closure
  traversal. Captures retain complete root declarations in encounter order,
  preserve written qualified paths, and close transitively without evaluation.
- Closure dependency identity is private, activation-aware, and independent of
  rendered names or source-expression equality. Obsolete placement flags and
  forwarding closure entry points are gone.
- Ordinary declaration and expression evaluation leave an `ExpressionBlock`
  as a value.
- Direct `WithExpression` evaluation explicitly consumes one block per operand
  when present, opens declaration families as strict peer layers, and retains
  the existing runtime overlap behavior.
- The rewrite stack owns structural scope transitions. Candidate captures have
  local continuation scopes, finalized actual children produce local effects,
  and scoped bodies wait for finalized sources.
- Syntax-only strict-import scheduling and the generic rewrite-scope machinery
  are gone.
- Production evaluation exposes explicit evaluate/execute boundaries; repeated
  closed-expression setup exists only in test support.
- Successful rendering is typed. Semantic string conversion propagates a
  presentation failure instead of turning diagnostic fallback text into a
  Datra string. The newline-map renderer and its legacy storage are gone.
- `mapInterpretedForm` is not part of the public `DatraTypes` surface. Its
  remaining internal consumers preserve declaration-branch envelopes while
  updating function, dependent-sum, or either forms, so it is retained as the
  private reconstruction primitive rather than replaced by another wrapper.
- Module preparation already has the minimal `PreparedModule` record and the
  intended cardinality tests, but retained-source evaluation and code ownership
  still need completion.

`RewriteNodeId` is intentionally retained as private scheduler identity.
Waiting parents, pending siblings, and blocked candidates need stable handles
after their original call stack unwinds. Removing node IDs would require a
zipper or explicit continuation graph and is outside this cutover.

## Invariants

### Structural values

`ClosedExpression` contains only captured declarations and a body expression.
`ExpressionBlock` contains captured declarations, body declarations, and a
yielded expression. Neither may retain a `Scope`, evaluator callback, cache,
module identity, or rendered source. An `ExpressionBlock` has no value
presentation; `_ExpressionBlock` renders only through its ordinary `val`
declaration.

`WithExpression` remains opaque structural DatraTypes data:

```text
WithExpression
  { withExpressionOperands :: [Expression]
  , withExpressionBody :: Expression
  }
```

It is not an AST form, interpreted-value form, DatraHost hook, presentation, or
source-level capability. `with_body` remains undefined. The application layer
may continue to evaluate explicitly constructed `WithExpression` values for
internal tests and future integration, but this gate must not add a source
declaration for it.

`FunctionSource` remains a compositional retained-source algebra. Separate
closed leaves must not be flattened into one capture list. Its AST presentation
may construct ordinary unresolved `with` and declared `begin` applications;
that presentation is not a second AST or a block renderer.

### Declarations and execution

There is one dependent-declaration system:

- `DependentDeclaration` is the structural source shape;
- `DependentDeclarationBinding` and `ScopedDependentDeclaration` carry runtime
  identity and captured scope; and
- `DependentDeclarationFamily` is the only capability for enumerating complete
  declarations exported by a value.

Do not reconstruct declarations from maps or `NamedMapView`. `NamedMapView`
still has live named-access, map-composition, generic-projection, and family
presentation consumers, but it is not declaration authority and never creates
lexical scope.

Only these boundaries may execute an `ExpressionBlock`:

1. explicit resource execution;
2. direct `WithExpression` operand consumption; and
3. module import preparation.

No general materialization or demand helper may execute blocks. Ordinary
function application, declaration lookup, scoped opening, renderer selection,
and closure helpers return block values unchanged. A block exports only its
yielded value, never its completed scope.

### Import modes

Module import behavior uses the existing dependent-declaration abstractions;
"one name" and "several names" are properties of complete declarations, not
new module or syntax-rule types.

Unqualified module import:

1. requires exactly one complete yielded declaration;
2. requires that declaration to define exactly one name;
3. evaluates that declaration through its captured environment;
4. explicitly executes one block if that evaluation returns a block;
5. requires a declaration family on the resulting value; and
6. installs that inner family's complete declarations unqualified.

Qualified module import:

1. accepts zero, one, or many complete yielded declarations;
2. accepts declarations defining several syntax rules or names;
3. evaluates every complete declaration through its captured environment;
4. explicitly executes one block result when present; and
5. retains each complete outer declaration around its prepared value.

If an executed block yields another block, unqualified import rejects the
second block as non-openable; qualified import retains it as the outer
declaration's value.

Direct `WithExpression` evaluation is unqualified but imposes no singleton or
single-name restriction. Every operand family is one strict peer layer. An
unused overlap is valid, using an equally applicable overlap reports
`AmbiguousStrictImport`, and a higher local declaration wins.

### Explicit `datra`

DatraHost supplies one ordinary complete `datraDeclaration`. That declaration
evaluates to the family containing the syntax category declarations and the
native declared `begin` hook.

Callers introduce it through the same ordinary declaration-extension operation
used for other supplied declarations. Do not add `explicitDatraScope`, a
`datra` scope kind, a filename-derived namespace, or name-aware behavior in
generic scope code. DatraHost should not publicly expose installation helpers,
raw declaration lists, or a prebuilt privileged scope.

The declared hook is:

```text
`begin %_Block? yield %_Expr`
```

It receives already rewritten AST captures, closes the declarations and yielded
expression with the shared closure collector, and returns an `ExpressionBlock`
value. It never evaluates its captures. `_Block` accepts an absent block, one
declaration, or an exact declaration sequence. Capture splitting continues to
use the ordinary prepared-arity rules; do not add `begin`-specific parser or
matcher behavior. Native dispatch occurs only after this declaration branch is
selected.

### Rewrite-stack boundary

The current structural stack model is complete for this cutover. Preserve:

- block-wide `let` predeclaration for map sequences and function bodies;
- source-order declaration publication;
- complete `FunctionBody` declarations as indivisible structural children;
- candidate-local capture continuations;
- actual-child effects rather than capture-definition effects;
- template names remaining template-local;
- named-argument views advancing downstream structural children;
- authoritative finalized scoped-source opening; and
- publication wake-up restricted to the nearest structural declaration frame.

Do not reintroduce `rewriteScope`, `RewriteLocus`, a generic stack environment,
stored frame-owner fields, synthetic scoped candidates, or a post-rewrite
normalization pass.

### Closure and presentation boundary

Closure collection starts from resolved declaration roots. A qualified path
such as `Std.Int` remains written as `Std.Int`; the collector captures the
complete `Std` declaration once, even when another path such as `Std.Bool` is
also used. Captured implementations resolve through their own captured scope
and provenance. Block locals remain local, and only an actual recursive self
edge is rewritten to contextual `this` and wrapped in `Fun`.

The focused closure suite is deliberately stdlib-free. It covers retained
qualified paths, capture-free and first-reference-order behavior, shared-root
deduplication, identity across distinct scope activations, transitive
dependencies, recursion, mutual recursion, block-wide `let`, and contextual
depth. The old bundled-stdlib closure suite has been removed rather than kept
as a second compatibility contract.

Keep one typed successful-value rendering path:

```text
InterpretedValue
  -> select ValuePresentation or private legacy presentation
  -> render selected presentation
  -> Either PresentationFailure String
```

`renderInterpretedValue` is diagnostic-only compatibility. Evaluator semantics
must use the typed result. `renderSelectedPresentation` and the legacy selector
remain private, and the legacy allowlist must not acquire a case for
`ExpressionBlock` or another value introduced by this cutover.

## Remaining implementation order

### 1. Finish module preparation in a focused module

Move `prepareModule`, prepared-module installation, and their private helpers
out of `Evaluation.Expression` into one focused application-layer module. This
is relocation of existing ownership, not a new module abstraction.

Complete retained-source preparation there:

- evaluate source and evaluated implementations through the existing complete
  declaration machinery;
- keep ordinary declaration lookup unchanged;
- perform the explicit one-block consumption only inside module preparation;
- enforce unqualified cardinality before opening the prepared value;
- preserve complete outer declarations in qualified mode; and
- install a module atomically only after every selected declaration succeeds.

Keep `dependentDeclarationsForValue` as the one family-extraction boundary. It
accepts an already evaluated value and fails when that value has no declaration
family. Callers own evaluation and any explicit block consumption before using
it. The old evaluate-and-open wrapper is gone; do not introduce another
combined boundary in the module code.

Delete duplicate preparation, export-scope reconstruction, namespace-shaped
module values, standard-library content bypasses, and installation paths as
their callers migrate. The prepared record remains only:

```text
PreparedModule
  { identity
  , importMode
  , declarations :: [DependentDeclarationBinding]
  }
```

Fix module loading at the same boundary:

- pass caller-selected standard-library visibility into module parsing instead
  of hardcoding `NoStandardLibrary`;
- prepare each requested module against the explicit base plus earlier
  requested modules;
- preserve request order for both rewriting and installation; and
- use module identity only for input location, deduplication, order, and
  diagnostics.

Reduce DatraHost's public application surface to `datraDeclaration`. Tests that
currently inspect `datraValue` or `datraDeclarations` should instead inspect the
ordinary binding through the same family/declaration operations used by
production.

Focused module tests must cover:

- unqualified zero, plural, and multi-name rejection;
- unqualified singleton evaluation and inner-family opening;
- qualified empty, singleton, plural, and multi-name retention;
- retained-source, already evaluated, native, and block-backed declarations;
- one block execution at the import boundary and no execution at lookup;
- nested yielded blocks;
- preservation of heads, modifiers, captures, identity, and provenance;
- non-family rejection where opening is required;
- non-yielded locals remaining private;
- ordered imports and filename independence; and
- atomic failure without partial installation.

Retain the direct `WithExpression` tests for unused overlap, disjoint members,
ambiguous use, higher-local precedence, non-singleton families, multi-name
declarations, explicit block operands, and nested block rejection. Do not move
those semantics into module preparation or source syntax.

### 2. Integrate and delete stale paths

Add one non-stdlib integration test which:

1. constructs the ordinary `datraDeclaration` binding;
2. installs it through ordinary declaration extension;
3. parses and rewrites declared `begin`;
4. constructs and executes a closed `ExpressionBlock`;
5. opens the yielded family through a scoped expression; and
6. prepares the same block-backed declaration in both module modes.

Assert that unqualified import opens the evaluated singleton's inner family and
qualified import retains the complete evaluated outer declaration. Include a
qualified closure capture so module preparation exercises the new collector.

At each checkpoint, audit `Evaluation/Expression.hs` first and then transitive
consumers. Remove stale exports, imports, diagnostics, fixtures, and helpers in
the same change that removes their final caller. In particular, the completed
tree must have no:

- ambiguous `interpret*` evaluation wrappers;
- general demand/materialization helper;
- duplicate block executor;
- public DatraHost installation or scope helper;
- public raw DatraHost declaration list/value;
- module preparation inside the evaluator knot;
- loader hardcoding `NoStandardLibrary`;
- generated closure aliases or name/expression-only dependency identity;
- renderer newline-map compatibility path;
- map-to-declaration reconstruction;
- privileged `datra` scope; or
- reintroduced rewrite-stack compatibility path.

Search gates must also prove that `Rendering.LegacyCanonical` is imported only
by `Rendering`, runtime `StrictImport` is used only by direct
`WithExpression`, and core `Begin`, `WithScopes`, syntax-only strict imports,
and old rewrite-scope symbols remain absent.

Run focused DatraTypes, parser, interpreter, CLI, closure, and module tests after
each checkpoint. Broad bundled fixtures may remain out of date while the
cutover is in flux; do not restore compatibility code merely to make old
`Std.(yield ...)` envelopes or namespace-shaped expectations pass.

The retained CLI contract is intentionally small:

- `eval 7` and `eval (7)` agree;
- `build 7` and `build (7)` report the same block-required failure;
- `build begin yield 7` executes once; and
- source execution and canonical-AST execution agree.

These tests currently meet the known bundled-stdlib `_declaration` boundary
before reaching their assertions. Do not bypass that boundary with synthetic
syntax or parenthesis-driven behavior; they become part of the focused gate
once ordinary `datra` installation and module preparation let the real standard
library load far enough.

## Standard-library gate

Only after the focused gate passes, load `libs/std.datra` through the same
production path:

1. construct and ordinarily install `datraDeclaration`;
2. parse and rewrite `std.datra` with that explicit binding;
3. execute the outer declared block;
4. verify that its yielded family contains exactly the complete `Std`
   declaration;
5. apply unqualified singleton/single-name selection;
6. evaluate `Std` through its retained captured environment;
7. execute the returned inner block at the module boundary; and
8. stop because `let_body` is unresolved.

The causal missing declaration must be `let_body`. Failure in parsing, explicit
host installation, declared `begin`, closure capture, module cardinality, or
block-backed import preparation has not reached the target.

Do not implement `with_body`, add `with` to DatraHost, or fill unrelated native
capabilities to move the trace forward. `public` remains declaration metadata
without evaluator meaning.

## Completion condition

The cutover is complete when the focused gates pass, the stale-path searches
are clean, and the standard-library trace reaches unresolved `let_body` through
the ordinary module path. At that point delete this transitional document; the
code and focused tests become the source of truth.
