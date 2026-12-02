# Datra Host, Execution Blocks, and Modules

## Goal

Finish the declaration-driven block and module cutover, then drive the current
`libs/std.datra` to its next real missing declaration: `let_body`.

Every executable source or canonical-AST input is one ordinary expression. The
entry point evaluates that expression, requires an `ExpressionBlock`, and
executes exactly that block. Parentheses are only expression grouping; they do
not select evaluation instead of execution, and the parser never supplies an
implicit block.

The CLI exposes evaluation separately through `eval`. `eval` parses and rewrites
ordinary source, evaluates it once, and returns that value without requiring or
executing an `ExpressionBlock`. `build` and canonical-AST `interpret` remain
execution commands.

The standard library is an ordinary unqualified module with one explicit input,
the dependent declaration `datra`:

```text
datra.(
  begin
    Std := (begin
      ...
    yield public this)
  yield this
)
```

The outer block yields a declaration family containing `Std`. `Std` is a source
declaration whose implementation constructs the inner block. Ordinary
declaration evaluation leaves that block as a value. The module import
mechanism is solely responsible for executing it during import preparation.
Unqualified import opens the resulting inner family; qualified import retains
the complete `Std` declaration around the resulting value. `Std` is neither a
filename-derived namespace nor the already-yielded value of that block before
import preparation.

Gate 1 finishes the shared machinery without loading a bundled library. Gate 2
supplies `datra` explicitly to `std.datra` and verifies parsing, outer block
execution, singleton/single-name unqualified selection, and entry into `Std`
import preparation before unresolved `let_body` stops evaluation.

The tree is partway through this cutover. Structural DatraTypes ownership,
ordinary resource parsing, explicit evaluation/execution entry points, the
minimal prepared-module record, and removal of core `Begin`/`WithScopes` are
already present. The remaining plan below starts from that tree. It must delete
the surviving compatibility paths rather than recreate abstractions already
removed.

## Foundation to preserve

The remaining work must use these existing abstractions:

- `DependentDeclaration head implementation` is the one structural declaration
  shape. Source declarations use `Expression` for both parameters;
  `EvaluatedDependentDeclaration` changes only the implementation parameter.
- A declaration implementation is retained source or evaluated. Evaluated
  implementations contain an interpreted value or typed native hook.
- `DependentDeclarationBinding` and `ScopedDependentDeclaration` carry runtime
  declaration identity and captured scopes.
- `DependentDeclarationFamily` is the sole capability for enumerating complete
  declarations exported by an evaluated value. It is not the syntax
  rewriter's view of declarations inside a captured block.
- `NamedMapView` is not a lexical or declaration capability. Current named
  access, map concatenation, generic projection, and declaration-family value
  projection still consume it, so this cutover must neither use it to drive
  structural scope nor delete it without first replacing those ordinary map
  consumers.
- Only a selected descriptor branch uses `DependentDeclarationBranchForm`.
  Native dispatch occurs only when that branch is applied.
- The explicit `datra` family contains seven simple capture-free `val` type
  declarations and one unnamed native `begin` declaration.
- `ExpressionBlock` and its type value are DatraTypes values. A block is
  structural and non-renderable; `_ExpressionBlock` renders only because its
  ordinary `val` declaration supplies that name.
- `WithExpression` is private-constructor structural DatraTypes data. It is not
  an AST form, interpreted-value form, type value, presentation, host
  declaration, or native hook. `with_body` resolves to nothing and stays that
  way. A direct application-layer evaluator may consume an explicitly
  constructed `WithExpression`; this does not expose `with` to Datra source.
- Runtime `StrictImport` and `AmbiguousStrictImport` remain solely for that
  direct evaluator. Strict-import syntax-candidate machinery and
  `AmbiguousStrictSyntaxImport` do not.
- Presentation is owned by `ValPresentation` or `ASTPresentation`. The central
  selector may use the private legacy allowlist only for pre-Gate-1 values.

Do not add another declaration, namespace, public-scope, syntax-registry,
module-value, block, hook, presentation model, resource envelope, or
execution-mode type.

## Target architecture

### Structural closure data

Use the existing DatraTypes structure with its private constructor:

```text
ClosedExpression
  { capturedDeclarations
      :: [DependentDeclaration Expression Expression]
  , bodyExpression :: Expression
  }
```

It contains syntax only: no `Scope`, callback, cache, module identity, rendered
string, or evaluator state. Its smart constructor normalizes the body and
declaration implementations.

`ExpressionBlock` remains the block-specific DatraTypes value:

```text
ExpressionBlock
  { capturedDeclarations
  , bodyDeclarations
  , yieldedExpression
  }
```

It does not encode its body with `FunctionBody`, `Begin`, or another generic AST
constructor. `ClosedExpression` and `ExpressionBlock` share one application-layer
capture algorithm and one set of capture invariants. They do not need a new sum
type merely to share code.

Use the existing separate DatraTypes structure with its private constructor:

```text
WithExpression
  { withExpressionOperands :: [Expression]
  , withExpressionBody :: Expression
  }
```

Its smart constructor normalizes its operands and body. It contains syntax only:
no `Scope`, import policy, evaluated operand, callback, cache, presentation, or
host identity. Its entire DatraTypes public surface is the opaque type,
`makeWithExpression`, and the two field projections above. Gate 1 does not make
it a source-level executable form or add it to `ValueForm`,
`ValueSemantics`, `CanonicalResult`, the canonical AST, or DatraHost. Direct
DatraTypes tests cover construction, normalization, equality, and ordering. It
has no Datra specification, subfederation, optional-name, or `of` surface in
this gate; do not add placeholder operations for them. A later `with_body`
implementation can add the application boundary it needs without reviving an
AST-owned semantic form.

The application layer retains direct evaluation of an explicitly constructed
`WithExpression`. It evaluates each explicitly supplied operand; when an
operand produces an `ExpressionBlock`, the `WithExpression` evaluator executes
exactly that block, then requires a `DependentDeclarationFamily` on the result.
A non-block operand is required to carry the family directly. It imports the
complete declarations from every family unqualified, without a singleton or
single-name restriction, and evaluates the body. Each operand family is one
strict peer layer. Reuse the existing runtime strict-overlap resolution: do not
reject an unused overlapping declaration at import time, but reject an
expression as soon as resolving it finds equally applicable declarations from
multiple peer families. A higher local declaration still wins. Preserve these
four semantic cases in direct evaluator tests:

- an unused overlapping name is accepted;
- disjoint members beside an overlap remain available;
- using the overlap reports `AmbiguousStrictImport`; and
- a higher local declaration wins over the overlap.

Also cover one operand family containing several declarations and one complete
dependent declaration defining several names. Neither is a cardinality error
for `WithExpression`.

Delete `WithScopes`, `WithScopesValue`, and `WithScopesForm` and all of their
normalization, lowering, traversal, canonical parsing, rendering,
pretty-printing, syntax-rewriting, evaluation, property-generator, and fixture
paths. With no source-level `with` path, delete `AmbiguousStrictSyntaxImport`
and the syntax-rewriter provisional-candidate machinery whose only purpose is
strict peer syntax imports. Do not preserve syntax-level strict imports for a
future host implementation. Retain the runtime strict layer and runtime
ambiguity diagnostic only because the direct `WithExpression` evaluator uses
them now. Before deleting any syntax-side strict branch, verify it is not the
implementation of the runtime overlap resolution just described; delete by
consumer, not by similar naming.

`FunctionSource` now lives in DatraTypes rather than `DatraLanguage.AST`. Keep
it as this small structural source algebra:

```text
FunctionSource
  = ClosedFunctionSource ClosedExpression
  | AppliedFunctionSource FunctionSource FunctionSource
  | SpecifiedFunctionSource FunctionSource FunctionSource
```

Keep constructors private behind leaf, application, specification, and
presentation operations. Composition nodes prevent two independently closed
capture scopes from being flattened into one collision-prone list; they are not
a second expression AST.

One pure `functionSourcePresentation :: FunctionSource -> Expression` projects
the structure to AST:

- a capture-free leaf projects to its body;
- a captured leaf projects to `with (begin <captures> yield this) <body>`;
- application and specification project their children and build the
  corresponding ordinary AST nodes.

The projected `begin` is ordinary unresolved declared syntax built from existing
raw AST forms. It is resolved against the explicit `datra` declaration. It is
not an `ExpressionBlock` rendering and does not justify a core `Begin`
constructor. `makeFunctionValue` and `makeFunctionBodyValue` attach
`ASTPresentation` from this projection; only the AST renderer produces text.

Recursion is represented in the leaf body with the existing `Fun` AST form.
For a captured recursive leaf, projection inserts the `with` scope inside the
outer `Fun`, allowing mutually recursive captured declarations to see function
self. Nonrecursive leaves place `with` around the body. Outer contextual values
are captured as ordinary roots rather than controlling presentation placement.

### One capture algorithm

Closing receives a lexical resolver and a structural boundary, then returns the
same body shape plus an ordered list of captured root declarations. It must:

- retain written references such as `Std.Int` in the body;
- capture `Std` once for both `Std.Int` and `Std.Bool`;
- retain the root declaration's head, modifiers, implementation, and provenance;
- close captured implementations transitively without evaluating them;
- honor source position, block-wide `let`, private dependencies, recursion, and
  contextual depth;
- deduplicate by declaration identity, not rendered name; and
- keep block locals out of captures and captures outside the block body's
  contextual `this`.

The collector may rewrite the actual recursive self edge to contextual `this`
and wrap that body in `Fun`. It must not rewrite ordinary paths, prefix names,
flatten a qualified member, generate a child scope, or recover declarations
from a map.

This replaces the current closure reconstruction. Delete its generated private
references, prefixing, grouped child scopes, and source-placement flags rather
than adapting them to produce `ClosedExpression`. `DependencyAddress` and
`dependentDeclarationBindingOrigin` are already absent; do not reintroduce
either as the collector is replaced.

### Declared `begin`

Raw `begin ... yield ...` is selected through the unnamed declaration in the
explicit `datra` family:

```text
`begin %_Block? yield %_Expr`
```

The native hook receives prepared AST captures and never evaluates them. It
decodes zero or more declarations plus the required yielded expression, runs
the shared closure collector, and returns `makeExpressionBlockValue`.

`_Block` accepts an empty block, one declaration, or an exact declaration
sequence, including a raw `SyntaxBoundary` introduced by grouping. Capture
splitting remains the ordinary prepared-arity rule: one Atlas-map expression is
one capture; several captures split only when their count equals the branch
arity.

Raw and canonical parsing both produce unresolved syntax and use the ordinary
syntax rewriter with an explicitly supplied `datra` binding. There is no parser
fallback to a core block constructor.

Core ownership of `begin` has been removed. Keep all of these absent:

```text
Expression.Begin
OperatorExpression.BeginValue
Reserved.BeginWord
canonical begin-block parsing
normalization, lowering, traversal, source, and pretty cases
syntax-rewriter Begin scope cases
evaluator Begin cases
closure-generated Begin
yieldedIdentifier and namedBeginBlock
```

### Resource evaluation and execution

Raw source parsing accepts one complete ordinary expression:

```text
layout -> elements until end of input -> one expression -> end of input
```

Reuse the existing element parser and sequence builder which preserve logical
newlines and semicolons inside parenthesized expressions. Generalize their
boundary from a closing delimiter to end of input; do not add a second resource
grammar. Rename helpers whose names still claim they are parenthesis-specific.
The resource boundary itself does not add `SyntaxBoundary`.
`SyntaxBoundary` remains only the transient grouping node introduced by written
parentheses.

The parser does not inspect the first token, require an outer parenthesis,
classify a resource envelope, or synthesize `begin`/`yield`.

Keep exactly two application entry points over the same evaluator and installed
scope:

```text
evaluate expression
  -> evaluate once
  -> return the value unchanged

execute expression
  -> evaluate once
  -> require ExpressionBlock
  -> executeExpressionBlock once
  -> return the yielded value
```

This is a thin entry-point split over the existing evaluator and
`BlockExecutionResult`, not a second evaluator or executor.

The block requirement uses one general typed failure, including the actual
value kind. Delete `ModuleRequiresBlock` and any command- or module-specific
block recognition once their callers use this boundary. Delete `demandValue`
entirely. An `ExpressionBlock` is an ordinary value everywhere except an
explicit execution boundary; function operands, arguments, scoped operands,
opening, rendering, and ordinary evaluator helpers must not execute it
implicitly. Direct `WithExpression` evaluation is itself an explicit execution
boundary for the operands supplied to it.

The CLI reuses the existing source input, module, standard-library, locale, and
output option parsers. It adds no mode flag or second parsing pipeline:

```text
ast        source        parse and rewrite only
eval       source        evaluate only
build      source        emit AST and execute
interpret  canonical AST execute
```

`eval`, `build`, and `interpret` render successful results through the same
typed presentation selection. Presentation unavailability is a typed command
failure; `eval` never executes a block merely to obtain renderable output and
does not use the diagnostic-string rendering adapter as value presentation.

Migrate callers to explicitly named evaluation or execution functions, then
delete the ambiguous top-level `interpret*` wrappers which combine evaluation
with permissive demand. Core evaluator tests use evaluation; program, module,
and CLI tests use execution.

### Execution and value opening

`executeExpressionBlock` is the only block executor. It:

1. creates an isolated lexical parent retaining activation, handoff, contextual
   levels, and captures, but no unrelated ambient declaration layers;
2. installs captures outside the body contextual `this`;
3. installs body declarations with source-order and block-wide `let` behavior;
4. evaluates the yielded expression exactly once; and
5. returns `{ value, completedScope }`.

`completedScope` is only for lexical execution, closure capture, and handoff. It
is never an export surface. There is no ordinary demand operation.

There are exactly three owners of block execution:

1. the resource execution entry point evaluated an expression and requires the
   result to be an `ExpressionBlock`; or
2. a direct `WithExpression` evaluator is consuming an explicitly supplied
   operand as an import source; or
3. the module import mechanism is preparing a selected declaration for import
   and that declaration's implementation evaluates to an `ExpressionBlock`.

Ordinary declaration resolution is not the second boundary. It evaluates or
applies the declaration implementation and returns the resulting value
unchanged, including an `ExpressionBlock`. Remove the current declaration-site
call to `demandValue` without replacing it. Module import owns the explicit
one-block execution needed to prepare a block-backed declaration such as `Std`.
Unqualified import opens the yielded family; qualified import installs that
yielded value behind the complete outer declaration. If that block yields
another block, unqualified opening rejects it while qualified import retains it
as the outer declaration's value.

The direct `WithExpression` evaluator implements its one-block rule at its own
operand boundary. It does not share a generic demand helper with module
preparation or resource execution. If the executed operand block yields another
block, family extraction rejects that second block as non-openable.

Keep one application-layer value-to-declarations boundary:

```text
declarations for value
  -> require DependentDeclarationFamily directly on that value
  -> enumerate complete DependentDeclarationBinding values
```

Callers own evaluation and then pass the resulting value to this boundary.
Scope-opening callers install the returned bindings as one explicit layer;
module preparation transforms selected bindings before atomic installation.
Failures remain typed; no caller converts them to absence. Scoped expressions
use preferential import. The direct `WithExpression` evaluator uses the same
family extraction with runtime `StrictImport`, without adding a source-syntax
opening mode. Do not add a second map-to-declaration or namespace-opening path.

Ordinary scoped opening of an `ExpressionBlock` therefore rejects the block
itself as non-openable; it does not execute it and then inspect the yielded
value. Direct `WithExpression` and module preparation perform their explicit
one-block consumption before calling the family boundary. The completed scope
and non-yielded locals are never declaration exports.

### Syntax-rewriting environments

Delete `rewriteScope`, `RewriteLocus`, and `stackRewriteScope`. Scope is not a
property that can be recomputed generically from an arbitrary expression/locus
pair. The rewrite machine already knows whether it is entering a structural
child, accepting an expansion, or resuming after a finalized child; those
transitions own the environment they need.

The replacement is structural and has no generic scope callback. Keep the
rewrite stack Datra-specific rather than preserving an unused generic
`environment` parameter: it has one caller and already schedules `Expression`
and declaration publication. `RewriteNode` owns a `Scope` directly, and the
stack calls the existing frame, predeclaration, and publication operations only
at the structural transitions below:

- the root uses the supplied environment unchanged;
- an accepted candidate expansion keeps the current environment;
- `AtlasMap` and `MapSequence` establish their block-wide `let` declarations
  once before child traversal, then publish ordinary declarations as finalized
  children advance;
- `FunctionBody` explicitly enters its declaration frame and predeclares its
  block-wide `let` declarations before traversing complete declarations and
  its result;
- the body edge of `MaybeThen` explicitly enters its declaration frame; and
- `ScopedExpression` rewrites its source in the enclosing environment, then at
  the existing fallible finalized-child/publication boundary evaluates that
  finalized source, requires its declaration family directly, installs one
  preferential layer, and traverses the body in the opened environment.

Ordinary traversal uses structural children, not an unqualified flattening of
every AST child. All expressions except `FunctionBody` retain their existing
immediate children. A `FunctionBody declarations result` instead traverses
`map DeclarationExpression declarations <> [result]`, with the inverse
installer rebuilding the `FunctionBody`. This makes one finalized declaration,
one publication cursor, and one complete head/implementation indivisible;
generic traversal of each `DependentDeclaration` remains inside its
`DeclarationExpression` child. Delete the current assumption that
`cursor < length declarations` identifies a declaration while generic AST
traversal may have produced several children for that declaration.

#### Finalization dependencies

Add one private structural ordering rule to ordinary traversal: a later child
may declare that its environment depends on an earlier child's finalized
result. This is scheduler ordering, not a new scope, AST, declaration, or
public dependency model. The only initial instance is the edge from a
`ScopedExpression` source to its body.

Most held children keep the existing behavior: record the child in
`ordinaryTraversalPending`, advance the cursor, and allow later siblings to
publish declarations which may wake it. A held `ScopedExpression` source does
not advance to the body. Keep that parent in `NodeWaiting` and treat a node
which is transitively waiting on a held descendant as a suspended child of its
outer parent. The outer traversal may put the whole scoped expression in its
existing pending map and continue with later outer siblings. If one of those
siblings publishes the declaration needed by the source, the existing wake
index resumes the source, then the scoped parent, and only then allocates the
body. A dependency cycle in which the source needs its own body remains
blocked and reports through the existing exhausted/rejection path.

Do not add another scheduler or copy the held-candidate index. Reuse
`NodeWaiting`, `NodeHeld`, `ordinaryTraversalPending`, and `machineBlocked`;
the missing operation is a transitive suspended-node check plus the one
source-before-body edge rule. Immediate and formerly pending finalized children
must pass through one shared child-installation function so the transition is
applied exactly once.

#### Finalized-child effects

The current `Maybe environment` publication result incorrectly interprets
every changed environment as a publication. Make the actual two-way
distinction private to the stack:

```text
continue Scope
  -> use this parent's continuation environment without waking blocked nodes

publish Scope
  -> replace the parent environment and wake blocked candidates owned by the
     same structural declaration frame
```

An ordinary child returns `continue` with the existing scope; this is the
trivial unchanged case, not a third effect. A finalized scoped source returns
`continue` with its advanced scope.

An `AtlasMap` or `MapSequence` does not itself publish merely because of its
constructor; it supplies an ordered local continuation to its actual children.
Any finalized actual child accepted by the existing `dependentDeclaration`
view produces `publish` to children on its right. Each complete `FunctionBody`
declaration child follows the same rule. Capture definitions do not enable or
suppress this effect: the same actual child has the same local structural
effect under `_Block`, `_Expr`, an alias, or no capture at all. A finalized
`ScopedExpression` source produces `continue`:
evaluate it authoritatively, extract its declaration family, install one
preferential layer, and do not wake unrelated nodes. The body edge then enters
its ordinary declaration frame using that advanced environment. No scoped
environment is written into an outer node or the global blocked-candidate
wake path.

Publication is local even though the blocker index is shared by the machine.
Derive a held node's nearest structural declaration-frame owner from its
immutable parent chain, starting at the held node's parent, and wake it only
from a publication by that owner. Do not store or propagate a second frame-owner
field on rewrite nodes. Starting at the parent is significant: a nested map's
own candidate still belongs to the surrounding frame until expansion is
accepted, while children allocated during that map's traversal belong to the
nested map. An earlier child of the same map or function body may be retried; a
held node in an outer sibling, nested block, scoped body, or candidate capture
may not be given the publishing node's environment. Keep one blocker index and
filter it by the derived owner rather than adding a second scheduler or blocker
table.

`RewriteNodeId` remains private scheduler identity: waiting parents, pending
siblings, and blocked candidates retain exact node handles after their original
call stack has unwound. Removing node identity would require a zipper or an
explicit continuation graph; it is not part of this cutover.

This effect may be a private stack type, but it must not be exported or become
a language-level import/scope abstraction. Consolidate the duplicate immediate
child and pending-child installation paths around it.

#### Candidate-capture continuations

Syntax-candidate captures are a second structural sequence. The matcher and
`CandidateFrame` already process them from left to right, but every child is
currently allocated from the candidate node's original environment. Give each
candidate frame a private continuation `Scope`; initialize it from the
invocation environment, allocate the next capture in it, and update it only
after the previous capture finalizes. Discard the continuation when that
candidate is rejected, and do not install it on the accepted expansion.

The continuation effect is selected by existing structural views, not by a
Datra identifier, an arbitrary AST constructor, or a generic named-map
projection:

- A name written on a template interpolation is template-local metadata, not a
  lexical declaration for another captured expression. In
  `%(_b : _Block) ... %(_e : _Expr)`, `_b` identifies the first capture to the
  declaration application, but it must not be installed in the `Scope` used to
  rewrite `_e`. Do not turn the second result of
  `compileDependentDeclarationTemplate` into a `DependentDeclarationBinding`
  or retain it in `CandidateFrame` as a scope effect.
- The evaluated named-argument view is the existing
  `argumentSchemaBindings . argumentSchemaFromValue` projection. When a finalized
  structural child exposes named-argument bindings, install those bindings
  through `evaluatedDependentDeclaration` in the child's continuation before
  the structurally dependent children run. This preserves cases where a named
  value such as `next : value` is available downstream. The parent expression's
  existing structural child topology still decides which children are
  downstream; this cutover does not redesign conditional or alternative-branch
  topology.
- Every capture child is rewritten as an actual structural child with its own
  local continuation. Effects produced by that child's finalized descendants
  are exported to the next capture; the capture definition is consulted only
  for matching and typing. Thus a captured map or sequence predeclares its
  actual `let` children, publishes its actual ordinary declaration children
  from left to right, and exports the resulting local continuation regardless
  of whether the admitting capture was `_Block`, `_Expr`, or an alias.
- A named block interpolation therefore has only the actual captured child's
  lexical effect. After `%(_b : _Block)` finalizes, later captures see
  declarations published by the captured expression, but they do not see
  `_b`. An absent optional capture has no actual child and therefore contributes
  no effect.

Keep the two declaration mechanisms distinct. A captured block exposes source
declarations structurally through `dependentDeclaration`; an evaluated value
opened by a scoped expression or import exposes complete declarations through
`DependentDeclarationFamily`. They meet only when both extend the same
ordinary `Scope`. Do not turn either one into a `NamedMapView` convention.

Keep typing dependency separate from lexical dependency:

- every completed capture may contribute its interpreted value to the existing
  `CandidateTypingContext`, allowing later expected types and the dependent
  declaration result to specialize from earlier inputs;
- a capture advances lexical scope only through structural views exposed by its
  finalized actual child; its capture definition never opens a scope.

Captures with neither view keep the candidate continuation unchanged. In
particular, an empty or ordinary-value map contributes no declarations merely
because it is map-shaped, while an actual child with a dependent-declaration
view contributes that declaration regardless of its capture type. Delete the
old adjacency rules for `DependentArgumentString` and
`ValueString`-of-`DependentArgument`; do not replace them with a template-name
binder or restore a parallel syntax context.

This is the declared `begin` instance of the general invariant. For
`begin %(_b : _Block)? yield %(_e : _Expr)`, rewrite a present `_b` completely
in the invocation environment, continue the candidate with its finalized
declaration environment, and only then allocate/rewrite `_e`. `_e` may use
declarations from the captured block but may not reference the template-local
name `_b`. If the block is absent, `_e` uses the unchanged invocation
environment. The native hook then receives the already rewritten block and
yielded expression and closes them; hook invocation is too late to repair
syntax resolution in `_e`.

The older matcher passed completed captures into later capture validation,
while the old core `Begin` node separately supplied the declaration frame
shared by its declarations and result. Preserve those two invariants through
one candidate-local continuation; do not restore core `Begin`, `rewriteScope`,
a parallel syntax context, template-name bindings, AST-based binder
reconstruction, or generic "captured maps open scopes" behavior.

Do not make a replacement `rewriteScope` fallible. Make the syntax evaluator
retain its `Either InterpretingError` result and convert failure to `Nothing`
only at speculative candidate-typing sites. The fallible finalized-child
boundary uses the same evaluator authoritatively and preserves its failure;
family extraction failures are preserved there as well. Replace the unused
generic `ExpectedDependentDeclaration` fallback with one scoped-source failure
which carries the finalized source and underlying `InterpretingError`. A failed
authoritative scoped open must never silently keep the enclosing scope.

Delete `openDependentDeclarationScope`. Also delete
`declaredCandidatesFor.scopedCandidates`: a `ScopedExpression` body is
traversed once in its opened environment, so enumerating a second synthetic
qualified application path is duplicate semantics. Delete the temporary
`openScopedSource` helper with `rewriteScope`; it is the same silent fallback
under a narrower name, not the finalized-child boundary described here.

### Recreated module boundary

The minimal prepared-module record now exists. Treat it as the replacement
boundary, not as permission to retain the old loader around it. Disconnect and
delete old preparation, namespace/export-scope reconstruction, standard-library
bypasses, and duplicate installation paths before completing behavior through
this record. Moving `prepareModule` out of the oversized evaluator module into
a focused application-layer module is file ownership, not a new module
abstraction.

The replacement stores only:

```text
PreparedModule
  { moduleIdentity
  , importMode
  , declarations :: [DependentDeclarationBinding]
  }
```

Preparation receives an explicit base and one ordinary source expression,
executes it through the shared resource boundary, and opens only its yielded
value through the shared family operation.

- `UnqualifiedModuleImport` requires exactly one yielded dependent declaration,
  and that declaration must define exactly one name. It evaluates that
  declaration through its captured environment, explicitly executes one block
  if evaluation returns an `ExpressionBlock`, requires a declaration family on
  the resulting value, and installs that resulting family's complete
  declarations unqualified. Zero declarations, multiple declarations, or a
  declaration which defines multiple names are rejected.
- `QualifiedModuleImport` accepts zero, one, or many yielded dependent
  declarations, including declarations which define multiple names. It
  evaluates every yielded declaration through its captured environment,
  explicitly executes one block when a declaration evaluation returns an
  `ExpressionBlock`, and retains each complete outer declaration around its
  evaluated result. It installs those prepared outer declarations under their
  declared names rather than opening each result's family.

These transformations belong to module preparation and occur before atomic
installation; ordinary declaration lookup never performs them. A non-block
declaration result is used unchanged. If an executed block yields another
block, unqualified import rejects it as non-openable, while qualified import
retains it as the outer declaration's value.

Both modes preserve the complete heads, modifiers, captures, syntax, identity,
and provenance appropriate to what they install. Neither derives a name from
the filename, inspects block locals, opens named-map members, or stores a
namespace/export scope. Imports fold in request order and one module installs
atomically.

The loader receives its base visibility from the caller. It must not hardcode
`NoStandardLibrary`. Each requested module is prepared with the same explicit
base plus declarations from earlier requested modules, so request order has one
meaning in both rewriting and installation. Gate-level tests may call the
lower-level preparation boundary with an explicitly constructed base instead of
loading bundled fixtures.

Module identity remains only for locating input, deduplication, request order,
and diagnostics.

## Gate 1 implementation order

Gate 1 is one production cutover. These are implementation/test checkpoints,
not permission to retain both semantic paths. Gate 1 tests explicitly construct
their environment and never load `std.datra` or another bundled library.

Net deletion is part of the gate. Each explicit local rule must replace and
delete a broader compatibility path in the same checkpoint; do not leave a
generic wrapper behind for hypothetical callers. Most of the expected line-count
drop comes from the evaluator demand path, rewrite-scope machinery, old closure
state, module-loader duplication, renderer adapters, and stale tests after their
replacement coverage is in place.

### 1. Lock structural ownership and remove host conveniences

The DatraTypes structures and removal of core `Begin`/`WithScopes` have landed.
Do not reimplement them. First make the remaining ownership boundary exact:

1. Keep `WithExpression` structural and opaque, with only its direct internal
   evaluator outside DatraTypes.
2. Preserve runtime `StrictImport` and `AmbiguousStrictImport` for the four
   direct semantic tests above.
3. Delete `AmbiguousStrictSyntaxImport`, provisional strict syntax candidates,
   and strict-candidate scheduler branches.
4. Reduce DatraHost's public application surface to the ordinary complete
   `datraDeclaration` binding. Delete `installDatraDeclaration` and
   `datraScope`; callers install the binding through the same declaration path
   as any other supplied value. Do not add `explicitDatraScope`, a special
   scope kind, or a name-aware bootstrap branch.

Search gates prove that core `Begin`, `WithScopes`, and all generated closure
alias helpers remain absent; `AmbiguousStrictSyntaxImport` is absent; runtime
strict imports have only the direct `WithExpression` consumer; and DatraHost
does not construct or install a privileged scope.

### 2. Establish explicit block consumers and remove implicit demand

1. Connect direct `WithExpression` operands to a local explicit one-block
   consumption case, keeping each resulting family as a separate strict peer
   layer.
2. Implement the two module-preparation rules at the module boundary:
   singleton/single-name evaluation followed by family opening for unqualified
   import, and evaluation of every complete outer declaration for qualified
   import. Both explicitly consume one block result when present.
3. At the retained-source declaration boundary, return the implementation or
   applied implementation result unchanged. Do not add a replacement helper.
4. Remove `demandValue` from declaration application, ordinary function
   application, operands, scoped expressions, opening, closed-expression
   helpers, and the old `WithExpression` path; then delete it.
5. Migrate callers to `evaluateExpressionInScope` or
   `executeExpressionInScope` and delete ambiguous `interpret*` wrappers whose
   only distinction was permissive demand.
6. Keep `executeExpressionBlock` as the single executor and verify that explicit
   resource execution, direct `WithExpression` operand consumption, and module
   import call it rather than duplicate its logic.
7. Make the shared family-opening boundary accept an already evaluated value
   and require the family directly.

Focused tests cover blocks remaining values in ordinary function/operand and
scoped-expression positions, direct family requirements for non-block import
sources, a block-backed retained declaration remaining a block under ordinary
resolution, one execution by the resource boundary, one execution of an
explicit block operand by direct `WithExpression`, one execution during module
import, a non-singleton/multi-name `WithExpression` operand, and a nested yielded
block remaining a value. Keep the four strict-import tests as direct
`WithExpression` evaluator tests.

### 3. Make rewrite environments structural

Make the Stack changes as small independently checked transitions. Do not land
one rewrite of the scheduler:

1. First replace the current simple-identifier Stack tests with a nontrivial
   declarative template whose selected expansion differs from ordinary
   `FunctionApplication` fallback. Add stdlib-free characterization for
   immediate and held children before changing production code. The held case
   places the declaration which resolves a scoped source in a later outer
   sibling; the body must not start until that source finalizes.
2. Delete syntax-only strict-import scheduling independently:
   `AmbiguousStrictSyntaxImport`, `ProvisionalCandidate`,
   `candidateSearchProvisional`, the strict candidate scan/commit branches,
   `stackStrictImportAmbiguity`, and the now-unused import-policy and layer
   fields on `StructuralCandidate`. Keep runtime `StrictImport` and
   `AmbiguousStrictImport` for direct `WithExpression` evaluation.
3. Introduce the private structural-child view and inverse installer. In
   particular, traverse each `FunctionBody` declaration as one
   `DeclarationExpression`, not as an assumed cursor over generic AST
   children. Prove that multi-rule/interpolated declaration heads publish only
   after their complete declaration finalizes.
4. Consolidate `resumeNode`'s immediate-child installation and
   `installPending` around one finalized-child installer. Add the private
   continue/publish effect there, retaining current publish-and-wake behavior
   for actual dependent-declaration children and complete function-body
   declarations. Do not infer an effect from a capture definition. Derive each
   blocked node's structural declaration-frame owner through its parent chain
   and restrict publication wake-up to that owner; do not add a stored owner
   field to rewrite nodes.
5. Give `CandidateFrame` a candidate-local continuation scope and allocate
   captures from it in source order. A finalized capture advances that
   continuation only with effects produced locally by its finalized actual
   child, including actual dependent declarations and evaluated named-argument
   views; a child with neither view leaves it unchanged. Capture definitions
   and template interpolation names never advance this scope. Reset the
   continuation for the next candidate and discard it after expansion. Keep all
   capture values in the existing typing context. Do not reintroduce the old
   adjacent-capture binder recognizers.
6. Add the source-before-body finalization dependency using the existing
   `NodeWaiting`, `NodeHeld`, pending-child map, and blocked-candidate index.
   Recognize transitively suspended children so an outer map can continue and
   publish what the held source needs. Do not add a second blocked-node table,
   a new scope kind, or a general dependency graph.
7. Move environment ownership into the structural transitions themselves:
   root and accepted expansions retain their environment; `AtlasMap` and
   `MapSequence` create an ordered local continuation and predeclare their
   actual `let` children once; `FunctionBody` enters one declaration frame and
   predeclares lets once; and only the body edges of `MaybeThen` and
   `ScopedExpression` enter their frames. Specialize the single-caller Stack
   and its nodes to `Scope` instead of retaining a generic environment
   parameter plus generic scope callbacks.
8. Make the syntax evaluator retain `Either InterpretingError` and suppress it
   only at named speculative typing sites. At the finalized scoped-source
   transition, evaluate authoritatively, require the family, return the private
   `continue` effect with the advanced scope, and never call a publication wake
   path. Preserve an evaluation/family failure in the scoped-source rewrite
   diagnostic.
9. In the same checkpoint, delete `rewriteScope`, `RewriteLocus`,
   `stackRewriteScope`, `openDependentDeclarationScope`, the temporary
   `openScopedSource`, `declaredCandidatesFor.scopedCandidates`, and the unused
   `ExpectedDependentDeclaration` fallback. Do not leave forwarding wrappers
   or an evaluator which silently returns the enclosing scope.
10. Delete the marked external `normalizeExpression` and
   `obsoleteNormalizeRewrittenSequence` seams by making candidate expansion and
   ordinary traversal construct the final sequence shape directly.
11. Fix declaration-template matching only where the declared `begin` path
   exposes generic matcher defects: programmatic optional interpolation must
   branch both present and absent forms, and logical line breaks must count as
   token whitespace for literal matching. Do not hardcode `begin`, add a parser
   fallback, or restore a core constructor.

Run the focused tests after every numbered checkpoint. They cover root and
accepted-expansion environment identity; `AtlasMap` and `MapSequence`
block-wide `let`; ordinary declaration publication waking an earlier held use;
complete `FunctionBody` declaration publication and result visibility;
`MaybeThen` frame isolation; immediate scoped opening; a held scoped source
resolved by a later outer declaration; no leakage into an outer sibling;
authoritative failure instead of silent scope fallback; identical immediate
and pending finalized-child effects; publication isolation between nested and
outer frames; candidate rejection rolling back its continuation; identical
effectful actual children producing identical local effects under `_Block`,
`_Expr`, and an alias; capture definitions with no effectful actual child
producing no effect; a template name such as `_b` remaining invisible to later
captured expressions; declarations from the actual captured block remaining
visible to those same expressions; an evaluated named-argument view extending
the existing downstream structural children; absent optional captures
contributing no effect; optional empty/single-declaration `begin`; and
multiline declared `begin`. These cases
construct their scopes directly, use syntax distinguishable from ordinary
application fallback, and do not load the standard library.

### 4. Replace closure collection from the roots

1. Replace the current collector with root-preserving structural capture using
   a collector-private scoped declaration identity.
2. Use the same collector for `ClosedExpression` and `ExpressionBlock` without
   adding a shared sum type.
3. Delete `closureSelfReferencedInDefinition`, its `inDefinition` plumbing,
   `selfIncludesDependencies`, and
   `contextualLevelIncludesDependencies` if their only remaining role is the
   ignored closure-placement path.
4. Do not revive public `DependencyAddress` or declaration-name prefixing to
   solve identity. The current `BindingDependency String Expression` key can
   collide for identical declarations in distinct scopes; fix that inside the
   collector with opaque scoped identity.

Tests cover capture-free and captured presentation, application/specification
composition, retained `Std.Int`, one capture for a shared `Std` root, source
position, block-wide `let`, recursion, mutual recursion, transitive/private
dependencies, and `_this`/`_it` depth. They assert that no generated alias,
flattened qualified member, or synthetic child scope appears.

### 5. Finish the focused resource and renderer cutover

1. Keep raw source as one end-delimited ordinary expression and remove any
   remaining helper/test assumption that written parentheses select behavior.
2. Route `eval` through evaluation and `build` plus canonical-AST `interpret`
   through execution.
3. Update the focused CLI cases and canonical/source goldens now: `eval 7` and
   `eval (7)` agree; `build 7` and `build (7)` fail with the same block-required
   error; `build begin yield 7` executes once; source and canonical execution
   agree.
4. Make test helpers choose evaluation or execution explicitly instead of
   wrapping expressions in parentheses or programs in an implicit `begin`.
5. Keep one typed successful-value rendering path. Privatize
   `renderSelectedPresentation`; remove the test-only
   `renderInterpretedValueAsNewlineMap` compatibility path and its legacy
   newline storage; retain a clearly diagnostic-only string adapter only where
   diagnostics independently need one.
6. Narrow or hide the public `mapInterpretedForm` surface after its remaining
   branch-preserving consumer has an appropriately scoped operation.

Do not migrate broad bundled-module fixtures merely to make unrelated suites
green while this implementation is in flux. In particular, defer mass changes
to old `Std.(yield ...)` envelopes and namespace-shaped expectations. Focused
CLI/golden changes are in scope because they directly specify the new resource
contract.

### 6. Clean and integrate the recreated module flow

1. Move preparation behind the minimal `PreparedModule` boundary and delete
   duplicate/legacy preparation, installation, export-scope, and std-content
   bypass paths.
2. Pass caller visibility into module loading instead of hardcoding
   `NoStandardLibrary`.
3. Preserve the mode-specific preparation behavior established in step 2 while
   moving it out of the oversized evaluator module; do not introduce a second
   preparation abstraction.
4. Prepare requested modules against the explicit base plus earlier requested
   modules, execute each source through the shared resource executor, and
   enumerate only the yielded value's family.
5. Install the fully prepared declarations atomically in request order. No
   ordinary declaration-resolution path may perform import preparation.

Focused Gate 1 tests construct explicit bases and cover unqualified zero,
plural, and multi-name rejection; unqualified single-name evaluation and inner
family opening; qualified empty/single/plural and multi-name evaluation;
non-family and scalar rejection where the selected mode requires opening;
non-yielded-local omission; block-backed import preparation; retained outer
heads, modifiers, and private captures in qualified mode; ordered imports;
atomic failure; and filename independence. Broad bundled-library fixture
migration waits for Gate 2 unless a fixture is needed to prove one of these
boundaries.

### 7. Final stale-path audit and verification

Audit `Evaluation/Expression.hs` first, then transitive consumers. At the
current checkpoint, delete or privatize these surviving paths:

- `interpretClosedExpression`, `interpretClosedWithDeclarations`, and other
  ambiguous wrappers which still demand or obscure evaluation versus
  execution;
- every `demandValue`/`interpretDemanded` call, including the retained-source
  declaration call; only direct `WithExpression` operand consumption and module
  preparation gain explicit non-resource execution calls instead;
- `rewriteScope`, `RewriteLocus`, `stackRewriteScope`,
  `openDependentDeclarationScope`, temporary `openScopedSource`, synthetic
  `scopedCandidates`, the generic Stack environment parameter, the unused
  `ExpectedDependentDeclaration` fallback, and the syntax-only strict-import
  scheduler/diagnostic machinery;
- marked post-rewrite normalization seams;
- unused closure state and dependency-inclusion flags, plus collision-prone
  collector identity which depends only on rendered name and expression;
- `installDatraDeclaration` and `datraScope`;
- module loading that hardcodes `NoStandardLibrary`, prepares inside the large
  evaluator module, or preserves duplicate preparation/installation paths;
- renderer compatibility exports and test-only newline-map rendering; and
- test helpers, focused CLI cases, README commands, and goldens which still use
  outer parentheses or an implicit core `begin` as a mode selector.

Do not use `NamedMapView` as declaration authority or as a structural-scope
trigger. It still has live ordinary named-access, map-composition, generic-
projection, and declaration-family projection consumers; deleting it belongs
only to a later change which replaces those consumers explicitly. Keep
`NoInsertion`: it is an ordinary value capability unrelated to this cutover.
Keep runtime `StrictImport` and `AmbiguousStrictImport` only for direct
`WithExpression` evaluation.

Search gates must prove deleted symbols are absent, that
`Rendering.LegacyCanonical` is imported only by `Rendering`, and that no second
block executor, block renderer, standard-library bypass, generated closure
alias, synthetic child scope, map-to-declaration reconstruction, or privileged
Datra scope remains. The rewrite Stack has no generic locus-to-scope callback;
its only finalized-child environment effects are the private continuation and
publication paths described above.

One non-stdlib integration test must install the ordinary `datraDeclaration`,
parse declared `begin`, construct and execute a closed block, open its yielded
family through a scoped expression, and import the same block in both module
modes. Assert that unqualified import opens the evaluated singleton's inner
family while qualified import retains the evaluated complete outer declaration.
Include a retained block-backed singleton and qualified closure capture.
Separate CLI integration tests cover evaluation versus execution. The direct
`WithExpression` cardinality and strict-overlap cases remain internal evaluator
tests; no Gate 1 source integration test parses or executes `with`.

At gate exit run affected DatraTypes, parser, interpreter, CLI, and focused
module suites. Classify unrelated bundled-fixture failures, but do not let them
drive compatibility code back into production. Gate 2 owns the bundled-library
trace.

## Gate 2: standard-library boundary

The standard-library caller explicitly installs `datra`, then parses, rewrites,
prepares, and imports `libs/std.datra` through Gate 1. No basename or content
check installs `datra` implicitly.

General `val`, captured/non-simple `val`, `val_body`, `_NaturalLiteral`,
`public`, `with_body`, and unrelated native capabilities remain unimplemented
unless the actual trace requires one before the target failure.

The trace must prove, in order:

1. explicit `datra` opens;
2. declared `begin` constructs and executes the outer block;
3. the yielded family contains exactly `Std`;
4. unqualified module preparation accepts `Std` as exactly one declaration
   defining exactly one name;
5. module preparation evaluates `Std` and enters its retained inner block; and
6. evaluation stops because `let_body` is unresolved.

The causal missing declaration must be `let_body`. Failure in parsing, bootstrap
opening, block construction, module cardinality, or `Std` import preparation does
not reach the target. No diagnostic or control path may refer to an implicit
`begin`.

## Non-negotiable invariants

- There is one dependent-declaration system and one declaration-family export
  capability.
- A block exports only its yielded value, never its completed scope.
- `public` has no evaluator meaning.
- `WithExpression` is structural DatraTypes data only. The AST has no semantic
  `with` form, DatraHost has no `with` declaration or hook, and `with_body`
  stays unresolved.
- Parentheses never select resource behavior. Execution requires one explicit
  expression-block value; top-level evaluation is selected only through the
  explicit evaluation entry point and `eval` command.
- Ordinary expression and declaration evaluation never auto-execute an
  `ExpressionBlock`. Only the explicit resource executor, a direct
  `WithExpression` consuming an explicitly supplied operand, and module import
  preparation execute blocks.
- Expression-block values never render. Function closures render only through
  `ASTPresentation` of explicit `with` syntax.
- Rendering is owned only by `val` or AST. The legacy allowlist never admits a
  Gate 1 value.
- Native hooks receive raw prepared captures and dispatch only from a selected
  declaration branch.
- Qualified closures retain written paths and capture each ordinary root once.
- A `ScopedExpression` body is not allocated until its source is finalized.
  Opening advances only that scoped parent's continuation environment and
  never wakes unrelated blocked nodes.
- Module mode is explicit: unqualified requires one declaration defining one
  name, evaluates it, and opens its resulting family; qualified evaluates every
  yielded declaration and retains the complete outer declarations around their
  resulting values.
- Direct `WithExpression` opening is unqualified but has no singleton or
  single-name restriction. Separate operand families are strict peers; an
  unused overlap is valid, an ambiguous use fails, and a higher local wins.
- Module preparation and direct `WithExpression`, not ordinary declaration
  lookup, own their explicit block-consumption rules.
- Module handling is deleted and recreated, not layered over the old loader.

After both gates, search gates, and focused integration tests pass, delete this
transitional design document rather than maintaining it as a second source of
truth.
