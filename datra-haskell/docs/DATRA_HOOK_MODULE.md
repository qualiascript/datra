# Datra Host, Execution Blocks, and Modules

## Goal

Finish the declaration-driven block and module cutover, then drive the current
`libs/std.datra` to its next real missing declaration: `let_body`.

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
declaration whose implementation constructs and executes the inner block when
the declaration is materialized. It is neither a namespace wrapper nor the
already-yielded value of that block.

Gate 1 finishes the shared machinery without loading a bundled library. Gate 2
supplies `datra` explicitly to `std.datra` and verifies that parsing, block
execution, singleton import, and `Std` materialization succeed before unresolved
`let_body` stops evaluation.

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
  declarations exported by a value. `NamedMapView` remains only an ordinary
  value projection.
- Only a selected descriptor branch uses `DependentDeclarationBranchForm`.
  Native dispatch occurs only when that branch is applied.
- The explicit `datra` family contains seven simple capture-free `val` type
  declarations and one unnamed native `begin` declaration.
- `ExpressionBlock` and its type value are DatraTypes values. A block is
  structural and non-renderable; `_ExpressionBlock` renders only because its
  ordinary `val` declaration supplies that name.
- Presentation is owned by `ValPresentation` or `ASTPresentation`. The central
  selector may use the private legacy allowlist only for pre-Gate-1 values.
- `WithScopes` remains an AST construct. `with_body` resolves to nothing and
  stays that way.

Do not add another declaration, namespace, public-scope, syntax-registry,
module-value, block, hook, or presentation model.

## Target architecture

### Structural closure data

Add this DatraTypes structure with a private constructor:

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

Move `FunctionSource` out of `DatraLanguage.AST` and into DatraTypes. It becomes
a small structural source algebra:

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
than adapting them to produce `ClosedExpression`. If `DependencyAddress` or
`dependentDeclarationBindingOrigin` has no remaining consumer after roots are
captured directly, remove it as part of that cutover.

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

After connection, delete all core ownership of `begin`:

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

### Execution and value opening

`executeExpressionBlock` is the only block executor. It:

1. creates an isolated lexical parent retaining activation, handoff, contextual
   levels, and captures, but no unrelated ambient declaration layers;
2. installs captures outside the body contextual `this`;
3. installs body declarations with source-order and block-wide `let` behavior;
4. evaluates the yielded expression exactly once; and
5. returns `{ value, completedScope }`.

`completedScope` is only for lexical execution, closure capture, and handoff. It
is never an export surface. Ordinary demand executes at most one block layer.

Create one application-layer value-opening operation:

```text
evaluate operand
  -> demand at most one ExpressionBlock
  -> require DependentDeclarationFamily on the yielded value
  -> materialize complete DependentDeclarationBinding values
  -> install one explicit import layer
```

Evaluation, syntax rewriting, every `WithScopes` operand, scoped expressions,
and modules use it. Failures remain typed; no caller converts them to absence.
Strict `WithScopes` operands stay separate peer layers. Scoped expressions use
preferential import.

Opening a block which yields `4` therefore attempts to open `4` and reports the
same non-openable-value error as every other consumer. The completed scope and
non-yielded locals are irrelevant.

### Recreated module boundary

Delete current module preparation and installation before adding the
replacement. Do not adapt it in place.

The replacement stores only:

```text
PreparedModule
  { moduleIdentity
  , importMode
  , declarations :: [DependentDeclarationBinding]
  }
```

Preparation receives an explicit base and one ordinary source expression,
requires an `ExpressionBlock`, executes exactly one layer, and opens only its
yielded value through the shared family operation.

- `UnqualifiedModuleImport` requires exactly one yielded declaration.
- `QualifiedModuleImport` accepts zero, one, or many and installs all of them.

Both preserve complete heads, modifiers, captures, syntax, and provenance.
Neither derives a name from the filename, inspects block locals, opens named-map
members, or stores a namespace/export scope. Imports fold in request order and
one module installs atomically.

Module identity remains only for locating input, deduplication, request order,
and diagnostics.

## Gate 1 implementation order

Gate 1 is one production cutover. These are implementation/test checkpoints,
not permission to retain both semantic paths. Gate 1 tests explicitly construct
their environment and never load `std.datra` or another bundled library.

### 1. Structural closure and declared syntax

1. Add private-constructor `ClosedExpression` and the DatraTypes
   `FunctionSource` algebra.
2. Add pure function-source projection and focused projection tests.
3. Replace closure collection with root-preserving structural capture.
4. Use the collector to construct `ExpressionBlock` from hook captures.
5. Route parser tests through an explicitly installed `datra` binding.
6. Connect declared `begin`, then delete core `Begin` and current closure
   reconstruction in the same production cutover.

Tests cover capture-free and captured presentation, application/specification
composition, optional empty and single-declaration blocks, exact capture arity,
retained `Std.Int`, shared `Std` prefixes, source position, block-wide `let`,
recursion, mutual recursion, transitive/private dependencies, and `_this`/`_it`
depth. They assert that no generated alias or synthetic child scope appears.

### 2. One execution and opening boundary

1. Tighten `executeExpressionBlock` to the isolation and one-yield rules.
2. Keep `demandValue` to one block layer.
3. Replace `openDependentDeclarationScope` with typed shared opening.
4. Route scoped evaluation, syntax rewriting, and `WithScopes` through it.
5. Delete direct-family and named-map alternatives which bypass it.

Tests cover scalar and `this` yields, omission of non-yielded locals, capture
visibility without membership in `this`, ambient isolation, lazy block-backed
declarations, nested-block one-layer demand, strict ambiguity, preferential
shadowing, syntax/value agreement, and failure when a block yields `4`.

### 3. Delete and recreate modules

1. Disconnect and delete current preparation/installation and the std parser
   bypass.
2. Introduce the minimal `PreparedModule` above.
3. Prepare through the shared executor and value opener.
4. Install complete declarations atomically in request order.

Tests cover unqualified zero/single/plural cardinality; qualified
empty/single/plural families; scalar rejection; non-yielded-local omission;
block-backed singleton materialization; retained heads, modifiers, and private
captures; ordered imports; atomic failure; and filename independence.

### 4. Current stale-path and integration audit

Audit `Evaluation/Expression.hs` first, then transitive consumers. The current
tree still contains these paths, and Gate 1 deletes or privatizes all of them:

- core block syntax: `Begin`, `BeginValue`, `BeginWord`, their canonical parser,
  normalizer, lowering, traversal, renderer, pretty-printer, syntax-rewriter,
  evaluator, and closure cases;
- resource-shape helpers `yieldedIdentifier` and `namedBeginBlock`;
- closure reconstruction through `dependencyReference`,
  `prependDependentDeclarationName`, `scopeDefinitions`, generated underscore
  aliases, synthetic qualified child scopes, and the current source-placement
  flags;
- scope opening through `openDependentDeclarationScope`, which converts typed
  evaluation/family failures to absence and bypasses one-layer demand;
- module flow through `prepareModuleWithBase`, `installPreparedModule`,
  `openPreparedModuleDeclarations`, `parsedDefaultModule`, Boolean
  `standardModuleScope`, implicit `defaultModuleScope`/
  `standardLibraryModuleSource` bootstrapping, and the standard-library
  filename/content bypass;
- module tests and CLI assumptions which still describe imported declarations
  as a filename-independent namespace rather than explicit import-mode results;
- presentation compatibility wrappers: privatize
  `renderSelectedPresentation`; migrate production callers of
  `renderInterpretedValue` and `renderInterpretedValueAsNewlineMap` to the typed
  presentation result where they must distinguish unavailable presentation;
  retain a diagnostic-string adapter only where it has an independent
  diagnostic responsibility;
- the public `mapInterpretedForm` surface after its external consumers are moved
  behind branch-preserving value operations; and
- `DependencyAddress`/declaration-origin plumbing if the new root capture and
  recreated module paths leave it without an independent semantic role.

Keep `NamedMapView`: ordinary named access and map behavior still use it. It
must not become declaration authority. Keep `NoInsertion`: it is an ordinary
value capability unrelated to this cutover.

Search gates must prove the deleted symbols are absent, that
`Rendering.LegacyCanonical` is imported only by `Rendering`, and that no second
block executor, block renderer, standard-library bypass, generated closure
alias, synthetic child scope, or map-to-declaration reconstruction remains.

One non-stdlib integration test must explicitly install `datra`, parse declared
`begin`, construct and execute a closed block, open its yielded family through a
scoped expression and `WithScopes`, and import the same block in both module
modes. Include a retained block-backed singleton and qualified closure capture.

At gate exit run affected DatraTypes, parser, interpreter, CLI, and library
suites. Bundled-library failures are not Gate 1 evidence.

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
4. unqualified import materializes `Std`;
5. materializing `Std` executes its retained inner block; and
6. evaluation stops because `let_body` is unresolved.

The displayed diagnostic may wrap this as missing implicit `begin`, but the
causal missing declaration must be `let_body`. Failure in parsing, bootstrap
opening, block construction, module cardinality, or `Std` materialization does
not reach the target.

## Non-negotiable invariants

- There is one dependent-declaration system and one declaration-family export
  capability.
- A block exports only its yielded value, never its completed scope.
- `public` has no evaluator meaning.
- `WithScopes` stays AST-owned; `with_body` stays unresolved.
- Expression-block values never render. Function closures render only through
  `ASTPresentation` of explicit `with` syntax.
- Rendering is owned only by `val` or AST. The legacy allowlist never admits a
  Gate 1 value.
- Native hooks receive raw prepared captures and dispatch only from a selected
  declaration branch.
- Qualified closures retain written paths and capture each ordinary root once.
- Module mode is explicit: unqualified means exactly one yielded declaration;
  qualified means every yielded declaration.
- Module handling is deleted and recreated, not layered over the old loader.
