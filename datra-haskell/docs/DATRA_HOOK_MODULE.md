# Native Declaration Hooks, Closed Expressions, and Module Bootstrap

## Goal

Datra source syntax, native capabilities, closures, expression blocks, and
modules use the same dependent-declaration model.

The bundled standard library is an ordinary source module. Its only additional
input is an initial dependent declaration named `datra`. Opening `datra.()`
exposes Haskell-backed dependent declarations through ordinary scope opening.

The first end-to-end boundary is reached when `std.datra`:

1. parses as one ordinary scoped expression;
2. opens the injected `datra` declaration;
3. recognizes its outer singleton `Std` dependent argument;
4. constructs and executes the `Std` expression block; and
5. fails because `let_body` has not yet been declared.

The diagnostic may report `UnknownIdentifier "let_body"` directly or wrap it
in the current no-implicit-`begin` diagnostic. The underlying cause must be the
missing `let_body`, not raw parsing, missing `datra`, legacy module shape, or a
standard-library special case.

## Core invariants

### One declaration system

Every lexical name is represented by a scoped dependent declaration. Source
declarations, evaluator-created values, opened namespace members, contextual
bindings, and native hooks share:

- declaration heads and branches;
- modifiers;
- captured and family scopes;
- lookup and syntax matching;
- import precedence;
- shadowing protection;
- provenance; and
- public declaration scopes.

Declared syntax is derived directly from declaration heads. There is no
parallel syntax-rule, adapter, hook-matcher, or syntax-only scope system.

### Three declaration implementations

The unified declaration implementation has exactly three cases:

1. a retained source expression;
2. an already evaluated value; or
3. a typed Haskell hook.

All three participate in the same branch matching, raw capture transport,
capture preparation, piping, lookup, and shadowing behavior. Implementation
dispatch occurs only after a concrete declaration branch has been selected and
its captures have been prepared.

A Haskell hook has a private algebraic identity. Its identity is not a string,
rendered declaration name, callback address, or syntax-rewriter token. Hook
dispatch is total over that identity, so two structurally equal closed
declarations cannot select different Haskell behavior.

### Raw structural captures

Syntax matching retains every capture as a raw `Expression`. Candidate
selection never evaluates, renders, reparses, or substitutes a capture into a
lookup string.

After branch selection, ordinary declaration capture preparation evaluates the
capture schema. A syntax-category schema validates the raw AST and produces a
typed syntax value which retains that AST. An ordinary value schema evaluates
the captured expression normally.

Source and hooked declarations receive the same prepared capture bindings.
Consequently, the standard-library translation:

```text
`begin %(_b : _Block)? yield %(_e : _Expr)` := begin _b yield _e
```

uses the ordinary capture and piping mechanisms. Neither `_b` nor `_e` is
special to the rewriter or evaluator.

## Closed expressions

### Representation

A closed expression is the reusable structural representation of a Datra
closure:

```text
ClosedExpression body
  = closed declarations
  + scope-construction mode
  + finalized body
```

It is pure and self-contained. It does not retain a live application `Scope`,
evaluator callback, evaluation cache, or rendered source.

The scope-construction mode distinguishes:

- a transparent dependency scope, which installs declarations without adding
  a contextual `this` or `it` level; and
- an ordinary contextual expression scope, which introduces the requested
  contextual role and exposes its declaration layer as the scope result.

This distinction prevents closure dependencies from changing `_this`/`_it`
depth or appearing in the body’s `this`, while still allowing an ordinary
closed expression body to construct a namespace by yielding its contextual
`this`.

### Recursive declaration bodies, not namespace nodes

Namespaces are represented by recursive use of `ClosedExpression`; there is no
`ClosedNamespace`, `ClosedDeclarationTree`, or parallel namespace value type.

For example, closing a body which depends on `Std.Int` retains an internal
declaration equivalent to:

```text
Std := <closed contextual expression
  Int := <closed implementation of Int>
yield this>
```

The body continues to reference:

```text
Std.Int
```

The closure does not rename it to `_Std.Int` or flatten it to a generated
identifier. Executing the internal `Std` expression constructs an ordinary
value with an ordinary public declaration scope containing `Int`.

Several captured members under the same root merge into the same internal
expression body:

```text
Std.Int
Std.Bool

→

Std := <closed contextual expression
  Int := ...
  Bool := ...
yield this>
```

Every nested level is another closed expression containing ordinary dependent
declarations. Qualified access therefore uses normal scope opening at every
level.

### Original names and collision safety

Closed dependencies retain their original declaration names. Collision safety
comes from lexical scope, not generated underscore names:

```text
caller scope
  └── hidden transparent closed-dependency scope
        └── body’s ordinary lexical scopes
```

The closed-dependency scope shadows the caller, making the closure independent
of later caller bindings. The body’s own declarations shadow the dependency
scope exactly where they shadowed the original environment. Because the
dependency scope is transparent, its declarations do not enter `this`, do not
change contextual depth, and are not exported as part of the body’s public
scope.

Closure construction must respect declaration position:

- a `let` declaration is visible throughout its declaration scope;
- an ordinary declaration is visible only after its position; and
- a nested function, expression block, or explicitly opened scope is a new
  lexical closure boundary.

It is invalid to classify every declaration name in a block as bound at every
position. A reference before a later ordinary declaration may still capture an
outer declaration of the same name.

Within one closed lexical environment, the same access path must identify the
same retained binding. Captured paths with a shared prefix merge only when
their prefix declarations are the same binding. A conflict is an internal
closure-construction error rather than a reason to rename either path.

### Closed declaration implementations

A declaration retained in a closed expression preserves its head, modifiers,
origin, and implementation semantics. Captured declarations are made lazy for
the internal recursive environment while retaining `def` and `val` protection.

A closed implementation is one of:

- a recursively closed source expression;
- an evaluated value with a complete structural closed representation; or
- a stable Haskell-hook identity.

An evaluated value which cannot supply a structural closed representation
cannot escape by retaining its ambient `Scope`. Closure construction must
reject that escape.

If an entire namespace value escapes, its producing declaration is retained as
a closed expression. If only qualified members are used, closure construction
may retain the minimal merged member paths needed by the finalized body.

### Contextual levels

Transparent dependency scopes do not add contextual levels. Closed expressions
also retain any outer contextual values required by `_this n` or `_it n` in a
structural form.

Execution reconstructs those inherited levels before entering the body’s local
contextual scope. Thus `_this n`, `_it n`, `this`, and `it` retain their written
meaning without function-specific lookup exceptions or evaluator remapping.

Only the required prefix through the greatest referenced depth needs to be
retained. Structural equality includes those retained contextual values.

### Equality

Closure equality is structural equality of the complete normalized closed
expression:

```text
normalize(finalClosedExpression left)
  == normalize(finalClosedExpression right)
```

This comparison includes:

- the finalized body;
- every retained declaration implementation;
- nested internal expression bodies;
- declaration modifiers and origins relevant to execution;
- Haskell-hook identities; and
- retained contextual levels.

Equality does not execute either closure. Separately constructed closures with
the same final closed structure are equal. The same written body closed over
different values is unequal. Different bodies which happen to produce equal
results are unequal.

## Function closures

Function closure construction produces a closed expression rather than an AST
containing generated block nodes.

Function recursion is function-specific metadata layered over the common
closed expression. It distinguishes:

- a non-recursive function;
- a fixed point around the function body after dependencies are installed; and
- a fixed point around the complete dependency environment when a captured
  declaration contains a back-edge to the function.

Dependency declarations remain ordinary lazy declarations. Mutual recursion
and transitive dependencies use their normal declaration-scope behavior.

Canonical function semantics retain the closed implementation separately from
the written function signature. A source signature is not overloaded to serve
as the closed dependency environment.

## Expression blocks

An expression block is a regular runtime Datra value whose semantics are a
closed computation:

```text
ExpressionBlock = ClosedExpression ExpressionBlockBody
```

`ExpressionBlockBody` has a private constructor which owns its local dependent
declarations and yielded expression together. No API projects or evaluates the
yielded expression independently of those declarations.

The `begin` hook:

1. receives prepared `_Block?` and `_Expr` syntax captures;
2. forms one `ExpressionBlockBody`;
3. closes that body against the declaration’s captured scope; and
4. returns the `ExpressionBlock` without executing it.

An expression block stores no yielded value, live `Scope`, evaluator callback,
preferred source spelling, or evaluation cache.

### Type behavior

`ExpressionBlockTypeFamily` is the only expression-block type family.

- `_ExpressionBlock` accepts every expression block.
- A concrete expression block is a singleton type.
- Two concrete blocks specify or include one another exactly when their closed
  structures are equal.
- Expression blocks are total independently of the value eventually yielded.

There is no `TotalBlock` compatibility family and no equality between a block
and the value produced by executing it.

### Execution

Executing an expression block:

1. reconstructs its transparent closed-dependency scope;
2. reconstructs required inherited contextual levels;
3. enters the body’s ordinary declaration scope;
4. evaluates the yielded expression; and
5. returns the yielded value together with the body declaration layer.

The result/public-layer pairing belongs to the application evaluator; it does
not enter `DatraTypes`. Opening the result and module preparation use that
retained layer directly.

## The initial `datra` declaration

`DatraDependentFamilyHooks` constructs an ordinary evaluated declaration named
`datra` with an ordinary public declaration scope.

The first bootstrap scope contains the private types required before the first
missing standard-library body is reached:

- `_Expr`;
- `_DependentArgument`;
- `_DependentDeclaration`;
- `_Block`;
- `_FunctionBody`;
- `_IdentifierExpr`; and
- `_ExpressionBlock`.

`_NaturalLiteral`, natural-literal parsing, and `val` are outside the first
boundary unless an earlier dependency proves they are required to reach
`let_body`.

The initial block declaration has the unnamed head:

```text
`begin %_Block? yield %_Expr`
```

Its implementation is the typed expression-block Haskell hook. Capture names
exist only in the standard-library republishing declaration.

`datra` is not an Atlas-map singleton, runtime payload, syntax registry, or
parser mode. Opening `datra.()` uses ordinary declaration public-scope opening.

## Module shape

A module source is one simply named dependent argument whose right-hand side
is an expression block:

```text
ModuleName : (begin
  ...
yield public this)
```

Surrounding qualified scopes are ordinary scoped expressions. The standard
library therefore has the shape:

```text
datra.(
  Std : (begin
    ...
  yield public this)
)
```

Module preparation:

1. opens surrounding scoped expressions normally;
2. requires exactly one simply named dependent argument;
3. evaluates its right-hand side to an `ExpressionBlock`;
4. executes the block;
5. installs the dependent argument as the module’s sole declaration; and
6. retains the block execution’s declaration layer as the module’s public
   scope.

Named export maps, mixed export federations, resource-level implicit blocks,
and AST inspection of declaration implementations are not module shapes.

## Uniform source pipeline

Raw parsing is declaration-independent and reads every resource as one ordinary
expression.

The caller explicitly supplies initial declaration dependencies. The
`std.datra` caller supplies `datra` in exactly the same way that another module
may receive `Std`. There is no bootstrap parser, filename test, source-content
test, pre-parsed standard module, or syntax-only bootstrap scope.

`NoStandardLibrary` supplies neither `Std` nor `datra` unless the caller
explicitly provides them.

## Implementation plan

Every work package ends with standalone construction-level tests before the
next package begins. No completed package retains both its replacement and the
superseded path.

### 1. Closed-expression model

Introduce the pure `ClosedExpression body` representation, transparent versus
contextual scope construction, recursively closed declaration implementations,
retained contextual levels, and structural equality.

Standalone tests construct closed values directly and verify:

- equality of independently constructed identical values;
- inequality for different captured implementations;
- transparent scopes do not introduce `this` or `it`;
- contextual closed expressions expose their declaration layer through
  `this`;
- nested closed expression bodies preserve qualified access; and
- unclosable evaluated bindings are rejected.

### 2. Scope-aware closure construction

Refactor dependency discovery into a position-aware traversal. Retain original
names and access paths. Merge shared namespace prefixes by recursively building
ordinary closed expression bodies.

For `Std.Int`, construct an internal `Std` declaration whose closed contextual
body defines `Int` and yields `this`; leave the source reference unchanged.

Standalone tests cover:

- direct and transitive dependencies;
- `Std.Int` without reference rewriting;
- `Std.Int` and `Std.Bool` sharing one internal `Std` body;
- identical leaf names under distinct roots;
- a body-local declaration shadowing a captured declaration;
- an outer reference before a later ordinary declaration of the same name;
- `let` visibility throughout its scope;
- nested lexical closure boundaries;
- mutual recursion and dependency back-edges; and
- retained `_this`/`_it` depths.

### 3. Function closure migration

Store closed function implementations separately from written signatures and
move fixed-point placement into function-specific metadata. Execute the closed
dependency environment through ordinary declaration scopes.

Delete generated closure block ASTs, underscore reference translation,
qualified-path rewriting, and transparent block projection.

Standalone function tests prove invocation from an otherwise empty root scope,
canonical structural equality, recursion, captured modules, nested scopes, and
contextual levels without rendering or reparsing.

### 4. Expression-block type

Add `ExpressionBlockBody`, `ExpressionBlock`, and
`ExpressionBlockTypeFamily`. Implement structural specification,
subfederation, totality, and application-layer execution returning the yielded
value and public declaration layer.

Standalone tests never parse `begin`; they construct bodies and closed
dependencies directly.

### 5. Structural capture values

Connect the existing syntax-category capture validation to ordinary declaration
materialization. A selected `_Block` or `_Expr` capture becomes a typed runtime
syntax value retaining its AST.

Direct declaration tests give source and hooked declarations the same head and
prove identical matching, lowering, preparation, and bindings. Only final
implementation dispatch differs.

### 6. Typed Haskell declaration hooks

Add the Haskell-hook case to `DependentDeclarationImplementation`. Hook
identity is structural and dispatch is total. Hooks receive the ordinary
captured scope and prepared capture bindings only after declaration
materialization.

Direct tests verify source, evaluated, and hooked implementations under one
head, including protection and shadowing behavior.

### 7. `DatraDependentFamilyHooks`

Construct the initial `datra` declaration, its private types, and the unnamed
begin/yield hook declaration. Install it into an explicitly constructed scope
and verify ordinary `datra.()` opening.

Direct tests match both optional-block branches, pipe syntax captures, construct
closed expression blocks without executing them, then execute them separately
and inspect their public layers.

### 8. Remove legacy block paths

Migrate all remaining block consumers and delete the old representation in the
same replacement gate.

Repository searches must show that the following are absent:

- `Begin`, `BeginValue`, and `BeginWord`;
- `namedBeginBlock` and `yieldedIdentifier`;
- begin-specific traversal, normalization, lowering, closure, rendering,
  canonical parsing, syntax-scope, and evaluation branches;
- `TotalBlockTypeFamily`, `totalBlockDatraType`, and `asTotalBlockValue`;
- resource-level implicit block evaluation;
- generated closure `Begin` expressions;
- underscore dependency-name translation and qualified reference rewriting;
- `scopeDefinitions`, `transparentDependencyBlock`, and the unused
  `inlineDependencies` mode; and
- `HostSyntaxHookRequiresAstCaptures` or any hook-specific syntax workaround.

### 9. Canonical module preparation

Accept only the singleton dependent-argument module shape and execute its
expression block. Retain the block’s declaration layer as the module public
scope.

Delete `ModuleExport`, named or mixed export federation preparation,
`resourceBlock`, declaration-implementation AST inspection, and legacy module
shape diagnostics.

Direct tests construct scopes, dependent arguments, expression blocks, and
public layers without raw parsing.

### 10. Uniform bootstrap integration

Make source parsing and rewriting accept explicit initial dependencies. Supply
`datra` only from the standard-library caller. Remove filename/content branches,
pre-parsed standard modules, and render/parse/rewrite rematerialization seams.

The final integration test reads the current `std.datra`, opens `datra.()`,
recognizes `Std`, constructs and executes its expression block, and proves that
the next missing dependency is `let_body`.

## Completion checks

The feature is complete only when all of the following hold:

- closed function and expression-block equality is structural and includes all
  retained dependencies;
- qualified captured references keep their original paths;
- internal namespaces are recursively closed expression bodies, not a parallel
  namespace representation;
- closure dependency scopes are transparent and do not pollute `this` or alter
  contextual depth;
- `ExpressionBlock` contains a closed body rather than a yielded value;
- hooks are ordinary dependent declaration implementations;
- the syntax rewriter has no hook-specific path;
- the AST contains no begin/block control constructor;
- modules accept only the singleton dependent-argument expression-block shape;
- parsing `std.datra` differs only by supplying the initial `datra` declaration;
  and
- the verified next failure is the unresolved `let_body` dependency.
