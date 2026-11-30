# Native Declaration Hooks and Expression Blocks

## Goal

Datra syntax, native capabilities, closures, expression blocks, and modules
must all use the ordinary dependent-declaration system.

The bundled standard library is an ordinary source module. Its only additional
input is an initial dependent declaration named `datra`. Opening `datra.()`
exposes Haskell-backed declarations through normal scope opening.

The first integration boundary is reached when `std.datra`:

1. parses as one ordinary scoped expression;
2. opens the injected `datra` declaration;
3. recognizes its outer singleton dependent argument, `Std`;
4. constructs and executes the `Std` expression block; and
5. fails because `let_body` has not yet been declared.

The diagnostic may currently wrap that failure as a missing implicit `begin`.
The underlying failure must nevertheless be `let_body`, rather than parsing,
bootstrap scope, or module-shape handling.

## Invariants

### One declaration system

Every lexical binding is a scoped dependent declaration. Source declarations,
evaluated bindings, opened declarations, contextual bindings, and native hooks
share declaration matching, capture preparation, lookup, modifiers, shadowing,
provenance, and public scopes.

A declaration implementation has exactly three forms:

1. a retained source expression;
2. an evaluated Datra value; or
3. a typed Haskell hook with a structural algebraic identity.

Declared syntax is derived from declaration heads. There is no parallel syntax
rule, hook matcher, adapter, or syntax-only scope. Matching transports captures
as raw `Expression` values; ordinary declaration materialization validates or
evaluates them according to the declaration's capture schema. Source and
Haskell-backed declarations receive the same prepared bindings.

### Context and shadowing are declaration behavior

`this`, `it`, `_this`, and `_it` are protected declarations, not evaluator
shortcuts. Interpreter-created contextual layers may replace those declarations
through the internal scope-construction API; user declarations may not.

Shadowing consistency compares semantic values only. Canonical presentation is
a future property of `val` and must not be approximated by retained references,
owners, eager evaluation, or rematerialization.

### An expression block is a closed computation

`ExpressionBlock` is a regular Datra value. It owns its declarations and yielded
expression as one indivisible body. The yielded expression is not a separately
projectable or executable value.

An expression block retains all values needed by its body in structural Datra
form. It contains no live `Scope`, evaluator callback, cache, or rendered source.
Two expression blocks are equal exactly when their final normalized closed
structures are equal. Equality never executes either block.

Executing a block produces an application-layer result:

```text
BlockExecutionResult
  { value
  , completedScope
  , publicLayer
  }
```

`completedScope` is used for lexical composition. `publicLayer` contains only
the declarations introduced by the executed body. Neither runtime scope belongs
in `DatraTypes` or participates in structural block equality.

### `with-scopes` composes expression blocks

During the migration, the existing AST form

```text
with-scopes (<environment block>) <body block>
```

is the canonical spelling of closed lexical composition. Constructing this form
is lazy: it produces a composite `ExpressionBlock` without executing either
operand. Executing it:

1. executes the environment block;
2. uses the environment's `completedScope` as the lexical parent of the body;
3. executes the body block; and
4. returns the body's value, completed scope, and public layer.

The environment's declarations are therefore visible to the body but are not
members of the body's `this` and are not re-exported by the body. Contextual
levels are inherited through the same explicit scope-parent relationship; they
are not reconstructed by function-specific rules.

Ordered lexical parents are represented by nested, single-source compositions.
Several sources in one `with-scopes` remain peer imports with the existing
strict ambiguity behavior.

This extends the existing scope-composition abstraction; it does not introduce
a special closure evaluator. Ordinary value-oriented `WithScopes` behavior may
coexist only as a temporary migration case.

### Captured namespaces keep their written paths

A closure body that uses `Std.Int` keeps the reference `Std.Int`. Its captured
environment is an expression block that declares `Std` through ordinary
declaration and expression-block machinery:

```text
with-scopes (
  begin
    Std := <closed expression block whose public scope contains Int>
  yield this
) (
  <actual closed body, still referring to Std.Int>
)
```

The source of `with-scopes` is the environment containing the `Std` declaration,
not `Std` itself. Opening `Std` would expose `Int` as an unqualified declaration
and would not preserve the written lookup path.

There is no closed-namespace data type, declaration tree, flattened capture
table, underscore-renaming scheme, or qualified-reference rewrite. Nested
namespaces are expression blocks that introduce ordinary declarations and
publish their ordinary public layers. Shared prefixes such as `Std.Int` and
`Std.Bool` retain one captured `Std` binding.

Closure collection remains position-aware: `let` declarations are visible for
their full declaration scope, ordinary declarations only after their position,
and nested functions or blocks establish new closure boundaries.

### `with-scopes` is temporary AST vocabulary

`with-scopes` is currently a core AST form because user-facing `with` is a
standard-library declaration backed by the not-yet-implemented `with_body`.
That is a migration seam, not the final ownership boundary.

Once expression-block composition is available in `DatraTypes`, the AST form is
removed. User-facing `with` then becomes an ordinary dependent declaration that
constructs the same composite block value. Deliberately yielding an
`ExpressionBlock` must remain distinct from executing or flattening it.

## Native bootstrap declarations

`DatraDependentFamilyHooks` constructs one ordinary declaration named `datra`
whose public scope contains the initial Haskell-backed declaration family.
The first boundary requires:

- `_Expr`;
- `_DependentArgument`;
- `_DependentDeclaration`;
- `_Block`;
- `_FunctionBody`;
- `_IdentifierExpr`;
- `_ExpressionBlock`; and
- the unnamed begin/yield declaration.

The begin declaration head is exactly:

```text
`begin %_Block? yield %_Expr`
```

Capture names are added only by the standard-library republishing declaration:

```text
`begin %(_b : _Block)? yield %(_e : _Expr)` := begin _b yield _e
```

The ordinary capture and piping mechanisms must make this translation work.
`_NaturalLiteral`, `val`, and unrelated native declarations are deferred unless
they prove necessary to reach the `let_body` boundary.

`datra` is not a runtime singleton payload, parser mode, syntax registry, or
special module object. Parsing `std.datra` differs from parsing another module
only in the explicit initial dependency supplied by its caller.

## Module contract

A module is exactly one simply named dependent argument whose right-hand side
evaluates to an `ExpressionBlock`:

```text
ModuleName : (begin
  ...
yield public this)
```

Surrounding qualified scopes remain ordinary scoped expressions. The standard
library therefore has the shape:

```text
datra.(
  Std : (begin
    ...
  yield public this)
)
```

Module preparation opens surrounding scopes, evaluates the singleton argument's
right-hand side, executes the resulting block, installs that argument as the
module's sole declaration, and uses the block's `publicLayer` as the module's
public scope. Previous export-map, mixed-federation, implicit-resource-block,
and declaration-AST-inspection shapes are not accepted.

## Implementation milestones

Each milestone ends with construction-level tests that do not require the full
parser/interpreter pipeline. A replacement and its stale predecessor are not
kept simultaneously after a migration gate closes.

### A. Expression-block value and execution

Add the structural `ExpressionBlock` representation, indivisible body, normalized
equality, and `BlockExecutionResult`. Direct tests construct and execute blocks,
compare closed structures, inspect completed and public scopes, and prove that a
yielded block is not implicitly executed.

### B. Lexical composition and closure migration

Extend `WithScopes` to construct composite expression blocks. Test laziness,
completed-scope inheritance, body-only publication, nested lexical ordering,
peer-source ambiguity, and contextual depth directly.

Then make function and expression-block closure construction emit captured
environment blocks composed with their actual bodies. Preserve original access
paths, merge identical captured prefixes, and make dependency discovery
position-aware. Remove generated `Begin` closure ASTs, underscore aliases,
qualified-path rewriting, rematerialization, and unused inlining modes.
Direct closure tests cover qualified and transitive captures, shared prefixes,
declaration-position shadowing, recursion, and inherited `_this`/`_it` depths.

### C. Native hooks and begin migration

Connect syntax-category values to ordinary capture materialization and add the
typed Haskell-hook declaration implementation. Directly prove that retained,
evaluated, and hooked declarations with the same head use identical selection,
capture preparation, piping, protection, and shadowing.

Build `DatraDependentFamilyHooks`, including the exact unnamed begin head. Its
hook constructs an `ExpressionBlock`; execution remains a separate ordinary
operation. After all consumers migrate, remove `Begin`/`BeginValue`/`BeginWord`,
`TotalBlock`, begin-specific normalization and evaluation, resource implicit
blocks, and hook-specific AST workarounds.

### D. Module bootstrap and final `with` migration

Refactor module preparation to accept only the singleton dependent-argument
contract. Make resource parsing accept explicit initial dependencies and supply
`datra` only from the standard-library caller. Delete legacy module export
shapes, filename/content branches, pre-parsed standard modules, and render/parse
round trips.

Direct module tests construct the dependent argument, expression block,
completed scope, and public layer without parsing source.

Verify the first integration boundary against the current `std.datra`: its next
unimplemented dependency is `let_body`, even if diagnostics currently present
that cause through the no-implicit-`begin` error.

Finally, move expression-block composition into `DatraTypes`, implement
user-facing `with` as an ordinary declaration, migrate remaining callers, and
delete `WithScopes` and its canonical AST form. Direct tests construct the
DatraTypes composition and invoke the declaration without AST `WithScopes`.

## Completion criteria

- Hooks are ordinary dependent-declaration implementations.
- Expression blocks are structurally closed computations with structural
  equality and no live runtime scope.
- Captured dependencies use expression-block environments and keep their
  original qualified paths.
- Block composition inherits completed lexical scope but publishes only the
  body's declarations.
- Context and shadowing use ordinary declaration and scope mechanisms.
- Begin handling, closure rewriting, module preparation, and bootstrap contain
  no legacy parallel paths.
- Modules accept only the singleton dependent-argument expression-block shape.
- The final design has no privileged `WithScopes` AST constructor; `with` is an
  ordinary declaration over expression-block composition.
- Supplying the initial `datra` declaration is the only semantic difference in
  parsing `std.datra`, and its verified next failure is unresolved `let_body`.
