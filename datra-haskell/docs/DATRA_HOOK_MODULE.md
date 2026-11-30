# Dependent Declaration Families and the `datra` Bootstrap

## Objective

Datra has one representation and one lookup path for every lexical name: a
scoped dependent declaration. Source declarations, evaluator-introduced
bindings, members introduced by opening named maps, contextual primitives, and
Haskell-backed hooks all use that representation.

The bundled standard library is parsed, rewritten, and prepared through the
ordinary module pipeline. Its only additional input is an initial dependent
declaration family which introduces `datra` into its base scope.

The first implementation ends after `std.datra` has been read as an ordinary
module expression, `datra.()` has opened normally, the outer `Std` declaration
has been recognized, and evaluation fails because `let_body` has not yet been
introduced.

## Unified dependent declarations

A scoped dependent declaration owns:

- its Datra AST head;
- modifiers such as `let`, `def`, and `val`;
- captured and family scopes;
- an optional ordinary `Expression` syntax adapter;
- its implementation;
- definition and presentation provenance; and
- any public declaration layer produced by materialization.

The implementation has three forms:

1. a source `Expression`;
2. an already evaluated `InterpretedValue`; or
3. a typed Haskell hook.

An evaluated implementation is a genuine declaration implementation, not a
cache. It is used for exact evaluator-introduced declarations such as function
arguments, generic witnesses, captures, private contextual functions, and
members of opened named maps.

A source declaration always retains its source implementation. Evaluating a
source declaration does not replace it with an evaluated implementation.

A Haskell hook is invoked only after the ordinary declaration machinery has
selected a family branch and prepared and piped its captures. Hook identity is
retained structurally by the declaration. It is never recovered from a
rendered name, AST equality, or adapter inspection.

## Syntax adapters

`SyntaxRule` continues to carry an `Expression` adapter. It does not gain a
hook constructor, callback, or second adapter representation.

Syntax is a capability of a declaration rather than the definition of a
declaration. A declaration with a syntax adapter is visible to
`scopeSyntaxRules`; a declaration without one still participates in ordinary
name lookup, overlap, protection, and scope precedence.

Source and hooked declarations provide adapters when they declare syntax.
Evaluator-introduced singleton declarations do not invent self-referential
adapters merely to become visible to lookup. When an opened named member comes
from a retained dependent declaration, that declaration and its real adapter
are opened directly. Otherwise the member becomes an evaluated singleton
declaration without custom syntax.

`scopeSyntaxRules` is the sole syntax-discovery path. There is no host syntax
registry, hook-specific declaration layer, or alternate rule enumerator.

## Scope model

`Scope` contains ordinary dependent declaration layers together with its
non-name state, including activation, handoff, and presentation ownership. It
does not contain a second exact-value environment, contextual-value registry,
runtime-singleton layer, or projected namespace lookup path.

Every lexical name is introduced as a dependent declaration:

- a function argument is an evaluated singleton declaration;
- a generic witness is an evaluated singleton declaration;
- a prepared capture binding is an evaluated singleton declaration;
- a source binding is a source declaration;
- an opened named member is an evaluated or retained source declaration;
- `_this` and `_it` are evaluated singleton declarations containing functions;
  and
- a native capability is a Haskell-hooked declaration.

These declarations share declaration-layer ordering, shadowing, import
precedence, protection, lookup, and closure provenance.

### Lazy `let` declarations

`let` controls visibility, not evaluation timing. A `let` declaration is
available throughout its declaration scope, including before its textual
position, but a concrete member is evaluated only when selected.

Scope construction does not force `let` declarations, rebuild the scope with
their values, or attach eager caches. This applies to singleton declarations
and dependent declaration families alike.

Shadowing consistency is checked when a concrete declaration member is
materialized. If the selected member overlaps an outer `def`, the original and
replacement are compared at that boundary. A bounded shadowing-consistency
reduction may prevent divergent validation, but there is no cache produced
under unrestricted evaluation which must later be bypassed. An unused
declaration does not fail merely because its scope was constructed.

### Contextual declarations

Each contextual scope introduces a private evaluated declaration named
`_this` or `_it`. Its value is a function whose numerical domain is determined
by the number of available contextual levels. For example, three `this` levels
give `_this` the domain `0..2`.

The public contextual names are ordinary source declarations:

```text
def this := _this 0
def it := _it 0
```

`this` and `it` always select depth zero. There is no `this 1` or `it 1`
syntax. The private functions do not advertise the public names as function
syntax. Internal or generated expressions may call `_this n` or `_it n`
directly.

The private function value retains the lazy contextual levels and any closure
evidence it requires. This state belongs to that evaluated function value, not
to a separate contextual declaration mechanism.

### Opening named maps

Opening a named map introduces its named members as regular dependent
declarations in an ordinary declaration layer.

For a finite named map, each named member becomes a singleton declaration. If
the member originated from a retained dependent declaration, the retained
declaration is used so its modifiers, family behavior, adapter, and public
scope survive. Otherwise the member becomes an evaluated singleton
declaration.

A lazy or name-indexed map may materialize an equivalent declaration on
demand, but the result still enters ordinary dependent-declaration lookup.
There is no projected-declaration constructor or parallel `NamedMapView`
authority inside the opened scope.

Consequently, in:

```text
someValue.(a + b)
```

`a` and `b` resolve through the same dependent-declaration path as locally
written declarations. Opened syntax is visible through `scopeSyntaxRules` only
when the opened declarations retain real expression adapters.

## Expression blocks

An expression block is a regular runtime Datra type owned by `DatraTypes`. It
is not an AST syntax category, parser envelope, rewriter expansion, or
application-layer control node. `DatraLanguage.AST.Expression` therefore has
no `Begin` constructor or renamed equivalent.

The source spelling `begin ... yield ...` is an ordinary dependent declaration
application. Its `_Block` and `_Expr` captures pass through ordinary matching
and piping to a Haskell-hooked declaration. Evaluating that declaration
constructs an `ExpressionBlock` value through `DatraTypes`.

The DatraTypes representation retains:

- the yielded value;
- canonical presentation source; and
- expression-block specification, subfederation, and totality evidence.

Application `Scope` does not enter `DatraTypes`. The application-layer
materialization result associates the evaluated expression block with its
public declaration layer. Opening the value and preparing a module consume
that retained declaration provenance rather than inspecting AST shape or
rendering and reparsing the value.

`ExpressionBlockTypeFamily` owns specification, subfederation, and totality.
There is no second `TotalBlock` name or compatibility family.

## The initial `datra` family

`DatraDependentFamilyHooks` implements the ordinary dependent-family
abstraction directly. It contributes one initial declaration family which
introduces the `datra` object and its public declarations.

The initial private types are:

- `_Expr`;
- `_DependentArgument`;
- `_DependentDeclaration`;
- `_Block`;
- `_FunctionBody`;
- `_IdentifierExpr`;
- `_NaturalLiteral`; and
- `_ExpressionBlock`.

The initial block declaration has the unnamed head:

```text
`begin %_Block? yield %_Expr`
```

Its implementation is a typed Haskell hook. Capture names are introduced only
when the standard library republishes it:

```text
`begin %(_b : _Block)? yield %(_e : _Expr)` := begin _b yield _e
```

The existing capture and piping mechanisms connect `_b` and `_e` to the
initial declaration. Neither the parser nor the rewriter recognizes this
translation specially.

`DatraDependentFamilyHooks` does not construct an Atlas-map namespace,
runtime-singleton declaration, second declaration registry, or hook-specific
syntax context.

## Canonical module shape

A module source is exactly one simply named dependent argument whose right
hand side evaluates to an `_ExpressionBlock`:

```text
ModuleName : (begin
  ...
yield public this)
```

Qualified wrappers are ordinary scoped expressions. The standard library is:

```text
datra.(
  Std : (begin
    ...
  yield public this)
)
```

Module preparation:

1. opens surrounding scoped expressions through ordinary scope opening;
2. requires one simply named dependent argument;
3. evaluates its right hand side as an `_ExpressionBlock`;
4. installs that dependent argument as the prepared module's sole declaration;
   and
5. retains the expression block's declaration layer as its public scope.

Named export maps, mixed export federations, resource-level implicit blocks,
and AST inspection of a block implementation are not module representations.

## Uniform source pipeline

Raw parsing is declaration-independent. Every source resource is one ordinary
top-level expression; `datra.(...)` and `Std.(...)` require no parser
production of their own.

The caller supplies the initial scope used by syntax rewriting and module
preparation. The bundled `std.datra` caller adds the ordinary `datra` family to
that scope. This is the same dependency mechanism by which `numbers.datra`
receives `Std`.

There is no filename test, bundled-source equality test, alternate resource
envelope, pre-parsed standard module, or bootstrap-only syntax scope. Source
using `NoStandardLibrary` receives neither `Std` nor `datra` unless the caller
explicitly supplies them.

## Required removals

The replacement is complete only after these obsolete representations and
paths are absent:

- `RuntimeSingletonPayload`, `RuntimeDeclarationValue`,
  `RuntimeDeclarationPresentation`, `ScopedRuntimeSingletonDeclaration`, and
  `RuntimeDeclarationLayer`;
- `ScopedProjectedDependentDeclaration` and scope-opening paths which leave a
  `NamedMapView` as a parallel lookup authority;
- eager `let` forcing, retained eager-value rebuilding,
  `runtimeDeclarationReevaluatesForRestrictedReduction`, and scope-construction
  shadowing validation;
- the `Begin` AST constructor and all traversal, normalization, lowering,
  pretty-printing, closure, evaluation, syntax-scope, and module branches for
  it;
- `BeginValue`, `BeginWord`, `namedBeginBlock`, `yieldedIdentifier`, and
  resource-level implicit-block evaluation;
- `TotalBlockTypeFamily`, `totalBlockDatraType`, `withEvaluationSource`, and
  other `TotalBlock` compatibility names;
- `SyntaxFunctionInsertion`, `SyntaxBegin`, or any hook callback invoked by
  the syntax rewriter;
- `ModuleExport`, named/mixed export federation handling, `resourceBlock`,
  `declarationPublicScope`, and the associated legacy module diagnostics;
- standard-library filename or source-content branches in parsing, rewriting,
  and module preparation; and
- post-rewrite or evaluator-side normalization and render/parse/rewrite
  rematerialization seams.

No compatibility constructor or temporary bridge may leave the old and new
paths active together.

## Implementation order

1. **Unify scoped declarations.** Introduce source, evaluated, and Haskell-hook
   implementations plus optional expression adapters. Migrate exact evaluator
   bindings to evaluated singleton declarations.
2. **Make contextual lookup declarative.** Introduce `_this` and `_it` as
   evaluated function declarations and retain `def this := _this 0` and
   `def it := _it 0` as ordinary source declarations. Remove public
   contextual function syntax.
3. **Make scope opening declarative.** Convert named-map members into ordinary
   declaration layers, preserving retained source declarations when present.
   Remove projected namespace lookup.
4. **Make `let` lazy.** Remove scope-construction forcing and caches. Move
   shadowing consistency to concrete declaration materialization.
5. **Delete the runtime declaration model.** Remove every runtime-singleton,
   runtime-layer, and projected-declaration type and helper after its callers
   use the unified path.
6. **Introduce `ExpressionBlock`.** Add its DatraTypes value, type family,
   specification, subfederation, totality, and presentation operations.
7. **Remove the block AST path.** Migrate evaluated block behavior and delete
   `Begin`, `TotalBlock`, and every syntax- or module-specific consumer.
8. **Replace module preparation.** Accept only the singleton dependent
   argument with an expression-block right hand side and delete export-map
   interpretation.
9. **Make resource processing uniform.** Parse one ordinary expression, pass
   dependency scopes explicitly, and remove all standard-library branches.
10. **Install the initial hook family.** Implement
    `DatraDependentFamilyHooks`, add `datra` to the `std.datra` base scope, and
    activate the unnamed `begin %_Block? yield %_Expr` hook.
11. **Verify the first boundary.** Confirm that `std.datra` reaches evaluation
    of the `Std` expression block and fails because `let_body` is unresolved.

Each step deletes the superseded path as its consumers migrate. Tests for
surviving behavior move to the unified path; tests specifying removed module,
block, or runtime-singleton representations are deleted rather than preserved
as compatibility requirements.

## First verification boundary

The first implementation is successful when:

1. `std.datra` is read by the ordinary resource parser;
2. the initial scope contains the ordinary `datra` dependent family;
3. `datra.()` opens through ordinary dependent-declaration scope opening;
4. the hooked `begin %_Block? yield %_Expr` declaration produces an
   `_ExpressionBlock`;
5. `Std : <expression block>` becomes the prepared module's sole declaration;
   and
6. evaluation enters the block and encounters unresolved `let_body`.

The diagnostic layer may report `UnknownIdentifier "let_body"` directly or
wrap it in the current no-implicit-`begin` diagnostic. Verification establishes
the unresolved `let_body` as the underlying cause. A raw parse failure, unknown
`datra` or `Std`, legacy module-shape diagnostic, or standard-library special
case means the boundary has not been reached.
