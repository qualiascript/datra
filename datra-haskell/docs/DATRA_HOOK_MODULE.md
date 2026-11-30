# `datra` Host Declarations and Module Bootstrap

## Invariants

`DatraHost` is an ordinary dependent-declaration family. Its declaration
heads are Datra ASTs and its implementations are typed Haskell hooks. It does
not construct an Atlas-map namespace, maintain a second declaration registry,
or dispatch hooks by rendered names or AST equality.

The declaration layer remains responsible for:

- declaration heads and capture matching;
- capture order and piping;
- modifiers, overlap, and import precedence;
- specification and subfederation;
- lexical and public scopes; and
- presentation derived from retained semantic evidence.

The host owns only the implementation of capabilities which cannot yet be
written in Datra. A hook is reached through its retained dependent declaration,
not through a parallel host namespace.

`SyntaxRule` adapters remain ordinary `Expression` values. Host declarations
must use the existing expression, capture, and piping mechanisms; they do not
introduce a second adapter representation or a hook-specific rewriting path.

## Initial `datra` family

The first host family provides these private types:

- `_Expr`;
- `_DependentArgument`;
- `_DependentDeclaration`;
- `_Block`;
- `_FunctionBody`;
- `_IdentifierExpr`;
- `_NaturalLiteral`; and
- `_ExpressionBlock`.

`_Block` is the declaration sequence captured between `begin` and `yield`.
`_ExpressionBlock` is the complete scoped expression which evaluates those
declarations and yields an expression. `_FunctionBody` is its deferred,
callable counterpart. The name `_ExpressionBlock` describes the value without
coupling its type to the surface keyword `begin` or to the incidental property
of totality.

The initial block declaration has the ordinary, unnamed head:

```text
`begin %_Block? yield %_Expr`
```

Capture names are not part of the host declaration. The standard library
introduces names when it republishes the syntax:

```text
`begin %(_b : _Block)? yield %(_e : _Expr)` := begin _b yield _e
```

The ordinary capture and piping rules connect `_b` and `_e` to the host
declaration. Neither the parser nor the syntax rewriter recognizes this
translation specially.

## Expression blocks

An expression block is a regular runtime Datra type owned by `DatraTypes`. It
is not an AST syntax category, parser envelope, rewriter expansion, or
application-layer control node. In particular, `DatraLanguage.AST.Expression`
must not contain a `Begin` constructor or a renamed equivalent.

The source spelling `begin ... yield ...` is an ordinary dependent declaration
application. Its `_Block` and `_Expr` captures flow through the ordinary
capture and piping machinery to an expression adapter. Evaluating that
ordinary expression constructs an `ExpressionBlock` value through
`DatraTypes`; the syntax rewriter does not construct a privileged block AST.

The `ExpressionBlock` representation and its checked construction operation
belong in `DatraTypes`. Its semantic evidence retains or produces:

- the declaration scope evaluated by the block;
- the yielded value;
- the source needed for canonical presentation; and
- the public declaration layer exposed when the value is opened.

Scope construction remains an application-layer responsibility and is passed
to the DatraTypes operation through the same typed callback boundary used by
other evaluator-owned recursive operations. `DatraTypes` must not import the
application `Scope`, and the application must not duplicate expression-block
typing rules.

Specification, subfederation, and totality belong to the expression-block type
family, as they do for every other Datra type. Rename the existing
`TotalBlockTypeFamily` around the value it represents rather than preserving
`TotalBlock` as a second name or compatibility family. Module preparation and
qualified scope opening consume retained expression-block evidence; they must
not recover it by inspecting source syntax or by rendering and reparsing a
value.

Removal of the old path precedes host implementation. Delete:

- the `Begin` AST constructor and every traversal, normalization, lowering,
  pretty-printing, and canonical-parser branch for it;
- evaluator, closure, syntax-scope, and module branches which recognize a
  block by matching `Begin`;
- `TotalBlockTypeFamily`, `totalBlockDatraType`, and other names which preserve
  the old representation rather than describe `ExpressionBlock`;
- `SyntaxFunctionInsertion`, `SyntaxBegin`, or any equivalent rewriter-side
  callback that invokes Haskell with raw captures; and
- diagnostics and tests whose only purpose is to accept the old block or
  module representation.

There must be one expression-block construction and typing path. A temporary
bridge which accepts both `Begin` and `ExpressionBlock`, or a host-only rewrite
branch added before `Begin` is removed, violates this design.

## Implementation order

The dependencies are implemented in this order:

1. Define the `ExpressionBlock` runtime type and checked operations in
   `DatraTypes`, including specification, subfederation, totality, and retained
   presentation evidence.
2. Move existing evaluated block semantics to that type and migrate their
   tests.
3. Replace consumers of the `Begin` AST with the ordinary expression-block
   value and declaration abstractions, then delete `Begin` and the old
   `TotalBlock` family completely.
4. Refactor modules to accept only the singleton-dependent-argument shape whose
   right hand side evaluates to `ExpressionBlock`.
5. Make raw resource parsing uniform and remove standard-library filename and
   source-content branches.
6. Activate the initial `DatraHost` dependent declarations and supply `datra`
   as the standard library's sole additional dependency.

No host hook or parser shortcut is introduced to make an intermediate
`Begin`-based system work. Compilation may be temporarily broken while the
representation is being replaced, but the finished change has only the new
path.

## Canonical module shape

A module source denotes exactly one singleton dependent argument whose right
hand side is an `_ExpressionBlock`:

```text
ModuleName : (begin
  ...
yield public this)
```

Qualified wrappers are ordinary scoped expressions. For example, the standard
library is:

```text
datra.(
  Std : (begin
    ...
  yield public this)
)
```

After opening `datra`, this has exactly the same module shape as every other
module. Module preparation:

1. opens any surrounding scoped expressions through the normal scope-opening
   operation;
2. requires one simply named dependent argument;
3. requires its right hand side to be an `_ExpressionBlock`;
4. installs that dependent argument as the module's sole prepared declaration;
   and
5. uses the expression block's retained declaration layer as the declaration's
   public scope.

The previous protocol in which a resource was a special block that yielded an
identifier-binder federation is not supported. Named-map exports, mixed export
federations, and AST inspection of a block implementation are obsolete rather
than alternate module encodings.

## Uniform parsing and dependency installation

All source modules use the same raw parser, syntax rewriter, and module
preparation path. A resource may be any ordinary top-level expression;
`datra.(...)` and `Std.(...)` require no parser production of their own.

The only difference while preparing the bundled standard library is its input
dependency: `datra` is installed before `std.datra` is rewritten and prepared.
There is no filename check, bundled-source equality check, special standard
library envelope, or bootstrap-only syntax scope.

Ordinary source evaluated with `NoStandardLibrary` receives neither `Std` nor
`datra` unless the caller explicitly supplies such a module.

## Native boundary

Host identities are typed and unforgeable. Source selects a hook only through
the dependent declaration which retains it. Haskell hook values are not
encoded as strings, reconstructed from rendered source, or stored in a host
Atlas map.

A host hook is a dependent declaration implementation. It is not a
`SyntaxRule` extension, an evaluated function-body insertion, or a callback
discovered by inspecting an adapter expression. `SyntaxRule` continues to
carry only its ordinary `Expression` adapter.

Evaluation does not normalize syntax a second time and does not reconstruct an
AST by rendering, parsing, and rewriting an evaluated value. Retained syntax,
scope, capture, and preimage evidence must cross each phase directly.

When a new path replaces an old bootstrap, module, or block path, the old path
is deleted. Compatibility branches are not retained merely because historical
tests still exercise them; tests for surviving semantics are migrated to the
canonical declarations and module shape.

## First implementation boundary

The first implementation begins by completing the `ExpressionBlock` migration
and deleting the old block path. It then ends at one precise bootstrap
failure:

1. `std.datra` is read by the ordinary resource parser;
2. `datra.()` opens through ordinary qualified-scope handling;
3. the host `begin %_Block? yield %_Expr` declaration produces an
   `_ExpressionBlock`;
4. `Std : <expression block>` is prepared as the module's singleton dependent
   argument; and
5. interpretation enters the block and fails because `let_body` has not yet
   been reintroduced.

The underlying failure is therefore the unresolved `let_body` implementation.
The diagnostics layer may currently report that cause directly as
`UnknownIdentifier "let_body"` or wrap it as the existing no-implicit-`begin`
diagnostic. Verification must establish the unresolved implementation as the
cause rather than relying only on the outer message. A source parse failure,
an unknown `datra` or `Std`, a legacy module-shape diagnostic, or a
special-case standard-library path means this boundary has not been reached.
