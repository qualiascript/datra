# Native Declaration Hooks, Execution Blocks, and Modules

## Target

Datra syntax, native capabilities, block execution, scope opening, modules, and
closures use the ordinary dependent-declaration system.

The bundled standard library is an ordinary unqualified module whose only
additional input is an initial dependent declaration named `datra`. Its source
already has the target shape:

```text
datra.(
  begin
    Std := (begin
      ...
    yield public this)
  yield this
)
```

The outer block yields a dependent-declaration family containing the single
declaration `Std`. That declaration retains the inner execution block as its
implementation. Importing `Std` materializes the declaration, executes the
inner block, and installs the value yielded by `public this`. `Std` is therefore
neither a namespace object nor the already-evaluated result of its inner block.

The first integration boundary is reached when the current `std.datra`:

1. parses as one ordinary scoped expression;
2. opens the explicitly supplied `datra` declaration through ordinary value
   opening;
3. constructs and executes the outer block;
4. obtains a singleton dependent-declaration family containing `Std`;
5. imports and materializes `Std`, thereby executing its retained inner block;
   and
6. fails because `let_body` has not yet been declared.

The diagnostic may initially wrap that failure as a missing implicit `begin`.
The underlying failure must nevertheless be `let_body`, rather than parsing,
bootstrap scope, module shape, block execution, or declaration-family import.

## Implementation foundation

The implementation builds on these existing abstractions:

- `DependentDeclarationBinding` is the complete identity of both source and
  evaluator-created declarations.
- `ScopedDependentDeclaration` closes one binding over its ordinary and family
  scopes.
- `DependentDeclarationLayer` and `DeclarationLayerImportPolicy` are the only
  scope-layer and import-policy representations.
- `SourceDependentDeclarationImplementation` permanently retains its source
  expression; materialization does not overwrite it with a cache.
- `EvaluatedDependentDeclarationImplementation` represents an already
  evaluated binding created by the evaluator.
- syntax rewriting reads the same dependent declarations and declaration
  layers as evaluation; it has no parallel syntax scope.
- `this` is constructed through `scopeEntriesValue` and the value-level named
  declaration-family view. Its collection projection is the language-level
  shape used by `Collection _DeclarationEntry`.
- contextual values are represented by contextual levels plus ordinary
  protected dependent declarations.

The implementation must not reintroduce runtime-singleton declarations,
projected-namespace declaration constructors, declaration-layer origins,
presentation owners, a syntax-only scope, a module namespace type, or a
render/parse reconstruction path.

## Semantic invariants

### One declaration system

Every lexical binding is a scoped dependent declaration. Source declarations,
evaluated bindings, contextual bindings, module imports, opened values, and
native hooks share declaration heads, matching, capture preparation, modifiers,
shadowing, protection, provenance, specification, subfederation, and syntax
discovery.

A declaration implementation has exactly three forms:

1. a retained source expression;
2. an evaluated Datra value; or
3. a typed Haskell hook with a structural algebraic identity.

The hook form changes only how a selected implementation is materialized. It
does not define another matcher, binding, runtime declaration, syntax rule, or
scope representation. Retained, evaluated, and hooked implementations use the
same declaration selection and prepared captures.

### An execution block is a closed computation

`ExpressionBlock` is a structural Datra value containing one closed declaration
body and its yielded expression. It contains no live `Scope`, evaluator
callback, cache, module identity, filename, or rendered source. Its structural
equality never executes it.

Executing a block produces an application-layer result:

```text
BlockExecutionResult
  { value
  , completedScope
  }
```

`value` is exactly the value of the yielded expression. `completedScope` exists
only for lexical execution, closure capture, and handoff. It is never an export
surface and is never implicitly opened by a module, qualified expression, or
`with`.

Block construction and block execution are distinct. In particular, the source
declaration:

```text
Std := (begin
  ...
yield public this)
```

retains an expression which constructs an execution block. The declaration is
not materialized merely because an enclosing block yields `this`. When `Std` is
materialized, its retained implementation constructs the block, the ordinary
execution boundary executes it, and the yielded value becomes the evaluated
value installed for `Std`.

A nested block is executed at most once in one materialization attempt. Source
declarations remain retained and may be materialized again under the ordinary
declaration rules; the block representation itself owns no global memoization.

### The yielded value is the only block export

`this` is an ordinary contextual value denoting the dependent declarations
available at that block position. Yielding `this` exports that value; it does
not export `completedScope`.

For example:

```text
begin
  x := 1
yield this
```

yields a value whose declaration-family view contains `x`, whereas:

```text
begin
  x := 1
yield 2 + 2
```

yields `4`. The declaration `x` does not cross the block boundary in the second
case.

Constructing the declaration-family value for `this` retains declaration
implementations without materializing them. A family containing `Std` therefore
retains the inner block until the consumer imports or selects `Std`.

### `public` has no evaluator meaning

There is no `PublicLayer`, public-scope execution result, public bit, or native
export filter. `public` is fully defined by `std.datra` as an ordinary
declaration over `Collection _DeclarationEntry`.

Consequently `yield public this` means only:

1. evaluate the contextual value `this`;
2. invoke the ordinary declaration named `public`; and
3. yield the returned Datra value.

Private declarations required by an exported value remain available through
ordinary closure capture. They do not require an attached public runtime scope.

### Values open through one declaration-family operation

Scope opening first evaluates its source, executes an execution-block result if
the source produces one, and then asks the resulting value for its dependent
declaration family:

```text
evaluate source
  -> execute block value when present
  -> obtain yielded value
  -> obtain its declared-member family
  -> materialize selected declarations
  -> install ordinary dependent declarations
```

The value-level declaration-family view used by `scopeEntriesValue` and
`NamedMapView` is the canonical capability for this operation. Its
`Collection _DeclarationEntry` projection is a Datra-visible representation,
not a second namespace or declaration layer. If the view needs more semantic
evidence, that evidence is added to the declaration-family capability rather
than stored in a module wrapper or attached public scope.

Materializing a member preserves its declaration head, syntax, modifiers,
definition protection, optional-name behavior, specification, subfederation,
provenance, and captured dependencies. Import must not flatten a declaration to
an approximate string-to-value pair and reconstruct it later.

A scalar such as `4` has no dependent-declaration family. Attempting to open it
is one ordinary non-openable-value error, regardless of whether the consumer is
a scoped expression, `with`, or a module loader.

### Context and shadowing remain ordinary declaration behavior

`this`, `it`, `_this`, and `_it` are protected declarations backed by explicit
contextual levels. Interpreter-created contextual scopes may replace those
declarations through the internal scope-construction API; user declarations may
not.

Each import installs complete declarations under one explicit
`DeclarationLayerImportPolicy`. Strict imports report ambiguity through
ordinary lookup; preferential imports shadow only through the ordinary layer
rule. Syntax and values observe the same layer order.

Shadowing consistency compares semantic values only. It must not be
approximated with retained references, owner tags, eager evaluation, or
rematerialization.

### Qualified paths retain their written declarations

A closure body containing `Std.Int` retains the written path `Std.Int` and one
captured `Std` declaration. It does not flatten the path to `Int`, generate an
underscore alias, or attach a captured public scope.

The captured declaration retains the implementation required to materialize
`Std`. Qualification executes that implementation, obtains the yielded
declaration-family value, and resolves `Int` through the same value-opening
operation used outside the closure. Shared paths such as `Std.Int` and
`Std.Bool` capture one shared `Std` prefix.

Closure collection remains position-aware: `let` declarations are visible for
their full declaration scope, ordinary declarations only after their position,
and nested functions and blocks establish new closure boundaries.

### `with` remains an AST-owned construct

`with` and `with_body` remain on the existing `WithScopes` AST path in this
plan. `WithScopes`, its canonical form, syntax-rewriter handling, and evaluator
branch are not removed or replaced with a DatraTypes composition.

The operand semantics are nevertheless unified. Each operand is evaluated and,
if it produces an execution block, that block is executed. The resulting value
is then opened through the canonical declaration-family operation. Therefore:

```text
with Std do
  yield Int

with (begin
  Int := ...
yield this) do
  yield Int
```

use the same evaluator path after operand evaluation. If the inline block
yields `4`, `with` attempts to open `4` and reports the same non-openable-value
failure as any other scope-opening consumer. Peer operands remain distinct
strict import layers.

## Module contract

A module source evaluates to one execution block. Module preparation executes
that block, obtains only its yielded value, and reads that value through the
canonical dependent-declaration-family operation.

The loader mode is explicit. It is not inferred from the filename or merely
from the presence of a scoped expression such as `datra.(...)`.

### Unqualified import

An unqualified import requires the yielded declaration family to contain
exactly one dependent declaration. It materializes that declaration through
the ordinary declaration machinery and installs the resulting evaluated
binding under the declaration's own head and modifiers.

For `std.datra`, the outer block yields a family containing only `Std`.
Materializing `Std` executes its retained inner block and installs the value
yielded by `public this`.

The singleton is determined by the yielded declaration family. The loader does
not inspect the block body, infer a name from the file, or treat the yielded
value as a generic export map.

### Qualified import

A qualified import materializes and installs every dependent declaration in the
yielded family into the destination scope. The family may be empty, singleton,
or plural. The loader creates no additional declaration named after the file
and does not mutate the value which supplied the module's lexical qualifier.

Surrounding scoped expressions still provide ordinary lexical input while the
module block is constructed and executed. For example, `Std.(...)` opens the
materialized value of `Std` while evaluating the enclosed module block; the
declarations yielded by that block are then installed by the explicit
qualified-import mode.

Imports are folded in request order. Each module sees declarations installed by
earlier successful imports. All declarations selected from one yielded family
are installed atomically under one import policy, and failure leaves the
prepared environment unchanged.

### Module identity

Module identity is used only to locate source, deduplicate requested inputs,
preserve request order, and report diagnostics. It never determines an export
name, module shape, public scope, or standard-library privilege.

The initial `datra` dependency is supplied explicitly only by the standard
library caller. No basename or content branch installs it implicitly.

## Gated implementation plan

Every gate ends in focused tests which do not load `std.datra` or any bundled
library. Tests construct expressions, declarations, execution blocks, scopes,
and module sources directly wherever possible. A parser-facing gate may parse a
minimal source under explicitly constructed declarations, but it may not obtain
those declarations from the standard library. The standard library is exercised
only by the final integration assertion.

When a gate replaces an abstraction, its previous representation, evaluator
branch, helpers, diagnostics, and obsolete tests are deleted before the gate is
closed. Compatibility branches do not cross gates.

### Gate 1: closed execution blocks and one execution boundary

Implement the structural `ExpressionBlock` representation and
`BlockExecutionResult { value, completedScope }`. Close block bodies over their
required declarations in structural Datra form; do not retain a live `Scope`.

Route block execution through one application-layer operation. A retained
declaration implementation which evaluates to an execution block is executed
when ordinary declaration materialization demands its value. Resource and
scope-opening consumers use the same execution operation rather than evaluating
block bodies themselves.

Keep the `Begin` AST constructor temporarily as a producer of the new block
representation. Remove `TotalBlockTypeFamily`, `asTotalBlockValue`, direct
`Begin` evaluation which bypasses the block representation, and every second
block-execution helper before closing the gate.

Construction tests prove:

- a block yielding a scalar returns that scalar;
- a block yielding `this` returns a declaration-family value;
- `completedScope` is not an implicit export;
- building `this` does not materialize a nested block-backed declaration;
- selecting that declaration executes its block exactly once for that
  materialization attempt;
- block-backed implementations retain optional-name, specification, and
  subfederation behavior through ordinary declaration materialization;
- deliberately yielding an execution block is distinct from executing it; and
- structural equality neither executes blocks nor depends on runtime scopes.

Gate exit: every active block execution passes through the new operation, and
the total-block compatibility type no longer exists.

### Gate 2: canonical declaration-family materialization

Define one operation which obtains importable dependent declarations from an
evaluated value. Build it on the declaration-family capability already produced
by `scopeEntriesValue` and exposed by `NamedMapView`. Generalize that capability
only where necessary to retain complete declaration semantics.

Materialize imported members as ordinary `DependentDeclarationBinding` values.
Do not create runtime payloads, projected declaration constructors, namespace
layers, or string/value export records.

This gate establishes the lower-level operation without adding a new import
wrapper or changing module and scope-opening consumers piecemeal. Those
consumers migrate as complete vertical replacements in the following gates.

Construction tests prove:

- `this`, an alias of `this`, and its collection projection open the same
  declarations;
- evaluated, retained, optional-name, specified, and subfederated declarations
  retain their behavior after materialization;
- materializing a block-backed family member executes its retained block and
  returns the yielded value;
- a scalar has no declaration family; and
- no evaluator behavior recognizes the identifier `public`.

Gate exit: one construction-tested operation converts values to ordinary
dependent declarations, and no new namespace, export, or public-scope
representation has been introduced.

### Gate 3: delete and recreate module loading

Delete the existing module preparation and export pipeline before connecting
the replacement. Remove `prepareModuleResource`, `ModuleExport`,
`moduleExportMembers`, `moduleExportsFromValue`, `moduleNamedMembers`,
`namedMembers`, declaration-AST public-scope recovery, collection export-map
projection, mixed-federation export inspection, filename/content branches,
pre-parsed standard-module special cases, and their obsolete diagnostics.

Do not adapt those helpers to accept execution blocks. Even where inputs or
outputs appear similar, recreate module preparation directly from:

1. an explicitly prepared base scope;
2. one evaluated execution block;
3. its yielded value;
4. the canonical value-to-declaration-family operation; and
5. ordinary declaration materialization and layer installation.

Replace `preparedModuleNamespaces` with prepared ordinary dependent
declarations and explicit import mode. Prepared modules retain the ordinary
scoped declarations required by their bindings, but contain no additional
module-owned scope, export map, public scope, or namespace wrapper.

Implement unqualified singleton validation and qualified all-declarations
installation as separate small operations over the same yielded family.
Installation is atomic and ordered.

Construction tests prove:

- an unqualified block yielding one declaration succeeds;
- zero and plural declarations fail only the unqualified cardinality rule;
- a qualified import accepts zero, one, or several declarations;
- a block yielding a scalar is not treated as an export map;
- a block local omitted from the yielded value is not imported;
- importing a block-backed declaration executes the retained block and installs
  its yielded value;
- imported syntax, modifiers, protection, optional names, specification,
  subfederation, provenance, and private closure dependencies survive;
- imports are ordered and atomic; and
- changing only a module filename cannot change its declarations.

Gate exit: no old module resource or export-projection code compiles, and module
tests use only execution blocks plus ordinary dependent declarations.

### Gate 4: unified scoped expressions and `WithScopes`

Migrate ordinary scoped-expression evaluation and syntax rewriting to the
canonical declaration-family operation. Migrate the `WithScopes` evaluator and
rewriter branches to the same operand preparation while retaining the AST
model and strict peer layers.

Delete `OpenedScopeContribution`, the attached-public-scope fast path from
ordinary scope opening, and named-map fallbacks which approximate a different
import result. The closure-only public-scope field may remain until Gate 5, but
it is no longer read by scope opening or modules.

Construction tests prove:

- a scoped expression opens `this`, an alias, and its collection projection
  identically;
- `with` opens a named block-backed declaration and an equivalent inline block
  identically;
- a block yielding `4` makes `with` reject `4` rather than import block locals;
- syntax and values come from the same imported declarations;
- strict peer ambiguity and preferential shadowing use existing layer policy;
  and
- `WithScopes` preserves distinct peer layers and its existing AST ownership.

Gate exit: scoped expressions and `WithScopes` have one value-opening path, and
no general opener consults an attached public scope.

### Gate 5: structural qualified closure capture

Migrate qualified dependency capture away from attached public scopes. Capture
the ordinary root declaration and its retained implementation, preserve its
written dependency address, and resolve later path segments by materializing
and opening the resulting value through the canonical declaration-family
operation.

Make function and execution-block closure construction emit structural captured
declarations rather than generated ambient-scope snapshots. Preserve declaration
position, recursion, shared qualified prefixes, and contextual depth.

Delete `dependentDeclarationBindingPublicScope`,
`scopedDependentDeclarationPublicScope`, `publicScopeForValue`, module-origin
public-scope recovery, generated qualified aliases, qualified-path rewriting,
flattened capture maps, rematerialization branches, and unused closure inlining
modes.

Construction tests prove:

- `Std.Int` retains one captured `Std` declaration and the written path;
- `Std.Int` and `Std.Bool` share that captured prefix;
- aliases of the same declaration-family value qualify identically;
- transitive and private dependencies remain available after import;
- ordinary declarations obey source position while `let` remains block-wide;
- recursive declarations terminate through the ordinary dependency graph; and
- `_this` and `_it` depths are inherited without reconstructed contextual
  declarations.

Gate exit: no binding or closure contains an attached public `Scope`, and
qualified closure resolution uses the same yielded-value opening semantics as
ordinary evaluation.

### Gate 6: typed native declarations and declarative `begin`

Add the typed Haskell-hook case to `DependentDeclarationImplementation`. Hook
identity is structural and typed. Hook invocation receives the same prepared raw
expression captures and ordinary capture bindings as a retained source
implementation.

Build `DatraDependentFamilyHooks` as an ordinary dependent declaration named
`datra`. Its evaluated value exposes the hook declarations through the canonical
declaration-family capability; it does not carry an attached public scope or
host namespace map.

The first bootstrap family contains only:

- `_Expr`;
- `_DependentArgument`;
- `_DependentDeclaration`;
- `_Block`;
- `_FunctionBody`;
- `_IdentifierExpr`;
- `_ExpressionBlock`; and
- the unnamed begin/yield declaration.

The native begin declaration head is exactly:

```text
`begin %_Block? yield %_Expr`
```

Its hook constructs a closed `ExpressionBlock`; it does not execute the block.
Capture names are introduced only by the ordinary standard-library declaration:

```text
`begin %(_b : _Block)? yield %(_e : _Expr)` := begin _b yield _e
```

After raw and canonical syntax can reach this declaration through the injected
`datra` value, delete `Begin`, `BeginValue`, `BeginWord`, begin-specific parser,
normalization, pretty-printing, and evaluator branches, resource implicit-block
fallbacks, and hook-specific AST workarounds. `WithScopes` and `with_body`
remain AST-owned and are not part of this deletion.

Construction tests prove:

- retained, evaluated, and hooked declarations with the same head share
  selection, capture preparation, piping, protection, and shadowing;
- hook declarations interact correctly with optional names, specification, and
  subfederation;
- opening `datra` uses the ordinary yielded-value import path;
- the begin hook captures its block and yield expressions without evaluating
  either;
- executing the constructed block returns only its yielded value; and
- a hook cannot introduce a parallel syntax rule or declaration layer.

Gate exit: `begin` is ordinary declared syntax backed by one typed hook, and no
core `Begin` representation remains.

### Gate 7: standard-library boundary

Supply the initial `datra` declaration explicitly to the standard-library
caller. Parse, rewrite, and prepare the current `libs/std.datra` through the
same module and scope-opening operations exercised by the construction tests.

Do not add `_NaturalLiteral`, `val`, `public`, `with_body`, or unrelated hooks
to advance the boundary. Add another native capability only if the actual
execution trace proves it is required before `let_body`.

The integration assertion requires the trace to reach materialization of the
inner `Std` block and fail on unresolved `let_body`. Parsing, bootstrap opening,
outer block execution, singleton module validation, and `Std` materialization
must already have succeeded.

Gate exit: the next failure of the current `std.datra` is `let_body`, even if
the rendered diagnostic still wraps it in the no-implicit-`begin` message.

## Completion criteria

- `DependentDeclarationBinding` remains the single declaration identity for
  source, evaluated, contextual, imported, and hooked declarations.
- Execution blocks are closed structural computations; executing one returns
  only its yielded value plus an application-layer completed scope.
- A block's completed scope is never an implicit export.
- `Std` retains its inner execution block until ordinary materialization, then
  installs the value yielded by that block.
- `this` and `Collection _DeclarationEntry` expose one canonical
  declaration-family capability without a namespace declaration layer.
- `public` has no evaluator or module-loader meaning.
- Scoped expressions, `WithScopes`, and modules open yielded values through one
  declaration-family operation.
- Unqualified modules require one yielded dependent declaration; qualified
  modules import every yielded dependent declaration.
- Module identity never determines module shape or declarations.
- Qualified closures retain written paths and ordinary declaration prefixes,
  without attached public scopes.
- Syntax, modifiers, protection, optional names, specification, subfederation,
  contextual depth, and shadowing remain ordinary declaration behavior across
  every import boundary.
- The old module resource/export pipeline, total-block compatibility type,
  public-scope attachment, core `Begin` representation, and other superseded
  pathways are deleted at their gates.
- `WithScopes` and `with_body` remain on the AST model in this plan while using
  the unified operand execution and value-opening semantics.
- Supplying the initial `datra` declaration is the only bootstrap-specific
  input to `std.datra`, and the verified next failure is unresolved `let_body`.
