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
- `EvaluatedDependentDeclarationImplementation` represents an implementation
  which requires no retained Datra source evaluation. Its payload is either an
  already interpreted value or a typed native hook.
- syntax rewriting reads the same dependent declarations and declaration
  layers as evaluation; it has no parallel syntax scope.
- `this` is constructed through `scopeEntriesValue` and carries one
  dependent-declaration-family capability. The named-map and collection views
  are projections of that capability; neither projection is the declaration
  identity.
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

A declaration implementation has exactly two top-level forms:

1. a retained source expression;
2. an evaluated implementation, containing either:
   1. an interpreted Datra value; or
   2. a typed Haskell hook with a structural algebraic identity.

The evaluated subforms distinguish returning an existing value from invoking a
host capability with prepared captures. A hook is not a third peer of source
and evaluated implementations. It changes only how an evaluated implementation
is materialized and does not define another matcher, binding, runtime
declaration, syntax rule, or scope representation. Every implementation uses
the same declaration selection and prepared captures.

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

The dependent-declaration-family view produced by `scopeEntriesValue` is the
canonical capability for this operation. It enumerates complete declaration
descriptors by declaration head, not by concrete member name, so it can retain
both a declaration such as `Std` and an unnamed template declaration such as
``begin %_Block? yield %_Expr``. `NamedMapView` and
`Collection _DeclarationEntry` are Datra-visible projections of that family,
not a second namespace, declaration layer, or source of declaration identity.
If opening needs more semantic evidence, that evidence is added to the family
capability rather than recovered from a named projection, module wrapper, or
attached public scope.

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
captured `Std` declaration. It does not flatten the path to `Int`, rewrite the
path to `_Std.Int`, generate any other private alias, or attach a captured
public scope. Language-defined `_this` and `_it` remain ordinary contextual
declarations; they are unrelated to generated closure names.

The captured declaration retains the implementation required to materialize
`Std`. Qualification executes that implementation, obtains the yielded
declaration-family value, and resolves `Int` through the same value-opening
operation used outside the closure. Shared paths such as `Std.Int` and
`Std.Bool` capture one shared `Std` prefix.

Closure collection remains position-aware: `let` declarations are visible for
their full declaration scope, ordinary declarations only after their position,
and nested functions and blocks establish new closure boundaries. An
`ExpressionBlock` stores captured declarations structurally and keeps its body
expressions unchanged. A renderable function source stores the same structural
capture information and projects it to an explicit closure `with` form only at
the presentation boundary; an expression-block value itself is never rendered.

### `WithScopes` remains an AST construct

`WithScopes`, its canonical form, syntax-rewriter handling, and evaluator branch
remain in this plan and are not replaced with a DatraTypes composition.
`with_body` is not an owner or implementation of that AST path: it currently
resolves to nothing and must continue to do so. Gate 1 adds no `with_body`
declaration, hook, bootstrap capability, or fallback.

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

There are two mergeable gates. Gate 1 is deliberately a broad vertical cutover:
its numbered workstreams are an implementation order, not compatibility stages
which may land independently. Replacement types and pure helpers may be built
and tested while disconnected, but production evaluation must never choose
between the replacement and legacy models. Gate 1 closes only after the new
block, hook, closure, value-opening, scoped-expression, and module paths are
connected together and all superseded paths are deleted.

Every workstream adds focused tests which do not load `std.datra` or any bundled
library. Tests construct expressions, declarations, execution blocks, scopes,
and module inputs directly wherever possible. Parser-facing tests use explicitly
constructed bootstrap declarations. Only Gate 2 loads the standard library.

### Gate 1: atomic execution-block and module cutover

#### 1. Add the final structural block value to `DatraTypes`

Add `src/DatraTypes/ExpressionBlock.hs` and re-export it from `DatraTypes`. The
closed representation is a Datra value, not an AST node or application-layer
evaluator object:

```text
ExpressionBlock
  { capturedDeclarations
  , bodyDeclarations
  , yieldedExpression
  }
```

`capturedDeclarations` are an outer structural environment. They are distinct
from `bodyDeclarations`, so captured dependencies are visible during execution
but are not members of the body's `this`. Every field contains normalized Datra
syntax and declarations, never a live `Scope`, callback, cache, module identity,
filename, or rendered source.

Keep the constructor private. Provide a smart constructor over already-closed
parts and read-only decomposition functions. Integrate it into the value model
with `ExpressionBlockForm`, structural semantics, a canonical form,
`makeExpressionBlockValue`, `interpretedExpressionBlock`, and an
`ExpressionBlockTypeFamily` whose specification and subfederation decisions
compare block structure without execution. The unexecuted block value is total;
that fact says nothing about the type of the value it eventually yields.

Update `DatraTypes.hs`, exhaustive value-form operations, Cabal modules, and
pure law tests in the same workstream. `_Block` remains the raw
syntax category for a declaration list. `_ExpressionBlock` denotes the closed
value and is not an alias of `_Block`. `ExpressionBlock` has no value-rendering
form. A caller which needs source presentation first projects the block through
the distinct closure `with` form, and renders that syntax rather than the block
value.

Workstream checkpoint tests cover normalization, structural equality and
inequality across all three fields, specification, subfederation, the absence
of a block-value rendering path, and totality without executing the block.

#### 2. Close blocks and qualified dependencies structurally

Refactor `Evaluation.Closure` so block closing returns structural captured
declarations separately from the body:

```text
closeExpressionBlock
  :: Resolver
  -> [DependentDeclaration Expression]
  -> Expression
  -> ExpressionBlock
```

Reuse position-aware dependency collection, recursion detection, transitive
collection, and contextual depth. Do not evaluate captured implementations.
Capture an ordinary qualified root declaration such as `Std` once, retain its
written addresses such as `Std.Int` and `Std.Bool`, and resolve later path
segments by materializing and opening the root value. Do not generate aliases,
flatten qualified paths, attach public scopes, or manufacture outer `Begin`
nodes.

Make function closure construction use the same structural capture model. Keep
`FunctionBody` as the existing distinct syntax-category value and callable
function path; it is not an execution block.

Delete `inlineDependencies`, `transparentDependencyBlock`,
`dependencyReference`, prefix-based `capturedDeclaration` rewriting, nested
synthetic child scopes, generated qualified aliases, qualified-path rewriting,
flattened capture maps, rematerialization branches, and closure construction
through generated `Begin` nodes. Do not retain the underscore implementation
for functions after removing it from blocks: both use the same structural
capture representation, while only functions have a renderable closure view.

Workstream checkpoint tests cover source position, block-wide `let`, recursion,
transitive and private dependencies, shared qualified prefixes, written-path
retention, and `_this`/`_it` depth without reconstructed contextual declarations.

#### 3. Add typed hooks and declarative `begin`

Add the typed Haskell-hook case to `DependentDeclarationImplementation`. Hook
identity is structural and typed. Hook invocation receives the same prepared raw
expression captures and ordinary capture bindings as a retained source
implementation; it does not introduce another matcher, binding type, syntax
scope, or declaration layer.

Build `DatraDependentFamilyHooks` as an ordinary dependent declaration named
`datra`. Its value exposes hook declarations through the canonical
declaration-family capability. It has no attached public scope or host namespace
map. The initial family contains only `_Expr`, `_DependentArgument`,
`_DependentDeclaration`, `_Block`, `_FunctionBody`, `_IdentifierExpr`,
`_ExpressionBlock`, and the unnamed begin/yield declaration.

The native declaration head is exactly:

```text
`begin %_Block? yield %_Expr`
```

Its hook uses `closeExpressionBlock` to close the captured declaration body and
yielded expression and constructs an `ExpressionBlock`; it does not execute
either capture. Capture names are introduced only by the ordinary
standard-library declaration:

```text
`begin %(_b : _Block)? yield %(_e : _Expr)` := begin _b yield _e
```

Raw and canonical parser paths must reach this declaration through an explicitly
supplied `datra` value before the cutover is connected. There is no fallback to
a core `Begin` constructor. A source file remains one ordinary expression; it
does not acquire a separate resource AST or an implicit block wrapper.

Workstream checkpoint tests compare retained, evaluated, and hooked
implementations of the same declaration head; cover selection, capture
preparation, piping, optional names, specification, subfederation, protection,
and shadowing; and prove that the hook captures without evaluation.

#### 4. Add the single execution boundary and one-layer demand

Keep `ExpressionBlock` in `DatraTypes`, but define the runtime result beside the
application evaluation types:

```text
BlockExecutionResult
  { value :: InterpretedValue
  , completedScope :: Scope
  }
```

The executor:

1. derives an isolated parent which retains activation, handoff, contextual
   levels, and contextual declaration slots but not ambient ordinary layers;
2. installs captured declarations without adding them to the body's `this`;
3. installs body declarations in source order, with normal block-wide `let`
   visibility and a `this` containing only body declarations;
4. raw-evaluates the yielded expression exactly once; and
5. returns that exact value plus the completed body scope.

There is no resource mode or resource evaluator. A source expression is
raw-evaluated normally; if a module consumer requires the result to be an
`ExpressionBlock`, that consumer executes it through this boundary. Every
execution block therefore has ordinary block-local `this` semantics.

Separate raw expression evaluation from ordinary value demand. Raw evaluation
may produce an `ExpressionBlock`; one-layer demand executes at most that block
through the single executor. Block execution raw-evaluates its result, so a
block which yields another block returns the inner block unexecuted. Wire demand
into declaration materialization, callable/operator operands, scoped-expression
operands, `WithScopes` operands, and module preparation.

Workstream checkpoint tests prove scalar and `this` yields, non-exported body
locals, isolation from ambient declarations, captured visibility without
membership in `this`, lazy block-backed members, exactly one execution layer,
and the separation of `value` from `completedScope`. Preserve source order,
block-wide `let`, contextual protection, optional names, specification,
subfederation, and shadowing.

#### 5. Define one value-to-declaration-family operation

Define one operation which obtains importable dependent declarations from an
evaluated value. Build it on the declaration-family capability produced by
`scopeEntriesValue`. Derive `NamedMapView` and the collection projection from
that capability rather than using named members as an authority; a named-only
authority cannot represent the unnamed native `begin` declaration.

Opening a value performs one-layer demand first. It then materializes selected
members as ordinary `DependentDeclarationBinding` values. It never creates a
namespace value, projected declaration constructor, export record, public
layer, or string/value reconstruction.

Workstream checkpoint tests prove that `this`, its alias, and its
`Collection _DeclarationEntry` projection open identically; complete retained
and evaluated declaration behavior survives materialization; a block-backed
member executes when selected; a scalar is non-openable; and no evaluator
behavior recognizes the name `public`.

#### 6. Reconnect scoped expressions and `WithScopes`

Migrate ordinary scoped-expression evaluation and syntax rewriting to the
canonical value-opening operation. Migrate `WithScopes` evaluation and
rewriting to the same operand preparation while retaining `WithScopes` as an AST
construct with distinct strict peer layers. Leave `with_body` unresolved.

Delete `OpenedScopeContribution`, attached-public-scope fast paths, and named-map
fallbacks which approximate a different import result.

Workstream checkpoint tests prove identical opening for `this`, aliases, and
collection projections; identical operand semantics for a named block-backed
value and an inline block; rejection when a block yields `4`; shared syntax and
value declarations; ordinary strict ambiguity and preferential shadowing; and
unchanged `WithScopes` AST ownership.

#### 7. Delete and recreate module loading

First disconnect and delete the existing module preparation and export
pipeline. Remove `prepareModuleResource`, `ModuleExport`,
`moduleExportMembers`, `moduleExportsFromValue`, `moduleNamedMembers`,
`namedMembers`, `resourceBlock`, declaration-AST public-scope recovery,
collection export-map projection, mixed-federation export inspection,
filename/content branches, pre-parsed standard-module special cases, and their
obsolete diagnostics. Do not adapt these helpers into the replacement even
where their surface types appear similar.

Then recreate module preparation directly from:

1. an explicitly prepared base scope;
2. one ordinary source expression which raw-evaluates to an
   `ExpressionBlock`;
3. the block executor's yielded `value`;
4. the canonical value-to-declaration-family operation; and
5. ordinary declaration materialization and layer installation.

Replace `preparedModuleNamespaces` with prepared ordinary dependent
declarations plus an explicit import mode. An unqualified import validates one
yielded declaration and installs it under its own declaration head. A qualified
import installs every yielded declaration. Both use the same yielded family;
installation is ordered and atomic. Prepared modules have no module-owned
scope, export map, public scope, namespace wrapper, or filename-derived shape.

Workstream checkpoint tests cover unqualified cardinality, qualified empty and
plural families, scalar rejection, omission of non-yielded locals, execution of
block-backed declarations, preservation of complete declaration semantics and
private captures, ordered atomic imports, and filename independence.

#### 8. Perform one atomic production cutover

Connect the workstreams in dependency order:

1. remove the resource-specific `Begin` interpretation and keep parser and
   rewrite roots as ordinary expressions;
2. supply `datra` explicitly and resolve declared `begin` through the normal
   dependent-declaration matcher;
3. construct closed `DatraTypes.ExpressionBlock` values through the hook;
4. route every demanded block through the single executor;
5. route every scope-opening consumer through the canonical declaration-family
   operation; and
6. connect only the recreated module loader.

Before the gate closes, delete all legacy representations and bridges:

- `Begin`, `BeginValue`, and `BeginWord`, including parser, normalization,
  traversal, pretty-printing, syntax-rewriter, evaluator, and generated-closure
  branches;
- `TotalBlockTypeFamily`, `totalBlockDatraType`,
  `Evaluation.TypeFamily.TotalBlock`, `asTotalBlockValue`, and yielded-value
  total-block laws;
- `evaluateBlockInScope` and every other direct block-body evaluator;
- `evalResourceInScopeWith` and every resource-specific expression-evaluation
  branch;
- `inlineDependencies`, `transparentDependencyBlock`, and generated outer
  block wrappers;
- `dependencyReference`, closure-generated underscore prefixes, nested
  synthetic child scopes, and every other capture-name reconstruction path;
- `dependentDeclarationBindingPublicScope`,
  `scopedDependentDeclarationPublicScope`, `publicScopeForValue`, and every
  attached-public-scope field or recovery path;
- the disconnected old module resource/export pipeline; and
- the parenthesized-resource root, standard-library content/filename parser
  bypass, `moduleExportNames`, and boolean `openMembers` compatibility mode;
- all compatibility diagnostics, tests, exports, imports, and Cabal entries
  owned only by those paths.

The only intentionally retained structures in this area are the ordinary source
`Expression`, `_Block` as raw declaration-list syntax, `ExpressionBlock` as the
closed Datra value, `FunctionBody` as callable syntax, and the `WithScopes` AST
construct. `with_body` remains unresolved rather than becoming a retained
structure.

Gate-wide tests run without the standard library and prove the combined path:
a minimal explicitly supplied `datra` family parses declared `begin`, constructs
and executes a closed block, opens its yielded declaration family through a
scoped expression and `WithScopes`, and imports the same block through both
module modes. Tests must also exercise qualified closure capture and a retained
block-backed singleton declaration, so no workstream is validated only in
isolation.

Gate exit requires focused tests, affected library/interpreter builds, and
searches showing no live references to:

```text
BeginValue
BeginWord
TotalBlockTypeFamily
totalBlockDatraType
asTotalBlockValue
Evaluation.TypeFamily.TotalBlock
evaluateBlockInScope
evalResourceInScopeWith
transparentDependencyBlock
inlineDependencies
dependencyReference
prependDependentDeclarationName
ModuleExport
prepareModuleResource
preparedModuleNamespaces
resourceBlock
OpenedScopeContribution
dependentDeclarationBindingPublicScope
scopedDependentDeclarationPublicScope
publicScopeForValue
moduleExportNames
openMembers
parsedDefaultModule
```

There must also be no `Begin` expression constructor, generated `Begin` closure,
implicit resource block or resource evaluator, second block executor,
module/public namespace wrapper, or production dispatch between legacy and
replacement semantics.

### Gate 2: standard-library boundary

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
  pathways are deleted in the atomic Gate 1 cutover.
- `WithScopes` remains an AST construct while using the unified operand
  execution and value-opening semantics; `with_body` remains unresolved.
- Supplying the initial `datra` declaration is the only bootstrap-specific
  input to `std.datra`, and the verified next failure is unresolved `let_body`.
