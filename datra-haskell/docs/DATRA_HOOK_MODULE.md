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

- `DependentDeclaration head implementation` is the single structural
  declaration shape. Source declarations instantiate it as
  `DependentDeclaration Expression Expression`.
- `EvaluatedDependentDeclaration` is only the heterogeneous alias
  `DependentDeclaration Expression
  EvaluatedDependentDeclarationImplementation`; it is not a parallel record
  with duplicate head and modifier fields.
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
- `this` is constructed directly from its scoped dependent declarations and
  carries one `DependentDeclarationFamily`. The named-map and collection views
  are projections of that family; neither projection is the declaration
  identity or an authority from which declarations are reconstructed.
- contextual values are represented by contextual levels plus ordinary
  protected dependent declarations.

The implementation must not reintroduce runtime-singleton declarations,
projected-namespace declaration constructors, declaration-layer origins,
untyped presentation-owner tags, a syntax-only scope, a module namespace type,
or a render/parse reconstruction path. The typed `ValuePresentation` boundary
defined below is the only presentation ownership added by this plan.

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

### Selected branches are transparent value envelopes

An `EvaluatedDependentDeclaration` is an ordinary heterogeneous
`DependentDeclaration`: it retains the same declaration head and modifiers as
the source form while replacing only the implementation parameter. It is a
complete declaration-family entry needed by scope opening and import, not a
second declaration abstraction. It is never wrapped in an `InterpretedValue`
merely so that named lookup can return it.

`EvaluatedDependentDeclarationBranch` is different: it is one already-selected
descriptor branch whose template and capture schemas have been prepared. A
selected branch is represented by one explicit `ValueForm` constructor for
both evaluated implementation subforms:

```text
ValueForm
  = ...
  | DependentDeclarationBranchForm
      EvaluatedDependentDeclarationBranch
```

The branch retains its evaluated implementation:

```text
EvaluatedDependentDeclarationBranch
  { template
  , captures
  , implementation
  }
```

`InterpretedValue` stores this in a private `interpretedStoredForm` field. The
public `interpretedForm` operation is the only ordinary observation of that
field and projects the operational form:

1. any non-branch form is returned directly;
2. a branch with an interpreted implementation recursively returns the
   implementation value's operational form; and
3. a branch with a native hook returns the stored
   `DependentDeclarationBranchForm`, because it has no interpreted payload.

Consequently ordinary function inspection, overload selection, specification,
argument presentation, type-family decisions, and map behavior do not each
acquire an interpreted-branch case. Those operational consumers continue to
consume the projected form through `interpretedForm`. Rendering is separate: it
consumes only the typed presentation selection described below, never
`ValueForm`. Only application and the few stored-form construction operations
inspect a branch directly. The private stored-form field is not exported as a
record updater; callers cannot bypass the projection or discard a branch
through a direct update.

Every operation which changes an operational form uses one centralized
branch-preserving transformation. For an interpreted branch it transforms the
implementation payload inside `DependentDeclarationBranchForm` while retaining
the selected branch. For an ordinary value it transforms the stored form. A
native branch has no underlying operational form to transform. No form-writing
operation can silently replace a branch with its payload.

Application projects a type-safe sum from the envelope:

```text
DependentDeclarationBranchApplication
  = ApplyInterpretedDeclarationBranch InterpretedValue
  | InvokeNativeDeclarationBranch
      [EvaluatedDeclarationCapture]
      NativeDeclarationHook
```

The interpreted alternative removes only `DependentDeclarationBranchForm` from
the current value and then follows ordinary eager argument evaluation and
`applyFunction`. It must retain protection, specification evidence, mapped
views, and other transformations accumulated on that current value; it must
not return a stale copy of the originally attached payload. The native
alternative prepares raw syntax captures and invokes the typed hook without
evaluating those captures.

For a native implementation, `DependentDeclarationBranchForm` is not an opaque
declaration value or an ordinary function containing a hidden hook. It is the
honest operational form of a selected branch which has no interpreted payload.
Its semantic identity is structural and includes the hook, selected template,
capture names, capture schema semantics, and capture-bound semantics. It is
non-renderable, has no ordinary `EvaluatedFunction`, is not coalizable, and has
indeterminate map length. An interpreted branch can obtain presentation only
from its underlying value; a native branch and an expression-block value have
no presentation.

There is no `DependentDeclarationForm`, declaration-wrapper semantics,
`makeDependentDeclarationValue`, `interpretedDependentDeclaration`, opaque
branch shell, or declaration-specific unwrapping in named lookup. Concrete
members contain their ordinary values directly. Only selected descriptor
members carry the branch envelope.

### The narrow `val` slice names ordinary values

Gate 1 implements exactly one `val` rule:

```text
val <simple identifier> := <interpreted value>
```

The declaration head must contain one literal simple identifier branch and no
captures. Its implementation must already materialize as an interpreted Datra
value. Selecting that declaration returns the ordinary implementation value
with a canonical-name semantic envelope. The envelope makes the value's
canonical result the identifier name itself, while preserving its operational
form, `DatraType`, insertion capability, map and federation views, totality,
protection, declaration-family capability, and every other value capability.
It is pure immutable reconstruction, not mutation of a shared value.

The envelope belongs to ordinary value semantics. Its source presentation is
owned separately by `val`, as described below. It is not a declaration wrapper,
named-map annotation, or renderer override.

This rule applies uniformly when the declaration implementation originated in
source or was constructed by the evaluator. It is decided from the complete
declaration head and modifiers before the declaration is flattened to a named
member. It does not reintroduce `namedMemberDeclaration` or attach declaration
metadata to `NamedMember`.

All other `val` shapes remain unimplemented in this gate. In particular, a
non-simple identifier head, any branch with captures, and any attempt to use
the descriptor name as a canonical member name continue to fail with
`InjectiveValueConstructionNotImplemented`. The implementation must not ignore
the modifier, guess a name, or approximate broader `val` semantics.

Repeated modifier applications remain in the declaration's ordered modifier
list. A duplicate `val` is rejected by the existing invalid/duplicated modifier
ordering diagnostic before this narrow materialization rule runs; it is not
deduplicated and does not become
`InjectiveValueConstructionNotImplemented`. Broader duplicate-modifier
semantics are outside this gate.

### Rendering is owned only by `val` or AST

Semantic identity is not source presentation. The presentation boundary has
exactly two owners:

```text
ValuePresentation
  = ValPresentation SimpleIdentifierString
  | ASTPresentation Expression
```

A simple capture-free `val` supplies `ValPresentation`. Every other newly
presented value supplies normalized Datra AST, including the explicit closure
`with` form used to present a closed function. The final `Rendering` boundary
consumes only `ValuePresentation`: it renders a `val` identifier or delegates to
ordinary AST source rendering. It never accepts semantic-result constructors.

Closed `ExpressionBlock` values, native declaration branches, and the unnamed
internal expression-block type capability have semantic identity but no
presentation. They therefore cannot be passed to `Rendering` at the type
level. `_ExpressionBlock` becomes renderable only after its ordinary `val`
declaration supplies `ValPresentation "_ExpressionBlock"`.

The existing use of `CanonicalResult` as both semantic identity and a rendering
AST is a stale conflation. Split or rename it so semantic equality remains
source-independent, then migrate renderable values to `ValuePresentation`. A
missing presentation is a typed result of presentation selection; it is never
discovered by an exhaustive renderer match.

#### Partial legacy presentation fallback

Gate 1 does not need to migrate every pre-existing numerical, range, map, and
identifier presentation. Until those values acquire AST ownership, isolate the
existing semantic-result presentation behind this explicit migration seam:

```text
SelectedPresentation
  = OwnedPresentation ValuePresentation
  | LegacyPresentation LegacyCanonicalPresentation

PresentationFailure
  = PresentationUnavailable InterpretedValueKind
```

Selection is ordered and total:

```text
explicit ValPresentation or ASTPresentation
  -> private legacy allowlist conversion
  -> PresentationUnavailable
```

`LegacyCanonicalPresentation` has a private constructor and lives in one module,
for example `Rendering.LegacyCanonical`. That module alone may inspect the old
semantic result for presentation. It stores only the already-rendered ordinary
and newline-map strings; it does not mirror `CanonicalResult` with a second
recursive tree. One exhaustive `CanonicalResult -> Maybe Doc` traversal both
validates and formats the allowlisted legacy forms. Compound forms traverse
every child, and unsupported forms return `Nothing`. It has no wildcard or
allegedly-impossible fallback.

Closed blocks, native declaration branches, the unnamed expression-block type
capability, and any compound value containing one of them return
`PresentationUnavailable`. The conversion and both renderers are total; none
contains `error`, `undefined`, or an allegedly impossible fallback match.

The central application boundary is the only module allowed to select between
owned and legacy presentation. Explicit ownership always wins. The legacy
module cannot attach presentation to a value, affect semantic identity, recover
declarations, or feed parsing. Nothing introduced or rebuilt by Gate 1 may be
added to its allowlist. In particular, `_ExpressionBlock` uses `ValPresentation`,
and function closures rebuilt by this gate use `ASTPresentation`.

The public `renderCanonicalResult` path is removed. Existing pretty logic needed
by the allowlist moves behind the private legacy type rather than continuing to
accept arbitrary semantic results. Only that bounded fallback may remain at
Gate 1 exit; its accepted-form manifest must shrink during the later general
presentation migration.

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

`_Block` and `_ExpressionBlock` are different bootstrap declarations. `_Block`
is the raw syntax category used to capture a declaration list. The value of the
simple capture-free `val` declaration `_ExpressionBlock` is the ordinary
Datra-level type value which admits closed `ExpressionBlock` values. It receives
the canonical name `_ExpressionBlock` from the narrow `val` rule above. A
closed `ExpressionBlock` instance is still a computation and is not directly
renderable. No presentation path invents `"ExpressionBlock"` or any other
source name for either the instance or its internal type-family capability.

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

`DependentDeclarationFamily` is the canonical capability for this operation.
It is built directly from scoped declarations and enumerates complete
declaration descriptors by declaration head, not by concrete member name, so
it can retain both a declaration such as `Std` and an unnamed template
declaration such as ``begin %_Block? yield %_Expr``. `NamedMapView` and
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

## Remaining gated implementation plan

There are two mergeable gates. Gate 1 is one vertical production cutover, not a
series of compatibility modes. Its numbered checkpoints define implementation
order and focused test boundaries; they do not authorize semantic or evaluator
dispatch between old and new representations. The sole temporary compatibility
boundary is the typed, presentation-only legacy allowlist defined above.
Disconnected constructors and pure helpers may exist while a checkpoint is
under development, but Gate 1 closes only after the declared `begin`, structural
closure, execution, value-opening, and recreated module paths are connected
together and every superseded semantic path is deleted.

The current foundation already contains the structural `ExpressionBlock`, the
source/evaluated declaration-implementation split, the interpreted/native
selected-branch envelope, and the initial executor and declaration-family
capabilities. The work below tightens and connects those abstractions. It must
not build a second block, hook, namespace, or module model beside them.

Every checkpoint adds tests which do not load `std.datra` or another bundled
library. Parser-facing tests receive an explicitly constructed `datra`
declaration. Only Gate 2 loads the bundled standard library.

### Gate 1: atomic declaration, block, closure, and module cutover

#### 1. Establish the presentation seam, narrow `val`, and block type

Add `ValuePresentation`, `SelectedPresentation`, and `PresentationFailure` as
defined above. Move the existing semantic-result pretty logic behind the
private legacy allowlist, make the central selector prefer explicit ownership,
and remove every non-renderable `error` branch before adding the new block type.
No Gate 1 constructor may be placed on the allowlist.

Implement canonical naming as an ordinary value-semantic envelope. The proposed
shape is:

```text
ValueSemantics
  = ...
  | CanonicalValueSemantics
      { canonicalValueName :: String
      , canonicalValueUnderlying :: ValueSemantics
      }

CanonicalResult
  = ...
  | CanonicalNamedValue String
```

The underlying semantics are retained for structural provenance and recursive
semantic inspection, but `canonicalResult` for the envelope is exactly
`CanonicalNamedValue name`. Separately attach
`ValPresentation (SimpleIdentifierString name)` through the ordinary value
presentation capability. Do not store an untyped preferred source string or
special-case a particular bootstrap type in `Rendering`.

Provide one pure helper which applies this envelope while preserving every
other field of the current `InterpretedValue`. Applying it twice with the same
name is idempotent. If the value already has a canonical-name envelope with a
different name, the newly selected outer `val` declaration replaces that outer
name while retaining its underlying semantics. Canonical-name envelopes never
nest merely because one simple `val` aliases another.

Admit the envelope only when all of these conditions hold:

1. the declaration is marked `DeclarationVal`;
2. its selected head is one literal simple identifier;
3. the selected branch has zero captures; and
4. its implementation is `InterpretedDependentDeclarationValue`.

Use the same predicate in declaration validation and member materialization.
Pass only the information that predicate needs—head shape, modifiers, prepared
capture count, and implementation—to the existing member-selection path. Do not
restore a declaration-valued `InterpretedValue`, `namedMemberDeclaration`, or a
declaration field on `NamedMember`.

`val` for a non-simple head, a branch with captures, or any unsupported
implementation remains rejected with
`InjectiveValueConstructionNotImplemented`. In particular, descriptor rendering
must not be mistaken for a canonical value name.

Add the ordinary Datra type value for closed execution blocks. It has a distinct
`ExpressionBlockTypeForm`; it is not an `ExpressionBlockForm` instance and is
not `_Block`. Extend `ExpressionBlockTypeFamily` so that:

- every `ExpressionBlockForm` is a member of `ExpressionBlockTypeForm`;
- the type value is a member of itself;
- two concrete blocks retain structural equality/specification behavior; and
- the all-blocks type is not a member of one concrete block.

The internal type-family identity does not own a source spelling. Its renderable
exposure is the simple capture-free `val` declaration `_ExpressionBlock`, so
ordinary selection produces both the semantic identity
`CanonicalNamedValue "_ExpressionBlock"` and the presentation
`ValPresentation "_ExpressionBlock"`. A closed block instance remains
non-renderable. No semantic result for the internal capability is admitted by
the presentation type, and no case in `Rendering` can turn it into the literal
`"ExpressionBlock"`.

Apply the same `val` declaration shape to the other bootstrap type capabilities
so their canonical values are their declaration names rather than Haskell
constructor text:

```text
_Expr
_DependentArgument
_DependentDeclaration
_Block
_FunctionBody
_IdentifierExpr
_ExpressionBlock
```

Checkpoint tests, without the standard library, must prove:

- a simple capture-free interpreted `val` renders as its identifier;
- `Rendering` is total over `ValuePresentation` and has no block, native-branch,
  or unnamed-type case;
- legacy conversion is limited to its exact pre-existing allowlist and rejects
  a compound value when any nested result is non-renderable;
- explicit owned presentation takes precedence over the legacy fallback;
- `PresentationUnavailable` is returned instead of raising an invariant error;
- no Gate 1 value is accepted by `Rendering.LegacyCanonical`;
- its operational form, `DatraType`, maps, family views, protection, and
  callable behavior are unchanged;
- source and evaluator-created declarations use the same rule;
- non-simple and captured `val` declarations retain the current unsupported
  failure;
- an `_ExpressionBlock` type value admits structurally different closed blocks;
- concrete block equality remains structural;
- `_Block` and `_ExpressionBlock` are not interchangeable; and
- presenting a closed block returns `PresentationUnavailable`.

Primary files to change are
`src/DatraTypes/Evaluation/Value/Semantics.hs`,
`src/DatraTypes/Evaluation/Value.hs`,
`src/DatraTypes/Evaluation/DatraType.hs`,
`src/DatraTypes/Evaluation/TypeFamily/ExpressionBlock.hs`,
`app/Evaluation/Expression.hs`, and `app/Rendering.hs`.

#### 2. Construct the explicit `datra` declaration family

Construct the bootstrap host as ordinary evaluated dependent declarations. The
host builder supplies bindings; it does not define a namespace class, public
scope, syntax registry, or module object.

The family contains exactly the seven simple capture-free `val` type
declarations listed above and this unnamed native declaration:

```text
`begin %_Block? yield %_Expr`
```

The syntax-category declarations use their existing
`syntaxCategoryTypeValue` payloads. `_ExpressionBlock` uses the new
expression-block type value. The unnamed declaration uses
`NativeDependentDeclarationHook ExpressionBlockDeclarationHook`.

Build the value of the outer simple declaration `datra` through the same
`DependentDeclarationFamily` construction used by `this`. Its named projection
serves ordinary named access, while its complete family retains the unnamed
`begin` descriptor. Do not reconstruct the family from `NamedMapView`, and do
not teach named maps to own declaration modifiers or hooks.

The begin hook receives the prepared raw captures selected by the ordinary
declaration matcher. It accepts the optional `_Block` capture and required
`_Expr` capture, closes their declarations and yielded expression with
`closeExpressionBlock`, and returns `makeExpressionBlockValue`. It must not
evaluate either capture. Native dispatch remains only at
`dependentDeclarationBranchApplication`; the hook does not enter
`EvaluatedFunction`.

Keep bootstrap declaration construction in a small application-layer module.
If sharing the existing family builder requires extraction, extract the
declaration-family construction operation rather than duplicating it or
exporting evaluator internals broadly.

Checkpoint tests construct and open `datra` directly, without parsing or loading
the standard library. They must prove:

- the complete family contains all seven named type declarations and the
  unnamed begin descriptor;
- every named type renders through its `val` name;
- the named projection is not used to discover the unnamed descriptor;
- optional block capture and required expression capture are prepared by the
  ordinary matcher;
- raw captures survive without evaluation;
- one Atlas-map expression remains one capture;
- multiple captures split only at the exact prepared arity; and
- hook, template, schema, and bound changes remain semantically distinct.

#### 3. Replace closure reconstruction and core `Begin` together

Do not preserve the current underscore/`Begin` closure representation as a
temporary bridge. First build the replacement structural closure operations
behind focused tests, then connect them and delete core `Begin` in the same
production cutover.

Refactor dependency collection so a closed expression retains:

```text
ClosedExpression
  { capturedDeclarations
  , bodyExpression
  }
```

The concrete type may be shared directly by `ExpressionBlock` and
`FunctionSource`, or represented by equivalent private structures, but there is
one capture algorithm and one set of invariants:

- capture each ordinary root declaration once;
- retain written qualified paths such as `Std.Int`;
- keep later path segments as ordinary scoped access;
- retain source position, block-wide `let`, recursion, transitive dependencies,
  private dependencies, and contextual depth;
- never generate `_Std`, flattened `Int`, or nested synthetic child scopes; and
- never evaluate a captured implementation while closing.

`ExpressionBlock` stores captured declarations separately from body
declarations. A renderable function source stores structural captures plus its
body expression. At the presentation boundary only, a function source with
captures is projected to the existing closure `with` syntax. That projection may
construct source syntax equivalent to opening a declaration-yielding block, but
it does not render an `ExpressionBlock` value and does not restore the core
`Begin` constructor.

Once the structural closure path is ready, route raw and canonical parsing of
`begin ... yield ...` through the explicitly supplied `datra` family and the
ordinary syntax rewriter. Then delete all core ownership of `begin`:

- `Expression.Begin`;
- `OperatorExpression.BeginValue`;
- `Reserved.BeginWord`;
- canonical/raw parser block rules;
- AST normalization, lowering, traversal, yielded-resource helpers, source
  rendering, and pretty-printing cases;
- syntax-rewriter `Begin` scope branches;
- evaluator `Begin` construction and recursion cases; and
- every closure-generated `Begin`.

Delete the old closure reconstruction at the same boundary:

- `dependencyReference`;
- `prependDependentDeclarationName`;
- prefix-aware `capturedDeclaration`;
- `scopeDefinitions`;
- generated underscore roots;
- synthetic qualified child scopes; and
- any function-only copy of that model.

There is no production fallback from failed declared syntax to core `Begin`.
There is also no implicit resource block: a source file remains one ordinary
expression.

Checkpoint tests use an explicit bootstrap declaration and no standard library.
They cover parser and direct-AST entry, optional empty block capture, declaration
body capture, unresolved yielded syntax, source-position visibility, recursive
and transitive capture, shared qualified prefixes, retained written paths,
`_this`/`_it` depth, function-source closure rendering through `with`, and the
absence of generated underscore aliases.

Primary files to clear are `src/DatraLanguage/AST.hs`,
`src/DatraLanguage/AST/Reserved.hs`,
`src/DatraLanguage/AST/Source.hs`, `src/DatraLanguage/Pretty.hs`,
`app/CanonicalParsing.hs`, `app/Parsing.hs`,
`app/SyntaxRewriting.hs`, `app/Evaluation/Closure.hs`,
`app/Evaluation/Expression.hs`, and `app/Rendering.hs`.

#### 4. Consolidate execution, demand, and value opening

Audit the existing `executeExpressionBlock` and `demandValue` implementations
against one execution rule:

1. create an isolated lexical parent which retains activation, handoff,
   contextual levels, and explicit captured declarations, but not unrelated
   ambient ordinary layers;
2. install captured declarations outside the body's contextual `this`;
3. install body declarations in source order with normal block-wide `let`
   visibility;
4. raw-evaluate the yielded expression exactly once; and
5. return its exact value plus the completed body scope.

Ordinary demand executes at most one `ExpressionBlock`. If a block yields
another block, the inner block remains a value until a later consumer demands
it. No declaration, scope opener, or module loader may call a second private
block executor.

Define one application-layer operation for opening a value:

```text
evaluate operand
  -> demand one block layer
  -> require DependentDeclarationFamily
  -> materialize complete DependentDeclarationBinding values
  -> install one declared import layer
```

Use this operation for ordinary scoped expressions, syntax-rewriter scoped
environments, and each `WithScopes` operand. `WithScopes` remains an AST
construct and keeps separate strict peer layers. `with_body` still resolves to
nothing; Gate 1 does not add a hook, declaration, fallback, or DatraTypes
composition for it.

Remove or rebuild `openDependentDeclarationScope`, which currently converts
opening failures to absence and bypasses one-layer demand. Remove any
named-map fallback or direct family access that produces different behavior
between evaluation and rewriting. `NamedMapView` remains for its independent map
and named-access responsibilities; only declaration authority is excluded.

Checkpoint tests prove scalar and `this` yields, omission of non-yielded locals,
captured visibility without captured membership in `this`, ambient isolation,
lazy block-backed declarations, exactly one demand layer, one shared opening
result for scoped expressions and `WithScopes`, strict ambiguity, preferential
shadowing, syntax/value agreement, and rejection when an inline block yields
`4`.

#### 5. Delete and recreate module loading on the shared boundary

Disconnect and remove the current module preparation and installation functions
before introducing their replacements. Even where the new data appears
superficially similar, do not incrementally adapt the current loader; this is
the explicit deletion/recreation boundary.

Delete the current production ownership in
`Evaluation.Expression`, `Interpreting.Source`,
`DatraTypes.Module`, and `DatraTypes.Module.Source`, including:

- `prepareModuleWithBase`;
- `installPreparedModule`;
- `openPreparedModuleDeclarations`;
- `standardModuleScope`'s boolean opening mode;
- `parsedDefaultModule`;
- the standard-library filename/content bypass;
- resource/yielded-identifier helpers; and
- any module path which opens named members instead of the yielded declaration
  family.

Recreate module preparation from only:

1. an explicitly prepared base scope;
2. one ordinary source expression;
3. one-layer demand requiring an `ExpressionBlock`;
4. the executor's yielded value;
5. the shared value-to-declaration-family operation; and
6. an explicit `ModuleImportMode`.

An unqualified import requires exactly one yielded dependent declaration. A
qualified import accepts an empty, singleton, or plural yielded family and
installs all declarations into the destination scope. Both modes install
complete declarations with their own heads and modifiers. Neither mode derives
a binding from the filename, block body, named-map contents, or completed
execution scope.

The recreated `PreparedModule` stores only module identity needed for
deduplication/diagnostics, explicit import mode, and prepared ordinary
declarations. It owns no scope, namespace value, export map, public layer, or
standard-library privilege. Imports are prepared and installed in request order;
each module sees earlier successful imports, and one module's declarations are
installed atomically.

Checkpoint tests, without bundled libraries, cover unqualified zero/single/plural
cardinality, qualified empty/single/plural families, scalar rejection,
non-yielded-local omission, block-backed singleton materialization, preservation
of heads/modifiers/private captures, ordered imports, atomic failure, and
filename independence.

#### 6. Complete the production cutover and stale-path audit

Connect checkpoints 1–5 in this order:

1. construct the explicit `datra` declaration;
2. parse and rewrite declared `begin` against that value;
3. close the selected raw captures structurally;
4. demand the resulting block only at the shared execution boundary;
5. open only the yielded value through its declaration family; and
6. install only the recreated module result.

Then audit `Expression.hs` first and the rest of the application transitively.
Delete any branch whose only purpose was core `Begin`, resource parsing,
underscore closure reconstruction, module-name inference, declaration recovery
from maps, or hook dispatch outside the selected-branch application boundary.

The gate cannot close while any live code retains these symbols or equivalent
behavior:

```text
Begin
BeginValue
BeginWord
parsedDefaultModule
dependencyReference
prependDependentDeclarationName
scopeDefinitions
```

There must also be no:

- generated underscore closure alias;
- synthetic qualified child scope;
- resource-specific evaluator;
- standard-library filename/content parser branch;
- second execution-block executor;
- module/public namespace wrapper;
- declaration reconstruction from `NamedMapView`;
- renderer spelling for an expression-block instance or internal type-family
  capability;
- native hook field on `EvaluatedFunction`; or
- production dispatch between legacy and replacement semantic paths;
- presentation dispatch outside the single central selector;
- an import of the private legacy presentation module outside that selector; or
- a Gate 1 value admitted by the legacy presentation allowlist.

Gate-wide tests run without the standard library. One construction test must
exercise the entire connected path: an explicitly supplied `datra` family
parses declared `begin`, constructs and executes a closed block, opens its
yielded declaration family through a scoped expression and `WithScopes`, and
imports the same block through both module modes. The test must include a
retained block-backed singleton declaration and qualified closure capture so no
checkpoint is validated only in isolation.

Run focused tests after each checkpoint, then the affected DatraTypes,
interpreter, parser, CLI, and library test suites at gate exit. Search gates are
assertions, not documentation-only checklists.

### Gate 2: standard-library boundary

Supply the initial `datra` declaration explicitly to the standard-library
caller. Parse, rewrite, prepare, and import the current `libs/std.datra` through
the same paths proven by Gate 1. No basename or content check may install
`datra` implicitly.

The narrow simple capture-free `val` rule from Gate 1 is available. General
`val`, captured or non-simple `val`, `val_body`, `_NaturalLiteral`, `public`,
`with_body`, and unrelated native capabilities remain unimplemented unless the
actual execution trace proves one is required before the target boundary.

The integration assertion requires the trace to:

1. open the explicitly supplied `datra` value;
2. construct and execute the outer block;
3. obtain the singleton declaration family containing `Std`;
4. materialize `Std` and execute its retained inner block; and
5. fail on unresolved `let_body`.

Parsing, bootstrap opening, outer block execution, singleton module validation,
and `Std` materialization must already have succeeded. The diagnostic may still
wrap the underlying failure as a missing implicit `begin`; the causal failure
must be `let_body`.

## Completion criteria

- `DependentDeclarationBinding` is the single declaration identity for source,
  evaluated, contextual, imported, and native-hook declarations.
- Declaration implementations are source or evaluated; evaluated
  implementations are interpreted values or typed native hooks.
- A simple capture-free interpreted `val` receives its identifier as canonical
  value presentation without changing its operational capabilities.
- Non-simple and captured `val` remain explicitly unimplemented.
- `_ExpressionBlock` is a normal `val` declaration in `datra`; its value is the
  type of closed expression blocks and renders through
  `ValPresentation "_ExpressionBlock"`.
- Closed `ExpressionBlock` instances remain structural, total computations and
  are not directly renderable.
- Rendering accepts only presentation-owned input: `ValPresentation` or
  `ASTPresentation`. It has no semantic-result cases and no partial invariant
  failures.
- The one central presentation selector prefers explicit ownership, may convert
  only the documented pre-existing forms through a private exact legacy
  allowlist, and otherwise returns typed `PresentationUnavailable`.
- The public `renderCanonicalResult` path is gone. No Gate 1 value, including a
  closed block, native branch, or unnamed block-type capability, can enter the
  legacy presentation fallback.
- Complete declarations remain family entries; only selected descriptor
  branches carry `DependentDeclarationBranchForm`.
- Native hooks are invoked only at selected-branch application and receive raw
  prepared captures.
- Core `Begin` and underscore closure reconstruction no longer exist.
- Qualified closures retain written paths and one ordinary root declaration.
- Block execution returns only the yielded value plus an application-layer
  completed scope; that scope is never an export.
- Scoped expressions, `WithScopes`, syntax rewriting, and modules use one
  one-layer-demand and declaration-family-opening boundary.
- `WithScopes` remains an AST construct; independently, `with_body` remains
  unresolved and points to no implementation.
- `public` has no evaluator meaning.
- Unqualified modules require one yielded declaration; qualified modules install
  every yielded declaration.
- Module identity has no effect on module shape or declarations.
- Module handling has been deleted and recreated rather than adapted around the
  legacy path.
- The explicitly supplied `datra` declaration is the only bootstrap-specific
  input to `std.datra`.
- The verified next standard-library failure is unresolved `let_body`.
