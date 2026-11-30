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
- its implementation;
- definition and module provenance; and
- any public declaration layer produced by materialization.

Part B implements two forms:

1. a source `Expression`;
2. an already evaluated `InterpretedValue`.

Part C adds a typed Haskell hook as the third form after the old runtime
payload path is absent.

An evaluated implementation is a genuine declaration implementation, not a
cache. It is used for exact evaluator-introduced declarations such as function
arguments, generic witnesses, captures, private contextual functions, and
members of opened named maps.

A source declaration always retains its source implementation. Evaluating a
source declaration does not replace it with an evaluated implementation.

A Haskell hook is invoked only after the ordinary declaration machinery has
selected a family branch and prepared and piped its captures. Hook identity is
retained structurally by the declaration. It is never recovered from a
rendered name, AST equality, or syntax-rewriter state.

## Declaration-owned syntax matching

Dependent declarations are the sole source of declared syntax. `SyntaxRule`,
`SyntaxRuleMode`, and `ScopeSyntaxRule` are not part of the replacement design.
They duplicate declaration heads, implementations, family scopes, layer
positions, and import policies in records which can disagree with the
declarations they represent.

The pure declaration layer exposes the alternatives of a declaration head as
branches. A branch retains its owning declaration, branch ordinal, and total
template; its constructor is private, so those fields can only be created
together by declaration branch enumeration. It is not freely constructible
with a copied head, implementation, or contract, and no accessor recovers a
branch by partial ordinal indexing. Capture descriptors are derived from that
total branch value. Evaluation may prepare the branch by evaluating its
capture schemas in the declaration's family scope, but the prepared value
continues to retain the owning scoped declaration and branch identity.

The syntax rewriter enumerates declaration occurrences directly from the
ordinary scope layers. Layer position and import policy belong to that
occurrence in the current scope; the occurrence retains the
`ScopedDependentDeclaration` rather than copying its semantic fields into a
syntax-only wrapper.

Simple identifier and non-simple template heads both derive their matching
behavior from the declaration itself. A simple identifier branch uses the
ordinary identifier-application matcher where declaration-directed extent and
candidate typing are required. A non-simple branch uses literal/interpolated
matching to determine the extent and captures of syntax embedded in an
unresolved application phrase. Neither requires a separately constructible
rule value.

For each such head branch, the rewriter transiently derives:

- an identifier-application or literal/interpolated matcher from the branch
  head;
- capture extents from the branch template;
- expected capture constraints from the prepared capture schemas; and
- candidate precedence from the declaration occurrence's layer and import
  policy.

Matcher plans, literal-pattern parts, capture extents, candidate frames, and
match selections may remain private rewriting data. They never contain an
adapter, implementation, independent domain or codomain, family scope, or
second declaration identity.

### Captures and matched declaration application

Every successful interpolation match retains its captures as raw
`Expression`s. This transport does not vary by capture type. `_Expr`, `_Block`,
`Bool`, and any other capture all remain source AST through matching and
candidate selection.

The declared capture schemas constrain candidate admissibility. Candidate
typing may evaluate a schema or inspect the type of a captured expression, and
structural capture preparation may validate or normalize an AST shape, but it
does not replace the retained capture with its evaluated result. Evaluation
occurs later through the selected declaration application.

A successful non-simple match is lowered to an ordinary application of the
selected declaration branch's callable descriptor. The descriptor lookup is
derived from the branch head and prepared schemas alone. The raw captured
expressions are supplied as the descriptor's ordinary application input; they
are never evaluated, rendered, or substituted into a concrete string lookup
key by the rewriter.

Conceptually:

```text
begin body yield result
  -> match the `begin %_Block? yield %_Expr` declaration branch
  -> look up that branch's ordinary callable descriptor
  -> apply the descriptor to the raw [body, result] expressions
  -> ordinary capture piping and declaration materialization
```

The callable descriptor is the declaration family's existing application
surface, not a syntax adapter, hidden hook name, or new AST constructor. The
same descriptor application is produced for source, evaluated, and hooked
implementations. Materialization prepares and pipes the captures, then
dispatches the retained implementation. A source implementation evaluates its
retained `Expression`; an evaluated implementation returns its retained value;
a hook implementation invokes its typed Haskell function. The rewriter does
not know which case it selected.

A lowering which instead constructs `Lookup (StringTemplate ...)` by inserting
the captured expressions into the lookup key is invalid: evaluating that key
can evaluate the captures before declaration materialization. No render/parse
round trip or selected-capture lookup special case is introduced to repair
such a lowering.

Optional and alternative heads produce ordinary branch alternatives. The
selected branch ordinal and capture expressions remain attached to rewriting
diagnostics, but evaluation derives all semantics from the owning declaration.

Candidate typing also uses declaration preparation rather than a copied syntax
contract. Expected holes come from the branch's evaluated capture schemas. A
candidate result is queried through the callable descriptor's ordinary result
contract in its family scope. The rewriter never infers an adapter/domain/
codomain/mode tuple by inspecting the RHS AST.

This removes the current `ExpressionMode` versus `FunctionMode` distinction.
Expansion shape is determined by ordinary language structure: simple names use
ordinary function application, while dependent templates apply their ordinary
callable descriptors. It is not determined by whether a declaration RHS
happens to look like a function signature.

### Shared scope operations

Rewriting still needs the lexical scope at every AST position, but it does not
maintain a syntax declaration system. `Evaluation.Scope.DependentDeclarations`
owns the shared operations for entering a dependent-declaration scope,
predeclaring lazy `let` declarations, publishing a completed declaration, and
opening a public declaration layer. The operations are named for declarations,
not syntax, and the internal frame constructor is not exported.

There is no host syntax registry, adapter registry, hook-specific matcher,
syntax-only declaration layer, `DependentSyntaxRule`, or syntax callback. A
Haskell-backed declaration participates because it has an ordinary declaration
head in an ordinary layer.

## Scope model

`Scope` contains ordinary dependent declaration layers together with its
non-name state: activation, handoff, and inherited contextual levels. It does
not contain a second exact-value environment, contextual-value registry,
runtime-singleton layer, projected namespace lookup path, or preferred source
presentation.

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
replacement are compared at that boundary using only semantic equality:

```text
interpretedSemanticResult original
  == interpretedSemanticResult replacement
```

Every protected outer declaration layer is checked, not only the nearest one.
A bounded shadowing-consistency reduction may prevent divergent validation,
but there is no cache produced under unrestricted evaluation which must later
be bypassed. An unused declaration does not fail merely because its scope was
constructed.

There is no additional “equal value, different presentation” condition. A
canonical source representation can be treated as genuinely canonical only
after `val` proves the relevant conversion injective. Until `val` exists,
ordinary evaluated values retain no preferred spelling or lexical presentation
owner. `CanonicalResult` is normalized semantic structure used for equality
and rendering; it is not evidence that some source spelling is canonical.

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

The inherited level lists are explicit non-name state on `Scope`, because
contextual depth belongs to nested lexical scope rather than to functions.
Each scope extension prepends its level and constructs the private function
declaration from the resulting list. Both the private and public contextual
declarations are `def`-marked, so user declarations cannot replace the active
contextual names.

Advancing to another interpreter-created contextual scope is not user
shadowing. Contextual declarations occupy a scope-owned declaration-layer slot;
reinstalling the same role atomically replaces that owned layer before normal
lookup. All members of the replacement remain ordinary dependent declarations.
User-authored layers have no owned-layer identity and never use this update
path, so they remain subject to ordinary `def` consistency. The prior values
remain accessible only through the new `_this n` or `_it n` function's retained
level list. Owned-layer identity is local construction state and is cleared
when a layer is imported. There is no function-specific contextual registry or
shadow-check exception in lookup.

### Opening named maps

Opening a named map introduces its named members as regular dependent
declarations in an ordinary declaration layer.

For a finite named map, each named member becomes a singleton declaration. If
the member originated from a retained dependent declaration, the retained
declaration is used so its head, modifiers, family behavior, and public scope
survive. Otherwise the member becomes an evaluated singleton declaration with
a simple name.

Opening consumes the map's declared named-member manifest and installs the
resulting declarations once. A lazy `NamedMapView` may supply that manifest,
but it is not retained as a lookup authority inside the opened scope. There is
no projected-declaration constructor or second name-resolution path.

Consequently, in:

```text
someValue.(a + b)
```

`a` and `b` resolve through the same dependent-declaration path as locally
written declarations. A retained non-simple declaration head participates in
matching directly from the opened declaration layer; no syntax adapter or
projected rule is copied while opening it.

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
- normalized semantic structure for canonical rendering; and
- expression-block specification, subfederation, and totality evidence.

It does not retain a source spelling. Any future preferred spelling belongs to
the injectivity guarantee supplied by `val`, not to expression blocks or
ordinary evaluated values.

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

The initial declaration's head is also its complete syntax authority. The
rewriter derives the `begin` matcher from that head and applies the branch's
ordinary callable descriptor to the retained raw captures. It does not require
an expression adapter for the hook, and it never invokes the hook during
rewriting.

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
- `PresentedSemantics`, `PresentationOwner`, `ValuePresentation`, retained
  canonical references/applications, lexical presentation stripping,
  `interpretedEvaluationSource`, `withEvaluationSource`, and every other
  pre-`val` preferred-spelling path;
- the semantically empty `InModule`/`InModuleValue` AST wrapper and its
  canonical parser/renderer form;
- the `Begin` AST constructor and all traversal, normalization, lowering,
  pretty-printing, closure, evaluation, syntax-scope, and module branches for
  it;
- `BeginValue`, `BeginWord`, `namedBeginBlock`, `yieldedIdentifier`, and
  resource-level implicit-block evaluation;
- `TotalBlockTypeFamily`, `totalBlockDatraType`, `asTotalBlockValue`, and
  other `TotalBlock` compatibility names;
- `SyntaxRule`, `SyntaxRuleMode`, `ScopeSyntaxRule`, `scopeSyntaxRules`,
  `declarationRules`, `declarationRuleBranches`, `ruleContract`, and the
  adapter/domain/codomain copies derived from declaration implementations;
- `identifierApplicationRule` as a standalone rule constructor; identifier
  application matching is derived directly from the owning declaration head;
- `syntaxRuleCaptures`, `mapSyntaxRuleCaptures`, rule-bearing `SyntaxMatch` and
  `DeclarativeMatch` fields, `rewriteRuleImplementation`, and mode-specific
  candidate expansion; matcher results retain only their originating scoped
  declaration branch and raw captures;
- the `RewriteRule` wrapper in its current syntax-owning form; structural
  candidates instead retain their scoped declaration occurrence and branch
  ordinal directly;
- syntax-only scope publication and opening helpers once their callers use the
  shared dependent-declaration scope operations;
- `SyntaxFunctionInsertion`, `SyntaxBegin`, or any hook callback invoked by
  the syntax rewriter, together with `DependentSyntaxRule` or any equivalent
  intermediate declaration semantics;
- `ModuleExport`, named/mixed export federation handling, `resourceBlock`,
  `declarationPublicScope`, and the associated legacy module diagnostics;
- standard-library filename or source-content branches in parsing, rewriting,
  and module preparation; and
- post-rewrite or evaluator-side normalization and render/parse/rewrite
  rematerialization seams.

No compatibility constructor or temporary bridge may leave the old and new
paths active together.

## Demolition strategy

Removal proceeds by semantic seam rather than by keeping compatibility layers
or by deleting every old subsystem in one unbuildable change.

For a small duplicated projection such as `SyntaxRule`, deletion-first is a
useful implementation technique: remove its definitions and exports locally,
use compiler failures and searches to enumerate every consumer, and repair
those consumers against scoped declarations in the same final change. The
completed change contains only the declaration-owned path.

For load-bearing representations such as `RuntimeSingletonPayload`, `Begin`,
and the current module result, repository-wide deletion before a replacement
would remove the ability to compile and test the next seam. These use a hard
replacement gate instead:

1. introduce only the minimal replacement abstraction;
2. migrate every consumer in that seam;
3. delete the old constructors, helpers, and tests immediately; and
4. do not begin the next feature until searches and focused tests show that the
   old path is absent.

The important boundary is not whether an intermediate editor state compiles.
It is that no completed refactor leaves old and new representations able to
interact. In particular, Haskell-backed declarations are not introduced until
the runtime declaration model is gone. The initial hook family is introduced
only as part of replacing block execution, and it is not installed into the
standard-library pipeline until module preparation uses expression blocks.

## Implementation order

### Part A — Declaration-owned rewriting (implemented)

Part A replaced the independent syntax-rule model with views derived directly
from dependent declarations:

1. `DependentDeclarationBranch` now retains its owner, ordinal, and total
   template behind a private constructor. Branch enumeration, matcher
   derivation, capture extraction, callable-descriptor construction, and raw
   capture application are pure declaration operations.
2. Structural candidates retain a `ScopedDependentDeclarationBranch` together
   with the import policy and layer of that occurrence. Matcher plans and match
   results contain no implementation, adapter, copied contract, family scope,
   or second declaration identity.
3. Candidate typing evaluates capture schemas and the ordinary descriptor
   application in the declaration's family scope. Expansion applies that same
   descriptor to the rewritten raw capture expressions.
4. Diagnostics derive the branch ordinal from the retained branch. Candidate
   progression and branch access use total structural values rather than
   impossible `error` cases or partial ordinal lookup.
5. Declaration scope entry, publication, lazy-`let` predeclaration, and opening
   now live in `Evaluation.Scope.DependentDeclarations`. The old syntax-named
   scope module and its exported frame helper are absent.

Part A deleted `SyntaxRule`, `SyntaxRuleMode`, `ScopeSyntaxRule`, `RewriteRule`,
`SyntaxMatch`, their rule constructors and adapters, mode-specific expansion,
and all syntax-rule enumeration paths. No compatibility candidate source
remains.

Its standalone tests construct declaration and unresolved-application ASTs
directly. They verify branch identity and ordering, matcher and raw-capture
derivation, descriptor application, declaration-owned rewriting, declaration
precedence, and unresolved postfix matching without preparing or evaluating a
module. Compilation and source search verify that the removed abstractions and
syntax-named scope paths are absent.

### Part B — Unified declaration scopes and runtime-path removal (implemented)

Part B replaced the parallel lexical binding mechanisms with ordinary scoped
dependent declarations. Haskell-backed declarations remain deliberately
excluded until Part C.

1. `DependentDeclarationImplementation` now distinguishes only retained source
   expressions from evaluator-supplied values. `DependentDeclarationBinding`
   owns the head, modifiers, implementation, definition/module provenance, and
   optional public scope. Every `ScopedDependentDeclaration` closes that same
   binding over its captured and family scopes.
2. Arguments, generic witnesses, prepared captures, module members, opened map
   members, and private contextual functions now use evaluated dependent
   declarations. Source bindings, including `let`, retain source expressions;
   evaluation never rewrites them into caches.
3. Contextual levels are inherited explicitly by `Scope`. Each contextual
   extension installs `_this` or `_it` as an evaluated numerical function and
   installs `def this := _this 0` or `def it := _it 0` as an ordinary source
   declaration. Both declarations are protected. Interpreter-created child
   scopes update a tagged, scope-owned layer rather than shadowing it through
   user lookup; user layers cannot use that replacement path. Valid inherited
   depths, depth zero, user replacement attempts, and the first invalid depth
   are covered by construction-level tests.
4. Declaration-scope construction predeclares `let` visibility without forcing
   implementations. Shadowing validation occurs only when lookup materializes
   a concrete member, compares semantic results only, and checks every outer
   `def` layer. Equal literals are accepted; unequal nested replacements fail.
5. Named-map opening installs evaluated dependent declarations in an ordinary
   imported declaration layer. Namespace values with a retained public layer
   install that layer directly. No projected declaration constructor or
   parallel named-map lookup authority remains in `Scope`.
6. The runtime singleton/contextual/projected variants, layer-origin split,
   eager-`let` rebuild, restricted-reduction cache bypass, and obsolete
   let-specific diagnostic were deleted. The repo-wide alias audit also
   replaced the contextual tuple alias with a real `ContextualLevel` type and
   found no other identity alias in the Part B scope path.
7. The pre-`val` presentation subsystem was deleted rather than folded into
   the unified declarations: evaluated values retain no canonical reference,
   presentation owner, application spelling, or evaluation-source fallback.
   The semantically empty `InModule` AST wrapper was deleted at the same gate.

The standalone Part B suite constructs AST and scope values directly. It
verifies inert unused `let` declarations, selected failure, contextual depth,
ordinary opened-map lookup, equal-value replacement, and validation across
multiple protected layers without depending on standard-library parsing. Source
searches verify that the removed runtime, projected, presentation, and
`InModule` paths are absent. This completed deletion is the prerequisite for
Part C.

### Part C — Expression blocks and Haskell-backed declaration families

Part C introduces native hooks only through the unified declaration
implementation and replaces block-specific AST behavior in the same sequence.

1. **Introduce `ExpressionBlock`.** Add the DatraTypes value and its
   specification, subfederation, totality, yielded-value, and normalized
   semantic operations. Direct DatraTypes tests construct values and test those
   laws without a parser, evaluator resource, or application `Scope`. It does
   not retain a preferred source spelling before `val` exists.
2. **Add the typed hook implementation.** Extend the unified declaration
   implementation with a typed Haskell hook selected only after ordinary branch
   lookup, capture preparation, and piping. Direct tests compare source,
   evaluated, and hooked declarations with the same head: matching and lowering
   are identical, while materialization alone distinguishes implementations.
3. **Build `DatraDependentFamilyHooks`.** Construct the initial `datra` family,
   including the unnamed `begin %_Block? yield %_Expr` declaration and the
   initial private type declarations. Direct tests install the family into an
   explicitly constructed scope, select the begin branch, pipe raw captures,
   invoke the hook, and inspect the resulting `ExpressionBlock` and public
   declaration layer.
4. **Delete block-specific paths.** Migrate block execution to the hooked
   declaration and remove `Begin`, `TotalBlock`, implicit resource blocks, and
   every parser, traversal, normalization, rewriting, closure, rendering,
   evaluation, and module branch dedicated to them. The replacement gate ends
   with compilation and source-search checks that those paths are absent.

### Part D — Canonical modules and the uniform bootstrap pipeline

Part D installs the completed declaration and expression-block model into
module and resource processing.

1. **Replace module preparation.** Accept only one simply named dependent
   argument whose right hand side is an `ExpressionBlock`; retain that block's
   declaration layer as the public module scope. Direct tests pass constructed
   scoped expressions, dependent arguments, blocks, and layers, and reject old
   export maps, mixed federations, and multiple declarations without raw
   parsing.
2. **Make dependency injection uniform.** Parse every resource as one ordinary
   expression and accept its initial dependencies explicitly. The `std.datra`
   caller contributes the ordinary `datra` family exactly as `numbers.datra`
   receives `Std`. Direct parser and scope-builder tests prove that filenames
   and source contents cannot select another pipeline.
3. **Delete legacy module and bootstrap paths.** Remove `ModuleExport`, export
   federation interpretation, `resourceBlock`, implicit blocks, standard-library
   filename or content checks, bootstrap syntax scopes, and render/parse/rewrite
   rematerialization seams.
4. **Verify the first end-to-end boundary.** First use a constructed evaluator
   test to establish unresolved `let_body` as the next missing declaration.
   Then run the resource pipeline once and verify that `std.datra` is parsed as
   an ordinary scoped expression, opens `datra.()`, recognizes the singleton
   `Std` dependent argument, materializes its expression block, and reaches the
   same unresolved `let_body` cause. The current diagnostic may wrap that cause
   as the no-implicit-`begin` error.

Every chunk in Parts B–D has a standalone construction-level test before its
pipeline integration. Each replacement gate migrates all consumers and deletes
the superseded representation immediately; no completed part retains both old
and new semantic paths.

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
