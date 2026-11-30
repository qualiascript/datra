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
rendered name, AST equality, or syntax-rewriter state.

## Declaration-owned syntax matching

Dependent declarations are the sole source of declared syntax. `SyntaxRule`,
`SyntaxRuleMode`, and `ScopeSyntaxRule` are not part of the replacement design.
They duplicate declaration heads, implementations, family scopes, layer
positions, and import policies in records which can disagree with the
declarations they represent.

The pure declaration layer exposes the alternatives of a declaration head as
branches. A branch is identified by its owning declaration and branch ordinal;
it is not freely constructible with a copied head, implementation, or
contract. Accessors derive its template and capture descriptors directly from
the owner. Evaluation may prepare that branch by evaluating its capture
schemas in the declaration's family scope, but the prepared value continues to
retain the owning scoped declaration and branch identity.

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
maintain a syntax declaration system. Entering a declaration scope,
predeclaring lazy `let` declarations, publishing a completed declaration, and
opening a public scope use the same declaration-layer operations as evaluation.
The current `enterSyntaxScope`, `predeclareSyntaxLets`,
`publishSyntaxDeclaration`, and `openSyntaxScope` helpers move behind those
shared scope operations or are deleted.

There is no host syntax registry, adapter registry, hook-specific matcher,
syntax-only declaration layer, `DependentSyntaxRule`, or syntax callback. A
Haskell-backed declaration participates because it has an ordinary declaration
head in an ordinary layer.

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
declaration is used so its head, modifiers, family behavior, and public scope
survive. Otherwise the member becomes an evaluated singleton declaration with
a simple name.

A lazy or name-indexed map may materialize an equivalent declaration on
demand, but the result still enters ordinary dependent-declaration lookup.
There is no projected-declaration constructor or parallel `NamedMapView`
authority inside the opened scope.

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
- the `Begin` AST constructor and all traversal, normalization, lowering,
  pretty-printing, closure, evaluation, syntax-scope, and module branches for
  it;
- `BeginValue`, `BeginWord`, `namedBeginBlock`, `yieldedIdentifier`, and
  resource-level implicit-block evaluation;
- `TotalBlockTypeFamily`, `totalBlockDatraType`, `withEvaluationSource`, and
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

1. **Build the declaration-owned branch operations.** Add the owner-retaining
   declaration branch API together with pure matching and
   callable-descriptor-application lowering over raw captures. These operations
   are tested directly but are not installed as a second active candidate
   source.

   Standalone verification constructs declaration ASTs directly and tests
   branch enumeration, optional and alternative heads, matcher extent, raw
   capture retention, and descriptor-application lowering without parsing
   source text or evaluating a module.

2. **Switch rewriting and delete the syntax projections.** Make the rewriter
   enumerate scoped declarations directly, migrate candidates and diagnostics
   to declaration occurrences and branch ordinals, and remove `SyntaxRule`,
   `SyntaxRuleMode`, `ScopeSyntaxRule`, the current `RewriteRule`, and their
   construction and inspection helpers. Move declaration publication,
   predeclaration, and scope opening behind the shared scope operations. The
   switch and deletion are one replacement, not a compatibility period with
   both candidate sources active.

   Standalone verification constructs scopes and unresolved AST applications
   directly, exercises candidate precedence and strict-import ambiguity, and
   confirms by compilation and source search that none of the removed types or
   helpers remains.

3. **Build the unified declaration representation.** Define source and evaluated
   implementation forms, owner-retaining scoped declarations, and ordinary
   singleton declaration construction. Keep this replacement outside active
   scopes until all runtime-declaration producers are ready. Do not add the
   Haskell-hook case while the runtime declaration model still exists.

   Standalone verification constructs each implementation form and declaration
   layer directly, then tests lookup, protection, precedence, provenance, and
   evaluated-singleton materialization without the parser or resource loader.

4. **Build contextual declarations.** Implement `_this` and `_it` as evaluated
   numerical function declarations and construct `def this := _this 0` and
   `def it := _it 0` as ordinary source declarations against the replacement
   representation. Do not install them beside contextual runtime payloads.

   Standalone verification builds contextual levels as values, invokes the
   private numerical function directly at valid and invalid depths, and checks
   that the public source declaration selects depth zero. It does not parse or
   prepare a module.

5. **Build declarative scope opening.** Implement conversion of named-map
   members into replacement declaration layers, preserving retained source
   declarations when present. Keep it as a directly tested operation until the
   projected namespace path is removed.

   Standalone verification opens constructed finite and lazy named maps into a
   constructed scope and checks that their members resolve as ordinary
   declarations with the expected layer policy, retained head, and provenance.

6. **Build lazy declaration materialization.** Implement predeclaration without
   forcing or caching and perform shadowing consistency when a concrete member
   is materialized. Test it directly without routing active scopes through both
   eager and lazy paths.

   Standalone verification constructs a scope containing a deliberately
   failing or counted `let` implementation, proves that scope construction does
   not touch it, and proves that first materialization performs evaluation and
   shadowing validation.

7. **Switch scopes and delete the runtime declaration model.** In one gate,
   migrate exact bindings, captures, contextual declarations, opened maps, and
   `let` declarations to the prepared replacement operations. Remove every
   runtime-singleton, runtime-layer, projected-declaration, and eager-`let` type
   and helper in the same change. This deletion is a hard prerequisite for
   introducing Haskell-backed declarations.

   Standalone verification compiles the scope, closure, and declaration test
   targets; exercises exact bindings, captures, contextual declarations, and
   opened members through the unified representation; and confirms by source
   search that the runtime and projected constructors are absent.

8. **Introduce `ExpressionBlock`.** Add its DatraTypes value, type family,
   specification, subfederation, totality, and presentation operations.

   Standalone verification constructs `ExpressionBlock` values directly and
   tests their specification, subfederation, totality, canonical presentation,
   and yielded-value behavior entirely within DatraTypes.

9. **Replace block execution with hooked declarations.** Add the typed hook
   implementation case and `DatraDependentFamilyHooks`, verify the unnamed
   `begin %_Block? yield %_Expr` declaration through an explicitly supplied
   scope, migrate block behavior to its `ExpressionBlock` result, and delete
   `Begin`, `TotalBlock`, and every syntax- or evaluator-specific block path in
   the same replacement gate.

   Standalone verification constructs the hook family, branch, raw captures,
   and scope directly; selects and invokes the hook without reading a resource;
   and checks the resulting `ExpressionBlock` and public declaration layer.
   Compilation and source search confirm that `Begin` and `TotalBlock` are
   absent.

10. **Replace module preparation.** Accept only the singleton dependent
   argument with an expression-block right hand side and delete export-map
   interpretation.

    Standalone verification calls module preparation with constructed scoped
    expressions, dependent arguments, expression blocks, and declaration
    layers. It accepts exactly the singleton named argument shape and rejects
    maps, mixed federations, and multiple declarations without invoking the raw
    parser.

11. **Make resource processing uniform.** Parse one ordinary expression, pass
   dependency scopes explicitly, remove all standard-library branches, and add
   the ordinary `datra` family to the explicitly supplied `std.datra` base
   scope.

    Standalone verification separately tests the raw parser on generic scoped
    expressions and tests the initial-scope builder from explicit dependency
    values. Neither test evaluates or prepares a module; filename and source
    content cannot affect the resulting scope.

12. **Verify the first boundary.** Confirm that `std.datra` reaches evaluation
    of the `Std` expression block and fails because `let_body` is unresolved.

    Before the end-to-end check, a standalone evaluator test invokes an already
    constructed `Std` expression block whose first unresolved dependency is
    `let_body` and confirms the underlying failure. The full resource pipeline
    is then run once to prove that parsing, dependency injection, rewriting,
    module preparation, and evaluation reach that same cause.

Each step deletes the superseded path as its consumers migrate. Tests for
surviving behavior move to the unified path; tests specifying removed module,
block, or runtime-singleton representations are deleted rather than preserved
as compatibility requirements.

The declaration-owned rewriting refactor preserves tests for template extent,
optional and alternative branches, capture typing, layer precedence, strict
import ambiguity, and diagnostics. Tests which construct `SyntaxRule` values or
assert `ExpressionMode`/`FunctionMode` are replaced with tests built from real
dependent declarations. The critical new assertion is that two declarations
with the same head but different implementation forms produce the same matcher
and descriptor-application lowering; only materialization distinguishes their
implementations.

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
