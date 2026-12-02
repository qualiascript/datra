# Datra Hook and Module Cutover: Remaining Work

## Objective

Finish the declaration-driven block and module cutover, then run
`libs/std.datra` far enough that its first causal missing declaration is
`let_body`.

The structural values, resource entry points, direct `WithExpression`
semantics, and rewrite-stack environment model have landed. This document now
describes only the remaining work:

1. replace closure collection from the roots;
2. remove ambiguous evaluator and renderer compatibility surfaces;
3. finish retained-source module preparation behind the existing minimal
   module boundary;
4. integrate the explicit `datra` declaration without privileged scope logic;
5. run the focused non-stdlib gate; and
6. trace the real standard library to unresolved `let_body`.

Delete stale paths while making each change. Do not preserve forwarding
wrappers or parallel implementations for hypothetical callers.

## Current checkpoint

Treat the following as fixed constraints, not work to reimplement:

- `ClosedExpression`, `ExpressionBlock`, `WithExpression`, and
  `FunctionSource` are structural DatraTypes values with private constructors.
- Core `Begin` and `WithScopes` AST/value paths are gone.
- Raw source is one ordinary expression. Parentheses only group expressions.
- `eval` evaluates once. `build` and canonical-AST `interpret` require and
  execute one `ExpressionBlock`.
- `executeExpressionBlock` is the single block executor.
- Ordinary declaration and expression evaluation leave an `ExpressionBlock`
  as a value.
- Direct `WithExpression` evaluation explicitly consumes one block per operand
  when present, opens declaration families as strict peer layers, and retains
  the existing runtime overlap behavior.
- The rewrite stack owns structural scope transitions. Candidate captures have
  local continuation scopes, finalized actual children produce local effects,
  and scoped bodies wait for finalized sources.
- Syntax-only strict-import scheduling and the generic rewrite-scope machinery
  are gone.
- Module preparation already has the minimal `PreparedModule` record and the
  intended cardinality tests, but retained-source evaluation and code ownership
  still need completion.

`RewriteNodeId` is intentionally retained as private scheduler identity.
Waiting parents, pending siblings, and blocked candidates need stable handles
after their original call stack unwinds. Removing node IDs would require a
zipper or explicit continuation graph and is outside this cutover.

## Invariants

### Structural values

`ClosedExpression` contains only captured declarations and a body expression.
`ExpressionBlock` contains captured declarations, body declarations, and a
yielded expression. Neither may retain a `Scope`, evaluator callback, cache,
module identity, or rendered source. An `ExpressionBlock` has no value
presentation; `_ExpressionBlock` renders only through its ordinary `val`
declaration.

`WithExpression` remains opaque structural DatraTypes data:

```text
WithExpression
  { withExpressionOperands :: [Expression]
  , withExpressionBody :: Expression
  }
```

It is not an AST form, interpreted-value form, DatraHost hook, presentation, or
source-level capability. `with_body` remains undefined. The application layer
may continue to evaluate explicitly constructed `WithExpression` values for
internal tests and future integration, but this gate must not add a source
declaration for it.

`FunctionSource` remains a compositional retained-source algebra. Separate
closed leaves must not be flattened into one capture list. Its AST presentation
may construct ordinary unresolved `with` and declared `begin` applications;
that presentation is not a second AST or a block renderer.

### Declarations and execution

There is one dependent-declaration system:

- `DependentDeclaration` is the structural source shape;
- `DependentDeclarationBinding` and `ScopedDependentDeclaration` carry runtime
  identity and captured scope; and
- `DependentDeclarationFamily` is the only capability for enumerating complete
  declarations exported by a value.

Do not reconstruct declarations from maps or `NamedMapView`. `NamedMapView`
still has live named-access, map-composition, generic-projection, and family
presentation consumers, but it is not declaration authority and never creates
lexical scope.

Only these boundaries may execute an `ExpressionBlock`:

1. explicit resource execution;
2. direct `WithExpression` operand consumption; and
3. module import preparation.

No general materialization or demand helper may execute blocks. Ordinary
function application, declaration lookup, scoped opening, renderer selection,
and closure helpers return block values unchanged. A block exports only its
yielded value, never its completed scope.

### Import modes

Module import behavior uses the existing dependent-declaration abstractions;
"one name" and "several names" are properties of complete declarations, not
new module or syntax-rule types.

Unqualified module import:

1. requires exactly one complete yielded declaration;
2. requires that declaration to define exactly one name;
3. evaluates that declaration through its captured environment;
4. explicitly executes one block if that evaluation returns a block;
5. requires a declaration family on the resulting value; and
6. installs that inner family's complete declarations unqualified.

Qualified module import:

1. accepts zero, one, or many complete yielded declarations;
2. accepts declarations defining several syntax rules or names;
3. evaluates every complete declaration through its captured environment;
4. explicitly executes one block result when present; and
5. retains each complete outer declaration around its prepared value.

If an executed block yields another block, unqualified import rejects the
second block as non-openable; qualified import retains it as the outer
declaration's value.

Direct `WithExpression` evaluation is unqualified but imposes no singleton or
single-name restriction. Every operand family is one strict peer layer. An
unused overlap is valid, using an equally applicable overlap reports
`AmbiguousStrictImport`, and a higher local declaration wins.

### Explicit `datra`

DatraHost supplies one ordinary complete `datraDeclaration`. That declaration
evaluates to the family containing the syntax category declarations and the
native declared `begin` hook.

Callers introduce it through the same ordinary declaration-extension operation
used for other supplied declarations. Do not add `explicitDatraScope`, a
`datra` scope kind, a filename-derived namespace, or name-aware behavior in
generic scope code. DatraHost should not publicly expose installation helpers,
raw declaration lists, or a prebuilt privileged scope.

The declared hook is:

```text
`begin %_Block? yield %_Expr`
```

It receives already rewritten AST captures, closes the declarations and yielded
expression with the shared closure collector, and returns an `ExpressionBlock`
value. It never evaluates its captures. `_Block` accepts an absent block, one
declaration, or an exact declaration sequence. Capture splitting continues to
use the ordinary prepared-arity rules; do not add `begin`-specific parser or
matcher behavior. Native dispatch occurs only after this declaration branch is
selected.

### Rewrite-stack boundary

The current structural stack model is complete for this cutover. Preserve:

- block-wide `let` predeclaration for map sequences and function bodies;
- source-order declaration publication;
- complete `FunctionBody` declarations as indivisible structural children;
- candidate-local capture continuations;
- actual-child effects rather than capture-definition effects;
- template names remaining template-local;
- named-argument views advancing downstream structural children;
- authoritative finalized scoped-source opening; and
- publication wake-up restricted to the nearest structural declaration frame.

Do not reintroduce `rewriteScope`, `RewriteLocus`, a generic stack environment,
stored frame-owner fields, synthetic scoped candidates, or a post-rewrite
normalization pass.

## Remaining implementation order

### 1. Replace closure collection from the roots

This is the next primary change. Replace the current name/expression-keyed
collector rather than adapting its placement flags.

The new collector receives a lexical resolver and a structural boundary and
returns the same body shape plus an ordered list of captured root declarations.
It must:

- retain written references such as `Std.Int` in the closed body;
- capture the root `Std` declaration once for both `Std.Int` and `Std.Bool`;
- emit each captured root's complete head, modifiers, and closed
  implementation;
- resolve that implementation through the root binding's own captured scope and
  provenance rather than the closing site's ambient scope;
- close captured implementations transitively without evaluating them;
- honor source position, block-wide `let`, private dependencies, recursion,
  mutual recursion, and contextual `_this`/`_it` depth;
- deduplicate by collector-private scoped declaration identity, not rendered
  name or source expression;
- keep block locals out of captures; and
- keep captures outside the block body's contextual `this`.

Only the actual recursive self edge may be rewritten to contextual `this` and
wrapped in `Fun`. Ordinary qualified paths remain written as written. The
collector must not prefix names, generate aliases, flatten qualified members,
recover declarations from maps, or create synthetic child scopes.

Use one collection engine for `ClosedExpression` and `ExpressionBlock`, with
separate result constructors. Do not add a sum type merely to share traversal.

Delete obsolete closure state as its last consumer disappears:

- `closureSelfReferencedInDefinition` and the `inDefinition` traversal flag;
- the ignored `selfIncludesDependencies` argument and its caller plumbing;
- `contextualLevelIncludesDependencies` if the audit confirms it has no
  remaining non-closure meaning; and
- `BindingDependency String Expression` as declaration identity.

Keep identity private to closure evaluation. Do not revive public
`DependencyAddress` or expose scope internals through DatraTypes.

Add focused tests before removing the old collector. Cover capture-free and
captured functions, composed function-source presentation, retained qualified
paths, one capture for a shared root, identical declarations in distinct
scopes, source order, block-wide `let`, private/transitive dependencies,
recursion, mutual recursion, and contextual depth. Assert that no generated
alias, prefixed member, or synthetic scope appears.

### 2. Shrink evaluator and renderer surfaces

After closure callers use the new collector, make evaluation versus execution
explicit throughout production and tests.

Keep the named application boundaries:

```text
evaluateExpressionInScope
executeExpressionInScope
executeExpressionBlock
evaluateWithExpression
```

Migrate callers away from ambiguous production wrappers such as
`interpretClosedExpression`, `interpretClosedWithDeclarations`,
`interpretLocatedExpression`, `interpretExpressionReason`, and
`interpretWithModules`. Repeated closed-expression setup belongs in test
support, not the evaluator API. Delete wrappers once their callers are explicit;
do not replace them with differently named aliases over the same operation.

Keep one typed successful-value rendering path:

```text
InterpretedValue
  -> select ValuePresentation or private legacy presentation
  -> render selected presentation
  -> Either PresentationFailure String
```

Make `renderSelectedPresentation` private. Remove
`renderInterpretedValueAsNewlineMap`, its test-only consumers, and legacy
newline-specific storage. Keep a clearly diagnostic-only string adapter only
where diagnostics cannot yet consume the typed rendering result. Migrate
evaluator call sites which currently use that adapter for semantic conversion
to the typed presentation result or to the narrower semantic operation they
actually require; diagnostic fallback text must not become a Datra value.
The private legacy selector remains an allowlist for pre-cutover values only; it
must not acquire a case for `ExpressionBlock` or another value introduced by
this cutover.

Audit `mapInterpretedForm` after renderer cleanup. If only branch-preserving
DatraTypes consumers remain, replace its public general-purpose surface with the
narrow operation those consumers need. Do not change semantic branches merely
to reduce exports.

The resource parser and CLI split are already implemented. Add or retain only
focused contract tests:

- `eval 7` and `eval (7)` agree;
- `build 7` and `build (7)` report the same block-required failure;
- `build begin yield 7` executes once; and
- source execution and canonical-AST execution agree.

Test helpers must choose evaluation or execution explicitly. Do not wrap input
in parentheses or synthesize a core `begin` to select behavior.

### 3. Finish module preparation in a focused module

Move `prepareModule`, prepared-module installation, and their private helpers
out of `Evaluation.Expression` into one focused application-layer module. This
is relocation of existing ownership, not a new module abstraction.

Complete retained-source preparation there:

- evaluate source and evaluated implementations through the existing complete
  declaration machinery;
- keep ordinary declaration lookup unchanged;
- perform the explicit one-block consumption only inside module preparation;
- enforce unqualified cardinality before opening the prepared value;
- preserve complete outer declarations in qualified mode; and
- install a module atomically only after every selected declaration succeeds.

Keep `dependentDeclarationsForValue` as the one family-extraction boundary. It
accepts an already evaluated value and fails when that value has no declaration
family. Callers own evaluation and any explicit block consumption before using
it. Delete the unused `openExpressionDeclarations` evaluate-and-open wrapper;
do not introduce another combined boundary in the module code.

Delete duplicate preparation, export-scope reconstruction, namespace-shaped
module values, standard-library content bypasses, and installation paths as
their callers migrate. The prepared record remains only:

```text
PreparedModule
  { identity
  , importMode
  , declarations :: [DependentDeclarationBinding]
  }
```

Fix module loading at the same boundary:

- pass caller-selected standard-library visibility into module parsing instead
  of hardcoding `NoStandardLibrary`;
- prepare each requested module against the explicit base plus earlier
  requested modules;
- preserve request order for both rewriting and installation; and
- use module identity only for input location, deduplication, order, and
  diagnostics.

Reduce DatraHost's public application surface to `datraDeclaration`. Tests that
currently inspect `datraValue` or `datraDeclarations` should instead inspect the
ordinary binding through the same family/declaration operations used by
production.

Focused module tests must cover:

- unqualified zero, plural, and multi-name rejection;
- unqualified singleton evaluation and inner-family opening;
- qualified empty, singleton, plural, and multi-name retention;
- retained-source, already evaluated, native, and block-backed declarations;
- one block execution at the import boundary and no execution at lookup;
- nested yielded blocks;
- preservation of heads, modifiers, captures, identity, and provenance;
- non-family rejection where opening is required;
- non-yielded locals remaining private;
- ordered imports and filename independence; and
- atomic failure without partial installation.

Retain the direct `WithExpression` tests for unused overlap, disjoint members,
ambiguous use, higher-local precedence, non-singleton families, multi-name
declarations, explicit block operands, and nested block rejection. Do not move
those semantics into module preparation or source syntax.

### 4. Integrate and delete stale paths

Add one non-stdlib integration test which:

1. constructs the ordinary `datraDeclaration` binding;
2. installs it through ordinary declaration extension;
3. parses and rewrites declared `begin`;
4. constructs and executes a closed `ExpressionBlock`;
5. opens the yielded family through a scoped expression; and
6. prepares the same block-backed declaration in both module modes.

Assert that unqualified import opens the evaluated singleton's inner family and
qualified import retains the complete evaluated outer declaration. Include a
qualified closure capture so module preparation exercises the new collector.

At each checkpoint, audit `Evaluation/Expression.hs` first and then transitive
consumers. Remove stale exports, imports, diagnostics, fixtures, and helpers in
the same change that removes their final caller. In particular, the completed
tree must have no:

- ambiguous `interpret*` evaluation wrappers;
- general demand/materialization helper;
- duplicate block executor;
- public DatraHost installation or scope helper;
- public raw DatraHost declaration list/value;
- module preparation inside the evaluator knot;
- loader hardcoding `NoStandardLibrary`;
- generated closure aliases or name/expression-only dependency identity;
- renderer newline-map compatibility path;
- map-to-declaration reconstruction;
- privileged `datra` scope; or
- reintroduced rewrite-stack compatibility path.

Search gates must also prove that `Rendering.LegacyCanonical` is imported only
by `Rendering`, runtime `StrictImport` is used only by direct
`WithExpression`, and core `Begin`, `WithScopes`, syntax-only strict imports,
and old rewrite-scope symbols remain absent.

Run focused DatraTypes, parser, interpreter, CLI, closure, and module tests after
each checkpoint. Broad bundled fixtures may remain out of date while the
cutover is in flux; do not restore compatibility code merely to make old
`Std.(yield ...)` envelopes or namespace-shaped expectations pass.

## Standard-library gate

Only after the focused gate passes, load `libs/std.datra` through the same
production path:

1. construct and ordinarily install `datraDeclaration`;
2. parse and rewrite `std.datra` with that explicit binding;
3. execute the outer declared block;
4. verify that its yielded family contains exactly the complete `Std`
   declaration;
5. apply unqualified singleton/single-name selection;
6. evaluate `Std` through its retained captured environment;
7. execute the returned inner block at the module boundary; and
8. stop because `let_body` is unresolved.

The causal missing declaration must be `let_body`. Failure in parsing, explicit
host installation, declared `begin`, closure capture, module cardinality, or
block-backed import preparation has not reached the target.

Do not implement `with_body`, add `with` to DatraHost, or fill unrelated native
capabilities to move the trace forward. `public` remains declaration metadata
without evaluator meaning.

## Completion condition

The cutover is complete when the focused gates pass, the stale-path searches
are clean, and the standard-library trace reaches unresolved `let_body` through
the ordinary module path. At that point delete this transitional document; the
code and focused tests become the source of truth.
