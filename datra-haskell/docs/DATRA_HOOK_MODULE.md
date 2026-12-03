# Datra Hook and Module Cutover: Final Gate

## Goal

Run `libs/std.datra` through the ordinary production path until it stops at the
first intentionally missing native declaration: `let_body`.

The structural value migration, closure collector, evaluate/execute split,
direct `WithExpression` semantics, rewrite-stack scope model, ordinary
DatraHost declaration, and module-preparation boundary have landed. Do not
reimplement them. Remove stale paths that obstruct the production trace, keep
new surface area minimal, and preserve the focused tests that define the new
model.

## Current failure

The standard-library path currently:

1. parses `libs/std.datra`;
2. constructs and ordinarily installs `datraDeclaration`; and
3. rewrites nearly the entire source.

It then stalls while finalizing the inner block's last expression:

```datra
yield this
```

The last observed event is `IdentifierReference "this"`. Generic resolution,
module preparation, block execution, and export enumeration have not started,
so this is currently a rewrite-time demand problem rather than an import
failure.

The temporary tracing used to locate this force has been removed.

`public` is temporarily disabled and the block directly yields `this`.
`Parsing.hs` records the separate bug where a delimiter inside a comment can
terminate the comment early. Do not fix comment parsing in this gate.

## Constraints to preserve

### Values and execution

- `ClosedExpression`, `ExpressionBlock`, `WithExpression`, and
  `FunctionSource` remain structural DatraTypes values.
- Parentheses only group expressions. Core `Begin` and `WithScopes` paths stay
  deleted.
- `eval` evaluates once. Resource execution requires and executes one
  `ExpressionBlock`.
- `executeExpressionBlock` is the only block executor.
- Ordinary evaluation, lookup, application, closure, and rendering return
  block values unchanged.
- Only explicit resource execution, direct `WithExpression` operand
  consumption, and module preparation may execute a block.
- A block exports its yielded value, never its completed scope.

Do not add a demand/materialization helper or another combined
evaluate-and-execute boundary.

### Declarations and local effects

`DependentDeclarationFamily` is the only authority for enumerating complete
declarations. Maps and `NamedMapView` may project family values but may not
reconstruct declarations or create lexical scope.

Constructing contextual `this` must be productive. It may attach family and
named-access capabilities, but it must not enumerate all declarations,
evaluate capture schemas, or execute declaration implementations. Manifest or
ordinal projection belongs to the explicit consumer that requests it.

Only actual finalized children produce local rewrite effects. Capture
definitions never publish names. A finalized child advances later children
when its resulting value structurally carries named arguments; a block child
may publish its dependent declarations. Do not special-case the spellings
`this`, `datra`, or `_Block` to simulate these capabilities.

### Rewrite stack

Preserve block-wide `let` predeclaration, source-order publication,
candidate-local capture continuations, template-local capture names,
finalized-source opening, and wake-up restricted to the nearest declaration
frame.

Do not reintroduce `rewriteScope`, `RewriteLocus`, a generic stack environment,
stored frame owners, synthetic scoped candidates, or post-rewrite
normalization.

`RewriteNodeId` remains private scheduler identity. Removing it would require a
zipper or explicit continuation graph, not a local cleanup.

### Modules and `with`

`Evaluation.Module` owns module preparation and installation. The evaluator
knot does not.

Unqualified import requires exactly one complete declaration with one literal
name, evaluates it through its captured environment, consumes one block result
when present, and opens the resulting declaration family.

Qualified import accepts zero or more complete declarations, including
multi-rule declarations. It evaluates each selected declaration, consumes one
block result when present, and preserves the complete outer binding.

These rules use the existing dependent-declaration abstractions. Do not invent
new singleton, multi-name, syntax-rule, export, or namespace types.

Direct `WithExpression` is deliberately different: it accepts non-singleton
families and multi-rule declarations as strict peer layers. Preserve unused
overlap, disjoint-member, ambiguous-use, and higher-local-precedence behavior.
It consumes at most one explicit block per operand. `with_body` remains
undefined and `with` is not added to DatraHost.

### Host, closure, and presentation

- DatraHost exports only the ordinary complete `datraDeclaration`.
- The declared `begin %_Block? yield %_Expr` hook closes captures and returns
  an `ExpressionBlock` without evaluating them.
- Do not add a privileged `datra` scope or public host installation helpers.
- Closure collection remains root-based, activation-aware, transitive, and
  evaluation-free; qualified paths retain their written root.
- Semantic rendering remains fallible. Diagnostic rendering is not Datra
  source.
- Logical line breaks use the AST source renderer; never replace newline
  characters across rendered text, because literals own their newlines.
- Concrete-string recovery belongs with `toStringValue`, and declaration
  syntax must preserve literal whitespace.

## Remaining work

### Implementation plan

The cutover is implemented in dependency order so that no replacement path can
silently retain the obsolete behavior it replaces:

1. Add stdlib-free productivity regressions for a final `yield this`, named
   arguments reaching later captures and ordinary children, rejected-candidate
   rollback, declaration-family construction, protected shadowing, closure
   collection, and held-candidate wake-up. Poison declarations in these tests
   must fail if an unrelated capture schema, implementation, or family manifest
   is evaluated.
2. Separate finalized syntax, typing evidence, and local rewrite effects.
   `RewriteResult` must not use one speculative value both to type candidates
   and to discover scope effects. A committed child effect records facts such
   as named bindings, declaration publication, or finalized-source opening; it
   does not contain a precomputed replacement `Scope`.
3. Remove `advanceWithNamedArguments`. Only an actual finalized child may
   derive a named-binding effect, only a later child may observe it, and an
   effect produced while trying a candidate remains candidate-local until that
   candidate is accepted. Apply named bindings as ordinary evaluated
   declarations at the single child-effect commit boundary.
4. Make contextual-family construction productive. Retain the declaration
   layer without folding over every member. Named lookup considers only the
   requested name, ordinal projection is constructed only for an ordinal
   request, and complete-family enumeration occurs only through
   `dependentDeclarationsForValue` at an explicit opening boundary.
5. Make ordinary lookup and shadow validation demand-directed. Stop after a
   second same-layer match proves ambiguity, select the winning layer before
   checking protected outer declarations, and validate only protected matches
   for the requested name. Scope construction and existence checks use retained
   structural declaration evidence rather than evaluating implementations.
6. Make closure collection evaluation-free. Dependency resolution uses retained
   declaration identity and structural heads. Only a statically evident ordinal
   selector may be resolved during collection; a dynamic selector stays in the
   closed expression and contributes its own dependencies. Closure collection
   never evaluates contextual `this`, a declaration schema, or an
   implementation.
7. Delete the remaining reconstruction surface and tracing. Replace external
   uses of raw `mapInterpretedForm` with narrow branch-preserving value
   operations, make raw form rewriting private, and remove every temporary
   `Debug.Trace` call.
8. Run focused DatraTypes, parser/rewrite-stack, closure, `WithExpression`,
   module, integration, and CLI gates before the production standard-library
   trace. Broad interpreting failures caused solely by the known stdlib-loading
   failure are expected during the cutover and are reported separately rather
   than treated as regressions.

### 1. Remove the final-`this` demand

Trace the force immediately after finalization of `IdentifierReference
"this"`. Check, in order:

1. whether every finalized child unnecessarily forces `rewriteResultType` to
   discover an empty named-argument effect;
2. whether contextual surface lookup evaluates or validates unrelated
   declarations before reaching `_inner_this`;
3. whether contextual-family construction forces a named or ordinal manifest;
4. whether shadowing validation recursively evaluates the same declaration;
   and
5. whether a held node is rescheduled without a structural state change.

Fix the first obsolete eager path proven by the trace. Do not add a
`this`-specific shortcut. Avoid changing the scheduler or stack algorithm
unless a small stdlib-free reproduction proves the fault is there.

Add the smallest stdlib-free regression containing ordinary declarations and
a final `yield this`. It must detect evaluation of unrelated implementations
or family manifests. The std rewrite must then terminate. Remove all tracing.

### 2. Finish focused coverage

The existing module tests cover singleton opening, qualified outer retention,
plural declarations, and multi-rule declarations. Add the missing boundary
cases:

- zero declarations and non-family rejection;
- qualified empty input;
- retained-source, evaluated, native, and block-backed declarations;
- one block execution at import and none at lookup;
- nested yielded blocks;
- preservation of heads, modifiers, captures, identity, and provenance;
- private non-yielded locals;
- ordered imports and filename independence; and
- atomic failure without partial installation.

Add one stdlib-free integration test that ordinarily installs
`datraDeclaration`, rewrites declared `begin`, executes its closed block, opens
the yielded family, and prepares the same block-backed declaration in both
module modes. Include one qualified closure capture.

Do not repair unrelated broad fixtures while implementation is in flux.

### 3. Run the final gates

Run focused DatraTypes, parser, rewrite-stack, closure, `WithExpression`,
module, integration, and CLI tests. The retained CLI contract is:

- `eval 7` and `eval (7)` agree;
- `build 7` and `build (7)` report the same block-required failure;
- `build begin yield 7` executes once; and
- source execution and canonical-AST execution agree.

Delete final-callers and residue as they become obsolete. The completed tree
must have no evaluator forwarding exports, located/`interpret*` wrappers,
general materialization helpers, duplicate block executors, eager declaration
capability envelopes, module preparation in `Evaluation.Expression`, public
DatraHost scope helpers, loader stdlib bypasses, closure aliases, newline-map
rendering, character-level logical-whitespace rewriting,
map-to-declaration reconstruction, privileged `datra` scope, rewrite-stack
compatibility paths, or `Debug.Trace` instrumentation.

Keep `Rendering.LegacyCanonical` private to `Rendering`. Runtime `StrictImport`
exists only for direct `WithExpression` layers and their ordinary lookup
behavior. Core `Begin`, `WithScopes`, syntax-only strict imports,
`rewriteScope`, and `RewriteLocus` remain absent.

## Acceptance trace

The unchanged production path must:

1. install ordinary `datraDeclaration`;
2. parse and rewrite `libs/std.datra`;
3. resolve generic function types;
4. execute the outer declared block;
5. obtain exactly the complete `Std` declaration;
6. apply unqualified singleton/single-name selection;
7. evaluate `Std` through its captured environment;
8. execute its returned inner block at the module boundary; and
9. stop causally at unresolved `let_body`.

A timeout, parse or rewrite failure, closure failure, cardinality failure,
block-required failure, or another missing identifier has not reached the
target. Do not implement `let_body`, `with_body`, `public`, or unrelated native
hooks to advance the trace.

## Completion

The cutover is complete when the final-`this` rewrite terminates, focused gates
pass without compatibility paths, stale-symbol and tracing searches are clean,
and the production trace stops at unresolved `let_body`.

Then delete this transitional document; the structural code and focused tests
become the source of truth.
