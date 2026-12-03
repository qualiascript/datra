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
3. enters syntax rewriting.

It does not reach generic resolution or module preparation. The rewrite stalls
while checking the declared host candidate:

```datra
begin %_Block? yield %_Expr
```

Capture zero is the inner block. Capture one is the final `this` in:

```datra
yield this
```

The cycle is in candidate continuation construction:

1. `stackFinalizeOrdinary` creates a lazy `RewriteResult` for the `_Block`
   capture. Its `rewriteResultNamedBindings` field is derived from speculative
   semantic evaluation of the captured block.
2. `advanceCaptureContinuation` immediately applies that field to construct the
   scope for the `_Expr` capture.
3. Demanding the scope therefore evaluates the entire block merely to discover
   whether it has named arguments.
4. That evaluation reaches the final `this`. Lookup misses the immediate local
   layer, the DatraHost preferential layer, and the outer `datra` layer, then
   reaches the suspended candidate-continuation tail and re-enters the same
   `_Expr` typing computation.

This is a nonproductive scope knot, not an import, contextual-family,
shadow-validation, scheduler, or capture-extent failure. Both captures are
correctly classified as `ProperCaptureExtent`, and no candidate has yet been
selected when the cycle occurs.

The root cause begins before continuation construction. The host declaration
retains its ordinary source head, so its captures reach the matcher as
`ValueString (IdentifierReference "_Block")` and `ValueString
(IdentifierReference "_Expr")`. `expectedHole` evaluates those target
expressions and obtains syntax-category values, but `advanceCandidateFrameWith`
treats any available expected value as a semantic hole. It accepts the raw AST
without calling `captureSyntaxExpression` and later asks `syntaxExpressionType`
to evaluate the captured AST as its actual value.

`prepareStructuralCapture` is reached only when the matcher already carries a
specialized structural `StringExpression`. That is not the ordinary host path.
`specializeStringExpression` is attached to evaluated callable syntax, while
candidate enumeration reads the retained declaration head. Structural capture
must therefore be selected from the evaluated target schema, not inferred only
from the matcher's presentation constructor.

The existing structural APIs overlap but disagree. `prepareStructuralCapture`
normalizes a singleton `_Block` into an `AtlasMap`, while
`captureSyntaxExpression` rejects the same non-map input for `BlockAST`.
`captureSyntaxExpression` also understands syntax-category lists, while the
rewriter-local helper does not. The replacement needs one authoritative
three-way decision: the target is not a syntax contract, the target is a syntax
contract which accepts and normalizes the AST, or the target is a syntax
contract which rejects it. A plain `Maybe Expression` cannot distinguish the
last two failure modes.

`ValueString` is also carrying incompatible phase meanings. In a retained
source declaration, `ValueString (IdentifierReference "_Block")` stores the
unevaluated schema expression. In evaluated `FunctionSyntax`, `ValueString`
stores the string federation produced by `toStringValue`, not the schema which
produced it. `specializeStringExpression` may then replace that constructor
with a structural presentation constructor. Matching and candidate typing
should not depend on a constructor whose payload changes meaning between
source, evaluated presentation, and rewrite phases.

Compile a declaration branch into two separate products instead:

- a literal/capture matcher whose capture positions contain stable slot
  identity and parsing extent only; and
- an ordered capture descriptor list containing every optional source name and
  target schema expression.

Candidate preparation evaluates a descriptor's target exactly when its slot is
reached and retains the resulting contract. Evaluated callable presentation may
continue to use `StringExpression`, but it must not be the transport for source
schema expressions. Rename or remove `ValueString` once its source-schema use is
gone so its remaining semantic-string meaning is unambiguous.

### Related stale paths

The confirmed cycle is one symptom of a wider result/effect conflation:

- `finalizeOrdinary` stores finalized syntax, a lazy speculative semantic
  result, and named-binding discovery in one `RewriteResult`;
- `rewriteResultType :: Maybe InterpretedValue` does not distinguish semantic
  evaluation not requested, evaluation deferred, and evaluation refuted;
- `candidateFrameResults` and `candidateFramePreparedCaptures` are parallel
  maps, and completion replaces only `rewriteResultExpression`. The retained
  type and named bindings may therefore describe the pre-normalized AST rather
  than the prepared capture;
- `CandidateTypingContext` does not instantiate later holes or the candidate
  return. Its input map is consumed only by diagnostics, and the return callback
  ignores the context;
- `captureActual` treats `rewriteResultType` as the proof for both structural
  and semantic captures, while `missingCaptureBlockers` turns a missing value
  into a blocker even after structural acceptance would have been sufficient;
- `candidateFrameContinuation :: Scope` hides whether its layers came from a
  completed child environment or from a pending semantic named-binding
  projection;
- `advanceCaptureContinuation` forces named-binding discovery merely because
  another capture exists. The force is duplicated for terminal and proper
  captures, with different implicit environment sources;
- `heldCandidateEnvironment` reuses that derived scope, while
  `refreshHeldCandidate` reevaluates the complete candidate application without
  identifying which semantic observation was stale;
- `evaluateSpeculatively` collapses every `InterpretingError` to absence, and
  `machineBlocked` indexes only by `Expression`. A permanent mismatch, a
  missing declaration, an expected-schema failure, and a return failure can
  become the same blocker;
- `wakeResolved` probes blockers in the publishing frame's ambient scope rather
  than the held candidate's continuation scope, then clears
  `candidateSearchFrame`. Completed structural captures and proven
  candidate-local effects are recomputed from scratch;
- `ordinaryTraversalFinalizedCaptures` scans accepted capture subtrees into a
  `Map Expression Int`. Structural equality is then used to guess which nodes
  in the expansion were already finalized, so an equal non-capture occurrence
  can consume the reuse count intended for the actual capture;
- `namedBindingsForType` repeats named-effect derivation after selected
  finalization, while ordinary child effects can still force semantic
  evaluation of every non-final child even when only structural publication is
  needed; and
- candidate rejection gathers rejections from every direct child ever
  allocated under the rewrite node. Children from prior candidate attempts are
  not owned by one attempt, so stale nested diagnostics can be attached to a
  later rejection.

Most of these are correctness or productivity risks in the capture lifecycle;
the duplicated named-effect derivation and unowned rejection trees are also
cleanup and ownership gaps. Address them in the same refactor because they
consume the same ambiguous result state.
Removing only the immediate force in `advanceCaptureContinuation` would leave
candidate proof, wake-up, expansion reuse, and ordinary child finalization able
to rematerialize the same capture later.

All diagnostic tracing used to locate the cycle is removed from the working
tree.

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
definitions never publish names. A semantic capture result may expose proven
named arguments to later captures of the same candidate; structural capture
evidence never does. An ordinary finalized child may expose proven named
arguments to later children, and a block child may publish its dependent
declarations. Do not special-case the spellings `this`, `datra`, `_Block`, or
`_Expr` to simulate these capabilities.

### Dependent declarations and dependent arguments

Dependent declarations and dependent arguments share a binding protocol but
not an ownership model. Both have a name computation, a target schema, supplied
values, an `ArgumentSchema`, binding extraction, and one side evaluated with the
other side available as contextual `it`.

The direction differs:

- a dependent argument evaluates its name family with the right-hand target or
  supplied specification as `it`; and
- a dependent declaration evaluates its right-hand implementation with the
  capture tuple selected by the left-hand head as `it`.

Unify the preparation and matching operations which are genuinely symmetric:
schema evaluation, slot construction, supplied-value preparation,
subfederation checking, and named-binding extraction. Use the existing
`ArgumentSchema` algebra rather than adding a second declaration-only overload
model. Make the `it` direction explicit through two named entry points over one
contextual-evaluation primitive; do not encode it as a Boolean or infer it from
AST shape.

Keep these surfaces separate:

- `DependentArgument` and `DependentDeclaration` AST ownership;
- declaration alternatives, modifiers, implementation, captured/family
  scopes, descriptor lookup, publication, and provenance;
- argument optionality, defaults, given values, identifier-family value
  semantics, and ordinary function-call preparation; and
- declaration contextual `this` versus the dependent computation's contextual
  `it`.

In particular, do not replace either construct with a generic dependent-pair
AST or make declarations into argument values. The safe convergence is a
shared prepared-slot and matching protocol, with direction and ownership kept
at the caller.

### Rewrite stack

Preserve block-wide `let` predeclaration, source-order publication,
candidate-local visibility between captures, template-local capture names,
finalized-source opening, and wake-up restricted to the nearest declaration
frame.

Candidate continuation state contains only completed structural judgments and
proven candidate-local effects. It must not store a `Scope` whose spine or tail
depends on evaluating an unfinished capture. Lookup must never force a pending
capture effect by traversing a scope.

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

### 1. Characterize every observation boundary

Add the failing stdlib-free host case before changing representations. It
installs `datraDeclaration` and rewrites a declared `begin` whose block contains
ordinary declarations and ends in `yield this`. A poison evaluator must fail if
the rewriter asks for the semantic value of either `_Block` or `_Expr`; target
schema expressions may still be evaluated once to obtain their contracts. The
rewrite must select the host declaration and construct an `ExpressionBlock`.

Add focused cases for:

- valid and invalid raw source captures targeting each syntax category;
- singleton, sequence, empty, and `SyntaxBoundary` `_Block` normalization;
- optional and list-valued syntax-category targets;
- a semantic target which genuinely requires actual-value evaluation;
- a permanent semantic failure which must refute rather than wait;
- a missing declaration which may be satisfied by later publication;
- equal ASTs appearing once as a finalized capture and once as an unrelated
  expansion node; and
- two structurally equal captures whose finalized identities remain distinct.

Keep the current stack cases as hard regressions: actual-capture child effects,
semantic named arguments reaching later captures and ordinary children,
template-name isolation, absent optional captures, rejected-candidate rollback,
held scoped sources, nested publication isolation, final-child non-demand,
block-wide `let`, source-order publication, and function-body scope.

### 2. Remove source schemas from `StringExpression`

Change declaration-branch compilation to retain an ordered source capture
descriptor for every interpolation. A descriptor contains its stable slot,
optional literal name, and target schema expression. The literal matcher refers
to the slot; it does not store the target as `ValueString Expression`.

Keep parsing extent separate from capture contract. Before its schema is
evaluated, an interpolated source capture may parse a candidate expression but
cannot claim that the expression is a block, declaration, identifier, or
semantic value.

Evaluated `FunctionSyntax` remains presentation attached to a callable and may
retain semantic string federations. It is not read back to recover a source
schema. Once the source use is removed, rename the remaining `ValueString`
constructor to describe semantic string presentation, or delete it if ordinary
string interpolation already covers its remaining consumers.

Tests for `declarationBranchMatcherPlan` and `declarationBranchCaptures` must
assert slot/descriptor alignment rather than the old
`ValueString (ref target)` encoding.

### 3. Establish one schema-driven capture contract

Resolve one descriptor when its candidate cursor reaches that slot. The result
is one of:

- a resolved syntax contract;
- a resolved semantic contract;
- a publication-resolvable deferred schema; or
- a refuted schema evaluation.

DatraTypes owns the authoritative syntax-contract decision. It distinguishes
"not a syntax category" from "syntax category rejected this AST" and returns
the normalized AST on success. Move singleton block normalization and syntax
list handling behind that operation. `prepareStructuralCapture` becomes a thin
adapter or is deleted; it must not duplicate category rules.

A resolved syntax contract produces structural evidence without evaluating the
captured expression. A resolved semantic contract evaluates the captured
expression and applies `decideValueSubfederation`. Rejection by a syntax
contract is final and never falls back to semantic evaluation.

Split or rename `syntaxExpressionType`. Production callers must say whether
they are resolving a target schema, evaluating a semantic capture, evaluating a
candidate return, or opening a finalized scoped source. One callback named as
if it merely computes a type must not perform all four operations.

### 4. Replace parallel frame maps with completed captures

Represent each accepted slot as one completed-capture record containing:

- slot and extent identity;
- original source AST;
- prepared AST;
- resolved contract;
- structural or semantic evidence; and
- any proven candidate-local semantic effect.

The frame cursor is derived from the ordered completed prefix. Remove the
parallel result, prepared-expression, typing-input, and expected-hole maps.
Candidate diagnostics project expected, actual, and prior inputs from completed
captures rather than maintaining a second `CandidateTypingContext`.

Do not update only the expression field of a general `RewriteResult` after
normalization. Evidence and effects belong to the completed prepared capture
which produced them. `RewriteResult` returns to its ordinary purpose: finalized
syntax, selected-candidate provenance, and an explicit semantic observation
state when one was actually requested.

The semantic observation state distinguishes at least not requested, proven,
deferred with a dependency, and refuted with an error. `Maybe` is not sufficient
for this boundary.

### 5. Make candidate continuation an opaque completed checkpoint

Replace the raw frame `Scope` with an opaque candidate-continuation state. Its
scope projection is constructed only by these transitions:

1. initialize from the candidate's stable node environment;
2. after a proper capture child fully finalizes, adopt that child's completed
   environment so its structural declaration publication and scoped-source
   effects remain visible to later captures; and
3. after a semantic capture is proven, append its named bindings for later
   captures.

Terminal and proper captures call the same completion transition. The only
difference is whether a finalized child environment is available. Applying
semantic bindings happens after adopting the completed child environment.

The continuation may retain a completed `Scope` checkpoint, but no checkpoint
may depend on an unrequested, deferred, or refuted semantic observation. Its
constructor and transitions remain private to the stack. Rejection drops the
whole candidate continuation; acceptance does not publish it to the surrounding
ordinary traversal.

Delete `candidateFrameContinuation`, `advanceCaptureContinuation`, and direct
scope construction from `RewriteResult` fields after the opaque transition is
in place.

### 6. Make held candidates retry exact dependencies

Replace expression-only blockers with blockers which identify candidate slot,
observation role, and the publication-resolvable dependency. Classify a
semantic error as deferred only when the evaluator can identify such a
dependency; other failures refute immediately.

Publication marks matching observations stale. Retry them inside the held
candidate's completed continuation, not in the publisher's ambient scope.
Retain completed structural captures, successful semantic captures, and proven
effects. Recompute the candidate return only when its own observation was
deferred.

Do not clear the whole candidate frame on wake-up. A restart from slot zero is
reserved for a structural change which invalidates the candidate match itself,
not ordinary declaration publication.

Track child rejection trees by candidate attempt. Rejecting one candidate
discards its continuation, child ownership, and nested diagnostics together;
later candidates cannot inherit them.

### 7. Preserve finalized-capture provenance through expansion

`PreparedExpansion` must retain where each prepared capture was inserted. Feed
that internal provenance into ordinary traversal so the exact occurrence can
reuse its finalized result. Do not recover capture identity with
`Map Expression Int`, expression closure scans, rendered text, or another
post-rewrite normalization pass.

The provenance is scheduler-internal and does not become a public AST node.
`RewriteNodeId` remains private machine identity. The implementation may use an
internal traversal plan or exact child paths, but it must identify occurrences
rather than values: two equal ASTs can have different rewrite histories.

Delete `ordinaryTraversalFinalizedCaptures` and `expressionClosure` after exact
reuse is connected.

### 8. Separate ordinary child effects from semantic observations

Keep `FinalizedChildEffect` as the single ordinary commit boundary for named
bindings, declaration publication, and finalized-source opening. Construct the
structural publication/opening parts without semantic evaluation.

If a later ordinary child can observe named arguments, explicitly request one
semantic observation of the finalized child at this boundary. Derive bindings
from the proven value with one shared operation. A final child requests no such
observation. Failure to obtain an optional ordinary named effect remains
distinct from candidate type refutation.

Remove `rewriteResultNamedBindings` and `namedBindingsForType`. Candidate-local
continuation and committed ordinary-child continuation consume the same pure
`namedBindingsFromValue` operation, but retain their different lifetime and
failure policies.

Preserve effect order: completed child environment, semantic named bindings,
scoped-source opening, declaration publication, then nearest-frame wake-up.

### 9. Share the dependent binding protocol safely

Use the source capture descriptors from step 2 as the declaration-side input to
the same slot preparation algebra used by dependent parameters. Consolidate the
current repeated paths around `evaluatedDeclarationCapture`, `captureSlot`,
`dependentDeclarationBindings`, `compileDependentParameter`,
`prepareArguments`, and `matchArguments`.

The shared layer owns:

- evaluated target schema and positional bound;
- optional resolved name;
- `ArgumentSchema` slot construction;
- supplied-value preparation and matching; and
- named-binding extraction.

Expose two direction-specific contextual operations:

- evaluate a dependent name with the target/supplied value as `it`; and
- evaluate a declaration implementation with prepared capture values as `it`.

Both operations use the existing contextual continuation machinery, but their
activation, handoff, and captured scope remain explicit inputs. Preserve the
declaration split between ordinary captured scope and family captured scope.

Do not merge `EvaluatedDependentArgumentType` with evaluated declarations.
Do not move declaration modifiers, alternatives, implementation, publication,
or provenance into `ArgumentSchema`. Do not move argument defaults, given
values, or identifier-family semantics into declaration bindings.

Add paired tests proving that both constructs compile equivalent simple named
slots and extract the same bindings, plus direction tests proving that a
dependent argument's left-hand name sees the right-hand value as `it` while a
declaration's right-hand implementation sees the left-hand capture tuple as
`it`. The opposite side must not become visible accidentally.

### 10. Delete residue and run the gates

Delete obsolete constructors, adapters, callbacks, and fields in the same
cutover: source-schema `ValueString`, duplicate syntax capture classification,
parallel candidate maps, `CandidateTypingContext` if no real dependent
instantiation remains, expression-only blocker probing, raw candidate
continuation scopes, equality-based finalized-capture reuse, and lazy named
bindings on `RewriteResult`.

Run focused DatraTypes syntax-capture and dependent-argument tests, then the
complete parser/rewrite-stack group. Run closure, `WithExpression`, module,
integration, and CLI gates only after the stack suite is clean. The retained CLI
contract is:

- `eval 7` and `eval (7)` agree;
- `build 7` and `build (7)` report the same block-required failure;
- `build begin yield 7` executes once; and
- source execution and canonical-AST execution agree.

Finally run the unchanged standard-library production path. It must leave
syntax rewriting, resolve generic function types, and enter module preparation.
Continue diagnosis at the first new causal failure only; do not preemptively
change module or execution code based on the current rewrite-time cycle.

Broad interpreting tests are expected to keep failing while the standard
library cannot load. Treat failures that have the same stdlib-loading cause as
known, but treat parser, rewrite-stack, syntax-capture, or stack-environment
regressions as failures of this refactor.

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
