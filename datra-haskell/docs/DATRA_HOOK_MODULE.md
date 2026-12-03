# Rewrite Scheduler and Semantic Boundary Refactor

## Goal

Make syntax rewriting, dependent binding, and value presentation enforce their
semantic boundaries in their types instead of recovering them through
speculative evaluation, structural equality, rendered strings, or whole-frame
restarts.

The production acceptance path remains `libs/std.datra`: it must eventually
reach module preparation and stop causally at the intentionally unresolved
`let_body` declaration. The current recursive `List` declaration is only a
diagnostic boundary. This refactor must not encode its observed repetition as a
special case or add a test whose contract is that standard-library loading
fails.

## Target invariants

### Syntax and semantic observation are separate

- Finalizing syntax does not evaluate it.
- Semantic observation happens only for a named consumer and has an explicit
  result: not requested, proven, deferred on a resolvable dependency, or
  permanently refuted.
- Only a missing declaration that publication can satisfy is deferrable.
  Type mismatch, unsupported evaluation, cycles, and structural contract
  rejection are not scheduler blockers.
- A structural capture is validated and normalized from the evaluated target
  type's canonical form. No capture mode depends on a source identifier such as
  `_Expr` or `_Block`.
- Normalizing a captured AST cannot leave type evidence or named bindings that
  describe the pre-normalized AST.

### Candidate state is monotonic and attempt-owned

- A capture slot advances only after its contract and evidence are proven.
- Completed slots form an ordered prefix; the next slot is derived from that
  prefix rather than stored independently.
- Candidate retry preserves completed slots and retries only the deferred
  observation in the continuation for which it was evaluated.
- A candidate attempt owns its children, dependencies, and rejection tree.
  Rejecting or abandoning the attempt discards those together.
- Descriptor/slot alignment is validated once when a declaration branch is
  compiled. Enumeration cannot silently drop a malformed branch.

### Scope changes are explicit effects

- A candidate continuation has a stable base plus replayable, candidate-local
  deltas. It is not an arbitrary `Scope` snapshot.
- A completed proper-capture child may advance the continuation to its
  finalized child checkpoint.
- A proven semantic capture may add named bindings. A structural capture never
  does.
- Ordinary child effects are requested independently: semantic named bindings,
  scoped-source opening, and declaration publication are distinct operations.
- Candidate-local effects become ordinary effects only after candidate
  acceptance.
- Publication stays in the nearest declaration frame and retains the existing
  block-wide `let`, source-order, and forward-wake semantics.

### Identity is not expression equality

- Scheduler dependencies identify candidate attempt, capture occurrence,
  observation role, and missing declaration.
- Prepared capture reuse identifies the exact inserted occurrence in the
  expansion.
- Equal ASTs in different roles, attempts, or positions share neither wake-up
  state nor finalized results accidentally.
- Candidate provenance and source provenance remain available after
  normalization and expansion.

### Dependent slots share one semantic protocol

- Dependent arguments and dependent declaration captures use one prepared-slot
  abstraction for name, target schema, positional domain, `ArgumentSchema`
  projection, supplied-value preparation, and named-binding extraction.
- Their AST ownership and runtime behavior remain separate.
- Contextual direction remains explicit:
  - dependent-argument name evaluation sees the right-hand target or supplied
    value as `it`;
  - declaration implementation evaluation sees the left-hand prepared capture
    tuple as `it`.
- Direction is represented by separate named entry points over a shared
  primitive, never by a Boolean.

### Canonical presentation has exactly two owners

- Evaluation never uses diagnostic rendering to recover a schema, compare a
  type, create semantic identity, prove injectivity, or decide a rewrite.
- A canonical rendered form is owned either by a proved `val` name or by a
  canonical AST. There is no third production presentation owner.
- `Rendering.LegacyCanonical` is the temporary migration bridge for values
  which do not yet own either presentation. Its absence for a value is an
  explicit WIP boundary, not permission to invent another fallback.
- The completed migration gives every Datra value a `ValPresentation` or
  `ASTPresentation`; until then, some values legitimately return presentation
  failure.
- A canonical `val` presentation requires the proof-carrying capability
  described in `DEPENDENT_DECLARATION_INJECTIVITY.md`. Rendering a semantic
  result is not such proof.
- Diagnostics use the value's canonical rendered form when available.
  They may add labels, locations, observation roles, and causal information
  around it, but may not substitute a summary or alternate rendering for the
  value. When presentation is unavailable, they report that failure rather
  than manufacture value text.
- Declaration-name evaluation uses explicit string conversion and retained
  insertion evidence. It never calls the diagnostic renderer or treats a
  render/parse round trip as an inverse.
- `Rendering.LegacyCanonical`, its recursive allowlist, and the public
  `SelectedPresentation` compatibility algebra are deleted completely after
  remaining value producers are migrated.

### Blocks, declarations, and modules keep their existing boundaries

- `ClosedExpression`, `ExpressionBlock`, `WithExpression`, and
  `FunctionSource` remain structural values.
- `executeExpressionBlock` remains the only block executor.
- A block exports its yielded value, never its completed scope.
- `DependentDeclarationFamily` remains the authority for complete declaration
  enumeration.
- Constructing contextual `this` does not enumerate declarations, evaluate
  unrelated schemas, or execute implementations.
- `Evaluation.Module` remains the module preparation and installation owner.
- Direct `WithExpression` layers remain distinct from module imports.
- `with_body`, `public`, and `let_body` remain outside this refactor.

## Stale paths to remove

### Candidate capture advancement

`advanceCandidateFrameWith` currently treats `CaptureDeferred` like a
completed semantic capture and advances the cursor. If the target schema later
resolves to a syntax category, the capture has already skipped structural
normalization and lacks the evidence required by that contract. A whole-frame
restart can hide this error, but does not make the state valid.

`CaptureRejected` is currently reported as `RequiredChildExhausted`,
conflating a rejected capture contract with failure to rewrite a child. These
must be separate typed rejection reasons.

`CandidateFrame` stores a cursor, results, prepared expressions, typing
inputs, expected holes, and structural-slot membership in parallel containers.
Frame completion can silently omit a missing map entry, and changing only
`rewriteResultExpression` can pair a normalized AST with semantic fields from
the old AST.

### Speculative observation

`evaluateSpeculatively` collapses every evaluator failure to `Nothing`.
Expected schema, captured value, candidate return, ordinary named bindings, and
blocker probes therefore cannot distinguish:

- observation not requested;
- a declaration that publication can later supply;
- permanent type or contract failure;
- a cycle; or
- an unsupported operation.

`CandidateTypingContext` records observations but does not instantiate a
single authoritative candidate schema. It has become a parallel diagnostic
cache rather than a typing model.

`RewriteResult` combines finalized syntax, speculative type, derived named
bindings, and selected-candidate provenance. This repeats the old
`advanceWithNamedArguments` problem in a less visible form: finalizing an
ordinary non-final child may force a semantic value merely to discover an
optional scope effect.

### Held candidates and wake-up

`machineBlocked` is keyed by `Expression`, so schema resolution, capture
evaluation, return evaluation, and scoped-source opening collide whenever
their ASTs compare equal.

Wake-up currently replaces the held node's environment with the publishing
frame's environment and clears `candidateSearchFrame`, restarting at slot
zero. Retaining the old frame without changing the continuation is also wrong:
its stored scope predates the publication that woke it. Exact retry therefore
requires a rebaseable continuation and dependency identity in the same
cutover.

The node table also retains child nodes from previous candidate attempts.
Rejection collection scans all direct children of the rewrite node, so a later
candidate can inherit stale diagnostics from an earlier attempt.

### Expansion and traversal provenance

`PreparedExpansion` retains only the expanded expression and remaining input.
Ordinary traversal reconstructs capture reuse by counting every expression in
each selected capture's closure. An unrelated expansion node with equal AST can
consume the count intended for a capture occurrence, and two equal captures
cannot retain distinct histories.

The fix is occurrence provenance carried through expansion, not a more careful
expression-equality map.

### Ordinary effects

Ordinary child commit currently packages named bindings, scoped-source
opening, and publication together. Every non-final child is eligible for named
binding derivation even when its parent only needs structural publication.

Keep one commit order:

1. start from the completed child checkpoint when the structural construct
   requires it;
2. add explicitly requested and proven semantic bindings;
3. open a finalized scoped source;
4. publish a declaration; and
5. wake matching dependencies in the nearest declaration frame.

The scheduler currently permits later finalized children to make progress and
publish while an earlier child is held. That behavior supports forward
declaration progress and must be modeled explicitly before changing commit
ordering.

### Capture descriptors and dependent binding

The source-descriptor duplication has been removed. `captureDescriptor` now
produces one `DependentSlot Expression`, and both `DeclarativeCapture` matching
and declaration evaluation consume that slot. `SyntaxBoundary` removal, the
optional binder name, and the target annotation therefore have one owner.

This is deliberately only the source half of the unification. After target
evaluation, declaration captures still become `EvaluatedDeclarationCapture`,
while dependent arguments compile independently into `ArgumentSchema`. Those
representations still duplicate positional-domain derivation, slot projection,
supplied-value preparation, and named-binding extraction. Do not widen the
source descriptor into a second evaluated schema representation; replace both
evaluated paths with the neutral prepared slot described below.

Declaration call preparation and implementation binding also build equivalent
ordered schemas twice:

- `declarationFamilyFunction` creates capture slots and calls
  `overloadArgumentSchemaComplete`;
- `dependentDeclarationBindings` reconstructs the slots and calls the same
  matcher again.

`compileDependentParameter`, `parameterDomain`, `prepareArguments`, and
`matchArguments` already expose the argument-side version of this protocol.
The declaration path should reuse the semantic core rather than reproduce it.

### Rendering, string conversion, and canonical presentation

The current renderer has two paths: owned `ValuePresentation` and a recursive
`CanonicalResult` legacy allowlist. `SelectedPresentation` exposes that
compatibility choice publicly, mostly so tests can inspect which branch won.

More importantly, `Evaluation.Expression` calls the presentation renderer while
constructing declaration descriptor keys, reverse-matching template captures,
attaching declaration syntax, and producing errors. This mixes owned
presentation, explicit string conversion, diagnostic formatting, and
the future proof-carrying `val` presentation.

Diagnostics must use the same owned `val` or AST presentation without changing
the presented value data. Evaluation must use the applicable semantic
operation directly: canonical-form inspection for types, explicit string
conversion for names, and retained insertions for reversible `val` naming.
The legacy renderer remains only while a value producer has not yet migrated
to one of the two owners. Its producer-by-producer migration and deletion are
stage 11 work: do not intermingle that broad presentation cutover with the
runtime-identity, capture-state, or stack-transition stages. Earlier stages may
remove semantic uses of rendering, but they retain the explicitly fallible WIP
presentation boundary until stage 11.

## Codebase-wide deletion ledger

The following paths are deletion goals, not interfaces to preserve during the
refactor.

### Raw syntax in semantic evaluation

`Expression` still contains raw-parser-only constructors, and
`Evaluation.Expression` still interprets or diagnoses them:

- `SyntaxBoundary` is stripped repeatedly;
- `UnresolvedApplication` is folded into ordinary application;
- `ReverseMapSpecification`, `ReverseOverload`, and `ReverseSafeOverload` are
  lowered again;
- `LineBreak` becomes an `UnknownIdentifier "\\n"`; and
- `UnresolvedSyntaxLiteral` becomes an `UnknownIdentifier` after whitespace is
  removed.

Introduce one checked raw-to-semantic AST boundary after declarative rewriting.
Then delete these evaluator cases, the repeated `stripSyntaxBoundary` helpers,
and raw-form cases from closure and semantic traversals. Prefer distinct raw and
resolved types, or private raw constructors, so semantic modules cannot regain
these cases.

### Structural identity and hidden evaluator state

Several runtime identities still contain ASTs or depend on hidden allocation:

- `ResolutionKey String Expression` detects recursion by expression equality;
- closure `DependencyKey` contains a name and `Expression`;
- function self-discovery scans captured declarations for
  `expressionValue == definition`;
- `evaluateWithExpression` removes operands with `nub` before evaluation; and
- scope activation allocates labels through `unsafePerformIO`, while
  `rootScope` and `enterScope` accept arbitrary `salt` values only to force
  allocation.

Give declaration slots, declaration occurrences, evaluations, and expression
occurrences explicit typed identities. Use the declaration identity for
recursion, closure capture, scheduler dependencies, and function self. Preserve
written `with` operand order and multiplicity. Move activation allocation into
explicit evaluator state, then delete `ResolutionKey`'s AST payload,
expression-bearing closure identity, equality scans, `nub`, the polymorphic
`salt` parameters, and both scope-allocation `unsafePerformIO` calls.

`dependentDeclarationBindingDefinition` is already dead compatibility state:
every production constructor writes `Nothing`, and the only reader falls back
to the ordinary source implementation. Delete the field and its retained
definition branch rather than carrying it into the identity model.

### Shadowing fuel as semantic evidence

Shadowing validation evaluates candidate functions under
`ShadowingConsistencyReduction` with a hard-coded fuel of 64 applications.
Exhaustion becomes `InconsistentShadowing`, so an operational budget is treated
as proof of semantic inconsistency and `ReductionContext` is threaded through
the complete evaluator knot.

Replace this with the ordinary structural proved/refuted/undecidable decision
boundary. Delete `shadowingConsistencyFuel`,
`ShadowingConsistencyReduction`, `consumeReduction`, and the fuel parameter
from function invocation. An undecidable comparison is not a refutation.

### Parallel declaration-family machinery

`dependentDeclarationProjection` returns a `(NamedMapView, manifest callback)`
pair that is isomorphic to `DependentDeclarationFamily`. Source and evaluated
declarations then use separate projection builders, and direct lookup repeats
the same work through `dependentDeclarationContainsName` and
`dependentDeclarationMemberByName`.

ASCII lookup first calls `scopeNameExists` and then resolves the same name.
Template lookup separately scans `scopeLookupKeys`, which sees only simple
singleton heads rather than the full declaration-family name capability.

Compile one declaration-family plan with a demand-directed selection result:
absent, selected, ambiguous, or failed. Existence is a projection of that
selection without implementation evaluation; member materialization is a
separate forced step on the selected descriptor. Delete:

- the projection tuple parallel to `DependentDeclarationFamily`;
- the separate source/evaluated named-view builders;
- `dependentDeclarationContainsName` and the duplicated member-selection path;
- `scopeNameExists` followed by a second lookup; and
- `scopeLookupKeys` as a substitute for declaration-family name projection.

### Render-and-recover template matching

Lookup and declaration templates currently distribute one conceptual codec
across `renderLookupTemplateKey`, `renderDeclarationDescriptorKey`,
`canonicalCaptureText`, `decodeCanonicalTemplate`, and
`preparedCaptureCandidates`. Candidate recovery evaluates a string
specification and accepts it only when rendering the prepared value reproduces
the captured substring.

That round trip is useful as a consistency check, but it is not insertion or
injectivity evidence. Build one prepared template operation over explicit
string conversion and, for `val`, retained insertion evidence. Forward naming
and reverse recovery must share the same prepared slots and witnesses. Delete
the five distributed helpers above and every path that turns a render/parse
round trip into semantic authority.

### Interpolation target evidence

Interpolations now retain either literal text or one `TypedString` carrying
the evaluated target and converted payload. There is no unresolved value-string
variant, post-evaluation retagging function, or parallel constructor for each
syntax category. `%_Expr`, `%_Block`, aliases, and structurally composed syntax
targets therefore keep the actual evaluated type at the interpolation boundary
instead of recovering behavior from a literal identifier or duplicate tag.

The remaining cutover is to compile that retained target into the same neutral
prepared-slot protocol used by syntax candidates and dependent declarations.
The slot must own either string conversion or structural syntax capture after
generic optional/list normalization. Literal template segments remain literal
data; capture behavior comes only from the evaluated target's canonical
capabilities.

### Stringly semantic identity

The supposedly source-independent semantic model still contains rendered
source identity:

- `DependentSumSemantics String` and `CanonicalDependentSum String`;
- `makeDependentSumValue :: String -> ...`;
- list and stream construction fed by `renderSourceExpression`;
- generic dependent sums fed by a rendered `signatureText`; and
- `DependentArgumentDependency` keyed by rendered source text with a
  `CanonicalResult -> String` callback, with compatibility decided by equality
  of those strings.

Replace these with structural dependent-sum and dependent-name-family
descriptors. Attach canonical AST presentation at the value producer where the
value is structurally renderable; use proved `val` presentation only when that
evidence exists. Delete the source string from dependent-sum semantics,
rendered family keys, string callbacks, and string-equality compatibility.

### Source-shape recursive collection recognition

`Expression.hs` contains two independent recognizers for recursive maps:

- `recursiveCollection` recognizes list/stream types while evaluating `Fun`;
- `lazyRecursivePrefix`/`recursivePrefixFor` recognizes access to repeated
  prefixes.

Both inspect AST shape and contextual self spelling, and both have their own
`RecursiveCollection`/`RecursivePrefix` representation in
`DatraTypes.Contextual`. Attach one evaluated recursive-family/fixed-point
capability when the recursive value is constructed. List, stream, and access
operations consume that capability rather than rematching source. Then delete
both recognizers, their helper types, `twoCellMapExpression`,
`isEmptyMapExpression`, and source rendering passed into list/stream semantic
identity.

### Generic capability synthesis

Generic function construction separately validates the telescope, infers
witnesses, reevaluates upper bounds for metadata, protects the domain, builds
an ordinal/named projection, rewrites `genericFamilyEnvelope` by AST shape, and
speculatively evaluates a reservation target. The reservation path converts
every failure to absence, and lazy projection converts evaluation failure to a
missing page.

Prepare one generic telescope carrying binder identity, evaluated bounds,
polarity, selected evidence, protection policy, and optional enumerable
capabilities. Delete duplicate upper-bound evaluation,
`genericFamilyEnvelope`, speculative body execution for reservation metadata,
and catch-all error-to-absence conversions. Capability absence and capability
failure must be different results.

### Explicit value capabilities

Declaration-branch invocation is an independent value capability. A selected
interpreted branch retains its ordinary primary form, while native invocation
retains its hook and evaluated captures without posing as a second form.
`interpretedForm` therefore exposes the stored form directly; function syntax,
Either alternatives, and dependent-sum views use narrow record operations
instead of a generic form-rematerialization operation.

Final-page length is likewise positive evidence. `Lengthable` carries the
meaningful final order type independently of totality: lazy maps may be
lengthable, while function, template, identifier-projection, dependent-sum,
and native-call placeholder maps are not. Length operations consume this
capability rather than maintaining a negative list of forms. New value
constructors must state length capability explicitly.

### Catch-all absence conversions

The codebase contains semantic probes which convert every `Left` into
`Nothing`, `False`, an empty list, or a missing lazy-map member. Confirmed
examples include generic inference/subfederation probing, reservation-target
construction, projected generic pages, identifier-name family recovery, syntax
list unwrapping, and template capture preparation.

Give each probe a typed decision or observation result. Delete catch-all
conversions wherever failure is semantically distinct from unsupported
capability or absent membership. Preserve suppression only at an explicitly
named alternative-search boundary which retains the rejected error for
diagnostics.

### Bootstrap, modules, and compatibility surface

`requiredBundledLibrarySource` performs file IO through `unsafePerformIO`, and
the prepared standard library is cached in top-level pure values. Parsing,
module preparation, and runtime evaluation reconstruct standard-library base
scopes separately. `PreparedModule` retains `preparedModuleImportMode` even
though no consumer reads it after preparation, while `installPreparedModules`
returns `Either` despite having no failure path.

Load bundled sources and prepare bootstrap artifacts explicitly at the IO
application boundary, then pass the prepared environment to parsing,
rewriting, module preparation, and execution. Delete the pure file-loading
shim, top-level prepared-library caches, repeated `standardLibraryScope`
reconstruction, the dead prepared import-mode field, and the impossible error
wrapper around module installation.

Finally delete compatibility-only or dead public surface:

- `DatraLanguage.Diagnostics.Interpreter`, after its remaining test imports
  `Evaluation.Error` directly;
- `definitionMarker`, `withTrailingIdentifierMarker`, and
  `hasTrailingIdentifierMarker`, which have no production consumers;
- module error constructors with no production producer, together with tests
  that only instantiate those obsolete constructors; and
- type re-exports from `Interpreting.Source` which belong to
  `DatraTypes.Module`.

## Target model

Names below describe responsibilities, not required exported spellings.

### Compiled declaration branch

Compile each branch once into a plan containing:

- its matcher;
- an indexed, ordered collection of source capture descriptors;
- capture extent per slot;
- validated slot cardinality and alignment; and
- the original branch/provenance.

Use one pure source-descriptor decoder for both rewriting and declaration
evaluation. It unwraps syntax boundaries and recognizes a named dependent slot
with its target annotation; all other captures are anonymous target
expressions.

Malformed slot references fail branch compilation with a typed internal
diagnostic. Candidate enumeration no longer uses `traverse` into `Maybe` to
silently erase the branch.

### Semantic observation

Use one observation algebra at each named observation site:

```text
NotRequested
Proven value
Deferred dependency
Refuted error
```

The evaluator must classify publication-resolvable lookup failure without
discarding the original error. Roles include:

- target-schema resolution;
- semantic capture value;
- candidate return value;
- ordinary named-effect discovery; and
- scoped-source opening.

Structural capture preparation consumes a proven target schema and inspects
its canonical semantic form directly. Syntax-category recognition handles
optional/list normalization generically and never renders or matches private
identifier spelling.

### Completed capture prefix

Replace the parallel candidate maps with one record per completed slot:

```text
CompletedCapture
  occurrence
  descriptor
  extent
  originalSyntax
  preparedSyntax
  resolvedContract
  evidence
  localEffects
```

The candidate frame contains the ordered completed prefix, the current
observation if any, and a rebaseable continuation. The next descriptor is the
prefix length. It is impossible to represent a complete frame with a missing
result.

A deferred target schema or semantic value does not create a completed
capture. The already-finalized child checkpoint is retained with the pending
slot so it can be classified and completed after wake-up.

### Rebaseable continuation and exact dependencies

Represent a continuation as:

- a stable base frame identity/version;
- the last completed child checkpoint justified by the prefix; and
- replayable semantic binding deltas from completed captures.

Publication advances the base version. Waking a dependency rebases and replays
only already-proven deltas, then retries the exact observation. Do not retain a
raw stale `Scope`, and do not restart completed slots.

A dependency key contains at least candidate attempt, capture occurrence or
return role, and missing declaration identity. The scheduler indexes these
keys, not source expressions. Resolution reports the precise dependencies made
available by a publication rather than reevaluating every blocker as a Boolean
probe.

### Attempt and occurrence identity

Introduce private `CandidateAttemptId` and capture/expansion occurrence IDs.
An attempt owns its allocated child roots and dependency registrations.
Candidate rejection reads only that attempt's tree, then releases it.

`PreparedExpansion` carries a mapping from capture occurrence to exact
insertion path. Post-rewrite application construction preserves those paths.
Ordinary traversal reuses a finalized capture result only at that marked path.
Delete expression-closure scans and `Map Expression Int` reuse.

### Explicit finalized-child effects

Split finalized syntax from optional semantic effects. Parent shape determines
which requests exist:

- declaration containers request publication;
- scoped expressions request source opening;
- only a later-child semantic dependency requests named bindings;
- the final child requests no unconsumed named effect.

Use the same pure `namedBindingsFromValue` operation for candidate-local and
ordinary consumers, but call it only from an explicit semantic observation.
After the cutover, remove speculative value and named-binding fields from the
structural rewrite result.

### Prepared dependent slots

Introduce a neutral prepared-slot type containing:

- optional resolved name;
- evaluated target schema;
- positional domain/bound;
- optional/default policy where the caller supports it; and
- its `ArgumentSchema` slot projection.

Provide one operation to compile ordered slots and one to prepare/match
supplied values, returning prepared values plus named bindings. Dependent
argument families and dependent declaration callables use those operations.

Declaration-specific code continues to own templates, alternatives, modifiers,
implementation evaluation, publication, and declaration provenance. Argument
code continues to own defaults, given values, identifier-family behavior, and
function invocation. Only slot semantics are shared.

Keep two contextual adapters with names that state direction. They delegate to
the shared slot operation but construct contextual `it` from the correct side.

### Owned presentation

Move every value form to `ValPresentation` or `ASTPresentation` at its
producer. Do not extend the presentation algebra with a semantic-result,
diagnostic, or generic-string variant, and do not recreate an unchecked
`CanonicalResult -> String` fallback under a new name.

During migration the owned presentation lookup remains fallible. That is an
explicit WIP boundary. At completion every Datra value succeeds through one of
the two owners. Diagnostics use that presentation unchanged for value data and
add structured context outside it.

Then:

- migrate `Evaluation.Expression` off `Rendering`;
- make diagnostics consume only the fallible owned-presentation API, retain the
  underlying structured error, and add context without changing value text;
- update tests to assert the result, not `SelectedPresentation` internals;
- remove `SelectedPresentation`, `selectValuePresentation`, and any adapter
  which replaces presentation failure with invented value text;
- delete `Rendering.LegacyCanonical` and its tests; and
- keep source round-trip tests only for values whose owned presentation is
  explicitly Datra source.

## Implementation sequence

Each stage removes the superseded representation in the same change. Do not
retain dual paths for compatibility.

### 1. Lock the model with stdlib-independent tests

Add focused tests for:

- every syntax category, optional target, syntax list, empty/singleton/sequence
  block normalization, and `SyntaxBoundary`;
- deferred schema resolution that later proves a structural contract;
- permanent schema, capture, and return errors becoming rejection rather than
  suspension;
- poison evaluators proving structural captures do not evaluate;
- dependent argument/declaration slot equivalence and both contextual `it`
  directions;
- syntax-capture aliases selecting the same prepared interpolation capability
  from canonical type form, without `_Expr`/`_Block` spelling checks;
- equal source expressions with distinct declaration/occurrence identity;
- duplicate `with` operands preserving source order and multiplicity;
- raw syntax being rejected at the semantic boundary;
- recursive collection and generic capability failure remaining observable;
  and
- fallible owned presentation as an explicit WIP boundary independently of
  stdlib loading.

Interpreting tests that implicitly load the standard library remain an invalid
gate while bootstrap is incomplete. Stdlib-free tests request
`NoStandardLibrary` and assert a positive semantic contract. No test asserts
stdlib failure.

### 2. Establish the resolved-AST boundary

Give raw parsing/declarative rewriting and semantic evaluation distinct types
or an equivalent private-constructor boundary. Perform application folding,
reverse-operator lowering, line-break handling, and syntax-boundary removal
exactly once when producing the resolved AST.

Delete all raw-form evaluator and closure cases in this stage. Add a search
gate proving semantic modules cannot construct or match raw-only forms.

### 3. Install real runtime identity and evaluator state

Add evaluation, declaration-slot, declaration-occurrence, and expression-
occurrence identities. Route recursion guards, closure dependencies, function
self, syntax dependencies, and `with` operands through those identities.

Move activation label allocation into explicit evaluator state. Delete
expression-bearing `ResolutionKey`/`DependencyKey` fields, equality-based self
discovery, operand `nub`, arbitrary scope salts, hidden IO allocation, and
`dependentDeclarationBindingDefinition`.

Replace shadowing fuel with the structural proved/refuted/undecidable decision
before removing `ReductionContext` from function invocation and the evaluator
knot.

### 4. Compile capture descriptors and dependent slots once

The shared source descriptor is now `DependentSlot Expression`, and both syntax
rewriting and dependent declaration preparation use `captureDescriptor`;
`captureExpression` is deleted. Keep that representation as source evidence,
not as an evaluated compatibility envelope.

Next, finish the compiled branch plan: move matcher slot/descriptor alignment
and extent classification into its smart constructor, then delete `listAt`
alignment and silent candidate omission.

Compile interpolation slots from normalized evaluated target types at this
boundary. Preserve structural syntax capture as a typed evaluator capability,
then consume the retained `TypedString` target directly; no capture mode is
recovered from a literal identifier or a parallel string-expression tag.

At the same boundary introduce the neutral prepared dependent slot over
`ArgumentSchema`. Route argument and declaration preparation through it, but
retain their separate contextual-direction adapters and runtime ownership.
Delete the declaration-side schema reconstruction and second binding match.

### 5. Introduce observation and completed-slot state

Add the observation algebra and typed failure classification. Replace
`CapturePreparation`, speculative `Maybe` values,
`CandidateTypingContext`, and parallel frame maps with pending/completed slot
states. Fix the deferred-slot advance and structural-rejection reason as part
of this cutover.

Candidate acceptance consumes authoritative completed-slot evidence and a
separate return observation. A prepared AST and its semantic evidence are
created together or not at all.

Replace `syntaxExpressionType` with role-specific observations. In particular,
remove its comparison-expression special cases and the public callback which
lets syntax rewriting evaluate an arbitrary expression without stating why.

### 6. Rebuild retry and continuation state together

Add attempt identity, dependency identity, stable continuation bases, rebasing,
and replayable local deltas in one stage. Preserve completed slots across
wake-up and retry only the deferred role. Release attempt-owned nodes and
diagnostics on rejection.

Do not first retain the current `CandidateFrame` across wake-up: without
rebasing it misses the publication that caused the wake and regresses held
scoped-source behavior.

### 7. Replace equality-based expansion reuse and implicit effects

Carry occurrence IDs and insertion paths from selection through prepared
expansion and ordinary traversal. Delete closure counting and expression-keyed
reuse. Add regressions for an unrelated equal subtree, two equal captures with
different histories, and repeated target expressions in one head.

Introduce explicit effect requests and the single ordered commit boundary.
Remove semantic type and named-binding payloads from structural rewrite
results. Preserve forward progress, block-wide `let`, source-order
publication, nearest-frame wake-up, proper-capture child checkpoints, and
final-child non-demand.

Run the complete rewrite-stack suite after every change in this stage. The
stack tests are a required gate, not collateral cleanup.

### 8. Collapse declaration projection and template matching

Build one compiled declaration-family plan for source and evaluated
implementations. Give name lookup one demand-directed selection result and
derive contains/member/manifest behavior without repeating preparation.

Build one prepared template operation whose forward string conversion and
reverse recovery share slots and witnesses. Do not infer insertion evidence
from a render/parse round trip. Delete the projection tuple, source/evaluated
parallel named views, duplicated contains/member functions, scope key scan,
and the distributed template encode/decode helpers.

### 9. Replace generic and recursive source heuristics

Introduce one prepared generic telescope and one evaluated recursive-family
capability. Move bound evaluation, polarity, selected evidence, protection,
enumeration, reservation metadata, list/stream structure, and repeated-prefix
access behind those representations.

Delete `genericFamilyEnvelope`, speculative reservation body evaluation,
error-to-missing-page conversions, `RecursivePrefix`, `RecursiveCollection`,
both recursive AST recognizers, and their syntax-shape helpers.

### 10. Remove stringly semantics and form rematerialization

Replace rendered dependent-sum and dependent-name-family identity with
structural descriptors. Keep all value capabilities orthogonal to the primary
form and require their constructors to state their evidence explicitly.

Delete `DependentSumSemantics String`, `CanonicalDependentSum String`, rendered
family keys/callbacks, and string compatibility checks. Audit capability
updates together so primary form, semantic identity, presentation, named-map
view, dependent-sum view, declaration application, and length evidence cannot
describe different values.

### 11. Complete owned presentation and delete the legacy renderer

This stage is intentionally later than the evaluator-state, prepared-slot, and
rewrite-stack cutovers. Until it starts, preserve the single existing migration
bridge and the eager temporary failure for values outside its allowlist; do not
partially grow a parallel producer migration during earlier stages.

Inventory every `CanonicalResult` case admitted by
`Rendering.LegacyCanonical`, migrate legitimate renderable forms to owned
`ValPresentation` or `ASTPresentation` at their producers, and record every
temporarily unpresentable value as unfinished migration work. Do not introduce
a replacement fallback.

Delete the legacy module and compatibility selection algebra once the
production import graph proves:

- `Evaluation` does not import `Rendering`;
- no semantic operation renders and reparses a value;
- no schema/type comparison uses text; and
- every CLI or diagnostic caller handles presentation failure explicitly.

Complete removal is the target; a permanently private fallback is not. The
presentation migration is complete only when every Datra value has one of the
two owned forms.

### 12. Make bootstrap and module preparation explicit

Load bundled source and prepare the standard library at the IO boundary. Pass
one prepared bootstrap environment through source rewriting, module
preparation, and runtime evaluation.

Delete `requiredBundledLibrarySource`, top-level prepared-library caches,
repeated `standardLibraryScope` reconstruction, the unused prepared import-mode
field, the impossible `Either` around module installation, dead module error
constructors, compatibility diagnostics re-exports, unused identifier-marker
APIs, and misplaced module-type re-exports.

### 13. Shrink `Evaluation.Expression` to the evaluator knot

Move contextual scope construction, function/generic preparation, lookup,
declaration-family preparation, template operations, and recursive-family
construction to owning modules. Follow the existing callback style used by
`Evaluation.Identifier`: helpers that genuinely recurse accept an evaluator
capability rather than importing the knot.

At the end, `Evaluation.Expression` owns expression dispatch and the few
operations which are actually mutually recursive. It does not own rendering,
file/bootstrap IO, declaration projection algebras, template codecs, raw AST
lowering, identity allocation, or compatibility adapters.

### 14. Resume the production trace

Add bounded scheduler progress observations before tracing the recursive
`List` declaration. A useful regression asserts monotonic transitions such
as new completed occurrences, newly proven observations, or new publications;
it does not merely assert that a timeout did not occur.

Only after stages 1-13 pass should the unchanged stdlib path be used to locate
the next semantic issue. Do not infer the cause of the current repeated
`begin` work until the new observation, attempt, dependency, and occurrence
identities show which state is repeating.

## Test gates

For each stage, run the smallest owning tests first, then:

1. resolved-AST boundary and parser tests;
2. DatraTypes identity, argument/schema, and fallible-presentation tests;
3. candidate and complete rewrite-stack tests;
4. dependent declaration/argument direction, selection, and template tests;
5. recursion, closure, `WithExpression`, generic, and shadowing-decision tests;
6. bootstrap, module, integration, and CLI tests that can run with
   `NoStandardLibrary`;
7. the build with `-f-liquid`; and
8. finally, the unchanged production stdlib trace.

The stack gate must continue to cover held scoped sources, publication order,
block-wide `let`, nested-frame isolation, actual-capture effects, named
arguments, final-child non-demand, rollback, optional captures, and structural
host captures.

The production acceptance trace must eventually:

1. install ordinary `datraDeclaration`;
2. parse and rewrite `libs/std.datra`;
3. resolve generic function types;
4. enter module preparation and execute the outer declared block;
5. select exactly `Std`;
6. execute its returned inner block at the module boundary; and
7. stop causally at unresolved `let_body`.

A timeout, repeated candidate work, parse/rewrite failure, or another missing
identifier has not reached the target.

## Completion

This refactor is complete when:

- candidate state cannot represent an advanced deferred slot or mismatched
  prepared/evaluated capture;
- wake-up retries exact dependencies in a rebased continuation;
- attempts and inserted occurrences have explicit identity;
- ordinary semantic effects are requested rather than inferred from syntax
  finalization;
- dependent arguments and declaration captures share one slot protocol without
  losing their directional semantics;
- semantic modules cannot construct or match raw parser forms;
- evaluator, declaration, dependency, and occurrence identity never use
  expression equality, rendered text, hidden IO allocation, or arbitrary
  fuel;
- declaration projection and template recovery each have one compiled semantic
  operation rather than parallel source/evaluated paths;
- interpolation capture mode is derived once from canonical evaluated type
  form, never from `_Expr`/`_Block` spelling or a retaggable string-expression
  constructor;
- generic and recursive capabilities do not rediscover semantics by matching
  source syntax;
- semantic identity contains no rendered source key, and declaration branches
  do not rematerialize a primary value form while retaining stale parallel
  capabilities;
- evaluator code is independent of diagnostic rendering;
- every Datra value owns either `ValPresentation` or `ASTPresentation`, so
  presentation lookup is total at the completed boundary;
- the legacy renderer and compatibility selector are absent, with no third
  presentation path replacing them;
- standard-library source and preparation enter through an explicit bootstrap
  value rather than `unsafePerformIO`, top-level prepared caches, or repeated
  scope reconstruction;
- `Evaluation.Expression` is only the mutually recursive evaluator knot, and
  obsolete compatibility exports, fields, error constructors, and wrappers are
  absent;
- focused and stack tests pass with `-f-liquid`; and
- the production trace advances monotonically toward the `let_body` boundary.
