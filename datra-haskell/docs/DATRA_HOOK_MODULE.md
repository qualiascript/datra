# Semantic Boundary Refactor

## Goal

Make evaluation, declarative syntax rewriting, scope management, and canonical
presentation enforce their boundaries in data types. The remaining migration
must delete recovery through rendered strings, expression equality, arbitrary
scope salts, hidden IO, and speculative whole-attempt restarts.

The production acceptance target is exact: `libs/std.datra` must load and
advance until the intentionally unresolved `let_body` declaration fails.
Interpreter tests which require the standard library may fail while library
loading is under repair, but an earlier parser, loader, presentation, or
evaluation failure is a regression and must not be asserted by tests.

Removing stale paths is required work, not a follow-up optimization. A cutover
is incomplete while compatibility aliases, duplicated rematerialization,
render-derived semantic recovery, superseded state representations, or tests
for deleted behavior remain reachable.

## Current architecture

The refactor crosses four concentrated boundaries:

- `app/Evaluation` owns runtime orchestration and scope-sensitive evaluation.
  `Evaluation.Expression` is the 3,300-line convergence point for declaration
  preparation, template decoding, recursive resolution, contextual bindings,
  presentation recovery, and ordinary expression evaluation.
- `src/DatraTypes/Evaluation` owns value semantics. `Evaluation.Value` and
  `Evaluation.Overload` are the main representation hubs; changes to their
  capabilities rebuild nearly every evaluator and test component.
- `SyntaxRewriting` owns declarative matching and the scheduler. Its stack is
  independent of standard-library loading and must stay testable with host
  declarations alone.
- `Rendering` remains a cross-layer dependency because evaluation and syntax
  diagnostics still import the same facade as user-facing output. The legacy
  renderer is therefore not isolated yet.

The important non-module boundaries are:

- scope identity is allocated inside otherwise pure evaluation through
  `unsafePerformIO` and `IORef`;
- bundled-library source is loaded through another pure `unsafePerformIO`
  cache;
- scheduler blockers and recursive resolution still use expressions as
  identity;
- canonical presentation is split between owned value presentation and the
  legacy `CanonicalResult` renderer; and
- the largest tests are monolithic entry modules, while the stack tests are a
  focused stdlib-independent gate.

Do not split large modules merely to reduce their line counts. First move each
semantic capability to its single owner and delete the displaced path; module
extraction should follow those ownership cuts.

## Audit snapshot and deletion map

The current code shape makes the next cuts explicit:

| Area | Current concentration | Required deletion cut | Must exist first |
| --- | ---: | --- | --- |
| Expression orchestration | `Evaluation.Expression`: 3,313 lines | renderer-derived keys, canonical-text decoding, duplicated slot reconstruction, expression-keyed recursion guards | typed observations, prepared-slot results, owned canonical forms |
| Runtime values | `Evaluation.Value`: 1,902 lines; `Evaluation.Overload`: 1,536 lines | string-tagged semantic recognition and duplicated dependent-value preparation | typed optional/complement capabilities and one prepared-slot protocol |
| Syntax scheduler | `SyntaxRewriting.Stack`: 873 lines | `Map Expression` blocker identity and any rematerialized attempt state | attempt/occurrence/observation identities and typed observation results |
| Presentation | `Rendering.LegacyCanonical`: 660 lines plus the `Rendering` facade | legacy selection algebra, allowlist, production imports, and compatibility tests | `ValPresentation` or `ASTPresentation` on every legitimate producer |
| Scope/runtime setup | `Evaluation.Scope.Protection`, closure identity, `LibraryFiles` | salts, `IORef` label supply, scope `unsafePerformIO`, pure bundled-library cache | explicit evaluator identity state and an IO initialization boundary |

The legacy renderer is not merely a leaf file: `Evaluation.Expression`, syntax
diagnostics, the executable, and interpreter test support still enter through
the shared `Rendering` facade. Deleting the 660-line implementation before
those callers own presentation would only recreate it elsewhere. Migrate those
owners, remove each facade branch as its last caller disappears, and then
delete the module and its tests in the same cut.

Likewise, the stack is now small enough that further scheduler cleanup should
be judged by state ownership, not raw line count. Its remaining structural
staleness is the expression-keyed blocker map. The larger deletions become
available only after that map no longer forces callers to rematerialize
expressions as dependency identities.

Every replacement in this plan has a deletion obligation. A new typed API is
not a completed migration while the old renderer-backed, string-tagged,
salted, expression-keyed, or reconstructing path remains callable. Do not add
compatibility wrappers for production callers; cut callers over and remove the
superseded symbol in the same batch.

## Required invariants

### Syntax and semantic observation

- Finalizing syntax does not evaluate it.
- Every semantic observation names its consumer and distinguishes: not
  requested, proven, publication-blocked, permanently refuted, and cyclic.
- Only a missing declaration which publication can satisfy is a scheduler
  dependency.
- Structural capture behavior comes from the evaluated target type and its
  canonical form, never from identifiers such as `_Expr` or `_Block`.
- A normalized capture owns matching syntax, type evidence, named bindings,
  and diagnostics; evidence for its pre-normalized AST cannot survive.

### Candidate and scheduler state

- Completed captures form an ordered prefix. No independent cursor, result
  map, prepared-expression map, or typing map may describe the same prefix.
- Deferral preserves that prefix and retries only the blocked observation.
- A candidate attempt owns its capture children, dependency registrations,
  prepared phase, and rejection tree.
- Wake-up rebases a stable continuation base and replays candidate-local
  effects. It neither restarts slot zero nor retains a stale scope snapshot.
- Prepared capture reuse is keyed by expansion occurrence and carries the
  exact finalized result. Equal ASTs do not share state.
- Publication remains ordered within the nearest declaration frame and keeps
  block-wide `let`, source-order, and forward-wake behavior.

### Scope effects

- Declaration publication, semantic named bindings, scoped-source opening,
  and child-checkpoint adoption are distinct effects.
- Candidate-local effects become ordinary traversal effects only after the
  candidate is accepted.
- The final child cannot expose an unconsumed named-argument effect.
- Rejected attempts cannot leave children, effects, blockers, or diagnostics
  visible to later attempts.

### Dependent slots

- Dependent arguments and dependent declaration captures share one prepared
  slot protocol for name, target, positional domain, argument-schema
  projection, supplied-value preparation, and binding extraction.
- Their AST ownership remains separate.
- Context direction remains explicit: argument-name evaluation places the
  target or supplied value on the right-hand side of `it`; declaration
  implementation evaluation places the prepared capture tuple on its
  left-hand side. Use named entry points over a shared primitive, not a
  Boolean switch.
- Descriptor/slot/value alignment is validated once and cannot truncate via
  `zip`, indexing helpers, or exhausted-list fallbacks.

### Canonical presentation

- Canonical presentation is owned by a proved `val` name or a canonical AST.
  There is no third production presentation owner.
- Diagnostics use that canonical form and may add context around it, but may
  not substitute different value text.
- A Datra value without canonical presentation is an explicit temporary WIP
  boundary. Requesting its canonical form fails eagerly; no compatibility
  function may invent text.
- Evaluation never renders and reparses a value to recover a schema, identity,
  capture, declaration key, or injectivity proof.
- `Rendering.LegacyCanonical` is temporary migration code. Delete it after
  every legitimate value producer owns `ValPresentation` or
  `ASTPresentation`.

### Determinism

- Evaluation state owns identity allocation explicitly.
- Scope activation, dependency identity, and recursion protection contain no
  `unsafePerformIO`, `IORef`, pointer identity, arbitrary salt, or rendered
  expression key.
- Bundled-library loading is an explicit IO boundary and is not hidden behind
  a pure top-level cache.

## Remaining stale paths

### Untyped scheduler dependencies

`machineBlocked` is still keyed by `Expression`. Expected-schema lookup,
capture observation, return observation, and scoped-source opening can collide
when their ASTs compare equal. Introduce private `CandidateAttemptId`,
`CaptureOccurrenceId`, and an observation-role sum. A dependency key must name
the attempt, occurrence or return role, and missing declaration identity.

`evaluateSpeculatively` still collapses all evaluator failures to `Nothing`.
Replace it with a typed observation result and allow only the missing-
declaration case to register a dependency. Permanent mismatch, unsupported
evaluation, and cycles must reject or fail immediately.

### Ordinary effect ownership

`RewriteResult` carries declaration publications, but ordinary child commit
still derives some requests from parent AST shape. Move all requested effects
into a private effect algebra and keep one commit order:

1. adopt a required finalized child checkpoint;
2. add explicitly requested semantic bindings;
3. open a finalized scoped source;
4. publish declarations;
5. wake exact dependencies in the nearest declaration frame.

Do not serialize later siblings merely to simplify this step: forward
declaration progress is intentional.

### Evaluation.Expression presentation recovery

Remove the render-derived paths around `renderLookupTemplateKey`,
`renderDeclarationDescriptorKey`, `canonicalCaptureText`,
`decodeCanonicalTemplate`, `preparedCaptureCandidates`, and
`renderSemanticValue`. Replace them with typed canonical-form inspection,
explicit string conversion, and retained insertion evidence.

Audit hardcoded identifier strings as suspected stale semantics. Text is valid
only when it is source syntax or a true textual monoid identity; runtime type
selection must use typed constructors and capabilities.

The stack cutover does not by itself unlock deletion of these presentation
paths. They depend on typed observation results and canonical presentation
ownership. Until those land, keep the boundary explicit and do not add another
renderer-backed compatibility route.

### Dependent slot duplication

Finish the prepared-slot cutover by making declaration calls and dependent
arguments consume the same supplied-value preparation and named-binding
extraction primitive. Delete call-site schema reconstruction, positional
re-indexing, and `zip`-based alignment left in `Evaluation.Expression` and
`Evaluation.Overload`.

This cleanup is already independent of presentation and deterministic scope
identity. Finish it before the larger cutovers: prepared slot matching should
return the prepared value, bindings, and aligned slot witnesses once, and all
declaration invocation paths should consume that result directly.

### Hardcoded semantic tags

Optional and complemented-integer recognition still pattern matches strings
such as `Nothing`, `Just`, and `Complement`. These are semantic constructors,
not presentation text. Replace them with typed optional/present and complement
capabilities, then delete string-based recognition in `Evaluation.Optional`,
`Evaluation.Numerical`, and construction special cases. This is separate from
the renderer migration but should use the same rule: names do not establish
runtime identity.

### Scope identity and hidden IO

Introduce evaluator state containing deterministic next-scope and next-attempt
identities. Thread it through root-scope creation, scope entry, rewriting,
module preparation, and evaluation. Then delete:

- `ScopeActivation`'s `IORef` supply;
- both scope-allocation `unsafePerformIO` calls;
- arbitrary `salt` parameters on `rootScope`, `enterScope`, and wrappers;
- IO-reference identity in closure/dependency keys; and
- rendered-expression resolution keys.

Move bundled library reads out of `requiredBundledLibrarySource`'s hidden
`unsafePerformIO` cache and into explicit runtime/module initialization.

### Legacy renderer

Legacy renderer deletion is required for this goal. Sequence it after the
scheduler, deterministic-state, slot, and typed-presentation cutovers so every
legitimate value has an owned replacement. Then delete
`Rendering.LegacyCanonical`, its recursive allowlist, selection algebra,
compatibility tests, and all production imports. The goal is not complete while
any legacy presentation path remains reachable.

## Implementation order

1. Finish immediately available deletion work in dependent-slot alignment and
   remove string-tagged optional/complement recognition behind typed value
   capabilities.
2. Replace expression-keyed blockers and speculative observation with typed
   attempt/occurrence dependencies.
3. Complete the explicit ordinary-effect algebra and add rollback/order tests.
4. Thread deterministic evaluator identity state; remove salts, `IORef`, and
   scope-allocation `unsafePerformIO`.
5. Make bundled-library loading explicit and drive `libs/std.datra` to the
   intentional `let_body` failure.
6. Replace render/parse semantic recovery in `Evaluation.Expression` with
   owned canonical-form and insertion capabilities, deleting displaced lookup,
   descriptor, capture, and scope-key paths.
7. Migrate all remaining canonical presentation owners and delete the legacy
   renderer completely.

## Required gates

Each scheduler change must run the stdlib-independent stack suite, including:

- held scoped sources and exact wake-up;
- deferred captures that do not advance;
- completed-prefix preservation;
- publication order and block-wide `let`;
- nested-frame isolation;
- actual capture-local effects;
- named arguments reaching later captures and downstream children;
- final-child non-demand;
- rejection rollback and optional captures; and
- structural host captures.

Also run `datra-types-test` and the stdlib-independent structural-with tests.
Run the full interpreter suite only when the standard-library boundary is the
subject of the change or after loading has been restored.

## Completion criteria

The refactor is complete when scheduler identity is typed and deterministic,
all scope effects are explicit, dependent slots share one semantic protocol,
evaluation contains no render/parse recovery, every Datra value has owned
canonical presentation, the legacy renderer is gone, bundled-library IO is
explicit, and `libs/std.datra` reaches the next genuine semantic boundary.
The required boundary for this goal is the intentional `let_body` failure.
No stale implementation or compatibility path superseded during the refactor
may remain.
