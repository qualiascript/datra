# Standard library hang and semantic-boundary refactoring plan

## Baseline and intended outcome

The December 4, 2026 audit covers commit `1e0b458`. The production CLI still
times out while preparing the standard library, before evaluating the user
expression. The immediate integration goal is a terminating load through
ordinary `datra`, declared `begin`, module selection, and `Std` execution.
The previous cutover named unresolved `let_body` as the first expected stopping
point. If the load reaches a different typed failure first, record the exact
phase and cause and check it against the contracts below. A reproducible
failure in an existing boundary belongs in this refactor. Implementing new
stdlib hooks is separate.

From `datra-haskell` after building with the project compiler:

```sh
env datra_haskell_datadir="$PWD" timeout 12s \
  dist-newstyle/build/x86_64-linux/ghc-9.14.1/datra-haskell-0.1.0.0/x/datra-haskell/build/datra-haskell/datra-haskell \
  eval --source '0' -o -
```

After `cabal build all --enable-tests --offline` passed, this command exited
124 after 12.00 s wall time and 11.98 s user CPU, with 17,920 KiB peak RSS and
no CLI output. The same executable returned `"ok"` for
`eval --no-std --source '"ok"' -o -`. The December 3 handoff reported no
filesystem reads after startup. `ast --no-std -i libs/std.datra` lacks the
private host input installed by `prepareStandardLibrary` and fails at
`datra`, so use an isolation harness that supplies the ordinary declaration.
[StandardLibrary.hs](../app/StandardLibrary.hs)

| Focused gate | December 4 result |
| --- | --- |
| All components, tests enabled | Build passed |
| Rewrite stack scope transitions | 22/22 |
| Scope-protection substrate | 12/12 |
| Structural with strict imports | 7/7 |
| Module preparation | 6/6 |
| DatraTypes | 44/44 |
| DatraCore | 53/53 |
| Structural closure collection | 10/12. Distinct-scope identity and the mutual-recursion back edge failed. |

## Established invariants

Read the last revision of the removed hook/module plan with
`git show a1d64f3:datra-haskell/docs/DATRA_HOOK_MODULE.md` (#98). Compare
`37d7798` (#97) for its declaration and closure model and `e09acc3` (#99) for
the semantic cutover that removed the plan. The earlier parser contract is
in `git show 62d7a10:datra-haskell/docs/PARSER_REMATERIALIZATION_REMOVAL.md`.
These revisions record the intended boundaries. Current callers and tests
show where those boundaries still leak.

- **One declaration system.** Source definitions, evaluated values, native hooks,
  and protected contextual bindings use ordinary dependent declarations. A
  complete declaration carries its head, modifiers, implementation, and
  lexical provenance. A selected branch is the unit of application.
  `DependentDeclarationFamily` is the authority for opening declarations.
  `NamedMapView` is a value projection. Constructing `this` attaches capabilities
  productively, without walking a manifest, evaluating unrelated schemas, or
  running implementations. Shadowing consistency compares semantic results.
- **Evaluation and execution have separate entry points.** Ordinary lookup,
  application, closure collection, and rendering preserve block values.
  Explicit resource execution, module preparation, and each direct
  `WithExpression` operand can consume one block at their respective
  boundaries. A block exports its yielded value. Its completed scope is for
  lexical execution and handoff. Parentheses group expressions. The deleted
  core `Begin` and `WithScopes` forms stay retired.
- **Rewrite effects have an owner and a time.** Block-wide `let` predeclaration,
  source-order publication, nearest declaration-frame wake-up, and
  candidate-local capture continuations remain distinct. A finalized child may
  publish declarations or structurally named arguments. Capturing a declaration
  in a pattern does not publish it. A scoped source opens after it finalizes.
- **Capture and matching preserve structure.** After parsing, syntax matching
  works on source-order AST regions with their original grouping and layout.
  Closure collection keeps written lookup paths, captures lexical roots
  transitively without evaluation, and deduplicates by declaration identity.
  `ClosedExpression`, `ExpressionBlock`, `WithExpression`, and
  `FunctionSource` remain structural values.
- **Rendering projects outward.** Source rendering preserves literal whitespace.
  Diagnostic rendering is fallible and separate from machine-readable outcomes.
  Canonical names require the corresponding evidence. The two insertion proofs
  for dependent `val` and the existing typed unsupported outcome are described
  in [the injectivity design](DEPENDENT_DECLARATION_INJECTIVITY.md).

## Work sequence

Start with phase isolation and land the smallest fix at the boundary the trace
implicates. The lookup and template-evidence work share the same capture
witness, so agree on that interface before cutting over either consumer.
Characterize the structural matcher and closure collector in independent
changes. Keep scheduler ownership changes separate from matcher changes so
a regression can be attributed to one boundary.

### 1. Locate the first diverging demand

- Instrument the production path temporarily at raw parse, rewrite, generic
  type resolution, outer block execution, declaration-family enumeration,
  selection of `Std`, and inner execution. Force the result each phase hands to
  its actual consumer before logging completion so that lazy constructors
  cannot report a false phase boundary. Record the first typed failure or the
  last demand that makes progress.
- Test both live hypotheses. #98 last observed finalization of the inner
  `yield this`. Trace the finalized child's requested observation, subsequent
  publication, family construction versus explicit projection, shadowing
  recursion, and repeated scheduling. #99 points to `lookupTemplateResult`.
  Log entry, requested row, finite or transfinite order, visited ranks, and
  distinct matches when that path runs. The measured timeout establishes
  divergence. It does not identify either call path by itself.
- Reduce the proved path to a stdlib-independent fixture at the failing
  boundary. Start with an ordinary host-backed block that yields `this` with
  a deliberately failing unused implementation and a separately failing schema.
  Observe construction before requesting a manifest. Separately add the
  infinite-template regression in step 2. Keep a wall-clock bound at the
  integration gate, and remove temporary instrumentation after diagnosis.
  [StandardLibrary.hs](../app/StandardLibrary.hs) ·
  [SyntaxRewriting.hs](../app/SyntaxRewriting.hs#L195) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L1690)

### 2. Make textual lookup finite by construction

- `evaluateLookup` filters the finite, deduplicated singleton names from
  `scopeLookupKeys` through `matchEvaluatedTemplate` and advertises that count
  as the result order. Each demanded row then scans the product again from
  rank zero through a separate rendering path. A match with no reachable
  forward witness can run forever over an infinite family. A finite family
  currently reports `AmbiguousStringTemplate` when position lookup runs out,
  conflating exhaustion with ambiguity.
  [Expression.hs](../app/Evaluation/Expression.hs#L1690)
- Prepare a finite ordered selection carrying a key, the validated capture
  witness, and its source position wherever order requires it. For a finite
  family an exhaustive pass can establish membership, order, and collision
  evidence once. For a transfinite family, invert each finite key through
  supported capture operations, recover its position structurally, and order
  the selected keys using the existing `foliageMapRankOf`. Extend the existing
  ordinal family behind the necessary position-recovery operation. Preserve
  witness distinctions and reuse its sum and product structure. A family
  without the required inverse reports a typed unsupported capability. A
  disproved key is a non-match. Multiple valid matches follow the existing
  ambiguity contract after characterization tests pin it down.
  [OrdinalIndexedFamily.hs](../src/DatraTypes/Evaluation/OrdinalIndexedFamily.hs) ·
  [FoliageMap.hs](../src/DatraTypes/FoliageMap.hs)
- Derive row count and indexing from the same selection. Keep declaration
  resolution lazy at row demand, where ordinary precedence, strict ambiguity,
  and typed implementation failure still apply. Key selection should never
  need to execute a declaration to prove that its name is present. Preserve
  current singleton-key discovery for template queries and the ability of a
  concrete string query to reach a dependent name.
- Test zero matches, a finite product and out-of-range requests, sparse
  transfinite keys in existing Cantor-diagonal order, a key with no valid
  witness in an infinite family, genuine ambiguity, and a well-formed row
  whose payload fails only on access. Exercise the checked access path
  through the normal evaluator. The existing foliage-order test uses
  `runProgram`, so add a stdlib-free equivalent with evaluated capture domains.
  [DatraInterpretingTests.hs](../test/DatraInterpretingTests.hs#L1677)

### 3. Consolidate template evidence and declaration selection

- `canonicalCaptureCandidates` calls `evalValues`, which renders a non-string
  target through `toStringValue`, specifies the input against the resulting
  template, and renders the prepared value again for equality. It also
  maps most failures to an empty list. Give evaluated capture domains a
  typed text inverse built from existing structural specification and
  federation operations. Keep match, refutation, ambiguity, unavailable
  capability, and execution failure distinguishable until selection has
  enough evidence to decide. Let the existing concrete-string projection
  handle actual strings. Preserve `evalValues` behavior at its own callers
  during the cutover and migrate its remaining render-backed decoding only
  after equivalent structural behavior is covered.
  [Eval.hs](../src/DatraTypes/Evaluation/Eval.hs) ·
  [Template.hs](../app/Evaluation/Expression/Template.hs)
- Make branch preparation the authority for capture schema, positional
  domain, and name evidence. `compileLookupCaptureFamily` and the dependent
  declaration ordinal projection each build a product and independently
  render a schema when reporting unsupported indexing. Share the family
  construction and carry the capture index and typed cause to the diagnostic.
  `attachDeclarationSyntax` also converts the schema through `toStringValue`.
  Check that its consumer can take the existing typed segments before
  deleting that conversion. Expose normalized template segments as `NonEmpty`
  or through folds, converting to a list only at consumers which genuinely
  accept an empty sequence.
  [Expression.hs](../app/Evaluation/Expression.hs#L1787) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L2250) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L2741) ·
  [Value.hs](../src/DatraTypes/Evaluation/Value.hs#L1030)
- `canonicalDeclarationDescriptorText` renders capture schemas into lookup
  keys. Keep descriptor selection structural, keyed by the prepared
  declaration and branch. Characterize text lookup of descriptors, including
  precedence over concrete matches and collisions between branches, then map
  any supported textual spelling at the lookup boundary. A renderer becoming
  unavailable or changing spelling must never alter branch identity or stop
  an unrelated branch from resolving. Reuse one selector for contains,
  named access, and ordinal access where their contracts agree. Build a
  selected callable or native branch on demand. The current source projection
  builds per-branch evaluated descriptors and can demand capture-free
  implementations during family enumeration. Keep complete declaration
  enumeration and value projection distinct through the existing family.
  [Expression.hs](../app/Evaluation/Expression.hs#L2182) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L2320) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L2600)
- Keep dependent `val` proof work in its own review. A supported capture codec
  is evidence for recovering that capture. Admitting a dependent `val` also
  requires independent name and implementation insertions with retained
  witnesses. Preserve the documented unsupported outcome until both proofs
  exist. Cover ordinary capture-free `val` and presentation-independent
  shadowing during this refactor.
  [Dependent declaration injectivity](DEPENDENT_DECLARATION_INJECTIVITY.md)

### 4. Replace parser rematerialization with a structural matcher

- `StringInterpolation.Matching` still chooses between
  `IdentifierApplicationMatcher` and `LiteralExpressionMatcher`.
  Multi-part literal matching calls `renderLogicalSourceExpression`, splits
  text, and reparses captures with `ExpressionParser` and `decodeCapture`.
  Keep exact textual matching for runtime string inversion. Build one
  source-order projection for parsed syntax with node and region ownership,
  logical breaks, and grouping. Verify it can project across an
  operator-child/sibling boundary and reassemble the selected region and its
  remainder with original boundaries. Use the same structural segment
  matching for constant heads and computed head patterns. Use finalized
  typed head information where a pattern needs it.
  [Matching.hs](../src/DatraTypes/StringInterpolation/Matching.hs) ·
  [Application.hs](../src/DatraLanguage/Application.hs)
- Cut callers over before deleting `ExpressionParser`, `decodeCapture`, the
  second matcher mode, and extent rules that depend only on which matcher was
  used. Preserve capture arity, candidate order, precedence, implicit resource
  block segmentation, whitespace and grouping, and exact ownership of
  `SyntaxBoundary` through completed resource rewriting. Cover literal-only,
  whole captures, multipart/infix and optional patterns, nested blocks,
  function bodies, whitespace-bearing literals, and partially selected
  phrases. Scope transitions and candidate scheduling can stay under their
  existing tests while the projection changes.
- Address the documented comment-delimiter issue in a separate parser edit.
  `sourceComment` currently stops at an enclosing delimiter or at end of
  line. The TODO and a test that expects `(123 #this is a comment)` to
  close the expression disagree about ownership of the delimiter. Resolve that
  contract explicitly before changing behavior. Include cases at newline and
  EOF, after a continued operator, and in existing string and interpolation
  modes. Comment contents must never be interpreted as active source by
  accident.
  [Parsing.hs](../app/Parsing.hs#L274) ·
  [DatraParsingTests.hs](../test/DatraParsingTests.hs#L1208)

### 5. Give rewrite observations and captures one owner

- `PreparedExpansion`, `ExpandedCandidate`, `OrdinaryTraversal`, and
  `RewriteNode` transfer finalized captures through whole maps and path
  remapping. Trace which transfers change ownership and which only change
  paths when accepted syntax expands. Make the active attempt own finalized
  capture results and let the expanded tree reference the occurrence it
  consumes. Preserve nested subcapture ownership. Reuse a completed capture
  once through acceptance, retries, and traversal, and discard it on
  rejection. Put counters in focused tests for repeated-looking captures,
  expansion with residual syntax, and rejected alternatives.
  [Types.hs](../app/SyntaxRewriting/Types.hs#L105) ·
  [Stack.hs](../app/SyntaxRewriting/Stack.hs#L735)
- Keep the private scheduler node IDs. The current dependency key types
  represent a role and missing declaration, while a `CandidateBlocker` holds
  an expression and probes `observeSemantic` again on publication. Store the
  suspended request with its role, occurrence, and scope/rebase requirements
  on the attempt. A dependency index should point to that request. Resume
  the requested observation once per relevant state transition and keep its
  outcome for the consumer. Trace retry progress when the missing name
  changes, terminal failure, and isolation across nested frames and rejected
  candidates. A capture schema, a captured value, and a candidate return can
  require different scopes even if their ASTs are equal.
  [SyntaxRewriting.hs](../app/SyntaxRewriting.hs#L223) ·
  [Stack.hs](../app/SyntaxRewriting/Stack.hs#L750)
- Audit which finalized children are allowed to publish and which consumers
  actually request a semantic observation. Today `finalizeOrdinary` derives
  named bindings from semantic evaluation, and scoped-source opening can
  evaluate a finalized expression again. Retain evidence at the consumer
  boundary and demand it only where it supplies the authorized effect. Test
  plain `this`, finalized named values, and finalization inside a capture.
  Keep the ordinary publication mechanism independent of particular spellings.
  Also audit `captureActual`, which can reinterpret an unproved identifier
  expression as an ASCII string. Request lexical spelling only for capture
  contracts that admit it, and keep unresolved semantic references eligible
  for the correct typed rejection or publication retry.
  [SyntaxRewriting.hs](../app/SyntaxRewriting.hs#L195)

### 6. Make identifier and closure identity explicit

- Replace the dependent-name field protocol with a closed capability covering
  literal names, fixed evaluated string federations, structurally identified
  host computations, and source families that can be evaluated at the
  supplied witness. Build semantic identity and the runtime rule together.
  The current `DependentArgumentIdentity` can equate different functions
  with the same sample, and `identifierNameFederationFor` uses
  `OperationHasNoEffect` for a missing operation. A source family reducing to
  one concrete name at its initial witness needs explicit evidence before
  it can be treated as constant at other witnesses. Give arbitrary callbacks
  an unsupported structural-comparison path wherever sufficient evidence is
  unavailable. Test same-sample/different-rule names, the same rule under
  narrower specifications, optional names, selection, name projection,
  specification in both directions, and subfederation.
  [Identifier.hs](../src/DatraTypes/Evaluation/Identifier.hs#L61) ·
  [Semantics.hs](../src/DatraTypes/Evaluation/Value/Semantics.hs#L34) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L713)
- Characterize the two failing closure tests first. The distinct-scope test
  currently uses `rootScope` for both sides, so give it two real activations
  and check two distinct declaration slots in one activation as well.
  Function self-detection currently searches for an equal source expression,
  while `DependencyKey` combines an activation label, a name, and an AST and
  `ResolutionKey` uses only a name and an AST. Thread the actual scoped
  declaration occurrence from installation and resolution into self detection,
  cycle detection, and capture deduplication. Compare their identity
  lifetimes before sharing a representation. Verify that identical syntax
  in separate slots does not alias, that the actual mutual-recursion back
  edge uses contextual self, and that `Std.Int` and `Std.Bool` retain one
  ordinary `Std` root and both written paths.
  [ClosureCollectorTests.hs](../test/Datra/Interpreter/ClosureCollectorTests.hs#L130) ·
  [Closure.hs](../app/DatraTypes/Closure.hs) ·
  [Resolution.hs](../app/DatraTypes/Resolution.hs) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L1223)
- Audit `rewriteBlockParts` against the position-aware runtime scope builder.
  The collector binds every literal name across the entire block, while
  runtime scope admits earlier declarations plus later `let` declarations.
  Test an ambient root referenced before a same-named ordinary local and the
  corresponding `let` case. Trace contextual depth and private transitive
  dependencies in the same audit. Keep structural equality independent of
  runtime scope and evaluation.
  [Evaluation/Closure.hs](../app/Evaluation/Closure.hs#L157) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L2040)

### 7. Complete module and map boundaries and clean up layout

- Use one request-owned prepared base scope for syntax rewrite and
  evaluation or module preparation. `ModuleInputs.prepareModuleInput`
  prepares std once in `parseDatraSourceSyntax` and again before
  `prepareModule`. Audit the same handoff in `Runtime` and `Main`, including
  how the standard library and explicit imports are layered. Share the
  prepared base for that request while keeping filesystem identity at the
  loader boundary. Preserve typed errors across the handoff. Today
  `Interpreting.Source` uses `show` for std scope failures and
  `StandardLibrary` renders parse failures into a string before wrapping them.
  Carry the original structured cause until diagnostic rendering.
  [ModuleInputs.hs](../app/ModuleInputs.hs#L115) ·
  [Interpreting/Source.hs](../app/Interpreting/Source.hs) ·
  [Runtime.hs](../app/Runtime.hs) · [StandardLibrary.hs](../app/StandardLibrary.hs)
- Verify the representation reaching `prepareImportedDeclaration`. It consumes
  blocks only from evaluated implementations, so the contract for
  retained-source family members must be tested through ordinary family
  opening. Unqualified opening selects exactly one complete literal-name
  declaration. Qualified imports preserve complete outer bindings, including
  multi-rule ones. Direct `WithExpression` keeps strict peer ambiguity on
  use and higher local precedence. Add boundary coverage for one execution,
  nested block results, unused private declarations, capture provenance,
  ordered imports, and atomic failure. Use the existing block executor and
  declaration-family operation at those boundaries.
  [Module.hs](../app/Evaluation/Module.hs) ·
  [ScopeTests.hs](../test/Datra/Interpreter/ScopeTests.hs#L449)
- Replace the `interpretedMapCardinality` compatibility alias after auditing
  each call site for its intended query. Some callers explicitly need the
  number of Atlas pages. Others ask about emptiness or a finite or
  transfinite final-page order. Follow up on `makeCheckedLazyMapValue`, which
  exposes a checked accessor and an ordinary view that turns failure into
  absence. Trace which ordinary consumers have independent structural
  evidence and route operations that demand a member through checked access.
  Test the difference between no row, failing row, and empty map.
  [Value.hs](../src/DatraTypes/Evaluation/Value.hs#L1025) ·
  [Value.hs](../src/DatraTypes/Evaluation/Value.hs#L1567)
- Normalize indentation in `*.std` files to four spaces per nesting level,
  with no tabs. This checkout has no tracked `*.std` files. Apply the same
  rule to the current `libs/std.datra`, which has continuation lines at 14
  spaces. Preserve line breaks and whitespace inside literals and templates.
  Check that formatting is idempotent and preserves the parsed structure,
  disregarding source locations. Keep the formatting diff separate from
  semantic changes. [std.datra](../libs/std.datra#L28)

## Reusable design principles

| Principle | Review question |
| --- | --- |
| Preserve intended semantics | Which established invariant or explicit design decision justifies the observable behavior of this change? What small example confirms it? |
| Preserve structure across phases | If the input already has an AST, a witness, or an identity, which operation consumes it directly? What information would a render/parse round trip lose? |
| Give each capability one authority | Which type owns the data and proves the operation? Can other consumers hold a projection or reference while keeping their own selection semantics? |
| Carry evidence with the decision | Can callers distinguish absence, mismatch, ambiguity, unavailable evidence, deferred work, and evaluation failure? Are only decisions relevant to this operation represented? |
| Separate identity from equality | What counts as the same declaration occurrence, the same semantic value, or the same presentation? Does each key survive the imports, aliases, and scope changes that should preserve it? |
| Make demand and progress explicit | Which consumer may force evaluation or execute a block? What proves each advertised row exists and each retry has made progress? Can a transfinite operation select directly using a witness? |
| Express invariants at construction | Does the public type preserve non-emptiness, valid capability combinations, and finite versus transfinite order? Can a constructor admit incomplete evidence? |
| Test through the smallest real boundary | Can a test supply ordinary declarations without stdlib, observe the exact effect or typed result, and also exercise optional names, specification (`~>` and `<~`), and subfederation (`of`) when extending a construct? Optional names (`a? : T`) and optional values (`T?`) require distinct cases. |

During a refactor, use established invariants and explicit design decisions to
fill gaps in the written design. Check them against existing tests and callers.
When a test or implementation disagrees with the intended contract, pin down
the discrepancy with a minimal example and check which behavior the contract
requires. Keep behavior-preserving changes reviewable on their own. Verify the
observable result at the smallest real boundary, then through the production
path for the affected feature.

Proceed when the evidence settles the behavior. If genuinely plausible
interpretations still lead to different observable results, show the smallest
input that distinguishes them and the result under each interpretation. Ask for
a decision before implementing that behavior, and continue work that can be
verified independently. Record the chosen behavior in a regression test and
capture its rationale in the design notes when it applies beyond that case.

## Acceptance

- Run the focused gates above for each affected boundary. Bring the two
  closure failures to green and check the previously passing counts against
  the new regressions. Include parser and closure scope laws, identifier
  specification and subfederation, block execution count, and typed lookup
  rejection with stdlib-independent fixtures.
- Add an ordinary host-backed integration case that parses declared `begin`,
  rewrites it, executes its closed block, opens the yielded declaration family,
  and exercises both module modes with a qualified captured root. Check
  source and canonical-AST parity and the existing eval/build grouping
  contract at the CLI.
- Re-run the bounded production command through the explicit host input,
  raw parse and rewrite, generic resolution, outer block, singleton `Std`
  selection, and one inner execution. Capture the causal typed result and
  distinguish a known missing library hook from an earlier boundary
  regression. Run the broader parser, interpreter, and CLI suites with
  per-suite bounds and record any remaining stdlib-dependent failures.
- Remove transient tracing and superseded callers as each replacement lands.
  The resulting paths should have one structural syntax matcher, no unbounded
  row search over a filtered lookup, no presentation-based capture recovery,
  and no repeated preparation of the same base scope within a request.
