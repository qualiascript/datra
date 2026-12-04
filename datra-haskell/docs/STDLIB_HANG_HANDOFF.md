# Standard library hang and semantic-boundary refactoring plan

## Refactoring goals

- Fix the immediate preparation failure through the ordinary rewrite,
  evaluation, and module boundaries. Trace the first diverging demand and
  cover the repaired boundary with a fixture independent of the standard
  library.
- Diagnose and fix why the delegated `begin` path fails to accept the block
  carried by `_e`. Preserve its structural `_Expr` capture and the explicit
  execution boundary for a yielded block.
- Delete stale paths as their replacements become usable. Audit each caller
  of a duplicated selector, compatibility projection, or render-and-recover
  path. Move the caller to the operation that owns the required structure or
  evidence, then remove the superseded path in the same change. Preserve
  independent behaviors and migrate their tests to the surviving path.
- Remove the render-and-reparse path from declarative syntax matching.
  Match source-order AST regions directly and preserve grouping, logical
  breaks, capture ownership, and the unconsumed suffix.
- Fix both structural closure regressions. Keep distinct declaration
  occurrences distinct during capture and deduplication, and preserve the
  contextual self reference on the actual mutual-recursion back edge.
- Break up `Evaluation.Expression` so it owns expression dispatch and
  recursive evaluation. Give declaration preparation and projection, block
  execution, function construction, and lexical resolution focused owners.
  Move each responsibility with its surviving callers and keep the evaluator
  import graph acyclic.
- Prioritize the name inverse and declaration admission required by ordinary
  lookup, matching, and capture recovery. Defer the implementation-image
  inverse and canonical presentation for dependent `val` to separate work.
  Keep its existing typed unsupported outcome where an operation actually
  requires that proof.


## Current state and verification

The production CLI still times out during standard-library preparation,
before evaluating the user expression. The target is a terminating load
through the ordinary `datra` input, declared `begin`, outer block execution,
`Std` selection, and one inner execution. If a missing library capability
stops that path, record the first typed cause and the boundary that demanded
it. Fix regressions at existing boundaries. Implementing new stdlib hooks
and restoring `public` are outside this refactor.

Run from `datra-haskell` after building the executable:

```sh
runner=$(cabal list-bin exe:datra-haskell --enable-tests --offline)
env datra_haskell_datadir="$PWD" timeout 4s "$runner" eval --source '0' -o -
env datra_haskell_datadir="$PWD" timeout 3s "$runner" eval --no-std --source '"ok"' -o -
```

The stdlib command exited 124 and the no-stdlib command printed `"ok"`.
The bounded trace reached `rewriteResourceSyntaxLocated` and the native
`begin` hook. The hook received `_b` as a block entry in a delegated
`begin` and an unresolved `def` entry in the outer block. Both observations
returned `NoApplicableFunctionAlternative` and rewriting revisited the
phrase. Separate observations blocked on `let_body`. The trace identifies
the rewrite demand to isolate. The first causal bootstrap outcome still
needs a reduced fixture. Supply the ordinary `datra` declaration in that
fixture because running `ast --no-std` on the library file omits it.
[StandardLibrary.hs](../app/StandardLibrary.hs) ·
[SyntaxRewriting.hs](../app/SyntaxRewriting.hs)

| Focused gate | Current result |
| --- | --- |
| Parser, canonical branch operations, generic syntax, and rewrite-stack transitions | 27/27. Includes function-local publication isolation. |
| Nested generic construction, domain ownership, scope protection, strict imports, and module preparation | 37/37. Includes named row absence versus failure, aliases targeting one slot, and protected `^` results. |
| Shared diagnostic and identifier-name decisions | 2/2. |
| Structural closure collection | 10/12. Distinct-scope deduplication and the mutual-recursion back edge still fail. |
| Bounded CLI | No-stdlib smoke passed. Stdlib initialization timed out. |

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
- **Names are disjoint within a declaration block.** Admission compares the
  accepted string federations of distinct declarations in the same block.
  Two declarations overlap if they accept the same concrete string. An
  overlap or an undecided disjointness check is rejected through the same
  overlap diagnostic. Ordinary lexical precedence still applies across blocks.
- **Each declaration has one proved name inverse.** The proof covers the
  whole declaration, including all alternatives. A string in its image
  recovers exactly one alternative and one valid capture tuple.
- **Declaration and branch operations are uniform across order types.** Use
  the same admission, selection, capture, and application machinery for
  finite and transfinite families. Let the federation proof and ordinal
  carrier supply the evidence appropriate to their data. Keep any finite
  enumeration inside proof construction.
- **A function domain owns its generic bindings.** An ordinary map or
  argumentative map can contain `&` and `^` introductions. They bind only
  when the map contributes to a function's domain. An introduction outside
  an owning domain reaches `GenericIntroductionOutsideFunctionType`. Compare
  generic and ordinary slot names in the same function scope by their accepted
  string federations. Reuse the shared name-overlap diagnostic for proved
  overlap and undecidable disjointness.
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

1. Isolate the current `begin` failure and remove render-and-reparse from
   source matching. Keep candidate ownership and rewrite retry changes
   reviewable independently. See steps 1, 4, and 5.
2. Build the string-federation disjointness decision and a whole-declaration
   inverse. Use that evidence for block admission and lookup, then remove
   descriptor selection and the separate finite/transfinite lookup paths.
   See steps 3 and 2.
3. Fix closure occurrence identity and the recursive back edge. Those
   regressions can be reduced independently of stdlib. Use the verified
   capture and family behavior to finish module opening and exports.
   See steps 6 and 7.
4. Finish generic name and projection evidence and extract the remaining
   evaluator responsibilities after their surviving interfaces are clear.
   See steps 8 and 9 and the module-boundaries section.

### 1. Isolate the rewrite failure

- Reproduce the delegated `begin _b yield _e` and the outer block separately
  with the ordinary `datra` input. Observe the selected declaration branch,
  finalized capture shape, and the first consumer that demands the block
  entries. In the outer block, distinguish a still-unresolved modifier
  from a declaration whose implementation genuinely needs `let_body`.
- Follow `_e` from `prepareCapture` through `candidateReturn`,
  `ExpressionBlockDeclarationHook`, and explicit block execution. Check
  where a block carried by that expression loses its structure or is
  rejected. The observed rejection of `_b` in the declaration-list slot
  leaves the `_e` path unverified. Use paired fixtures where `_e` supplies
  a block-producing expression and a scalar expression. Verify that the
  block remains a value until the appropriate execution boundary and that
  the scalar case still yields its value.
- Make `candidateReturn` invoke the selected
  `ScopedDependentDeclarationBranch` with its prepared captures. Keep
  `DeclarationBranchReference` for canonical serialization. Trace acceptance,
  suspension, and rejection of the reduced candidates and check that a retry
  sees new relevant state. Track structural syntax rejections separately from
  operations that require name or implementation-image proofs.
- Add a stdlib-independent host-backed fixture that rewrites and executes
  declared `begin` and yields `this`. Include an unused declaration with a
  failing implementation and a separate failing schema. Check which demand
  first forces either failure. Run the bounded production command again.
  If rewriting completes, trace outer execution, family opening, `Std`
  selection, and inner execution to the first typed outcome. Remove any
  temporary tracing after verifying the boundary.
  [SyntaxRewriting.hs](../app/SyntaxRewriting.hs) ·
  [Expression.hs](../app/Evaluation/Expression.hs) ·
  [Module.hs](../app/Evaluation/Module.hs)

### 2. Make textual lookup finite by construction

- `evaluateTemplateLookup` already selects keys before constructing checked
  lazy rows. `scopeLookupKeys` supplies deduplicated singleton names, and
  row access resolves the selected declaration on demand. The split that
  remains inside `selectTemplateLookupKeys`. The finite path renders
  captures forward. The transfinite path seeks captures by key and checks
  them by rendering forward.
  [Lookup.hs](../app/Evaluation/Expression/Lookup.hs)
- Prepare a finite ordered selection carrying a key, the validated capture
  witness, and its source position wherever order requires it. Use the proved
  name insertion's inverse for each candidate string in both finite and
  transfinite families. The inverse returns no witness or exactly one valid
  capture tuple. Recover its position structurally and order the finite
  selection with `foliageMapRankOf`. Reuse the ordinal family's sum and product
  structure. Exhaustive finite decisions may build inverse tables during
  proof construction. A family supplies its inverse before lookup can use it.
  A missing witness is a non-match. Collisions between providers use the
  shared overlap diagnostic described in step 3.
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
  witness in an infinite family, overlapping providers, and a well-formed row
  whose payload fails only on access. Exercise the checked access path
  through the normal evaluator. The existing foliage-order test uses
  `runProgram`, so add a stdlib-free equivalent with evaluated capture domains.
  [DatraInterpretingTests.hs](../test/DatraInterpretingTests.hs#L1677)

### 3. Consolidate template evidence and declaration selection

Track proof blockers by the operation that actually requires the proof.
Admitting a dependent `val` requires both the name and implementation
insertions. Constructing a non-total pointwise string image also requires
its insertion. In both cases the matcher and capturer must receive the inverse
and its witness as evidence. A decimal parser or a successful renderer is
insufficient evidence. A key outside a proved image is a non-match.

Invoke a selected syntax branch using its prepared capture evidence. For
example, `begin` consumes an optional structural `_Block` capture and an
`_Expr` capture. Looking up the branch through a synthetic string template
over those domains would demand a pointwise string insertion before ever
reading the captures. A branch reference that survives into the canonical AST
must carry structural selection information and resolve through the ordinary
lexical declaration system. Only an error caused by an operation that needs
the actual insertion proof counts as a `val` blocker.
[StringInterpolation.hs](../src/DatraTypes/StringInterpolation.hs#L92) ·
[SyntaxRewriting.hs](../app/SyntaxRewriting.hs#L223) ·
[ToString.hs](../src/DatraTypes/Evaluation/ToString.hs)

- `canonicalCaptureCandidates` calls `evalValues`, which renders a non-string
  target through `toStringValue`, specifies the input against the resulting
  template, and renders the prepared value again for equality. It also
  maps most failures to an empty list. Cut `matchEvaluatedTemplate` over to
  the proved name inverse, using structural specification and federation
  operations to construct the proof. Move segmentation evidence into that
  construction. A branch proof recovers at most one capture tuple. The
  whole-declaration proof also recovers which alternative supplied it. A
  collision between tuples within one alternative refutes that alternative's
  insertion. Keep unproved capabilities and execution failures distinct from
  a proved inverse returning no witness. Remove `canonicalCaptureCandidates`
  after its callers move to that inverse. Preserve `evalValues` behavior at
  its other callers until equivalent structural decoding is covered.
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
  declaration and branch. Build a selected callable or native branch on
  demand. Reuse one selector for contains, named access, and ordinal access
  where their contracts agree. The current source projection builds per-branch
  evaluated descriptors and can demand capture-free implementations during
  family enumeration. Keep complete declaration enumeration and value
  projection distinct through the existing family.
  [Expression.hs](../app/Evaluation/Expression.hs#L2182) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L2320) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L2600)
- Build the ordinary declaration name inverse and defer the independent
  implementation insertion and canonical presentation for dependent `val`.
  A supported capture codec is evidence for recovering that capture. Admitting
  a dependent `val` also requires both insertions with retained witnesses.
  Preserve the documented unsupported outcome until both proofs exist. Cover
  ordinary capture-free `val` and presentation-independent shadowing during
  this refactor.
  [Dependent declaration injectivity](DEPENDENT_DECLARATION_INJECTIVITY.md)

#### Block admission and the shared overlap diagnostic

1. Start from each alternative's proved name insertion in
   `prepareDependentDeclarationBranches`. Compose the insertions into one
   insertion from the tagged sum of alternatives and their valid capture
   tuples to strings. The tags identify the alternatives in the source.
   Prove that the string images are pairwise disjoint before constructing
   the combined inverse. Internal overlap and undecided disjointness use
   the same overlap error as conflicts between declarations in a block.
   Keep the combined image and inverse with the prepared declaration.
   Switch `matchEvaluatedTemplate` and lookup row selection to the proved
   evidence. The whole-declaration inverse replaces the match collection in
   `selectPreparedBranch`. Keep AST capture preparation in `prepareCapture`.
   Remove the rendered keys from `canonicalDeclarationDescriptorText` from
   semantic selection. `identifierExpressionMatchingBranches` can filter
   impossible candidates where that is sound, but its skeleton match cannot
   establish semantic membership or disjointness.
   [Expression.hs](../app/Evaluation/Expression.hs#L2322) ·
   [Template.hs](../app/Evaluation/Expression/Template.hs#L42) ·
   [Lookup.hs](../app/Evaluation/Expression/Lookup.hs#L72) ·
   [Capture.hs](../app/SyntaxRewriting/Capture.hs#L19)
2. Implement a shared string-federation disjointness decision alongside
   `selectStringFederationMember`. Return proof of disjointness, a shared
   string with evidence of membership on each side, or an undecided result.
   A literal against a family uses concrete membership. A finite side can
   be checked exhaustively. Transfinite comparisons need terminating
   structural rules over the actual string federations. Keep all three
   results until the admission decision. The Boolean result used by
   `makeEitherValue` and the template priority in
   `decideSyntaxFunctionAlternatives` cannot establish this invariant.
   [Specification/String.hs](../src/DatraTypes/Evaluation/Specification/String.hs#L53) ·
   [Either.hs](../src/DatraTypes/Evaluation/Either.hs#L32)
3. Check each declaration against earlier declarations in the same lexical
   block through `Evaluation.Scope.DependentDeclarations`. Share admission
   between rewrite and runtime. Resolve each head in its lexical environment
   with the existing source-order and block-wide `let` visibility. Treat
   predeclaration and publication of one declaration as the same occurrence.
   Report conflicts between distinct declarations even when their ASTs or
   implementations are equal or the shared name is never requested.
   `publishDependentDeclaration`, `predeclareDependentDeclarationLets`, and
   `buildDeclarationScope` must cooperate so publication cannot overwrite a
   duplicate and direct canonical-AST execution cannot bypass the check.
   Demand the name federations and leave the implementations lazy.
   [Scope/DependentDeclarations.hs](../app/Evaluation/Scope/DependentDeclarations.hs#L26) ·
   [Expression.hs](../app/Evaluation/Expression.hs#L1840)
4. Use the existing `OverlappingNames` and `NameOverlap` for both proved
   overlap and undecided disjointness at admission. Populate both structural
   providers and a concrete string when proved. Carry the same typed cause
   through syntax and interpretation wrappers. Determine name conflicts in
   `resolveIdentifierAccess`, `dependentDeclarationMemberByName`,
   `namedAccessValue`, and `appendNamedMapProjections` before demanding the
   unique member's payload. Ordinary maps can report conflicts during named
   access. Preserve `AmbiguousStrictImport` timing and local precedence.
   [Error.hs](../src/DatraTypes/Evaluation/Error.hs) ·
   [Access.hs](../src/DatraTypes/Evaluation/Access.hs) ·
   [Value.hs](../src/DatraTypes/Evaluation/Value.hs)
5. Keep canonical `DeclarationBranchReference` as a structural head plus
   alternative discriminator. `resolveDeclarationBranchReference` uses the
   nearest lexical declaration with that head. Verify the selected branch
   through source/canonical round trips, captured roots, and imports, and
   enforce ordinary admission on the canonical execution path. Use the
   already selected scoped branch directly during rewriting as described
   in step 1.
   [Scope.hs](../app/Evaluation/Scope.hs) ·
   [AST.hs](../src/DatraLanguage/AST.hs) ·
   [CanonicalParsing.hs](../app/CanonicalParsing.hs)

Test different heads sharing a concrete string, same-shaped templates with
disjoint images, an undecided pair, and an unused overlap whose implementations
would fail if forced. Test a declaration with a literal alternative `item 1`
and a template alternative `item %Nat`. Each can have its own inverse, but
their shared string prevents constructing a whole-declaration inverse and
must trigger the shared overlap error. Also cover undecided disjointness
between alternatives and a successful inverse that returns the selected
alternative with its unique capture tuple. Test two map members matching one
key, a string outside a proved image, and source/canonical parity for
shadowing, qualified imports, and closure capture. A test with one unprojectable
declaration should check missing evidence at branch preparation.
[DatraInterpretingTests.hs](../test/DatraInterpretingTests.hs#L1803) ·
[ScopeTests.hs](../test/Datra/Interpreter/ScopeTests.hs#L367)

#### Branches to remove after the proofs are in place

- In `matchEvaluatedTemplate`, remove `matchExactSegments` as a lookup
  enumerator, `nubBy samePrepared`, and the multiple-match arm. The prepared
  inverse owns membership and recovery. In `selectPreparedBranch`, remove
  the traversal that collects matches and the multiple-alternative error arm.
  Its replacement consumes the combined inverse and takes the selected
  alternative and captures from the result.
- Retire `selectTemplateLookupKeys` once the prepared inverse and ordinal
  evidence can supply ranked witnesses. The finite path currently enumerates
  capture tuples and renders their keys. The transfinite path starts from
  a key, tries to recover its captures, and renders them back for validation.
  Replace both with the same operation in `evaluateTemplateLookup`: for
  each key exposed by the scope, apply the proved name inverse, recover its
  source position through the ordinal-family evidence, and order matching
  rows by `foliageMapRankOf`. The lookup consumer owns row selection and
  ordering. The prepared proof owns membership, capture recovery, and any
  exhaustive finite check. Name injectivity and a witness's unique ordinal
  position require distinct evidence.
- The lookup cutover needs the name-side insertion also used by dependent
  `val`. The independent implementation-side insertion recovers captures
  from a produced semantic value and belongs to dependent `val` work.
  A particular name codec may depend on existing `val` evidence, so record
  that dependency at that codec's proof boundary.
- In `selectPreparedDeclaration`, delete the rendered-descriptor-first
  lookup through `canonicalDeclarationDescriptorText` and the
  `PreparedDeclarationDescriptor` selection arm once structural branch
  references own descriptor application. Keep `preparedBranchesView` on the
  original ordinal carrier and carry the selected branch into payload
  evaluation. Dispatch on
  `dependentDeclarationBindingImplementation` directly at the projection
  boundary so the paired `Maybe` queries cannot fall through to an impossible
  third implementation case.
- Remove the literal-name overwrite and duplicate suppression in
  `publishDependentDeclaration` and
  `predeclareDependentDeclarationLets` once shared admission rejects overlap
  between distinct declarations. Lookup in an admitted block can stop at its
  first proved match. Keep the shared conflict check for named projections
  without a disjointness proof and the existing strict-import checks.
- Keep `CandidateHeld` and `CandidateRefuted` in the rewrite scheduler. A
  captured AST can still fail its schema, competing candidates can consume
  different extents of the phrase, and a schema can still await publication.
  These cases remain relevant with a proved string inverse.

#### Remaining evaluator audit

| Path | Finding and verification |
| --- | --- |
| Named access and family projection | The source name path calls `evaluateDeclarationDefinitionActive` for a descriptor. The collection path can build a lazy `declarationFamilyFunction` for the same prepared branch. Compare direct lookup and family lookup with a body that needs capture-local `it`. Both routes should share selected-branch materialization. |
| Multi-branch ordinal projection | `preparedBranchesView` now selects on the original ordinal carrier and evaluates the selected member once. Add coverage for a transfinite position, an ordinal demand whose payload fails, and disjoint alternatives whose formatted descriptions are similar. |
| Function syntax attachment | `attachDeclarationSyntax` reconstructs a string federation from capture schemas. `FunctionSyntax` still has live consumers in `Either` and structural function comparison. Migrate those consumers to the retained typed pattern and insertion evidence before removing the attachment. Test overload separation and function subfederation independently of presentation. |
| Generic map projection | Checked row access distinguishes an absent row from a failed row. The named route's contains callback still reaches `mapMemberByName` and can evaluate a body to see whether it yields an empty map. Characterize when a mapped branch can be known empty without invoking it. |
| Generic name evidence | `prepareGenericBinders` admits exact closed string images and routes their aliases to one witness slot. Extend preparation to consume the shared federation evidence for name images that need a structural membership decision. Preserve the same argument routing, lexical scope, and overlap diagnostic. |
| Declaration-family opening | A source occurrence can become one evaluated declaration per prepared branch, each retaining the whole original head. Opening then rebuilds scopes from those bindings. Test multi-branch imports for branch duplication and retained-source declarations that depend on private lexical bindings before changing ownership. |
| Diagnostic construction | `identifierValueMismatch` and `reportCandidateRejections` require canonical rendering to construct structured diagnostic results. Rendering failure can replace the specification or syntax rejection that triggered it. Test a mismatch whose values lack presentations and keep the original typed cause available to the locale renderer. |

[Expression.hs](../app/Evaluation/Expression.hs) ·
[TypeFamily/Function.hs](../src/DatraTypes/Evaluation/TypeFamily/Function.hs) ·
[Either.hs](../src/DatraTypes/Evaluation/Either.hs) ·
[Scope/DependentDeclarations.hs](../app/Evaluation/Scope/DependentDeclarations.hs) ·
[SyntaxRewriting/Diagnostics.hs](../app/SyntaxRewriting/Diagnostics.hs)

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
- Keep outward publication confined to the owning container. Maps can
  forward finalized declarations and a function body consumes its local
  publications. The regression exercises both in one traversal. Audit which
  consumers actually request a semantic observation. Today `finalizeOrdinary` derives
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

- Verify the request-owned prepared base through `Runtime` and `Main`,
  including standard-library visibility, explicit import layering, and a
  resource that both rewrites and executes. `ModuleInputs.prepareModuleInput`
  already uses the same scope for rewrite and preparation, and
  `Interpreting.Source` retains the typed syntax-environment failure.
  Keep filesystem identity at the loader boundary. Pass the structured
  parse/rewrite cause out of `StandardLibrary` to the locale renderer.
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
- Require four-space indentation per nesting level and spaces-only indentation
  in `*.std` files and in the bundled `libs/std.datra`. This checkout has no
  tracked `*.std` files, and `libs/std.datra` passes the indentation check.
  Preserve line breaks and whitespace inside literals and templates.
  Check that formatting is idempotent and preserves the parsed structure,
  disregarding source locations. Keep the formatting diff separate from
  semantic changes. [std.datra](../libs/std.datra#L28)


### 8. Finish generic projection and retained exports

- The stdlib-independent nested-generic fixture exercises an outer supplied
  bound, ordinary invocation, ordinal and named projection, lazy row bodies,
  and the difference between empty and failing rows. Keep these checks
  through the ordinary evaluator and independent of `public` and
  `_DeclarationEntry`.
- In `createFunctionWithEvaluatedTypes`, separate the callable's required
  domain and codomain from metadata needed only by
  `genericFunctionCoalizedMapView`. `genericFamilyEnvelope` evaluates a body
  for reservation only when a range envelope exists. Check whether named
  projection discovery can defer the ordinal capability to its consumer.
  Audit the fallback between `coalizeNamedOrdinalMapView` and
  `coalizeNamedMapView` against the two projection contracts, and retain
  source position separately from the named member's value.
- The named presence check currently reaches `mapMemberByName` and may
  invoke the mapped body to establish whether a row was filtered out. Reuse
  its result when a consumer goes on to demand that row. Skip body evaluation
  only when structural evidence decides membership or absence. Keep typed
  failures on checked rows and share the prepared invocation.
- Add a separate declaration-family export fixture through ordinary module
  opening. Export a subset while retaining a visible declaration's closure
  over a private helper. The importer can use the exported declaration and
  has no direct selection of the private helper. Exercise optional names,
  specification in both directions, and subfederation on any ordinary map
  filtering operation involved.
  [FunctionTests.hs](../test/Datra/Interpreter/FunctionTests.hs) ·
  [Expression.hs](../app/Evaluation/Expression.hs)

### 9. Finish generic name and telescope evidence

The written domain is the single source of generic introductions.
`FunctionTypeExpression` stores the written domain and codomain, and
`prepareGenericBinders` derives an ordered telescope with positions local
to that preparation. `&` and `^` share argument routing and
`evaluateGenericBound`. Names admitted by one binder address one witness
slot. The protection boundary remains in `prepareProtectedDomain` and
the return handoff.

1. Generalize `prepareGenericBinders` beyond its current exact closed
   string images. Retain a proved name-federation capability and allow
   argument routing, inference, and lexical resolution to consume it.
   Reuse the disjointness operation from step 3 for generic peers and
   ordinary identifiers in function scope, with structural providers and
   the same `OverlappingNames` error for overlap or an undecided comparison.
   Preserve `GenericIntroductionOutsideFunctionType` and
   `ForwardGenericBoundReference` for their existing triggers.
2. Replace `staticGenericDomain`'s name-based substitution with scoped
   preparation that preserves the actual telescope entry. Inspect
   `compileParametersWithGenerics` for any remaining rediscovery of the
   binder from a lowered name and preserve earlier-bound visibility,
   nested shadowing, private inference, and optional-name routing. Ordinary
   domain annotations can still refer to an introduction appearing later
   in the written domain.
3. Extend stdlib-independent tests to non-literal name images, disjoint and
   undecided comparisons, nested shadowing in actual evaluation, and
   source/canonical behavior through the same function. Include a mixed
   telescope where an `&` bound inherits protection from an earlier `^`,
   a protected closure or dependent argument that tries to escape, and a
   closed public result that can leave the body. Test ordinary and projected
   invocation under that policy.
   [FunctionType.hs](../src/DatraTypes/FunctionType.hs) ·
   [FunctionArguments.hs](../src/DatraTypes/Evaluation/FunctionArguments.hs) ·
   [Overload.hs](../src/DatraTypes/Evaluation/Overload.hs) ·
   [GenericProtection.hs](../app/Evaluation/Scope/GenericProtection.hs)

## Expression evaluator module boundaries

`Evaluation.Expression` should dispatch on AST forms, direct evaluation of
child expressions, and pass the current scope, reduction context, and
evaluation identity to the operation that owns each form. Remove any forwarding
export as its caller moves to the owning module. Reuse the existing interpreter
operation for recursive evaluation at an explicit lexical scope. Keep the
dispatch module above its dependencies so the split introduces no import cycle.

| Responsibility | Destination and extraction order |
| --- | --- |
| Text lookup and row ordering | `Evaluation.Expression.Lookup` owns template selection and checked lazy rows. The expression dispatcher supplies name presence and resolution. The template module owns preparation shared by lookup and declaration branches. |
| Declaration selection and lexical visibility | Extend `Evaluation.Scope.DependentDeclarations` with prepared-branch selection and complete-family opening. Give the name resolver a single selected-branch operation for `contains`, named selection, and ordinal selection where their demands agree. Delete the competing descriptor routes and lookup reconstruction as part of the move. Iterate on scope/frame construction in the existing scope modules. |
| Block execution and contextual scope | `Evaluation.Expression.Block` owns `ExpressionBlock` and `WithExpression` execution. Move contextual declaration setup and lexical level access under `Evaluation.Scope`. Let the module loader reach the existing executor and declaration-family opening through the final explicit scoped-evaluation boundary. |
| Function evaluation and generics | `Evaluation.Function` owns ordinary application, including argument preparation, overload selection, invocation, and result checking. Move function creation into that boundary next, then extract telescope validation and witness inference once their common inputs are explicit. Share the selected invocation through ordinary application, native declaration application, and projected generic calls. Move the generic map projection with the witness selection that defines it. Verify the construction and projection split with the isolated nested-generic fixture. |
| Structural closure and recursive identity | Keep collection in `Evaluation.Closure` and move its lexical resolver out of the expression dispatcher when actual declaration occurrence identity is available. Move the recursion detection with that resolver. Audit the name-plus-AST resolution key and the equality scan for function self before moving either. |
| Specification diagnostics | Keep protected execution and operand interpretation at the expression boundary. Move typed mismatch recognition next to specification and subfederation decisions. Render diagnostic operands in the diagnostic layer. |

Lookup is a small extraction because its application logic needs only two
lexical operations. Declaration and function extraction should follow the
structural selection and identity changes. Moving the existing textual
descriptor pipeline or the parallel source and evaluated selection routines
wholesale would preserve the responsibilities that are currently intertwined.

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
  and exercises both module modes with a qualified captured root. Verify that
  a block carried by `_e` survives delegation and executes only at the
  applicable boundary. Check source and canonical-AST parity and the
  existing eval/build grouping contract at the CLI.
- Re-run the bounded production command through the explicit host input,
  raw parse and rewrite, outer block, singleton `Std` selection, and one
  inner execution. Capture the causal typed result and
  distinguish a known missing library hook from an earlier boundary
  regression. Run the broader parser, interpreter, and CLI suites with
  per-suite bounds and record any remaining stdlib-dependent failures.
- Remove transient tracing and superseded callers as each replacement lands.
  The resulting paths should have one structural syntax matcher, no unbounded
  row search over a filtered lookup, no presentation-based capture recovery,
  and no repeated preparation of the same base scope within a request.
