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
- **Names are disjoint within a declaration block.** Admission compares the
  accepted string federations of distinct declarations in the same block.
  Two declarations overlap if they accept the same concrete string. An
  overlap or an undecided disjointness check is rejected through the same
  overlap diagnostic. Ordinary lexical precedence still applies across blocks.
- **Each declaration has one proved name inverse.** The proof covers the
  whole declaration, including all alternatives. A string in its image
  recovers exactly one alternative and one valid capture tuple.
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

The production trace completed raw parsing and host setup. During rewriting,
the selected `begin` candidate was evaluated through a generated
`FunctionApplication` over `MapAccess (MapAccess (Lookup (StringTemplate ...)) ...)`.
That observation returned `InjectiveValueConstructionNotImplemented`, and
rejection led back into repeated matching of the large application. An isolated
probe with only the ordinary `datra` host installed reproduced the same error
by evaluating the generated `begin` string template over `_Block?` and `_Expr`.
It occurs during pointwise string conversion before named lookup. Invoke the
selected branch using its prepared capture evidence. A branch reference that
survives into the canonical AST must carry structural selection information
and resolve through the ordinary lexical declaration system. That preserves
canonical-AST execution without requiring a proof for a synthetic string image.
Only an error caused by an operation that needs the actual insertion proof
counts as a `val` blocker.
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
- Keep dependent `val` proof work in its own review. A supported capture codec
  is evidence for recovering that capture. Admitting a dependent `val` also
  requires independent name and implementation insertions with retained
  witnesses. Preserve the documented unsupported outcome until both proofs
  exist. Cover ordinary capture-free `val` and presentation-independent
  shadowing during this refactor.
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
   `matchEvaluatedTemplate` and `selectTemplateLookupKeys` consume the proved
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
4. Replace `OverlappingDependentDeclarations` and `NamedFieldAmbiguous`
   with one shared typed overlap error and one diagnostic. Both a proved
   overlap and an undecided comparison reject admission through that error.
   Include the conflicting providers and a concrete string when one is
   proved. For an undecided comparison, say that disjointness could not be
   established. Carry the same typed cause through syntax and interpretation
   wrappers. Route `resolveIdentifierAccess`, `dependentDeclarationMemberByName`,
   `namedAccessValue`, and `appendNamedMapProjections` through the same
   conflict handling. Determine distinct matching members by name before
   demanding the unique member's payload. Ordinary maps can still expose
   the conflict during named access. Preserve existing `AmbiguousStrictImport`
   timing and local precedence.
   [Application.hs](../src/DatraLanguage/Diagnostics/Application.hs#L54) ·
   [Error.hs](../src/DatraTypes/Evaluation/Error.hs#L101) ·
   [Expression.hs](../app/Evaluation/Expression.hs#L1653) ·
   [Access.hs](../src/DatraTypes/Evaluation/Access.hs#L542) ·
   [Value.hs](../src/DatraTypes/Evaluation/Value.hs#L935)
5. During rewriting, `candidateReturn` should pass the selected
   `ScopedDependentDeclarationBranch` and prepared captures directly to
   evaluation. For canonical output, retain the structural head and its
   branch discriminator in `DeclarationBranchReference`. Remove
   `declarationReferenceOccurrence` and the same-head counting in
   `scopeDependentDeclarationBranches`. `resolveDeclarationBranchReference`
   should resolve the declaration through ordinary lexical precedence, then
   select its recorded branch. Update `declarationBranchApplication`, the
   canonical printer and reader, and their round-trip tests together. Carry
   captured roots through the existing closure and import machinery. The
   serialized reference still requires ordinary admission and preparation
   of the selected declaration.
   [SyntaxRewriting.hs](../app/SyntaxRewriting.hs#L223) ·
   [Scope.hs](../app/Evaluation/Scope.hs#L80) ·
   [AST.hs](../src/DatraLanguage/AST.hs#L223) ·
   [StringInterpolation.hs](../src/DatraTypes/StringInterpolation.hs#L92) ·
   [CanonicalParsing.hs](../app/CanonicalParsing.hs) ·
   [Pretty.hs](../src/DatraLanguage/Pretty.hs)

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
- In `selectTemplateLookupKeys`, replace the finite enumeration and separate
  transfinite path with one path once preparation supplies ranked witnesses. Remove
  `collectFiniteMatch`, its duplicate-key comparison, and `verifyPosition`'s
  render-back comparison. Invert the key, use its proved source position,
  and sort by `foliageMapRankOf`. Keep any exhaustive finite check at proof
  construction. Name injectivity alone does not prove that a generic ordinal
  view gives a witness a unique position. Establish that property in the
  prepared lookup capability before removing position validation.
- In `selectPreparedDeclaration`, delete the rendered-descriptor-first
  lookup through `canonicalDeclarationDescriptorText` and the
  `PreparedDeclarationDescriptor` selection arm once structural branch
  references own descriptor application. In `preparedBranchesView`, remove
  `selectedAt`'s second lookup via `namedMemberName` and carry the ordinal
  selection into payload evaluation. Dispatch on
  `dependentDeclarationBindingImplementation` directly at the projection
  boundary so the paired `Maybe` queries cannot fall through to an impossible
  third implementation case.
- Remove the same-head counting from `scopeDependentDeclarationBranches`
  and the occurrence field from `DeclarationBranchReference` and its
  canonical encoding. Keep the discriminator for an alternative within the
  selected declaration. Remove the literal-name overwrite and duplicate
  suppression in `publishDependentDeclaration` and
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
| Multi-branch ordinal projection | `selectedAt` obtains a `NamedMember` at a position and reselects it using `namedMemberName`. The first projection can already have evaluated the member. Carry the selected branch and position witness into one demand for the payload. Check overlapping rendered names and a failure or expensive computation behind the ordinal. |
| Function syntax attachment | `attachDeclarationSyntax` reconstructs a string federation from capture schemas. `FunctionSyntax` still has live consumers in `Either` and structural function comparison. Migrate those consumers to the retained typed pattern and insertion evidence before removing the attachment. Test overload separation and function subfederation independently of presentation. |
| Generic map projection | The unnamed ordinal route converts `Left` from `build` into an absent member. The named route's contains callback also reaches `mapMemberByName` and can evaluate a body to see whether it yields an empty map. Preserve checked access, then characterize when a mapped branch can be known empty without invoking it. |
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
| Block execution and contextual scope | Put execution of `ExpressionBlock` in its own evaluator and keep exactly one executor. Move the contextual declaration setup and lexical level access under `Evaluation.Scope`; leave `WithExpression` strict-peer composition at the scope boundary. The module loader calls the block executor and declaration-family opening directly. Keep an explicit scoped-evaluation operation available to the executor for evaluating the yield. |
| Function evaluation and generics | `Evaluation.Function` owns ordinary application, including argument preparation, overload selection, invocation, and result checking. Move function creation into that boundary next, then extract telescope validation and witness inference once their common inputs are explicit. Share the selected invocation through ordinary application, native declaration application, and projected generic calls. Move the generic map projection with the witness selection that defines it. Keep its checked row access. |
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
