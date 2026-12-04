# Standard library hang and semantic-boundary refactoring plan

## Refactoring goals

- Fix the immediate preparation failure through the ordinary rewrite,
  evaluation, and module boundaries. The expected stdlib checkpoint is the
  existing `UnknownIdentifier "let_body"` error at its first real demand.
  Cover the repaired boundaries with fixtures independent of the standard
  library and record the first causal failure the full library reaches.
- Preserve the lexical provider of selected declaration branches through
  syntax expansion, closure construction, canonical execution, and module
  opening. Keep `_e` as a structural `_Expr` capture and execute a yielded
  block only at the applicable boundary. Verify capture forwarding in the
  delegated `begin _b yield _e` implementation separately.
- Delete stale paths as their replacements become usable. Audit each caller
  of a duplicated selector, compatibility projection, or render-and-recover
  path. Move the caller to the operation that owns the required structure or
  evidence, then remove the superseded path in the same change. Preserve
  independent behaviors and migrate their tests to the surviving path.
- Remove the render-and-reparse path from declarative syntax matching.
  Match source-order AST regions directly and preserve grouping, logical
  breaks, capture ownership, and the unconsumed suffix.
- Keep application continuation in `SyntaxRewriting.Stack` and source-line
  splitting in `DatraLanguage.Application`. Remove `SyntaxRewriting.PostRewrite`
  so one scheduler owns candidate acceptance and operand composition.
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
before evaluating the user expression. The expected first failure in a
terminating run is `UnknownIdentifier "let_body"` at an actual use of the
`let` implementation. Record the declaration and boundary that demanded the
actual first failure and verify the terminal outcome after scheduler retries
settle. The module gate uses the reduced `Std` fixture through the ordinary
`datra` input, declared `begin`, outer block execution, `Std` selection, and
one inner execution. Implementing new stdlib hooks and restoring `public`
are outside this refactor.

Run from `datra-haskell` after building the executable:

```sh
runner=$(cabal list-bin exe:datra-haskell --enable-tests --offline)
env datra_haskell_datadir="$PWD" timeout 4s "$runner" eval --source '0' -o -
env datra_haskell_datadir="$PWD" timeout 3s "$runner" eval --no-std --source '"ok"' -o -
```

The stdlib command exits 124 and the no-stdlib command prints `"ok"`.
The production run reaches `rewriteResourceSyntaxLocated` and times out
before `prepareModule`. Keeping the stdlib through `InhabitedList` reaches
module preparation. Adding the next declaration, `let val Just`, exceeds
the short rewrite budget. The bounded observation trace shows repeated
capture and return observations and can reach `UnknownIdentifier "begin"`
when this prefix finishes. An intermediate observation of `let_body` as
blocked is not a terminal stdlib outcome. Reduce the repeated candidate
work and verify which original declaration still needs the correct syntax
path after retries settle.
Reduced probes using the ordinary `datra` declaration establish distinct
outcomes.

- A scalar `yield` constructs an `ExpressionBlock` and returns the string on
  explicit execution. Both grouped and explicitly qualified nested `begin`
  forms construct an outer block whose first execution returns the inner
  block. The inner execution resolves an outer local through its closure.
  These cases also run after a canonical AST round trip and with a different
  `datra` binding supplied by the execution caller.
- The `Std := (begin … yield this)` skeleton constructs the outer block and
  exports one `Std` declaration holding the inner block. Inner execution
  resolves `this` to its own declarations. The module fixture verifies that
  unqualified import exposes the inner members and qualified import retains
  the outer `Std` declaration.
- A flat `begin` with two literal declarations rewrites to a
  `DeclarationBranchApplication` with one block slot and one yield slot.
  The focused regression verifies that evaluating the rewritten program and
  its canonical AST both export the two declarations through `this`.
- A source rule forwards `_b` and `_e` through a selected native `begin`
  in both rewritten source and canonical AST execution. An unused forwarding
  definition leaves the invocation deferred. The named `_Block?` slot carries
  `()` when omitted, while a block-producing `_e` remains an expression
  until execution. The full library's first causal blocker still needs to be
  established.

Separate structural `ExpressionBlock` fixtures also verify that constructing
`this` and selecting a literal sibling succeed with an unused failing body
or a failing template schema. Complete-family enumeration currently forces
each failure. An exact request for the affected declaration reports its
typed cause. This isolates family enumeration from the source capture issue.

Supply the ordinary `datra` declaration in these probes because
`ast --no-std` on the library file omits it.
[StandardLibrary.hs](../app/StandardLibrary.hs) ·
[SyntaxRewriting.hs](../app/SyntaxRewriting.hs)

| Focused gate | Current result |
| --- | --- |
| Declaration branch operations, generic syntax, normalization, and rewrite-stack transitions | 43/43, including all 39 stack cases. Covers structural capture extents, rejected operand grouping, residual arguments and logical lines, lexical branch and capture-schema selection, observation reuse on publication, nested `begin`, supplied and omitted forwarded captures, same-head providers, and the host-backed `Std` module. |
| Nested generic construction, domain ownership, scope protection, strict imports, and module preparation | 39/39. Includes named row absence versus failure, aliases targeting one slot, protected `^` results, and contextual depth through `with`. |
| Shared diagnostic and identifier-name decisions | 2/2. |
| Structural closure collection | 17/17. Includes distinct scopes and slots, contextual recursion, paired surface and private contextual names, and source-order capture. |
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
- **`with` extends lexical visibility and preserves contextual depth.**
  The direct body sees the caller's `_this` and `_it` levels. Executing an
  operand block can introduce its own levels for that execution. A function
  call in the resulting lexical scope introduces its usual body levels.
  Each level owns both spellings of its role. Closure collection treats
  `this` and `_this`, and `it` and `_it`, as paired bindings. Explicit depth
  access still accounts for the levels introduced by the enclosing syntax.
- **Rewrite effects have an owner and a time.** Block-wide `let` predeclaration,
  source-order publication, nearest declaration-frame wake-up, and
  candidate-local capture continuations remain distinct. A finalized child may
  publish declarations or structurally named arguments. Capturing a declaration
  in a pattern does not publish it. A scoped source opens after it finalizes.
- **Capture and matching preserve structure.** After parsing, syntax matching
  works on source-order AST regions with their original grouping and layout.
  A composition can retain a region as one operand while still visiting its
  contents. Only the boundary's owning operation consumes the grouping or
  capture delimiter. Atlas coalization is the evaluated operation for
  retaining an Atlas as a one-page operand.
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

1. Fix capture-slot preservation and lexical branch provenance. Use the
   reduced fixtures in step 1 to drive the closure and module work in steps
   6 and 7. Take the delegate, selected invocation, structural matcher,
   and retry ownership in separate changes. See steps 1, 4, and 5.
2. Build the string-federation disjointness decision and a whole-declaration
   inverse. Use that evidence for block admission and lookup, then remove
   descriptor selection and the separate finite/transfinite lookup paths.
   See steps 3 and 2.
3. Finish complete-family ownership and module exports on top of the branch
   provenance work. Use the verified occurrence, recursive back-edge, and
   contextual depth behavior to check source and canonical portability.
   Move lexical selection and declaration projection out of
   `Evaluation.Expression` as their consumers converge. See steps 6 and 7.
4. Move function construction out of `Evaluation.Expression` with the
   function-body closure regression. Finish generic name and projection
   evidence in the function modules. See steps 8 and 9 and the
   module-boundaries section.
5. Audit the codebase for stale paths left by these refactors and remove
   them. Follow callers across parsing, syntax rewriting, scheduling,
   evaluation, closure and module opening, and canonical AST execution.
   Look for duplicate selectors or representations, compatibility paths,
   eager evaluation or serialization, render-and-recover loops, and
   declaration logic split by cardinality. Move live callers and regressions
   to the operation that owns the structure or proof, then delete the
   superseded path in the same change. Verify each surviving behavior at
   its owning boundary and exercise the affected production entry points.

### 1. Preserve selected branches through closure and delegation

- `DeclarationBranchApplication` carries the selected branch reference and
  ordered syntax capture slots through traversal and canonical encoding.
  Normalize the expression within each slot. The slot is the syntax-level
  boundary corresponding to a single operand in coalization. It keeps the
  original expression, including any author-written `Coalization`, for its
  capture consumer. Use ordinary coalization when constructing Atlas values
  that require that operation. Ordinary function arguments and sequence
  flattening use their existing semantic paths.
- `DeclarationBranchReference` carries the structural provider of a branch
  selected through an explicit open. Qualified callee resolution prefers
  that open and keeps the capture slots in the caller's scope. An
  `EvaluatedExpressionBlock` retains the evaluated bindings reached by its
  provider expressions. Block execution installs those bindings and its
  structural source captures in the isolated scope. Canonical AST encodes
  the provider expression separately from the capture slots. Replace the
  current `@` map access spelling, which duplicates `[]`, and reuse it
  for the standalone canonical string form for provider-qualified syntax.
  In `datra@(begin ... yield ...)`, read the inner body using `datra` as
  its declaration provider. Keep the caller's lexical scope and contextual
  depth. Test an inner reference to a caller-local binding and verify that
  qualification preserves `_this 1` and `_it 1`.
  [Pretty.hs](../src/DatraLanguage/Pretty.hs)
- Finish occurrence-based selection for source providers and for computed
  opens whose source expressions are equal in different lexical scopes.
  Preserve the provider obtained by the open across closure construction
  without repeating its computation. Keep the branch ordinal relative to
  that provider, and keep live scopes, callbacks, and runtime occurrence
  numbers out of canonical artifacts.
- `ObserveSelectedBranch` invokes the `ScopedDependentDeclarationBranch`
  chosen by the matcher. Canonical evaluation resolves its structural
  reference before entering the same preparation and invocation path through
  `Evaluation.Declaration`. Capture targets use the declaration's family
  scope, and captures use the caller's scope. `DeclarationCapture` carries
  checked structural slots or observed semantic values. Raw canonical slots
  prepare at invocation, and a type-only observation of a comparison leaves
  its concrete value to the argument consumer. Ordinary identifier
  applications still use lexical access and its strict-import and protected
  shadowing checks.
- Source `begin _b yield _e` binds the template names only in its
  implementation. Rewrite selection can retain the host branch before the
  named captures are supplied. Invocation uses the prepared slot schemas and
  retains structural bindings with their caller scopes. Native `begin` and
  the stdlib rule both declare `%(_b : _Block?)`. The existing structural
  matcher retains one slot and supplies `()` for an omitted block. Test an
  unused delegate, a supplied block, omission, and scalar and block-producing
  yields through source and canonical AST execution.
- Re-run the bounded production command after each boundary fix. Distinguish
  a raw or unfinished `def` entry from an actual need for `let_body`. Use
  reduced fixtures to audit `val`, `do`, generic declarations, and recursive
  declarations that the missing hook prevents the production run from
  reaching. Keep unsupported `val` evidence separate from stale paths and
  remove temporary tracing after verification.
  [SyntaxRewriting.hs](../app/SyntaxRewriting.hs) ·
  [Closure.hs](../app/Evaluation/Closure.hs) ·
  [Block.hs](../app/Evaluation/Expression/Block.hs) ·
  [Expression.hs](../app/Evaluation/Expression.hs) ·
  [Module.hs](../app/Evaluation/Module.hs)

Use the following explicit-host fixture for the nested interpreter regression.

```text
datra.(
    begin
        x := "unused"
    yield (begin
        y := "also unused"
    yield "inner")
)
```

Run it through `parseDatraRawLocatedWithSourceName`,
`rewriteResourceSyntaxLocated`, and `evaluateExpressionInScope`. Assert that
construction produces the outer block, one explicit execution returns a
block, and the second returns `"inner"`. Replace the whole yielded expression
with `"scalar"` for the control. Add a qualified inner open and a case with
same-head declarations in different lexical scopes to test provider
selection, and repeat the nested case after canonical AST encoding and
decoding under the same explicit inputs. Drive `prepareModule` with the
`Std` skeleton in step 7.

The capture-slot regression uses a flat, two-declaration fixture.

```text
datra.(
    begin
        x := "a"
        y := "b"
    yield this
)
```

At rewrite completion assert two slots, one block with both declarations
and one yielded expression. After canonical encode and decode, construct
and execute the block once, then select `x` and `y` through its ordinary
declaration family. Repeat with zero and one body entry and with a non-`begin`
syntax declaration whose first capture is a map. Preserve ordinary map
flattening in a separate assertion.

### 2. Make textual lookup finite by construction

- `evaluateTemplateLookup` already selects keys before constructing checked
  lazy rows. `scopeLookupKeys` supplies deduplicated singleton names, and
  row access resolves the selected declaration on demand.
  `prepareFiniteTemplateNameInverse` checks the whole finite source for
  collisions and records the typed tuple and its source position. For a
  transfinite source, `selectTemplateLookupKeys` still recovers candidates
  through the matcher and checks them by rendering forward. Supply a
  structural name insertion for these sources before removing that path.
  [Template.hs](../app/Evaluation/Expression/Template.hs) ·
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
- The stdlib-free finite lookup regressions exercise zero matches, product
  order, out-of-range access, collisions outside the visible scope, and
  deferred payload failures through the normal evaluator. Test sparse
  transfinite keys in existing Cantor-diagonal order, a key with no valid
  witness in an infinite family, and overlapping providers. The existing
  foliage-order test uses
  `runProgram`, so add a stdlib-free equivalent with evaluated capture domains.
  [DatraInterpretingTests.hs](../test/DatraInterpretingTests.hs#L1677)

### 3. Consolidate template evidence and declaration selection

Track proof blockers by the operation that actually requires the proof.
Admitting a dependent `val` requires both the name and implementation
insertions. Constructing a non-total pointwise string image also requires
its insertion. In both cases the matcher and capturer must receive the inverse
and its witness as evidence. A decimal parser or a successful renderer is
insufficient evidence. A key outside a proved image is a non-match.

Computed names and interpolation consume `CanonicalAsciiString`. Character
map decoding belongs at operations that already have a string, such as
slicing and concatenation. A singleton natural may be a valid character
code, but its numeric identity gives name matching no string evidence.
When the prepared inverse takes over, carry the selected capture from its
evidence through argument preparation. This removes the rendered equality
check in `canonicalCaptureCandidates` and avoids erasing unavailable proof
or evaluation failure into a missing match.
[Eval.hs](../src/DatraTypes/Evaluation/Eval.hs) ·
[ToString.hs](../src/DatraTypes/Evaluation/ToString.hs)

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
  `withFunctionSyntax` carries the original `EvaluatedStringTemplate` to
  the function subfederation and overload decisions. Type checks over its
  structural capture schemas do not demand a textual name insertion.
  Expose normalized template segments as `NonEmpty` or through folds,
  converting to a list only at consumers which genuinely accept an empty
  sequence.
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
2. `decideStringNameOverlap` keeps one decision for disjointness, a shared
   string with membership evidence on each side, or an undecided result.
   It uses `selectFederationMember` for concrete witnesses, exhausts a proved
   finite side, and rejects incompatible required prefixes or suffixes in
   open images. Retain this decision through declaration admission and
   extend the terminating structural rules as prepared name images require
   them. `identifierNameDisjointness` already consumes the shared decision
   for evaluated generic name federations.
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
5. Keep canonical `DeclarationBranchReference` structural. Resolve the head
   and alternative discriminator within its lexical provider as described in
   step 1. Verify the selected branch through source/canonical round trips,
   captured roots, and imports, and enforce ordinary admission on the
   canonical execution path. Use the already selected scoped branch directly
   during rewriting.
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
  evidence can supply ranked witnesses for every supported source. Replace
  the remaining split with one operation in `evaluateTemplateLookup`: for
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
- Delete `replaceDeclaration`, the literal-name overwrite used by
  `publishDependentDeclaration`, once shared admission rejects overlap
  between distinct occurrences. Remove the parallel duplicate suppression in
  `predeclareDependentDeclarationLets` and preserve one occurrence across
  predeclaration and publication of the same `let`. Lookup in an admitted
  block can stop at its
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
| Member invocation | `evaluateDependentDeclarationMemberActive` packs selected values into `makeArgumentativeMap`, then overload preparation extracts and aligns them. Prepare ordered witnesses directly once the name inverse supplies admitted slots. `evaluateDependentDeclarationPayload` builds an argumentative map when applying a callable and keeps the contextual argument deferred until `it` is used. Check whether `contextualCaptures` can reuse the prepared annotations and named bindings without specifying them again. |
| Multi-branch ordinal projection | `preparedBranchesView` keeps the capture ordinal family behind `namedProjectionOrdinal`. Collection and direct name operations can proceed with structural schemas that supply no ordinal family. Add coverage for a transfinite position, an ordinal demand whose payload fails, and disjoint alternatives whose formatted descriptions are similar. |
| Function syntax attachment | `withFunctionSyntax` retains the same typed template prepared for the declaration. Check overload separation and function subfederation without rendering a name image. Use the proved insertion separately when a caller needs textual matching. |
| Generic map projection | Checked row access distinguishes an absent row from a failed row. The named route's contains callback still reaches `mapMemberByName` and can evaluate a body to see whether it yields an empty map. Characterize when a mapped branch can be known empty without invoking it. |
| Generic name evidence | `prepareGenericBinders` admits exact closed string images and routes their aliases to one witness slot. Extend preparation to consume the shared federation evidence for name images that need a structural membership decision. Preserve the same argument routing, lexical scope, and overlap diagnostic. |
| Declaration-family opening | `dependentDeclarationFamilyForScope` calls projection while listing complete declarations. `evaluatedDeclarationForBranch` can force a capture-free body and emit one evaluated declaration per branch with the whole original head. `dependentDeclarationsForValue` then turns the results back into bindings. Retain one complete declaration per lexical occurrence, including its provider and alternatives. Keep body and schema demand with the operations that require them. Test multi-branch imports and private lexical dependencies in step 7. |
| Diagnostic construction | `identifierValueMismatch` provides the more specific diagnostic when its two presentations are available and preserves the original specification failure otherwise. `reportCandidateRejections` can still replace a syntax rejection with a presentation failure. Keep that typed rejection available to the locale renderer. |

[Expression.hs](../app/Evaluation/Expression.hs) ·
[TypeFamily/Function.hs](../src/DatraTypes/Evaluation/TypeFamily/Function.hs) ·
[Either.hs](../src/DatraTypes/Evaluation/Either.hs) ·
[Scope/DependentDeclarations.hs](../app/Evaluation/Scope/DependentDeclarations.hs) ·
[SyntaxRewriting/Diagnostics.hs](../app/SyntaxRewriting/Diagnostics.hs)

Cover the member-invocation change with the same multi-capture declaration
accessed by name, by ordinal, and through an ordinary callable. Include named
and unnamed captures, an optional slot, contextual `it`, and an
implementation returning a callable. Check that a plain payload reaches its
result without forcing an argumentative-map union. Each caller should use the
same prepared bindings for the same accepted tuple while retaining its own
argument and result contract.

### 4. Replace parser rematerialization with a structural matcher

- `SyntaxRegion` owns the source-order projection of parsed syntax,
  including cursor movement, literal spelling and whitespace, and extraction
  of original operands or structurally clipped subtrees. It uses source
  pretty-printer spellings for operators and whole atoms. The declarative
  matcher carries each `MatchedCapture` with the actual extent of its
  region. Whole captures finish at that boundary, and proper captures can
  enter the rewrite stack. Keep exact textual matching for runtime string
  inversion. Use the same structural segment matching for constant heads
  and computed head patterns as their typed contracts converge.
  [Matching.hs](../src/DatraTypes/StringInterpolation/Matching.hs) ·
  [Application.hs](../src/DatraLanguage/Application.hs)
- Use a shared notion of a whole AST region wherever a parent can splice its
  children. This is coalization at the AST composition boundary. The parent
  sees one operand while recursive rewriting, closure collection, and
  capture validation can still inspect its contents. Keep the boundary kind
  explicit so source grouping, capture slots, and Atlas value coalization
  can be consumed where each contract requires it. Introduce a shared
  representation when more than one composition needs it. Derive which
  regions can splice from the parent operation.

  | Boundary | Who may open or splice it |
  | --- | --- |
  | `SyntaxBoundary` | Parentheses protect an operand during source projection, application and arrow binding, and sequence composition. Retain the group until its parent has composed it. Lower the marker once the chosen AST structure carries the grouping. |
  | `DeclarationBranchApplication` | A capture slot holds one structural region even when that region contains several declarations. The selected invocation receives the ordered slots. Rewriting and canonical normalization operate inside each slot independently. |
  | `UnresolvedApplication`, `MapSequence`, and `AtlasMap` | The application spine and sequence constructors each expose their own ungrouped operands. Reuse the region operation for longest-prefix selection, fallback, and sequence installation, while preserving logical breaks and the different composition rules. |
  | `FunctionBody` and `ScopedExpression` | A body introduces declaration ownership or scoped visibility. Splice rules may describe their position in a containing phrase; existing scope and publication operations still govern their children. |
  | `Coalization` | The authored `><` expression reaches `coalizeValue`, which changes Atlas page decomposition. Argument and specification consumers may inspect its operand under the value contract. AST grouping and capture delimiters use syntax operations. |

  `rawApplicationPhrase` sees `(f g) h` as two operands and `f g h` as
  three. The logical renderer emits the same string for both. Use these as a
  structural matcher regression, alongside `f (g h)`, a grouped capture
  whose contents resemble the template delimiter, and a residual suffix.
  Exercise a grouped function as the last member of a domain and the
  corresponding ungrouped arrow through `delimitedSequenceExpression`.
  [Parsing.hs](../app/Parsing.hs) ·
  [Source.hs](../src/DatraLanguage/AST/Source.hs) ·
  [Coalization.hs](../src/DatraTypes/Evaluation/Coalization.hs)
- `IdentifierApplicationMatcher` requires an actual identifier head and
  stays within one logical line. Reuse the structural region operations as
  the two matcher modes converge. `SyntaxRewriting.Stack` runs anchored
  operand candidates through the same capture and acceptance machinery as
  whole-phrase candidates. Only acceptance commits the matched extent.
  Exhausting the operand candidates returns to the original first operand.
  `splitApplicationLine` separates the next logical line so application
  completes before sequence traversal continues. Preserve candidate order,
  precedence, whitespace, and grouping through resource rewriting. Cover
  typed refutation, an accepted operand with a residual argument, a logical
  line continuation, and an operand that wakes after publication while
  retaining the function's named bindings.
- Audit grammar boundaries that the textual matcher can cross or split.
  Compare a literal adjoining an interpolation, an infix operator with a
  grouped operand, and a logical line break followed by an unconsumed
  declaration. Use original token spans where the template contract admits
  lexical matching. Specify which region owns a split before allowing an
  AST capture to cross a token or grouping boundary.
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

- The active candidate attempt owns finalized capture results. Its selected
  AST is composed from those results, and acceptance hands the completed
  prefix and return observation to the application or sequence continuation.
  `CandidateContinuation` retains its effective scope so completing a slot
  applies only the new effects. Replay the retained effects when the outer
  declaration frame changes.
  Preserve nested subcapture ownership and discard attempt-local evidence on
  rejection. Put counters in focused tests for repeated-looking captures,
  accepted syntax with residual operands, and rejected alternatives.
  [Types.hs](../app/SyntaxRewriting/Types.hs#L105) ·
  [Stack.hs](../app/SyntaxRewriting/Stack.hs#L735)
- Keep the private scheduler node IDs and index a suspended request by its
  attempt, role, occurrence, and missing declaration. `CandidateBlocker`
  retains its `SyntaxObservationRequest`, including the selected branch for
  return observation. `wakeResolved` retains the capture target, captured
  value, and return observations for the resumed attempt. Rebase the target
  check with the capture continuation's effects. An observed capture value
  reaches the branch invocation and diagnostics through the same stored
  result. Trace retry progress when the missing name changes, terminal
  failure, and isolation across nested frames and rejected candidates.
  [SyntaxRewriting.hs](../app/SyntaxRewriting.hs#L223) ·
  [Stack.hs](../app/SyntaxRewriting/Stack.hs#L750)
- Keep outward publication confined to the owning container. Maps can
  forward finalized declarations and a function body consumes its local
  publications. `ordinaryTraversalPublications` is the live accumulation
  path. Replace it only when owned publication effects cover those callers.
  `openFinalizedScopedSource` consumes the finalized source observation.
  When a selected prefix leaves residual syntax, the completed expression
  supplies its own observation before opening. `finalizeOrdinary` derives
  named bindings from semantic evaluation. Request observations where their
  effects are needed. Test one evaluation of a scoped-source opening,
  zero observations of an unused finalized body,
  and one return observation per relevant publication transition. Cover
  plain `this`, finalized named values, and finalization inside a capture.
  Keep the ordinary publication mechanism independent of particular spellings.
  `decideCandidate` consumes the captured expression's semantic observation.
  A bare unresolved identifier remains eligible for a publication retry.
  Contracts that accept an identifier's syntax use structural capture
  preparation.
  [SyntaxRewriting.hs](../app/SyntaxRewriting.hs#L195)
- Keep one set of neutral-element and singleton rules in `sequenceFrom`
  and `expansionFrom`.
  `finalizeOrdinaryShape` first composes source sequence members and then uses
  those rules. A grouped child stays whole until the parent composes it.
  `normalizeExpression` is the single AST normalization entry point. It
  uses the shared child traversal, with canonical
  access to identifier and branch-selector syntax. Its local rules apply
  only where the node changes shape. Alternatives keep their order and
  share their already-normalized right subtree. Blocks and function sources
  apply `normalizeExpression` through the declaration traversal.
  Keep grouped `a; (b; c)`, flat `a; b; c`, insignificant
  empty and singleton groups, and explicit `a; >< (b; c)` as separate
  regressions. Extend coverage to argumentative maps, nested map sequences,
  and canonical execution when the shared region operation lands.
  [Stack.hs](../app/SyntaxRewriting/Stack.hs#L894) ·
  [AST.hs](../src/DatraLanguage/AST.hs#L603)
- Collect and replace rewrite children through `traverseRewriteChildren`.
  It shares the expression tree walk with analysis and normalization, and
  presents a function-body declaration as one child. Executable traversal
  visits interpolation expressions and capture slots. Canonical
  normalization also visits branch-selector syntax so it can normalize the
  selector without presenting it as an executable dependency. Keep the
  contracts explicit when adding AST forms.

### 6. Make identifier and closure identity explicit

- Split lexical selection from payload evaluation. `scopeNameExists` performs
  a presence traversal, `resolveIdentifierAccess` combines search with payload
  materialization, and `dependentDeclarationByName` returns the first
  structural candidate. The last operation drives `closureResolver` and
  `lazyRecursivePrefix`. A reduced block with a leading `item` template whose
  capture accepts only `a`, followed by a literal `itemx`, evaluates `itemx`
  to the literal directly. Closing `yield itemx` captures the template and
  later fails with `UnknownIdentifier "itemx"`. Resolve the same proved
  lexical member before collecting a dependency, recognizing a recursive
  tail, or demanding a payload. Keep the winning occurrence, branch, and
  witness together. Let skeleton matching narrow candidates without deciding
  ownership. Reject strict-peer conflicts from selection evidence and keep
  protected `def` semantic equality at its value-checking boundary. Add
  closure, productive recursion, named access, and checked lookup regressions
  with a refuted inner candidate and a valid literal sibling or outer name.
  Two literal strict-import peers currently produce `AmbiguousStrictImport`
  when both bodies succeed. A failing near or far body masks the ambiguity.
  Exercise both orderings and verify strict selection before payload demand.
  [Scope.hs](../app/Evaluation/Scope.hs#L301) ·
  [Closure.hs](../app/Evaluation/Closure.hs#L311) ·
  [Recursion.hs](../app/Evaluation/Expression/Recursion.hs#L41) ·
  [Expression.hs](../app/Evaluation/Expression.hs#L1481)
- `evaluateDeferredDeclarationWith` uses `recursiveFunctionImplementation`
  to scan raw attachment and `EitherType` shapes for a fixed-point seed. The
  scan takes its first eligible implementation and the presence path can
  substitute a successful result from that seed. Audit both consumers when
  retaining the selected declaration branch. Keep the seed attached to the
  callable whose signature is being checked. Test recursive signature
  construction and an overload whose selected alternative differs from the
  first syntactic arm. Keep membership independent of seed evaluation.
  [Expression.hs](../app/Evaluation/Expression.hs#L1581)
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
- Keep installed `DeclarationOccurrence` as the authority for function
  self, recursive tails, and closure capture. `ResolutionKey` also retains
  the selected member name for recursion within one declaration family.
  Test occurrence preservation through scope opening and retained module
  exports. Cover a private transitive dependency and qualified roots
  through source/canonical execution. Keep structural equality independent
  of runtime occurrence keys.
- `rewriteBlockParts` uses source order for ordinary names and block-wide
  visibility for `let`. Retain the passing checks for identical declarations
  across scopes and slots, lexical roots, contextual mutual recursion,
  and an ambient name referenced before a later ordinary local. Keep
  the direct `with` and called-closure checks for `_this 1` and `_it 1`.
  [ClosureCollectorTests.hs](../test/Datra/Interpreter/ClosureCollectorTests.hs) ·
  [Closure.hs](../app/Evaluation/Closure.hs) ·
  [Evaluation.hs](../app/DatraTypes/Evaluation.hs)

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
- Make `prepareModule` select the required complete declaration before
  demanding its implementation. `prepareImportedDeclaration` currently
  consumes a block only after projection has provided an evaluated binding.
  Let the explicit module operation demand a retained-source member when
  its mode requires execution. Unqualified opening selects exactly one
  complete literal-name declaration. Qualified imports preserve complete
  outer bindings, including multi-rule ones. Direct `WithExpression` keeps
  strict peer ambiguity on use and higher local precedence. Use the existing
  block executor and declaration-family operation at those boundaries.
  Add regressions for these demands.

  - In the host-backed `Std := (begin … yield this)` fixture, assert that
    the outer block exports one `Std` declaration. Verify its inner block
    executes once at the module boundary and that the unqualified and
    qualified modes expose their respective declaration families.
  - A complete-family open retains a private, failing implementation and a
    disjoint template whose schema fails. Selecting a separate literal
    sibling succeeds. Requesting the failing body or the schema at a boundary
    that needs it produces its existing typed error. Include a separate
    admission case that really needs schema evidence to decide overlap.
  - Open a multi-alternative declaration through a module and `with`.
    Verify one complete declaration, each alternative callable once, and a
    transitive lexical dependency surviving a same-head caller shadow.
    Include ordered imports, failure without partial installation, and one
    nested block value left for a later explicit execution.

  [Module.hs](../app/Evaluation/Module.hs) ·
  [ScopeTests.hs](../test/Datra/Interpreter/ScopeTests.hs#L449)
- Rename the source-visible host types `_DependentDeclaration` to
  `_Declaration` and `_DependentArgument` to `_Argument`. Update the
  `DatraHost` declarations, the `let`/`def`/`val` signatures in
  `libs/std.datra`, and source fixtures and expectations together. Preserve
  the `DeclarationAST` and `DependentArgumentAST` capture contracts. Verify
  that the new names resolve through ordinary `datra` opening, that the
  host exposes one name for each category, and that both categories still
  accept and reject the same AST shapes. Keep the rename reviewable as a
  source-facing change.
  [DatraHost.hs](../app/DatraHost.hs) ·
  [std.datra](../libs/std.datra) ·
  [DatraParsingTests.hs](../test/DatraParsingTests.hs)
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

- Unify the retained source of runtime `FunctionBody` values with the closed
  source produced by `createFunctionWithEvaluatedTypes`. The `FunctionBody`
  dispatch currently builds `EvaluatedRuntimeFunctionBody` with
  `makeClosedExpression [] expressionValue`; `makeFunctionBodyValue` uses
  that source for semantics and presentation. A body that returns a captured
  declaration works live, yet its presented AST contains only the unbound
  reference. Executing that AST in an empty scope fails with
  `UnknownIdentifier`. Use the already-closed source as the authority and
  expose presentation only if it can preserve the captures. Exercise bare
  bodies, typed attachment, signature refinement, and a private helper
  reached through a closure. The regression compares live invocation with
  canonical re-execution where supported and checks the existing unavailable
  presentation result for an unrepresentable closure.
  [Expression.hs](../app/Evaluation/Expression.hs#L412) ·
  [Value.hs](../src/DatraTypes/Evaluation/Value.hs#L510) ·
  [FunctionSource.hs](../src/DatraTypes/FunctionSource.hs#L30)
- `specifyFunction` rebuilds a function from the target signature with
  `makeFunctionValue`, copying the invocation and source fields. An
  equivalent-signature probe preserves the function type and drops a
  `CoalizedMapView` attached to the original value. Refine the payload and
  its argument/result contract while retaining the capabilities supported by
  the refined signature. Test the same generic callable before and after
  equivalent refinement, checking ordinary invocation, named and ordinal
  projection, and dependent-sum access. Add a separate narrowed-signature
  test so a retained view cannot bypass the new contract or `^` protection.
  [TypeFamily/Function.hs](../src/DatraTypes/Evaluation/TypeFamily/Function.hs) ·
  [Value.hs](../src/DatraTypes/Evaluation/Value.hs#L1478)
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
   in the written domain. `evaluateFunctionType` and
   `createFunctionWithEvaluatedTypes` separately derive this static signature
   and compile the parameter schema. Share that preparation for signature
   values and definitions. Keep per-invocation codomain evaluation, supplied
   argument validation, and protected witness handoff at their own demands.
   Compare a dependent signature evaluated alone, directly attached to a
   body, and applied to the same argument after refinement.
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
| Declaration preparation and application | Extract the surviving `prepareDependentDeclarationBranch`, selected invocation, and `evaluateDependentDeclarationPayload` logic to `Evaluation.Declaration`. Keep template evidence construction shared with string lookup through `Evaluation.Expression.Template`. Accept the evaluator as a `ScopedInterpreter` where capture schemas or bodies require recursive evaluation. Leave block construction with the block boundary. |
| Lexical lookup | Put the live lexical policy of `resolveIdentifierAccess` in `Evaluation.Scope.Lookup`. Share the selection behind `scopeNameExists`, closure roots, and recursive tail recognition. Separate precedence and strict-peer checks from the operation that demands a selected value or compares protected `def` values. Retire the skeleton-only `dependentDeclarationByName` callers as they move to proved selection. `Evaluation.Expression.Lookup` continues to own query ordering and checked lazy rows. |
| Scope installation and family projection | Put `buildDeclarationScope`, rewrite publication, and shared declaration admission in `Evaluation.Scope.DependentDeclarations`. Put `dependentDeclarationFamilyForScope` and named/ordinal views in `Evaluation.Declaration.Projection` once they consume prepared branch evidence. Open retained declarations as a separate operation on the existing family capability. Route `ScopedExpression`, `with`, and module imports through it with their existing import policies and activation boundaries. |
| Block execution and contextual scope | `Evaluation.Expression.Block` owns `ExpressionBlock` and `WithExpression` execution. `Evaluation.Scope.Contextual` owns contextual declaration setup and level access. Pass the block executor and scope installer through the existing scoped-evaluation boundary. |
| Function construction and application | Move `evaluateFunctionType` and `createFunctionWithEvaluatedTypes` into `Evaluation.Function` with ordinary application and the shared signature preparation. Extract `prepareGenericBinders`, witness inference, `prepareProtectedDomain`, and generic map/existential projection into `Evaluation.Function.Generics` as their inputs converge. Have ordinary and projected invocation use the same prepared call and retained source. Verify the split with the function-body closure regression and the existing isolated nested-generic fixture. |
| Structural closure and recursive identity | `Evaluation.Closure` owns closure collection and consumes lexical selection evidence. `Evaluation.Expression.Recursion` uses the same selected occurrence for productive tails. Verify that runtime import and capture paths preserve their lexical owners. |
| Specification diagnostics | Keep protected execution and operand interpretation at the expression boundary. Move typed mismatch recognition next to specification and subfederation decisions. Render diagnostic operands in the diagnostic layer. |

Land declaration preparation, lexical lookup, and projection with the
selection and identity changes. Keep the lexical selector below closure and
payload invocation in the import graph so closure can select a dependency
without importing the evaluator that builds it. Keep the recursive evaluation
knot in `Evaluation.Expression`. Then move function construction and its
generic projection with their focused regressions.

The container AST arms call the protected map operations directly. Use
`extendImportedDeclarationLayer` if it can carry retained declaration owners
in the scope-opening refactor. Otherwise remove it and
`withDeclarationLayerImportPolicy` once the surviving import path is in place.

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

- Run the focused gates above for each affected boundary. Keep the closure
  occurrence and mutual-recursion regressions green. Include parser and closure scope laws, identifier
  specification and subfederation, block execution count, and typed lookup
  rejection with stdlib-independent fixtures.
- Run the explicit-host capture-slot, closure, and delegated `begin`
  regressions in step 1, plus the module and declaration-demand regressions
  in step 7. Check source and canonical-AST parity and the existing eval/build
  grouping contract at the CLI.
- Re-run the bounded production command through the explicit host input and
  record the first causal typed failure and its demand boundary. The expected
  checkpoint is `UnknownIdentifier "let_body"`. Completion is based on
  implementing and verifying all changes in this plan. A different next
  stdlib failure is compatible with completion once those changes are
  implemented and verified. Use the reduced `Std` fixture to verify
  successful outer execution, singleton `Std` selection, and one inner
  execution.
  Run the broader parser, interpreter, and CLI suites with per-suite bounds
  and record any remaining stdlib-dependent failures.
- Remove transient tracing and superseded callers as each replacement lands.
  The resulting paths should have one structural syntax matcher, no unbounded
  row search over a filtered lookup, no presentation-based capture recovery,
  and no repeated preparation of the same base scope within a request.
