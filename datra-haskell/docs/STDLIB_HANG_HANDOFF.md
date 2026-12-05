# Standard library hang and semantic-boundary refactoring plan

## Refactoring goals

- Fix the immediate preparation failure through the ordinary rewrite,
  evaluation, and module boundaries. The expected stdlib checkpoint is the
  existing `UnknownIdentifier "val_body"` error at its first real demand.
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
  lookup, matching, and capture recovery. Refactor the dependent `val`
  injectivity plan around the same declaration, witness, and demand
  invariants. The implementation-image inverse and canonical presentation
  for dependent `val` remain separate implementation work. Keep the existing
  typed unsupported outcome at the operation that needs that proof.


## Current state and verification

The production CLI reaches the stdlib checkpoint during syntax rewriting
with `UnknownIdentifier "val_body"` at an actual use of the `val`
implementation.
The module gate uses the reduced `Std` fixture through the ordinary
`datra` input, declared `begin`, outer block execution, `Std` selection, and
one inner execution. Implementing new stdlib hooks and restoring `public`
are outside this refactor.

Run from `datra-haskell` after building the executable:

```sh
runner=$(cabal list-bin exe:datra-haskell --enable-tests --offline)
env datra_haskell_datadir="$PWD" timeout 4s "$runner" eval --source '0' -o -
env datra_haskell_datadir="$PWD" timeout 3s "$runner" eval --no-std --source '"ok"' -o -
```

The stdlib command exits 1 in `rewriteResourceSyntaxLocated` and the
no-stdlib command prints `"ok"`. `invokeSyntaxBranch` cannot resolve
`val_body` when rewriting `val Bool := false | true`. The attempt settles
without publishing a declaration. When a later name schema demands `Bool`,
`admitRewrittenDeclarations` reports the unique corroborated failure of a
preceding transform with a declaration-to-declaration signature and a
matching literal input name. The input name provides diagnostic context.
Only finalized output supplies a binding. This demand occurs before
`prepareModule` and before any dependent `val` implementation-image proof.
[std.datra](../libs/std.datra#L17)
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
  until execution.

Separate structural `ExpressionBlock` fixtures also verify that constructing
`this` and selecting a literal sibling succeed with an unused failing body
or a failing template schema. Scope opening and import consume the retained
`ScopedDependentDeclaration` entries. Their named view stays lazy and reports
the existing typed cause when an operation demands the failing member.

Supply the ordinary `datra` declaration in these probes because
`ast --no-std` on the library file omits it.
[StandardLibrary.hs](../app/StandardLibrary.hs) ·
[SyntaxRewriting.hs](../app/SyntaxRewriting.hs)

| Focused gate | Current result |
| --- | --- |
| Declaration branches, template parsing, structural captures, bracket syntax, generic domain AST, and rewrite-stack transitions | 59/59. Covers the full rewrite stack, nested `begin`, supplied and omitted capture slots, lexical selection of forwarded captures, qualified wake-up, occurrence-preserving replay, proved and undecided name conflicts, typed causes across ungrouped sequence continuations, and line-sensitive comment boundaries. |
| Closure collection, module preparation, strict imports, focused generics, textual lookup, and runtime admission | 113/113. Covers lexical occurrence and name selection for blocks, functions and recursion, protected shadowing after deep finite evaluation, opaque provider-dependent closure identity, private dependencies and admitted name inverses of retained module exports, shared branch preparation for descriptors and ordinals, deferred capture schemas and member failures, sparse transfinite name recovery, whole-declaration alternative admission, pointwise string and numerical template witnesses and collisions, named map overlap, collection projection without an ordinal carrier, open generic names, mixed generic protection in ordinary and projected calls, optional-name specification after generic filtering, and dependent identifier identity and selection. The six source-based argument-schema matrix cases require stdlib. |
| Argument schemas | The isolated types test passes, including default completion, named routing, and the typed private-optional boundary. |
| String image and generic name decisions | 4/4 focused checks. Includes finite intersection witnesses and incompatible open prefixes. |
| Atlas-map federation presentation | The `atlas-map federations` example fails with `TemporaryCanonicalPresentationUnavailable MapValueKind`. |
| Bounded CLI | Stdlib rewriting terminates at `UnknownIdentifier "val_body"`. No-stdlib string evaluation and bracket AST generation pass. A literal `()` and an empty lookup both report `TemporaryCanonicalPresentationUnavailable MapValueKind` at the CLI output boundary. |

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
6. Update the [dependent `val` injectivity design](DEPENDENT_DECLARATION_INJECTIVITY.md).
   Start from the whole declaration's selected branch and capture witness.
   Specify the independent implementation-image inverse, when each proof is
   demanded, and how the composed presentation survives opening, imports,
   aliases, and canonical execution. Specify regressions independently of
   `val_body` and `public`.

### 1. Preserve selected branches through closure and delegation

- `DeclarationBranchApplication` carries the selected branch reference and
  ordered syntax capture slots through traversal and canonical encoding.
  Normalize the expression within each slot. The slot is the syntax-level
  boundary corresponding to a single operand in coalization. It keeps the
  original expression, including any author-written `Coalization`, for its
  capture consumer. Use ordinary coalization when constructing Atlas values
  that require that operation. Ordinary function arguments and sequence
  flattening use their existing semantic paths.
- `DeclarationBranchReference` distinguishes `CallerProvider` from
  `EnclosingProvider`. An explicit `@` evaluates its operand in the caller
  and selects only from the resulting group. Syntax selected in the body of
  `.` addresses an enclosing open by lexical depth. An
  `EvaluatedExpressionBlock` retains the groups for addressed opens and the
  lexical bindings used by explicit provider expressions. Block execution
  installs the retained provider slots alongside the structural and evaluated
  captures. In
  `datra@(begin ... yield ...)`, `@` selects the branch from `datra`
  and prepares the captures in the caller's lexical scope. Canonical AST
  uses `@` to carry the provider separately from the capture slots. Source
  map insertion uses `[]`. The regressions check an inner caller-local
  binding, shadowed providers with equal source expressions, and the
  contextual depths `_this 1` and `_it 1` through source and canonical
  execution. A pending provider keeps the caller scope it receives when a
  publication wakes it.
  [Pretty.hs](../src/DatraLanguage/Pretty.hs)
- The branch ordinal is relative to its declaration in the selected group.
  Canonical `@` carries an operand expression or a relative lexical address.
  Closure construction retains a computed open by its runtime occurrence and
  readdresses captured references to the corresponding slot. A live function
  requiring a retained provider can execute from its lexical scope. Its
  standalone canonical value form remains unavailable. A relative slot makes
  the syntax reusable but supplies no equality evidence for runtime providers.
- `ObserveSelectedBranch` invokes the `ScopedDependentDeclarationBranch`
  chosen by the matcher. Canonical evaluation resolves its structural
  reference before entering the same preparation and invocation path through
  `Evaluation.Declaration`. Capture targets use the declaration's family
  scope, and captures use the caller's scope. `DeclarationCapture` carries
  checked structural slots or observed semantic values. Raw canonical slots
  prepare at invocation, and a type-only observation of a comparison leaves
  its concrete value to the argument consumer. Ordinary identifier
  applications still use lexical access and its strict-import and protected
  shadowing checks. `selectForwardedDeclarationSyntax` uses the same lexical
  selector to identify a forwarded capture before preparing its syntax in
  the original caller scope. A nearer declaration shadows that capture when
  its name image accepts the concrete reference.
- Source `begin _b yield _e` binds the template names only in its
  implementation. Rewrite selection can retain the host branch before the
  named captures are supplied. Invocation uses the prepared slot schemas and
  retains structural bindings with their caller scopes. Native `begin` and
  the stdlib rules both declare `%(_b : _Block?)`. The existing structural
  matcher retains one slot and supplies `()` for an omitted block. An
  optional schema inside `%()` stays in that slot, including unnamed
  `%(_Block?)`. `literalTemplateToken` owns optional template-part
  alternatives. The reduced `do` delegate exercises a supplied block, a
  written empty block, omission, and scalar and block-producing yields
  through source and canonical AST execution.
- Re-run the bounded production command after each boundary fix. Verify that
  the `val_body` failure comes from a selected `val` transform. Use reduced
  fixtures to audit `val`, `do`, generic declarations, and recursive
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

- `evaluateTemplateLookup` selects keys with the prepared name inverse
  before constructing checked lazy rows. `scopeLookupKeys` supplies
  deduplicated singleton names, and row access resolves the selected
  declaration on demand. `prepareTemplateNameInverse` consumes the shared
  name evidence from `prepareTemplateNames` and requires a source position
  for each selected witness. Exhaustive proofs retain positions from
  enumeration. Structural proofs compose capture recovery with the
  product's positional inverse when available.
  [Template.hs](../app/Evaluation/Expression/Template.hs) ·
  [Lookup.hs](../app/Evaluation/Expression/Lookup.hs)
- Both lookup paths consume the same inverse result, which carries the
  validated capture tuple and source position. `foliageMapRankOf` orders
  the finite set of matching keys. A missing witness is a non-match. Extend
  the shared overlap diagnostic in step 3 to collisions between providers.
  [OrdinalIndexedFamily.hs](../src/DatraTypes/Evaluation/OrdinalIndexedFamily.hs) ·
  [FoliageMap.hs](../src/DatraTypes/FoliageMap.hs)
- Derive row count and indexing from the same selection. Keep declaration
  resolution lazy at row demand, where ordinary precedence, strict ambiguity,
  and typed implementation failure still apply. Key selection should never
  need to execute a declaration to prove that its name is present. Preserve
  current singleton-key discovery for template queries and the ability of a
  concrete string query to reach a dependent name. Zero matches produce the
  ordinary empty Atlas map. Nonempty selections retain checked row access.
- The stdlib-free finite lookup regressions exercise zero matches, product
  order, out-of-range access, collisions outside the visible scope, and
  deferred payload failures through the normal evaluator. The stdlib-free
  transfinite regression uses evaluated capture domains to verify sparse
  Cantor-diagonal order, noncanonical numeric names, and names outside the
  numeric domains. Add overlapping-provider coverage as admission moves to
  the shared declaration evidence.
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
Prepared name images carry the selected capture tuple into argument
preparation. An unavailable proof or undecided membership remains distinct
from a key outside the image.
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

- `prepareTemplateNames` constructs the evidence used by `prepareTemplateNameImage`
  and `prepareTemplateNameInverse`. It proves finite images by enumeration and
  composes structural codecs for fixed values, valued decimal carriers, and open
  strings. The evaluated literal segments determine the cuts between captures.
  Name-only callers can use a structural image without a positional inverse.
  `prepareDeclarationNameImage` combines the prepared alternatives after
  proving disjointness. Its selector returns the branch and capture tuple
  together. `evaluateStringTemplate` and `toStringValue` build and retain the
  image of supported pointwise templates through `Evaluation.TemplateNames`.
  Concrete specification, `eval`, and textual lookup use the retained inverse.
  Ordinal access uses the forward map when the source has positional evidence.
  The decimal codec handles valued natural and integer domains. It can fix a
  boundary from either end of the template and checks canonical spelling and
  membership. Finite Boolean captures are exhausted as Boolean members.
  An interpolation retains its own federation as one capture. An explicit
  capture name retains its annotation and the underlying witness domain.
  Finite string coordinates enumerate whole members of the federation in
  source order. String indexing still accesses characters. Unsupported
  pointwise domains keep the existing typed outcome. `evalValues` preserves
  its separate surface contract.
  [StringTemplate.hs](../app/Evaluation/Expression/StringTemplate.hs) ·
  [Eval.hs](../src/DatraTypes/Evaluation/Eval.hs) ·
  [TemplateNames.hs](../src/DatraTypes/Evaluation/TemplateNames.hs)
- Branch preparation carries the capture schemas, positional domains, and a
  lazy name image. The lookup and declaration ordinal projections share
  `templateOrdinalFamily`. Keep the capture index and typed cause
  available when a caller demands unsupported indexing.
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
- Source and evaluated declaration names both use `selectPreparedBranch`.
  `canonicalDeclarationDescriptorText` supplies collection labels. Callable
  and native branches still have structural selection. Complete declaration
  enumeration stays on the family's retained entries.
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

1. `DeclarationNameAlternatives` carries the written branches and their
   deferred schema evidence. `admitDeclarationNameAlternatives` checks the
   same images within a declaration and across declarations in a block.
   It rejects proved overlap and undecided disjointness with `OverlappingNames`.
   `prepareDeclarationNameImage` requires disjointness for the whole
   declaration before exposing the inverse. An exact query then uses the
   skeleton filter to exclude irrelevant alternatives and recovers the
   selected branch and its typed capture tuple. Keep AST capture preparation
   in `prepareCapture`.
   [Declaration.hs](../app/Evaluation/Declaration.hs) ·
   [Template.hs](../app/Evaluation/Expression/Template.hs#L42) ·
   [Lookup.hs](../app/Evaluation/Expression/Lookup.hs#L72) ·
   [Capture.hs](../app/SyntaxRewriting/Capture.hs#L19)
2. `decideStringImageOverlap` powers both template admission and
   `decideStringNameOverlap`. It keeps one decision for disjointness, a shared
   string with membership evidence on each side, or an undecided result.
   It uses `selectFederationMember` for concrete witnesses, exhausts a proved
   finite side, and rejects incompatible required prefixes or suffixes in
   open images. Retain this decision through declaration admission and
   extend the terminating structural rules as prepared name images require
   them. `identifierNameDisjointness` already consumes the shared decision
   for evaluated generic name federations.
   [Specification/String.hs](../src/DatraTypes/Evaluation/Specification/String.hs#L53) ·
   [Either.hs](../src/DatraTypes/Evaluation/Either.hs#L32)
3. `buildDeclarationScope` calls `admitDeclarationNames` before executing a
   written block body. Admission returns each occurrence's prepared selector
   in its source order. The completed lexical prefixes use `AdmittedDeclarations`.
   Name schemas evaluate through a provisional scope with the same lexical
   bindings so proof construction cannot depend on the completed group's proof.
   The rewrite stack calls the same check on the retained
   publications of each settled declaration frame, in source order. A
   `DeclarationPublication` retains one `DeclarationOccurrence` through
   `predeclareDependentDeclarationLets`, `publishDeclaration`, and candidate
   replay. Distinct occurrences stay visible even when they share identical
   syntax. A sequence that collapses to its only child forwards that child's
   publication. Incompatible written skeletons separate names without evaluating
   schemas. Remaining pairs use prepared images and each declaration's
   lexical environment with source order and block-wide `let` visibility.
   Implementations stay lazy unless needed by a name schema.
   [Scope/DependentDeclarations.hs](../app/Evaluation/Scope/DependentDeclarations.hs#L26) ·
   [Expression.hs](../app/Evaluation/Expression.hs#L1840)
4. Use the existing `OverlappingNames` and `NameOverlap` for both proved
   overlap and undecided disjointness at admission. Populate both structural
   providers and a concrete string when proved. Carry the same typed cause
   through syntax and interpretation wrappers. Declaration layers select
   a name and retain its payload computation until conflicts are ruled out.
   Strict imports check their peers at name demand and preserve local
   precedence. `namedAccessValue` and `appendNamedMapProjections` also
   retain selected payload computations until the name is unique. An
   unindexed map uses checked row access where it has to inspect values
   to discover names.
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

- `evaluateTemplateLookup` owns row selection and ordering.
  `prepareTemplateNameInverse` owns membership, capture recovery, and any
  exhaustive finite check. Keep the proof of name injectivity distinct from
  the ordinal evidence that recovers a witness position. Declaration lookup
  consumes the same name image without requiring an ordinal projection.
- The lookup cutover needs the name-side insertion also used by dependent
  `val`. The independent implementation-side insertion recovers captures
  from a produced semantic value and belongs to dependent `val` work.
  A particular name codec may depend on existing `val` evidence, so record
  that dependency at that codec's proof boundary.
- `Evaluation.Declaration.Projection` keeps the collection and ordinal views
  independent and invokes each source row with the selected branch and its
  original witness. The family owns concrete name selection. Projection
  dispatch uses `scopedDependentDeclarationImplementation` directly so it
  can account for rewrite-only capture parameters at that boundary.
- `selectDeclarationMemberInGroup` uses the retained inverse and stops at the
  first proved match in an admitted group. Unchecked groups check competing
  members before returning a payload. Strict imports still check peer groups.
  `this`, scope opening, and prepared modules carry the group and its evidence.
- Keep `CandidateHeld` and `CandidateRefuted` in the rewrite scheduler. A
  captured AST can still fail its schema, competing candidates can consume
  different extents of the phrase, and a schema can still await publication.
  These cases remain relevant with a proved string inverse.

#### Remaining evaluator audit

| Path | Finding and verification |
| --- | --- |
| Named access and family projection | Direct lookup and the named view select the branch through its prepared evidence. The collection path can build a lazy `declarationFamilyFunction`. The witness-order regression compares the capture-local `it` through lexical lookup, the named view, ordinal access, and an ordinary call to the descriptor's function. Protected shadowing compares evaluated results through ordinary lexical access, including deep finite computation. |
| Member invocation | `prepareDependentSlotWitnesses` prepares the selected name or ordinal witness in slot order with the shared specification operation. `evaluateDeclarationPayload` attaches the declared annotation to each underlying capture when `it` is demanded. A callable returned by the body receives an ordinary argument map at its own call boundary. |
| Multi-branch ordinal projection | `DeclarationNameEvidence` shares prepared branches between the inverse and projections. `sourceDeclarationProjections` preserves each capture ordinal family and composes them with `appendNamedMapOrdinals`. Regressions cover a transfinite position in the second alternative, a deferred payload failure, and descriptor collection for structural schemas without ordinal families. |
| Function syntax attachment | `withFunctionSyntax` retains the same typed template prepared for the declaration. Check overload separation and function subfederation without rendering a name image. Use the proved insertion separately when a caller needs textual matching. |
| Generic map projection | The checked ordered carrier distinguishes an absent row from a failed row through named and unnamed generic projection. A successful invocation filters a row when its result is the exact empty map. A callable result remains a row. Check the collection fallback separately where a source lacks ordinal evidence. |
| Generic name evidence | `prepareGenericBinders` retains a `GenericNameFamily` for each witness slot. Exact closed images and supported open string families use the same membership for argument routing, lexical access, and overlap. Exact name access can select an open alias without enumerating the family. |
| Declaration-family opening | `dependentDeclarationsForValue` returns one complete retained entry per lexical occurrence. Complete admission and canonical provider selection on those entries. Keep body and schema demand with the operations that require them. |
| Diagnostic construction | `identifierValueMismatch` provides the more specific diagnostic when its two presentations are available and preserves the original specification failure otherwise. `reportCandidateRejections` retains the capture AST, typed observation failures, and per-value presentation results. The locale renders the original rejection with available evidence and any presentation failure. |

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
  enter the rewrite stack. `enumerateDeclarativeMatcherSelections` shares
  the prefix and region projections across candidate owners while preserving
  declaration order. Keep exact textual matching for runtime string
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
- `sourceComment` consumes the rest of its line or stops at the closing
  parenthesis of the group opened on that same line. The parser records the
  immediate group's opening line, including compound interpolations, so
  newlines consumed by `continuedOperator` count even when no AST `LineBreak`
  survives. Braces and brackets use the line boundary. Quoted text retains
  its own comment rule. Regressions cover nested groups, continued operands,
  CRLF, EOF, and both string modes.
  [Parsing.hs](../app/Parsing.hs) ·
  [DatraParsingTests.hs](../test/DatraParsingTests.hs)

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
  `rejectHeldCandidate` records terminal blockers as typed causes.
  An ordinary application fallback retains a rejected attempt for
  diagnostics when its own final observation reports the same cause.
  `ordinaryTraversalDeclarationEffects` feeds source-ordered publications
  and corroborated failures to the owning frame. Ungrouped sequence
  continuations share one admission pass after their slots settle. Explicit
  grouping retains its own admission. A failed attempt only contributes
  diagnostic evidence and leaves lexical bindings untouched.
  [SyntaxRewriting.hs](../app/SyntaxRewriting.hs#L319) ·
  [Stack.hs](../app/SyntaxRewriting/Stack.hs#L775)
- Keep outward publication confined to the owning container. Maps can
  forward finalized declarations and a function body consumes its local
  publications.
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

- `Evaluation.Scope.Lookup` gives `scopeNameExists` and
  `resolveIdentifierAccess` one lexical layer search. Access checks strict
  import peers before demanding its selected value, then compares protected
  `def` values using semantic equality. `lazyRecursivePrefix` uses the same
  selected occurrence. A finite unfolding can reuse a capture-free literal
  declaration whose access requires no protected value comparison. The
  ordinary evaluator owns invocation and protected value checks.
  `closeExpressionBlockWith` uses `selectClosureDeclaration` for free roots
  and retains the proved occurrence in its source dependency. Closing
  `yield itemx` selects the literal after a preceding template accepts only
  `itema`. Closing over an ambiguous name retains the existing typed overlap
  error. Resolving a root selects its source or evaluated provider binding
  once, and transitive captures preserve the written path on ordinary back
  edges. A function's retained source uses the same lexical selection at
  source demand. `makeFunctionValue` and `makeFunctionBodyValue` attach the
  presentation lazily. If selection fails while recovering a source, its
  presentation is unavailable and live invocation still resolves references
  at their ordinary demand. Keep the winning occurrence, branch, and witness
  together and preserve protected
  value checks after capture. Add named access and checked lookup coverage
  with a refuted inner candidate and a valid literal sibling or outer name.
  [Scope.hs](../app/Evaluation/Scope.hs#L301) ·
  [Scope/Lookup.hs](../app/Evaluation/Scope/Lookup.hs) ·
  [Closure.hs](../app/Evaluation/Closure.hs#L311) ·
  [Recursion.hs](../app/Evaluation/Expression/Recursion.hs#L41)
- `selectDependentDeclarationMember` proves name membership first and
  defers `evaluateDependentDeclarationMember`. A recursive signature resolves
  the implementation attached to its active `ResolutionKey` while that arm
  is being prepared. Each overload arm checks its own codomain. The regression
  invokes both arms through the evaluator and after canonical round trips.
  [Evaluation.hs](../app/DatraTypes/Evaluation.hs) ·
  [Expression.hs](../app/Evaluation/Expression.hs) ·
  [ScopeTests.hs](../test/Datra/Interpreter/ScopeTests.hs)
- `IdentifierNameRule` carries a literal name, a fixed evaluated federation,
  a host callback, or a source evaluator. Fixed federations and source rules
  proved closed over the supplied witness can establish structural identity.
  Arbitrary callbacks and source rules with external dependencies have
  opaque identity. `valuesProveEqual` protects whole-family comparisons
  through composite values. A concrete match runs the target rule at the
  source witness and retains the selected name for projection. The
  stdlib-independent regressions exercise same-sample/different-rule names,
  narrower and wider specifications, optional names, and selected-name
  access.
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
  Keep filesystem identity at the loader boundary. `StandardLibrary`
  preserves the typed `ParseFailure` inside `StandardLibraryParseFailure`
  so the locale renderer translates the nested cause with its enclosing path.
  [ModuleInputs.hs](../app/ModuleInputs.hs#L115) ·
  [Interpreting/Source.hs](../app/Interpreting/Source.hs) ·
  [Runtime.hs](../app/Runtime.hs) · [StandardLibrary.hs](../app/StandardLibrary.hs)
- `DependentDeclarationFamily` carries complete `ScopedDependentDeclaration`
  entries with their original implementation and schema scopes.
  `dependentDeclarationsForValue` supplies those entries to scope opening,
  `WithExpression`, and module preparation. The named view handles member
  demand independently of opening the family. `WithExpression` keeps strict
  peer ambiguity on use and higher local precedence.

  `prepareModule` selects a single literal outer declaration as the module
  wrapper. It demands that member in its lexical scope and executes a yielded
  block at the explicit module boundary. Unqualified import exposes that
  result's family. Qualified import preserves the wrapper or the complete
  outer family, including multi-rule declarations. Runtime occurrence keys
  carry separate origins for the host family, each loaded module, and
  standalone evaluation. Opening an existing declaration preserves its key.

  - In the host-backed `Std := (begin … yield this)` fixture, assert that
    the outer block exports one `Std` declaration. Verify its inner block
    executes once at the module boundary and that the unqualified and
    qualified modes expose their respective declaration families.
  - The module regression opens a family with an unused failing body and
    template schema. Selecting a separate literal sibling succeeds.
    Exact access reports each existing typed error. Include a separate
    admission case that needs schema evidence to decide overlap.
  - A module and a `with` operand expose one multi-alternative declaration.
    Both alternatives use the original private dependency under a caller
    shadow, and opening the family leaves the helper private. Exercise
    separate module identities, ordered inputs, and a nested block left for
    later explicit execution. A loader failure after the first input returns
    the typed error for the second input and yields no partial module set.

  [Module.hs](../app/Evaluation/Module.hs) ·
  [ScopeTests.hs](../test/Datra/Interpreter/ScopeTests.hs#L449)
- The source-visible host types are `_Declaration` and `_Argument`. The
  `let`/`def`/`val` signatures refer to `_Declaration`. The host
  regression opens both names through the ordinary `datra` declaration
  family and checks that each accepts its own AST shape and rejects the
  other's.
  [DatraHost.hs](../app/DatraHost.hs) ·
  [std.datra](../libs/std.datra) ·
  [DatraParsingTests.hs](../test/DatraParsingTests.hs)
- Use `interpretedMapPageCardinality` for Atlas page counts and
  `interpretedMapFinalOrderType` for the final page's ordinal order.
  `isEmptyMap` checks the exact sequence identity. The checked semantic
  carrier in `orderedAtlasMapView` retains failures in both ordinal
  selection and positional inversion. Argument preparation, list validation,
  map-valued selectors, generic projection, and template witnesses use the
  checked row. Proof-only consumers use a structural approximation where
  their decisions require only positive evidence. Regressions distinguish an
  absent row, a failing row, the empty map, and a returned callable.
  [Value.hs](../src/DatraTypes/Evaluation/Value.hs)
- Require four-space indentation per nesting level and spaces-only indentation
  in `*.std` files and in the bundled `libs/std.datra`. This checkout has no
  tracked `*.std` files, and `libs/std.datra` passes the indentation check.
  Preserve line breaks and whitespace inside literals and templates.
  Check that formatting is idempotent and preserves the parsed structure,
  disregarding source locations. Keep the formatting diff separate from
  semantic changes. [std.datra](../libs/std.datra#L28)


### 8. Finish generic projection and retained exports

- A runtime `FunctionBody` takes its semantics and presentation from the
  same retained source as its callable. `createFunctionWithEvaluatedTypes`
  constructs the body value directly and applies scope protection to that
  value. Live bare, typed, and refined calls retain transitive private
  captures. A capture-free body can be re-executed through its canonical AST.
  Closures whose presentation cannot carry the captures report the existing
  unavailable presentation result.
  [Function.hs](../app/Evaluation/Function.hs) ·
  [Value.hs](../src/DatraTypes/Evaluation/Value.hs) ·
  [FunctionSource.hs](../src/DatraTypes/FunctionSource.hs#L30)
- `specifyFunction` checks subfederation and validates calls against the
  requested signature. `makeRefinedFunctionValue` retains the original
  scope protection. Equivalent domain and codomain contracts retain the
  original named, ordinal, and dependent-sum projections. A changed
  contract requires fresh projection evidence because the original
  callbacks close over its witness domain and result contract. Regressions
  exercise equivalent and narrowed signatures, including a protected
  `^` witness and separate ordinary, named, ordinal, and package access.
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
  `coalizePreferredNamedMapView` chooses between the ordinal and collection
  projections using `NamedMapOrdinalAvailability`. The ordinal diagnostic
  stays lazy until a consumer explicitly demands that projection.
  Retain source position separately from the named member's value.
- Named projection uses `namedMapMemberByName` to recover one checked row.
  It distinguishes an absent source member, an empty mapped row, and a body
  failure. Use lexical name evidence for operations that only need to
  identify a declaration. Keep named row lookup and ordinary calls on the
  same prepared invocation.
- The module export fixture builds the exported family as `this` of a nested
  lexical scope. `prepareModule` exposes the multi-rule declaration with the
  same occurrence in qualified and unqualified imports. Either alternative
  still reads the private helper under caller shadowing. The helper is absent
  from the exported family. `ScopedExpression` and `with` open that same
  retained family.
- The generic map filtering fixture suppresses a row and keeps the other
  through named and ordinal access. The retained ordinary value participates
  in forward and reverse specification and subfederation against an optional
  name. Declaration export operates on complete lexical occurrences. The
  generic map regression operates on value projections.
  [ScopeTests.hs](../test/Datra/Interpreter/ScopeTests.hs) ·
  [FunctionTests.hs](../test/Datra/Interpreter/FunctionTests.hs) ·
  [Function.hs](../app/Evaluation/Function.hs) ·
  [Generics.hs](../app/Evaluation/Function/Generics.hs)

### 9. Finish generic name and telescope evidence

The written domain is the single source of generic introductions.
`FunctionTypeExpression` stores the written domain and codomain, and
`prepareGenericBinders` derives an ordered telescope with positions local
to that preparation. `&` and `^` share argument routing and
`evaluateGenericBound`. Names admitted by one binder address one witness
slot. The protection boundary remains in `prepareProtectedDomain` and
the return handoff.

1. `prepareGenericBinders` uses the string federation's membership procedure
   for closed images and supported open images. A representative labels the
   completed slot. Routing and lexical access accept any proved member
   of the image and use the same witness. The shared disjointness operation
   compares generic peers and ordinary identifiers. Both proved overlap and
   undecided disjointness use `OverlappingNames` with the structural providers.
   `GenericIntroductionOutsideFunctionType` and `ForwardGenericBoundReference`
   retain their existing triggers.
2. `prepareFunctionSignature` constructs the shared schema for standalone
   signatures and callable definitions. It evaluates bounds in telescope
   order and uses the resulting lexical scope for ordinary annotations and
   the static codomain. `compileParametersWithGenerics` consumes the
   prepared binder entries directly. `prepareFunctionDomain` contributes a
   bare introduction to the telescope once. An introduction inside an
   ordinary parameter annotation also leaves that ordinary parameter in the
   schema with the witness as its annotation. An ordinary annotation can
   refer to a binder whose introduction appears later in the written domain.
   Preserve nested shadowing, private inference and optional-name routing as
   name evidence broadens. Keep per-invocation codomain evaluation, supplied
   argument validation and protected witness handoff at their own demands.
   The stdlib-independent regression compares a dependent signature
   evaluated alone, directly attached to a body, and applied to the same
   argument after refinement.
3. The stdlib-independent generic tests cover non-literal name images,
   disjoint, proved and undecided comparisons, nested shadowing, a forward
   reference through an open alias, and source/canonical AST parity.
   A mixed telescope where an `&` bound inherits protection from an earlier
   `^` runs through ordinary application, ordinal access, and named access.
   All three permit a closed observation of the selected witness. A returned
   witness, a closure that captures it, and a dependent argument with that
   witness as its annotation become `Never` at the return boundary.
   [FunctionType.hs](../src/DatraTypes/FunctionType.hs) ·
   [FunctionArguments.hs](../src/DatraTypes/Evaluation/FunctionArguments.hs) ·
   [Overload.hs](../src/DatraTypes/Evaluation/Overload.hs) ·
   [GenericProtection.hs](../app/Evaluation/Scope/GenericProtection.hs)

## Expression evaluator module boundaries

`Evaluation.Expression` should dispatch on AST forms, direct evaluation of
child expressions, and pass the current scope and
evaluation identity to the operation that owns each form. Remove any forwarding
export as its caller moves to the owning module. Reuse the existing interpreter
operation for recursive evaluation at an explicit lexical scope. Keep the
dispatch module above its dependencies so the split introduces no import cycle.

| Responsibility | Destination and extraction order |
| --- | --- |
| Declaration preparation and application | `Evaluation.Declaration` owns selected invocation, branch preparation, and payload evaluation. It receives recursive evaluation through `DeclarationInterpreter`. `Evaluation.TemplateNames` constructs shared template evidence for declaration preparation, pointwise conversion, and lookup. |
| Lexical lookup | `Evaluation.Scope.Lookup` owns the lexical layer search for `scopeNameExists`, `resolveIdentifierAccess`, forwarded capture selection, productive recursion recognition, and closure collection. `SyntaxRewriting.Capture` identifies rewrite placeholders structurally. `Evaluation.Expression.Lookup` owns query ordering and checked lazy rows. |
| Scope installation and family projection | `Evaluation.Scope.DependentDeclarations` owns `buildDeclarationScope`, rewrite publication, shared name admission, and opening retained declarations. `Evaluation.Declaration.Projection` composes the family collection and ordinal views from prepared branches and uses the shared member selector for name queries. The evaluator supplies the contextual `this` view to the block installer. Preserve the import and activation policies of `ScopedExpression`, `with`, and module imports. |
| Block execution and contextual scope | `Evaluation.Expression.Block` owns `ExpressionBlock` and `WithExpression` execution. `Evaluation.Scope.Contextual` owns contextual declaration setup and level access. Pass the block executor and scope installer through the existing scoped-evaluation boundary. |
| Function construction and application | `Evaluation.Function` owns scoped signature preparation, `createFunctionWithEvaluatedTypes`, and ordinary application. `Evaluation.Function.Generics` owns generic binder preparation, witness inference, `prepareProtectedDomain`, and generic map and existential projection. The evaluator supplies recursive expression evaluation and body-scope installation. Ordinary and projected invocation use the same prepared call and retained source. |
| Structural closure and recursive identity | `Evaluation.Closure` owns closure collection and consumes lexical selection evidence. `Evaluation.Expression.Recursion` uses the same selected occurrence for productive tails. Verify that runtime import and capture paths preserve their lexical owners. |
| Specification diagnostics | Keep protected execution and operand interpretation at the expression boundary. Move typed mismatch recognition next to specification and subfederation decisions. Render diagnostic operands in the diagnostic layer. |

Land declaration preparation, lexical lookup, and projection with the
selection and identity changes. Keep the lexical selector below closure and
payload invocation in the import graph so closure can select a dependency
without importing the evaluator that builds it. Keep the recursive evaluation
knot in `Evaluation.Expression`.

The container AST arms call the protected map operations directly.
`extendImportedDeclarationLayer` installs retained owners for qualified
scope opening, modules, and strict imports. `installLocalDeclarationLayer`
allocates occurrences for new local bindings and contextual layers.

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
  checkpoint is `UnknownIdentifier "val_body"`. Use it to catch regressions
  in stdlib preparation. If the final run reaches a different failure,
  record its cause and demand boundary. Completion depends on implementing
  and verifying all changes in this plan. Use the reduced `Std` fixture to verify
  successful outer execution, singleton `Std` selection, and one inner
  execution.
  Run the broader parser, interpreter, and CLI suites with per-suite bounds
  and record any remaining stdlib-dependent failures.
- Verify the standalone dependent `val` design uses the same evidence
  boundaries as ordinary declarations and reflects the supported pointwise
  conversions. Keep implementation proof work and the missing stdlib hook
  outside this refactor.
- Remove this handoff once the plan has been implemented and verified.
- Remove transient tracing and superseded callers as each replacement lands.
  The resulting paths should have one structural syntax matcher, no unbounded
  row search over a filtered lookup, no presentation-based capture recovery,
  and no repeated preparation of the same base scope within a request.
