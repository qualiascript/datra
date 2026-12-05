# Remaining Lean/LiquidHaskell alignment audit

This is a static audit of every `partial` and `pending` entry in
[`lean-correspondence.json`](../../datra-lean/lean-correspondence.json), together
with the relevant Haskell boundaries and Lean definitions. It separates the kind
of work needed from the manifest's conservative completion status and records
validation evidence separately below.

The inventory contains **64 aligned, 84 partial and 14 pending modules**, and
**1,336 theorem correspondences**. This audit covers all **98 unfinished entries**.
Counts are module counts, not percentages of effort or proof completion. Several
entries are layers of the same abstraction and share one outstanding bridge.

`Charter.Counit.Coverage`, `Charter.Counit.Transversal` and `Charter.Lower` are
aligned after a declaration review and full LiquidHaskell checks (98, 27 and 39
constraints). The cached-witness accessor and its private callback match
`cachedCounitCachedWitness` and `cachedCounitCoverage_spec`; the pointwise
application helper uses `applicationImageAt` and `cachedCounitMorphism_coverage`.
The remaining exported image and coverage laws match their named Lean
counterparts. `cachedCounit` models the final constructor, and
`cachedCounit_interpretation` identifies it with the written counit.
`cachedLower` models the complete lowering composite;
`cachedCartographyHomEquiv_from` identifies it with the inverse of the written
hom equivalence transported to the actual cached Atlas. The targeted Lean build,
two public baselines, 29 counit/lowering rejection cases and six Charter runtime
cases pass. The surrounding Charter assembly remains partial.

`Charter.Unit.Component` is aligned after its complete 46-constraint check,
11 public rejection cases, and declaration review of its value constructor,
projection, insertion and reverse cache round trip. Lean proves both insertion
directions after reindexing and models the full cached unit with its written
interpretation. The runtime lift uses the checked value and reverse-round-trip
helpers; all 28 selected Atlas, transposal and Charter core cases pass. The outer
Haskell morphism-map and remaining hom-equivalence assemblies remain incomplete. Shared source-domain
changes also require refreshing their downstream proof interfaces; an aligned
module classification does not replace dependency-sensitive verification.

`Charter.Unit.Action` is aligned after its full 161-constraint check, public
baseline and 15 rejection cases. Its four exports match the cached unit's
normalization, transport naturality, complete identity-indexed insertion and
primitive morphism assembly. The shared `DomanialInsertion.Accepted` helpers preserve explicit accepted
carrier predicates while reusing checked insertion operations; the page and
naturality proofs supply the actual morphism constructor. Lean retains the full
insertion composition and both inverse directions under its interpretation.
All 66 selected downstream rejection cases and all six Charter core-runtime
cases pass against the refreshed interfaces and library.

`AtlasTransposal.Element.Reindex` and `Charter.Unit.Ordered` are aligned after
complete eight- and 59-constraint checks, the targeted Lean build, two public
baselines, 33 rejection cases and six Charter core-runtime cases. Relabeling
preserves the complete normalized raw occurrence and transfers owning validity
between equal paginations. The unit's raw inverse retains results on off-domain
targets, while proving validity and the complete left inverse on owning inputs.
Its checked ordered packet retains the exact action, inverse, native owners,
compatibility and indexed data evaluation. Lean retains that same raw native
construction and connects its object behavior to the certified unit. Runtime
regressions check complete occurrence recovery and off-domain inverse behavior.
The unit's image, coverage callback and final transversal constructor are
aligned as detailed below.

The following six modules are aligned after complete LiquidHaskell checks,
the targeted Lean build and declaration-by-declaration review:

| Module | Constraints | Declaration coverage |
| --- | ---: | --- |
| `Charter.Coverage` | 101 | `chartCoverageWitness` and `chartAtlasMap` match the cached witness decoder, final-region construction and allocated Atlas-map owner. |
| `DomanialInsertion.Accepted` | 16 | All three helpers preserve explicit accepted carriers, the complete composed insertion and its exact application. Lean uses accepted subtypes and the existing insertion composition. |
| `AtlasMap.Index` | 1 | `atlasMapFor` reveals nominal indices while preserving the complete owner; Lean's `RawAtlasMap.forIndices` retains the whole stored map. |
| `Charter.Unit.Image` | 76 | The component, normalized image and image-coverage exports retain the complete dependent pair, actual primitive evaluation and selected cached witness. Its normalized image reuses the shared action laws without importing native evaluation. |
| `Charter.Unit.Coverage` | 67 | The three exports identify the native ordered image, retain its exact witness and certify that witness for the actual output. The two private elimination helpers match pointwise application and covered-input observation in Lean. |
| `Charter.Unit.Transversal` | 32 | The allocated-object alias, complete constructor, public unit and private owner-elimination helper match `cachedUnit`, `cachedUnitAt` and the written-unit interpretation, including native and coverage owners. |

The selected public fixtures pass seven positive baselines and 59 rejection
cases in 15 compiler calls. They include the shared identity-payload proof and
the refreshed counit component; its complete module verifies 437 constraints.
All six Charter core-runtime cases pass, including the assembled unit's full
normalized occurrence, cached datum and output coverage witness. All 32 tooling
tests pass. The shared insertion and image helper definitions replace their
private duplicates; the coverage implementation is exposed through
`Charter.Coverage`. The complete cached-map insertion reindexing law also builds,
preserving forward behavior and every inverse lookup. The outer morphism-map,
lift and remaining hom-equivalence construction still need their own contracts.

`Charter.Map.Insertion` is aligned after its full 50-constraint check, the
targeted Lean build, one public baseline and 14 rejection cases in two compiler
calls. Its constructor matches `cachedMapInsertion`, retains both callbacks
through `cachedMapInsertion_functions`, and has the complete carrier-change
interpretation `cachedMapInsertion_reindex`. Its public preimage observer
matches `cachedMapInsertion_preimage`; the private round-trip proof supplies
the constructor's left-inverse law. The runtime map uses this exposed leaf,
with no duplicate mapping helpers in `Charter.Data`. All six Charter runtime
cases pass, including original-decoder failure, successful source recovery and
source-cache-decoder failure. All 33 tooling tests pass. The shared data module
also exports its complete 413-constraint check; downstream proof interfaces
invalidated by that extraction will be refreshed at their next construction
boundary. This closure does not certify the outer morphism-map assembly.

`Charter.Map.Component` and `Charter.Insertion` are aligned. The declaration
review for `Charter.Map.Component` covers both exports and its three callback
refinement aliases. `cachedMapComponents` and its function
equations preserve the complete forward map and both inverse stages;
`cachedMapNaturality` proves equality of the full canonical cache at the
actual normalized endpoints. The complete LiquidHaskell check verifies 71
constraints and exports in 238 seconds. `Charter.Insertion` covers all three
allocated-carrier exports: its forward and preimage operations preserve the
original values, and its constructor retains both callbacks and derives the
left inverse from the original insertion. Lean's `allocateCachedInsertion`
uses the carrier equivalence; its callback and value equations cover every
inverse result. Its complete 56-constraint check exports in 27 seconds, and
the targeted Lean build passes. Both public baselines and all 28 rejection
cases pass in four compiler calls. All six Charter core-runtime cases and all
33 tooling tests pass; dependency regressions protect the independent mapping
and allocation closures. The runtime mapping component delegates to these
helpers. The mapping value's agreement with the actual transversal image
remains unfinished.

`Charter.Map.Action` is aligned after its complete 171-constraint check and
successful interface export, the targeted Lean build, one public baseline,
20 rejection cases in three compiler calls, six Charter runtime cases and
33 tooling tests. The declaration review covers its allocated component and
action constructors and the private application, page-law and naturality
proofs. The constructor retains both allocated owners, the original object-map
witness and callback, and the complete component callback. Lean's
`cachedMapAction` retains the same operations and proves the exact inverse
lookup. Runtime mapping delegates its whole primitive action to this assembler.
The actual transversal coverage agreement at `chartMapValue` remains an
obligation at the caller.

The complete dependent-image boundary is aligned across four modules:

| Module | Constraints | Declaration coverage |
| --- | ---: | --- |
| `Atlas.Morphism.ActionData` | 14 | The normalized primitive evaluator retains the entire owned insertion, matching `actionAcceptedImage`, including both callbacks. |
| `Atlas.Morphism.Complete` | 71 | The canonical packet and structural interpreter live in `Atlas.Morphism.Internal`. Image evaluation and elimination consume that same packet. Composite construction retains both factor actions; the composite eliminator exposes their exact images and the complete composed insertion. Lean's `CompleteAction`, `composeCompleteActions`, `completeCompositeActions`, `completeActionImage` and both packet eliminators model these operations. The private image helper follows the composite constructor equation. |
| `Atlas.Morphism.Data` | 92 | Source-witness validity, materialized and symbolic evaluation, primitive-image observation/agreement and the full-data and composite eliminators match their named models. `completeActionImage_interpretation` identifies the complete accepted image with the original morphism's image; the existing finite interpretation and accepted-carrier equations retain forward and inverse behavior. The source-domain alias is the actual owning witness's validity predicate. |
| `Atlas.Morphism.NormalizedData` | 8 | Normalizing the retained action again preserves its entire dependent image, matching `normalizedDataImage`. |

All full checks exit successfully and export interfaces. The public Atlas
facade refresh verifies 184 constraints. Four public baselines and 50 selected
rejection cases pass in ten compiler calls. They retain both owners, the exact
selected morphism, complete image and normalized insertion, and reject missing
compatibility or owning-source premises. All 26 selected Atlas and Charter
core-runtime cases pass, including a nontrivial composite with inverse failures
in either stage, and all 34 tooling tests pass. The targeted Lean model builds.
Data evaluation uses the same retained package exposed to callers; the separate
evaluation helper is removed. Charter consumes the full-data eliminator but
still needs to connect its image certificate to the transversal's actual
coverage witness. Downstream proof caches invalidated by this shared-core
change must refresh at their next construction boundary.

`AtlasTransversal.Image.Payload` separates the exact image pair and witnessed
packaging from native evaluation. Its complete check verifies 23 constraints
and exports in 31 seconds with 46 dependencies reused. `mapTransversalAction`
uses `coverTransversalImage`; its result retains both the complete native image
and the chosen coverage witness. The refreshed `AtlasTransversal.Image` and
`AtlasTransversal.Internal` verify 42 and 432 constraints, and the public facade
exports successfully. The payload remains partial pending its complete
raw-to-certified interpretation review. Lean's `Transversal.mapCovered_nativeImage`
proves the normalized covered-output/native-image equation for primitives,
structural identity and all composites, and the targeted model builds. The
Haskell covered-operation contract, composition and owned eliminators still
need that equation before Charter can certify its selected output datum.
Three public baselines and 26 selected rejection cases pass in ten compiler
calls. They cover exact payload/witness retention, normalization, index transport,
owner substitution and invalid source premises. Private constructor/caller checks
select their guard binder against the fully checked module; every rejection
must be a refinement mismatch at that binder. All 35 tooling tests and eight
selected transversal/Charter runtime cases pass. The padded-occurrence regression
checks that packaging retains page 8 while normalization selects page 2, with
the same datum and valid witness at both occurrences.

`compositeAtlasMorphismObserve` retains the complete dependent observation across
the nominal composite index. Its proof packet is constructed before transport
along the genuine type equality. `composeAtlasMorphismComponentsApply` exposes
sequential application at the checked intermediate accepted carrier. The full
primitive module verifies 512 constraints and its public facade verifies four,
both with successful interface export. `AtlasTransversal.Image.Action` places
the identity and sequential-composition payload laws outside native evaluation;
its full check verifies 47 constraints and exports successfully. Charter's
identity callers import it directly. `AtlasTransversal.Image.Normalization`
verifies 59 constraints and exports in 26 seconds. `Image.Evaluation` exports its
nine-constraint check and owns the shared accepted-image evaluator. The action
and normalization laws identify its complete payload, preserve its image under
source normalization, and prove sequential composite evaluation. Their targeted
Lean build and 11 public rejection cases pass in three compiler calls, and all
37 tooling tests pass. `Image.Materialized` extends source normalization to the
retained action of a complete morphism and proves that its actual output is
normalized without changing its datum. `transversalImageValid` requires both an
owning trace and an accepted datum. The materialized-image evaluator retains
those properties, and its composition theorem identifies the actual composite
with sequential evaluation of both complete dependent pairs under the same
source, middle and target owners. Its complete 261-constraint check exports in
46 seconds, reusing 51 of 52 dependencies and targets. The raw Lean predicate
keeps trace validity and acceptance explicit; the certified evaluator agrees
with the existing dependent data action. The targeted Transversal Lean build,
two public baselines and all 33 image-validity/materialized-image rejection
cases pass in seven compiler calls. All 26 selected Atlas/Charter runtime cases
and 37 tooling tests pass. The padded nontrivial composite fixture checks the
intermediate/final validity and matching sequential/composite occurrence and
datum observations. The full selected closure reuses 52 of 52 interfaces. The reverse owning-payload bridge remains
open. The complete-action eliminators preserve arbitrary callback
result refinements. The canonical interpreter checks 400 constraints, and
`Complete` and `Data` verify 71 and 126 constraints. The composite packet law and
eliminators identify the complete images of both factors and their composite,
requiring compatible syntax and equal actual middle owners. The direct
`Executable.Atlas.CompleteAction` build, one public baseline and all 38 complete
image rejection cases pass; the cases use six compiler calls. All 26 selected
Atlas/Charter core-runtime cases and 37 tooling tests pass. The composite fixture
checks the new eliminator's forward result, successful inverse and failure in
either inverse stage. The read-only syntax eliminator retains strict child
sizes and exact node equations; `Atlas.Materialization.Composition` separately
certifies the raw composite fold, exact normalization cases, strict descent,
identity simplification and recovered target-witness equations. Its full
65-constraint check exports successfully. Public clients reconstruct the entire materialized
morphism using these facts. `withIdentityAtlasMorphismDataAction` retains the
identity node's actual owner and complete insertion image. The materialized
identity law then identifies its evaluated occurrence/datum pair with source
normalization. The syntax, complete-action and transversal Lean models build;
two public baselines and all 20 new rejection cases pass in five compiler calls.
All 26 selected Atlas/Charter core-runtime cases and 37 tooling tests pass,
including identity-image validity, padded occurrence normalization, retained
payload and the identity action's inverse. Parsing/interpreting tests are excluded.
The raw-fold proof leaf excludes data evaluation and coverage, and the combined
selected closure reuses 53 interfaces. `AtlasTransversal.Image.Symbolic` proves
that symbolic composition preserves the whole sequential dependent image,
including identity removal and reassociation. It transports identity laws before
opening their dependent arguments and recurses on a strict syntax child.
`materializedTransversalImageOwners` supplies equality of images under the same
complete owners. The full symbolic check exports 297 constraints in 35 seconds
with all 53 dependencies reused; the syntax and transversal Lean targets build.
Three public baselines and all 24 composition-case, owner-transport and
symbolic-image rejection cases pass in seven compiler calls. All 26 selected
Atlas/Charter core-runtime cases and 37 tooling tests pass. Padded inputs exercise
both identity simplifications, two identities and nontrivial reassociation;
the regression checks complete occurrence/datum agreement and the production
insertion's forward value and inverse. The complete selected closure reuses
54 interfaces. The symbolic proof's dependency regression excludes native
evaluation and Charter. The reverse raw-to-certified interpretation remains open. Carry the equation
into the covered-operation contract and refresh required downstream Charter/native
interfaces at that construction boundary.
The targeted Lean build passes, including exact native-image coverage by the
covered mapper's chosen witness on padded inputs. Two public baselines and all
16 materialized-image/callback-result rejection cases pass in five compiler
calls. The cases require compatible owners, the exact source and target owners,
valid occurrences, accepted data, and a callback that proves its returned claim.
All eight selected transversal/Charter core-runtime cases pass. Padded-input
checks compare occurrence observations and the datum for structural identity,
primitive and composite paths, and check the returned witness against the native
image. They supplement the complete-image proofs without closing the separate
owning-payload interpretation. The 38 selected unit/counit/application caller
rejection cases await the downstream dependency refresh.
The native image relation still needs to reach the
Haskell covered-operation contract; these proof leaves remain partial pending
their complete interpretation review. Four public baselines and 28 selected
rejection cases pass in eight compiler calls, including invalid ownership,
unaccepted data, changed dependent images and dropped normalization. The
targeted Lean build, all 36 tooling tests and all eight selected transversal/Charter
runtime cases pass. Their Lean
counterparts use fully owning `ValidElement` inputs. The shared proof that an
executable accepted occurrence retains that dependent payload remains required;
a successful scalar trace test does not discharge it.

## Classification

- **P — proof/coverage closure candidate:** an existing computation and its
  relevant checked boundary provide a plausible basis for completion. Remaining
  work is interpretation, observation equations, proof transfer or a complete
  declaration-by-declaration closure review. No independent runtime redesign was
  identified. Some rows may need only a closure review; others need substantial
  proofs. This is not a claim that every remaining proof is easy or that source
  edits will be unnecessary.
- **C — checked-contract/assembly work:** a specific constructor, wrapper or law
  boundary still needs checked Haskell refinements, evidence propagation or
  assembly helpers. Existing runtime algorithms may survive unchanged, but
  adding Lean theorems alone will not close these entries. Failed proofs may
  expose further representation changes.
- **R — representation/API repair:** the current interface admits data without
  an invariant needed by the intended mathematics, or exposes representatives
  without the required equivalence discipline. A stronger admissibility or
  elimination interface is necessary. This can sometimes be implemented with
  refinements/certificates rather than changing the underlying runtime storage.
- **M — missing dedicated executable Lean model:** an additional requirement on
  **every pending entry**. Its manifest target has no dedicated counterpart found
  in `datra-lean/Executable`. Related abstract mathematics and reusable generic
  models exist, but new executable definitions and their interpretation are
  needed, not only a theorem over an already matched datatype.

| Manifest status | P | C | R | Total | Also M |
| --- | ---: | ---: | ---: | ---: | ---: |
| partial | 69 | 15 | 0 | 84 | 0 |
| pending | 3 | 6 | 5 | 14 | 14 |
| **Total** | **72** | **21** | **5** | **98** | **14** |

The P classification is deliberately provisional. A `partial` status does not
identify a missing theorem, and an ALIGN marker is not evidence that every
Haskell input satisfies its Lean counterpart's premises. The inventory checker
checks declarations, markers, imports and trust directives; it does not prove
semantic equivalence or decide that a module can be marked aligned.

## Concrete repair findings

### Confederation components and presentation

[`AtlasConfederation.Internal`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Internal.hs)
packages each component arrow existentially. `atlasConfederationHom` accepts a
per-tag component callback without requiring its endpoints to be the selected
source component and mapped target component. Component composition accepts any
two such values, and removes an identity without checking which component it
belongs to. Typed primitive stable transversals do not repair the lost endpoint
relationship at this outer boundary. In contrast,
`Semantics.StableAtlasFamilyHom.component` is dependent on exactly those selected
components. Checked endpoint evidence or a dependent component package is needed.

There is a separate specification/representation gap: `atlasConfederation`
accepts the tagged family and merge presentation independently. A nonempty family
can be paired with the empty presentation; forgetting evaluates only that
presentation. **The semantic `StableAtlasFamily` repeats this independence.**
Merely aligning these two records would not establish that the presentation
actually assembles the stated family. Resolve the relation required by the
written definition, including how the countable family relates to finite merge
syntax, and enforce it in code on both sides. This audit does not rewrite the
written definition or assert that arbitrary countable merging is implementable.

### Federation evidence

[`AtlasFederation.Internal`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasFederation/Internal.hs)
accepts a function returning `DifferentPageOrderTypes page` or
`SeparatedCorrespondingPageElements page ordinal`. Neither alternative contains
or requires evidence about the actual two components. In particular, two tags
may select the same nonempty singleton Atlas while a constant
`DifferentPageOrderTypes 0` callback is accepted. Checking that tag ranks differ
only checks which tags were requested; it does not validate separation.
`Semantics.IsAtlasFederation` requires an actual ordinal inequality or the
specified no-common-element property. The public constructor needs checked
evidence for that property.

### Kan extension and Day convolution

[`StableDataTransversal.Internal`](../src/DatraCore/DataTransformations/DataTransformations/StableDataTransversal/Internal.hs)
retains a Kan-extension representative and exposes it through
`withLeftKanExtensionValue` to an arbitrary callback. Its comment requires
invariance under stable reindexing, but the interface does not enforce this.
`extendStableDataTransversalToDataTransformation` ignores the supplied presheaf
action and precomposes only the represented arrow.

Similarly,
[`HorizontalSum.Internal`](../src/DatraCore/DataTransformations/StableConfederalData/HorizontalSum/Internal.hs)
represents Day generators, ignores the supplied presheaf dictionaries in
`horizontalSum`, and has no enforced coend relation. The public `HorizontalSum`
facade exports `HorizontalSumValue(..)`.

Precomposition can be a lawful action on free representatives. That is
insufficient to identify its carrier with the Kan extension or Day convolution
in [`Semantics.lean`](../../datra-lean/Semantics.lean), which uses `lan` and the
Day-convolution construction. Retaining representatives is possible, but the
relation, equality discipline and allowed eliminators must respect the quotient;
the universal property and monoidal structure then need proofs. Simply hiding
constructors, or proving presheaf identity/composition on raw representatives,
does not complete this repair.

### Monad law interface

[`StableConfederalDataMonoidal.Internal`](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataMonoidal/Internal.hs)
stores endofunctor and monad law callbacks returning unrefined `()`. Its unit and
multiplication are polymorphic families of base-category homs, without checked
naturality in arrows between presheaves. The supplied Fubini family also needs
checked naturality/coherence and commutativity. Polymorphic families alone do
not provide those laws. Define a complete law-bearing API and connect it to the
repaired horizontal sum. The current Kleisli bind order, `join . fmap continuation
. computation`, is not itself an identified algorithm defect.

### The remaining core payload gate

There is also an unresolved gate in otherwise advanced partial modules.
[`PageElementLookup.lean`](../../datra-lean/Executable/PageElementLookup.lean)
explicitly proves that fully indexed occurrences pass the scalar `traceValid`
test, while the converse needs agreement of the cached existential payload.
Matching page, position and trace does not prove that agreement.

Finish the proof that the exposed construction paths retain the necessary
payload invariant, or strengthen the relevant accepted-cell/constructor boundary
where they do not. The audit does not establish which of those approaches
suffices everywhere. This is tracked as C for owning PageElements/Atlas/morphism
boundaries, not concealed under the P classifications of their scalar helpers.

## Partial modules

Source links identify the inspected Haskell module. The manifest supplies its
exact Lean target and mapped declarations. Each row records the next closure
gate, not a claim that every listed observation is currently absent.

| Module | Class | Evidence and completion gate |
| --- | :---: | --- |
| [Atlas.Internal](../src/DatraCore/Atlases/Core/Atlas/Internal.hs) | C | Accepted-carrier and presentation contracts exist. Finish the complete dependent-payload interpretation and propagate owning-cell premises through remaining action/coherence assembly; scalar trace validity alone is insufficient. |
| [Atlas.LiquidInternal](../src/DatraCore/Atlases/Core/Atlas/LiquidInternal.hs) | C | The membership/action package exists. Close its full dependent action and law boundary against the retained owner and accepted carriers; keep this separate from scalar normalization lemmas. |
| [Atlas.Morphism.Internal](../src/DatraCore/Atlases/Core/Atlas/Morphism/Internal.hs) | C | Symbolic ownership, materialization and the canonical retained-action interpreter are checked. Its composite packet retains the exact composed action, exposed by the public composite data eliminators with actual intermediate-owner compatibility. Close the remaining carrier/payload interpretation and generic construction boundary. |
| [Atlas.Morphism.Evaluation.Internal](../src/DatraCore/Atlases/Core/Atlas/Morphism/Evaluation/Internal.hs) | C | The raw element, pagination and arrow evaluators are unannotated wrappers. Give their results the same ownership, compatibility and action-agreement contracts as the checked materializer/data evaluator. |
| [Atlas.Morphism.LiquidInternal](../src/DatraCore/Atlases/Core/Atlas/Morphism/LiquidInternal.hs) | C | Primitive law records, normalization and accepted components are checked. Finish the dependent-payload bridge and any remaining identity/composition assembly contracts over the actual owners. |
| [Chain.Internal](../src/DatraCore/Atlases/Core/Chain/Internal.hs) | P | Checked chain construction, reindexing and index lookup already exist. Close declaration coverage for order/lookup observations and their Chain interpretation; no replacement of the chain representation identified. |
| [Chain.Sum](../src/DatraCore/Atlases/Core/Chain/Sum.hs) | P | Sum construction has bound, injectivity and surjectivity certificates. Close position, lookup and comparison correspondence for the complete exposed sum operation. |
| [Consolidation.Core](../src/DatraCore/Atlases/Core/Consolidation/Core.hs) | P | Construction, identity, composition, chosen preimages and transport have contracts. Close the remaining observation/interpretation coverage, preserving the exact chosen preimage as well as forward action. |
| [DatraOrdinal.Internal](../src/DatraCore/Atlases/Core/DatraOrdinal/Internal.hs) | P | The canonical coefficient algorithms have executable Lean counterparts. Audit remaining arithmetic/comparison/encoding declarations and their normalization equations, rather than treating existing marker coverage as complete. |
| [DatraOrdinal.Laws](../src/DatraCore/Atlases/Core/DatraOrdinal/Laws.hs) | P | Arithmetic, comparison, subtraction and finite-position proofs are present. Close coverage of the exported laws and their precise domains; no arithmetic algorithm defect identified in this audit. |
| [Dominion.Internal](../src/DatraCore/Atlases/Core/Dominion/Internal.hs) | P | The checked constructor retains rank and decoder. Close constructor/observation correspondence, including off-image decoder behavior; no carrier redesign identified. |
| [Folio.Internal](../src/DatraCore/Atlases/Core/Folio/Internal.hs) | P | The nonempty finite spine, padded lookup and public transport have existing models/contracts. Close all exposed lookup/transport observations against the exact stored spine. |
| [Folio.Presentation](../src/DatraCore/Atlases/Core/Folio/Presentation.hs) | P | Origin/snoc presentation and transport laws are represented. Close constructor/eliminator and interval-transport coverage, including the chosen inverse operations. |
| [PageElements.Internal](../src/DatraCore/Atlases/Core/PageElements/Internal.hs) | C | Allocation and lookup retain traces and owners. Finish the full owning-payload bridge through public construction/elimination; do not promote a successful scalar trace test into equality of an arbitrary cached dependent cell. |
| [PageElements.Structure](../src/DatraCore/Atlases/Core/PageElements/Structure.hs) | P | Raw trace, arrow and normalization operations have proofs. Close their full scalar-operation coverage and payload-retention equations; this does not by itself solve the owning-payload gap in PageElements.Internal. |
| [Pagination.Internal](../src/DatraCore/Atlases/Core/Pagination/Internal.hs) | C | The owning PageElements projection and morphism constructor are checked. Close the public map/coherence/identity/composition wrappers so their observable contracts retain the same owner and action. |
| [Pagination.LiquidInternal](../src/DatraCore/Atlases/Core/Pagination/LiquidInternal.hs) | C | Arrow-preservation fields and identity/composition proof workers exist. Finish exact map/normalization/identity/composition result contracts and full correspondence; lack of a local ALIGN marker is not itself a missing algorithm. |
| [AtlasMerge.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Internal.hs) | C | Left/right inclusion callbacks still assemble morphisms, inverse and order evidence with unannotated callers and unit callbacks. Supply checked membership, object lookup, inverse, owner and order certificates using the existing merge interpretation. |
| [AtlasSequence](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/AtlasSequence.hs) | C | The top-level Atlas and member-inclusion assemblers still use unannotated callbacks. Connect checked folio/data helpers to exact membership, arrow, inverse, order and Atlas-law obligations. |
| [AtlasExtent.Internal](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasExtent/Internal.hs) | P | Cell Dominions, origin-rank insertion and trace evidence are checked. Close full cell/extent interpretation and observation coverage through the public owner-preserving eliminators. |
| [AtlasTransposal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Internal.hs) | P | The native syntax, ownership, inverse and image interfaces are checked. Close remaining pagination/arrow observations and complete representation coverage; caller assembly and the shared payload bridge remain separate dependencies. |
| [AtlasTransversal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Internal.hs) | P | Constructor, coverage, composition and covered-image validity contracts are checked. Primitive mapping retains its exact image pair and chosen witness. Carry agreement of the normalized covered output with the native dependent image through owned elimination and composition; structural identity retains a raw occurrence, and target validity alone does not identify the datum. Close remaining wrapper/interpretation coverage against the exact retained actions. |
| [OrderedAtlasTransposal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Internal.hs) | P | Order, owning-domain composition and execution-normalization are checked. Close remaining order/pagination/inverse observations and full interpretation coverage. |
| [StableAtlasTransversal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Internal.hs) | P | Explicit coalition-inverse evidence, ownership and normalization are checked. Close remaining stable observations and full interpretation coverage; this audit found no reason to replace the repaired inverse design. |
| [AtlasMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/Internal.hs) | P | Owner retention, coverage, Hom wrappers and data images are checked. Close complete public observation/full-subcategory correspondence; derived Atlas-map factories are separate assembly obligations. |
| [AtlasTransversalMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/AtlasTransversalMap/Internal.hs) | P | Underlying-arrow, composition and image/coverage contracts exist. Close projection/inclusion and full-subcategory coverage using those checked wrappers. |
| [ChainedDominionAtlas](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas.hs) | C | chainedDominionInsertionTraversal is an unannotated coaToDomInc caller. Thread the retained target, coalition insertion and component inverse evidence through the completed stable constructor. |
| [Charter.Data](../src/DatraCore/Atlases/Derived/Cartography/Charter/Data.hs) | P | Allocation-facing membership, rank, decoder, normalized map and coverage operations are checked. Close full declaration/interpretation coverage and exact observation equations; the outer Charter construction is tracked separately. |
| [RankedDominionAtlas](../src/DatraCore/Atlases/Derived/Cartography/RankedDominionAtlas.hs) | C | rankedDominionInsertionTraversal is an unannotated coaToDomInc caller. Transfer the checked ranked coalition/component inverse and retained target into its stable assembly contract. |
| [TotalAtlasMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/TotalAtlasMap/Internal.hs) | P | Singleton construction, owner-restricted totality and elimination are checked and interpreted. Expose the exact Haskell construction/observation equation, including the selected accepted datum; no singleton representation repair identified. |
| [Coalition.Internal](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Internal.hs) | P | Coalizing identity/composition and complete inverse observations have contracts. Close the complete functor/interpretation inventory over canonical, owning coalition values. |
| [Coalition.Element.Internal](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Internal.hs) | P | This is the private raw carrier and code-based observations. Close its correspondence to canonical certified elements through Coalition.Element.Data; do not claim arbitrary raw records satisfy the certified laws. |
| [DomanialInclusion.Internal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Internal.hs) | C | coaToDomInc and higher functor/hom-equivalence assembly are unannotated. Connect canonical-origin elimination to the checked primitive, then inverse/order/coverage/stable certificates and both hom maps. |
| [DomanialInclusion.LiquidInternal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/LiquidInternal.hs) | P | The constant-origin and coalition insertion/equivalence helpers have checked contracts. Close their complete retained-owner/forward/inverse correspondence; the outer hom construction belongs to DomanialInclusion.Internal. |
| [DataTransformation.Internal](../src/DatraCore/DataTransformations/DataTransformations/DataTransformation/Internal.hs) | C | The generic presheaf core and primitive natural constructor are checked. Finish symbolic Hom naturality/category and Yoneda-map wrapper contracts, retaining their actual presheaf actions through identity/composition. |
| [Charter.Internal](../src/DatraCore/Atlases/Derived/Cartography/Charter/Internal.hs) | C | The counit delegates to Charter.Counit.Transversal, the unit to Charter.Unit.Transversal, and lowering and the inverse hom-map to Charter.Lower. Mapping delegates the complete allocated primitive action to Charter.Map.Action and consumes withAtlasMorphismDataAction. chartMorphism/chartHom, the morphism map, lift and remaining hom-equivalence assembly need their own contracts. Carry the full-data eliminator's image equation through normalizedMorphismDataAgrees and the transversal's actual owners and covered-image agreement, so chartMapValue's selected witness certifies the datum passed to chartCellData. Preserve the original partial-inverse results through the cached-carrier map. Primitive component and data-image evaluation require valid owning occurrences; propagate that domain through all remaining assembly callbacks. Raw Atlas datum membership alone does not imply trace validity. |
| [AtlasMerge.Resolution](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Resolution.hs) | P | Native component resolution has checked trace/tag/page-position observations. Close all resolver correspondence and owning-input coverage needed by inclusion assembly. |
| [AtlasSequence.Resolution](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Resolution.hs) | P | Native sequence cell resolution has checked callbacks. Close full tag/member/trace observation and interpretation coverage before using it in member inclusions. |
| [PageElements.TraceChain](../src/DatraCore/Atlases/Core/PageElements/TraceChain.hs) | P | Trace-chain construction, membership and transport helpers are checked. Close the complete scalar-trace/lookup interpretation; this is not certification of an arbitrary existential cell payload. |
| [AtlasMerge.Page](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Page.hs) | P | Page-chain encoding/decoding, transitions and position equations have checked helpers. Close the remaining native page/transition correspondence to the merge model. |
| [AtlasMerge.Action](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Action.hs) | P | The raw merge Atlas action and its presentation laws are checked. Close full action/observation coverage; do not reopen this assembly merely because AtlasMerge.Internal inclusions are unfinished. |
| [PageElements](../src/DatraCore/Atlases/Core/PageElements/PageElements.hs) | P | The facade's own allocation/lookup/normalization functions have contracts. Close public-interface coverage and prove retained observations without exposing private constructors. |
| [Atlas](../src/DatraCore/Atlases/Core/Atlas/Atlas.hs) | P | The facade exports checked ownership, accepted insertion and image operations. Close the complete public-observation inventory; core payload and derived assembly obligations remain in their owning modules. |
| [Pagination](../src/DatraCore/Atlases/Core/Pagination/Pagination.hs) | P | The facade preserves the allocated PageElements owner. Close public constructor/observation coverage after the internal morphism-wrapper contracts are complete. |
| [Chain](../src/DatraCore/Atlases/Core/Chain/Chain.hs) | P | The public spine/chain interface has checked construction. Close public observation coverage against the retained order and lookup operations. |
| [Dominion](../src/DatraCore/Atlases/Core/Dominion/Dominion.hs) | P | Constructor and checked rank lookup preserve the original functions. Close public lookup/decoder observations, including rejected candidates and off-image results. |
| [AtlasExtent](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasExtent/AtlasExtent.hs) | P | The public cell/extent wrappers carry owning evidence. Close facade observations and their relation to the existing cell-Dominion model. |
| [Coalition.Element.Data](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Data.hs) | P | Canonical construction, reconstruction, rank round trips and owner-aware transport are checked. Close the complete canonical-carrier interpretation and public observation inventory. |
| [AtlasCoveredPageElement](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasCoveredPageElement/AtlasCoveredPageElement.hs) | P | The public covered-element interface preserves owning coverage and dependent input observations. Close its complete construction/elimination and normalization correspondence. |
| [NaturalEncoding](../src/DatraCore/Atlases/Core/NaturalEncoding.hs) | P | Pair/unpair and list encode/decode laws are checked. Close the encoding inventory and ordinal integration; no change to the pairing algorithm identified. |
| [Charter.Allocation](../src/DatraCore/Atlases/Derived/Cartography/Charter/Allocation.hs) | P | Generative allocation retains its presentation, owner and supplied data action. Close all allocation/observation correspondence used by the higher Charter assembly. |
| [Atlas.Construction](../src/DatraCore/Atlases/Core/Atlas/Construction.hs) | P | Fixed recipes have a checked class-method construction contract. Close correspondence for the retained recipe/presentation and its consumers. |
| [PageElements.Construction](../src/DatraCore/Atlases/Core/PageElements/Construction.hs) | P | The class method has a checked fixed-folio contract. Close the public allocation/retained-folio correspondence. |
| [DomanialInclusion.Data](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Data.hs) | P | Constant carrier rank, raw decoder and identity insertion are checked. Close all forward/inverse observation coverage without silently filtering the original decoder. |
| [DomanialInclusion.Presentation](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Presentation.hs) | P | The one-page predicate action and four Atlas presentation laws are checked. Close their allocation/action interpretation and exact retained observations. |
| [AtlasMap](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/AtlasMap.hs) | P | The public facade retains the constructed Atlas map. Close public observation coverage using the existing checked owner/coverage interface. |
| [Coalition.Action](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Action.hs) | P | The checked mapping worker preserves the actual coverage target and canonicalization. Close full forward-action interpretation and observations over owning input coverage. |
| [ChainedDominionAtlas.Presentation](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Presentation.hs) | P | The two-page presentation, compatibility, normalization and Atlas laws are checked. Close complete presentation/action correspondence. |
| [ChainedDominionAtlas.Owner](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Owner.hs) | P | The owner handle retains the supplied chain, Dominion and presentation through allocation. Close exact constructor/observer correspondence. |
| [ChainedDominionAtlas.Canonical](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Canonical.hs) | P | Canonical recipe, pagination and owner construction have contracts. Close their public observation and interpretation coverage. |
| [ChainedDominionAtlas.Coverage](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Coverage.hs) | P | Region/extent coverage and Atlas-map construction are checked. Close complete coverage-witness and retained-owner correspondence. |
| [ChainedDominionAtlas.Coalition](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Coalition.hs) | P | Canonical coalition construction, reconstruction and insertion have contracts. Close full carrier and inverse observations; the outer insertion traversal is a separate C entry. |
| [AtlasTransposal.Element.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Internal.hs) | P | This small private raw carrier has no separate executable algorithm. Close its representation correspondence through the checked Element interface; do not require duplicate law workers in the carrier module. |
| [AtlasTransposal.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Action.hs) | P | Owner-dependent forward/inverse actions and compatible composition have contracts. Close their full raw-versus-certified interpretation and observation coverage. |
| [AtlasTransposal.Objects](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects.hs) | P | Materialized object packages retain owners, domains and object-map agreement. Close their complete construction/elimination correspondence under the actual compatibility premises. |
| [AtlasTransposal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/AtlasTransposal.hs) | P | The public native facade carries the checked owning/image contracts. Close full exported-observation coverage without duplicating the private implementation's proofs. |
| [Atlas.Witness.Internal](../src/DatraCore/Atlases/Core/Atlas/Witness/Internal.hs) | P | Construction/elimination retain the complete owner and explicit index evidence. Close witness observation coverage, including the cross-carrier owner agreement laws already provided. |
| [Atlas.Witness](../src/DatraCore/Atlases/Core/Atlas/Witness.hs) | P | The public witness interface exports the checked retained-owner laws. Close the facade inventory and source/target witness observations. |
| [AtlasTransposal.Syntax.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Syntax/Internal.hs) | P | Native syntax normalization, ownership and execution equations are checked. Close the entire syntax/interpretation inventory over compatible trees. |
| [AtlasTransposal.Primitive.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Primitive/Internal.hs) | P | The primitive-from-action constructor retains exact owners, Hom and inverse. Close its full interpretation under the supplied object-action and owner agreements; callers must establish those premises. |
| [OrderedAtlasTransposal](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/OrderedAtlasTransposal.hs) | P | The facade preserves checked order and owning data-image behavior. Close public observations against the internal ordered-action model. |
| [Atlas.Materialization](../src/DatraCore/Atlases/Core/Atlas/Materialization.hs) | P | The public materializer retains structural source/target observations. Close complete facade correspondence under compatibility and source-owner agreement. |
| [Atlas.Morphism](../src/DatraCore/Atlases/Core/Atlas/Morphism.hs) | P | The exposed primitive-action interface retains owners, callbacks and laws. Close facade observation coverage rather than bypassing it through LiquidInternal. |
| [Charter.Counit](../src/DatraCore/Atlases/Derived/Cartography/Charter/Counit.hs) | P | The ordered counit, complete dependent image, cached coverage helpers and data evaluation with an owning witness are checked. Close the full observation/interpretation inventory; the application proof and outer constructor now have separate modules. |
| [Atlas.Morphism.Index](../src/DatraCore/Atlases/Core/Atlas/Morphism/Index.hs) | P | Identity/type-equality transport retains complete values at matching carriers. Close all index-transport observations needed by dependent image assembly. |
| [OrderedAtlasTransposal.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Action.hs) | P | The ordered-action wrapper has normalization and execution equations. Close complete forward/inverse/path and primitive-image observation coverage. |
| [AtlasTransversal.Image](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image.hs) | P | Runtime image operations and exact payload retention are checked. Application/index observations have moved to AtlasTransversal.Image.Application so their edits do not invalidate the runtime transversal implementation. Close the remaining observation/interpretation inventory. |
| [AtlasTransversal.Image.Payload](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Payload.hs) | P | Exact image pairs, normalization, whole-image identity and witness packaging live outside native evaluation. The packaging contract retains the complete pair and selected witness; elimination certifies that witness for both raw and normalized occurrences. Close the raw-to-certified dependent-payload interpretation and declaration review. Generic covered-action/native-image agreement through composition remains in AtlasTransversal.Internal. |
| [AtlasTransversal.Image.Evaluation](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Evaluation.hs) | P | Evaluate the actual owned insertion and retain its complete dependent image. Its full nine-constraint check exports. Close the raw-to-certified payload interpretation and declaration review; native and covered-application callers share this evaluator. |
| [AtlasTransversal.Image.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Action.hs) | P | Identity and composite dependent-payload laws are isolated from native evaluation. The full 47-constraint proof also identifies the actual evaluated image with its normalized action payload. Close the raw-to-certified interpretation review; normalized covered-action agreement remains in AtlasTransversal.Internal. |
| [AtlasTransversal.Image.Normalization](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Normalization.hs) | P | The full 59-constraint proof preserves the complete dependent payload through action normalization and normalized composition, including the actual evaluator. Close its interpretation review and carry the equations through native evaluation into the covered-action contract. |
| [AtlasTransversal.Image.Materialized](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Materialized.hs) | P | Its full 261-constraint check preserves source-normalization invariance, normalized output and validity of both image fields. Materialized identity equals occurrence normalization with its datum retained; composition equals sequential evaluation of the complete dependent pairs under the actual owners. Close the raw-to-certified interpretation review; the covered-operation relation remains a downstream obligation. |
| [AtlasTransversal.Image.Symbolic](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Symbolic.hs) | P | Its full 297-constraint check proves the whole dependent-image composition equation through symbolic identity removal and reassociation under the actual source, middle and target owners. The named executable Lean theorem builds. Close the reverse owning-payload interpretation and declaration review; propagate the equation into native/covered evaluation without treating this proof as completion of those callers. |
| [AtlasTransversal.Image.Application](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Application.hs) | P | The separately checked application packet retains its indexed action, source, input and complete image. Close the declaration/interpretation review of its public observation equations. |

## Pending modules

All rows additionally require **M**: a dedicated executable Lean model and its
interpretation. P here means that no independent Haskell algorithm/API repair
was identified, not that the Lean implementation already exists.

| Module | Class | Evidence and completion gate |
| --- | :---: | --- |
| [AtlasConfederation.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Internal.hs) | R + M | Existential component arrows are not tied to the selected source/target tags, and component composition accepts unrelated endpoints. Repair that boundary. Also resolve the family/merge-presentation relation in both models; currently their fields are independent. |
| [AtlasFederation.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasFederation/Internal.hs) | R + M | A page/ordinal hint is accepted as separation without a proof about either actual component. Introduce checked separation evidence tied to the two components and the written predicate. |
| [AtlasMapFederation.Internal](../src/DatraCore/DataTransformations/DataTransformationMaps/AtlasMapFederation/Internal.hs) | C + M | The wrapper combines a federation, canonical forgetting and a map witness. Require the exact retained federation/forgotten object and navigation-owner contracts after federation and Kan-extension repairs. |
| [DataTransformationMap.Internal](../src/DatraCore/DataTransformations/DataTransformationMaps/DataTransformationMap/Internal.hs) | C + M | The rank-polymorphic callback returns an AtlasMap at the same nominal object. Require the actual navigation owner and underlying presheaf action to agree, then prove the full-subcategory/expedition observations. |
| [Expedition.Internal](../src/DatraCore/DataTransformations/DataTransformationMaps/Expedition/Internal.hs) | C + M | expedition forwards a checked navigation inverse, but expeditionFromNavigation pairs a map and navigation directly. Establish actual representing-owner agreement and retained-observer contracts. |
| [Navigation.Internal](../src/DatraCore/DataTransformations/DataTransformationMaps/Navigation/Internal.hs) | P + M | The constructor already requires a checked pointwise left inverse. Build its executable model and prove interpretation into semantic Mono, plus constructor/eliminator observations; do not assume every semantic mono has an executable partial inverse. |
| [DataTransversal.Internal](../src/DatraCore/DataTransformations/DataTransformations/DataTransversal/Internal.hs) | C + M | Identity/composition/naturality callbacks are only unrefined unit functions. Add checked law packages tied to the stored actions, and model the presheaf/Hom syntax. An indexed value-family refactor may help but is not established as mandatory by this audit. |
| [StableDataTransversal.Internal](../src/DatraCore/DataTransformations/DataTransformations/StableDataTransversal/Internal.hs) | R + M | In addition to unchecked presheaf laws, the purported Kan extension exposes unrestricted representatives and has no enforced coend relation. Supply quotient-respecting equality/elimination and the extension universal property. |
| [HorizontalSum.Internal](../src/DatraCore/DataTransformations/StableConfederalData/HorizontalSum/Internal.hs) | R + M | The public value constructor exposes Day generators, with no enforced coend relation; horizontalSum ignores both presheaf dictionaries. Define the relation, respectful operations/elimination and Day interpretation, including the required monoidal structure. |
| [StableConfederalData.Internal](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalData/Internal.hs) | C + M | Presheaf/Hom law callbacks and representable/restriction assemblies are unrefined. Add checked packages and exact singleton-family/owner contracts; forgetting also depends on the repaired stable Kan extension. |
| [StableConfederalDataKleisli.Internal](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataKleisli/Internal.hs) | P + M | The wrapper and composition implement join after fmap after the first arrow. Once the monad is lawful, model them and prove category/evaluation equations; no independent composition algorithm defect identified. |
| [StableConfederalDataKleisli.Syntax](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataKleisli/Syntax.hs) | P + M | ProgramResult retains the target and passes the same supplied monad through composition. Model and prove run/return/sequence equations, retaining intermediate objects; correctness depends on the repaired monad interface. |
| [StableConfederalDataMonoidal.Internal](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataMonoidal/Internal.hs) | R + M | Endofunctor/monad laws are unrefined unit callbacks; unit/join families lack checked naturality in presheaf arrows and Fubini lacks checked coherence. Strengthen the law-bearing API and model the resulting lawful monad; bind's evaluation order itself is standard. |
| [AtlasHorizontalSum.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasHorizontalSum/Internal.hs) | C + M | Either reindexing gives the expected braider/associator/unitors. Certify each selected component's actual endpoints through the repaired confederation API, then prove inverse, naturality and coherence laws. |

## Dependency order and closure rules

The plan's [mathematical priorities and post-Charter milestones](LEAN_LIQUIDHASKELL_ALIGNMENT_PLAN.md#mathematical-priorities-and-work-after-charter)
give the rationale and completion criteria for this order. Module counts do not
determine mathematical priority.

1. Close Charter's remaining maps, unit and hom equivalence using the checked
   counit and lowering contracts. Establish valid owning occurrences at the
   component boundary before assembling the unit.
   Complete Dominion-inclusion assembly and its chained/ranked callers using
   the existing checked lower components.
2. Resolve the core owning-payload gate and remaining pagination/morphism
   boundary coverage. Reuse public contracts; do not repeat already completed
   native/ordered/stable ownership work or reopen the explicit inverse design.
3. Finish merge/sequence inclusion assembly. Repair confederation component
   endpoints and settle its presentation relation, then certify federation
   separation and base horizontal-sum coherence before dependent confederal
   constructions.
4. Build checked data-transversal/confederal law packages and their executable
   Lean models. Navigation/expedition/map work can proceed against the checked
   presheaf core, retaining actual owner/action relationships.
5. Repair Kan extension and Day convolution, proving their universal properties
   and required coherence, then the monad interface. Prove the dependent
   forgetting, federation-map and Kleisli results against those repaired
   interfaces.
6. Close P entries in coherent dependency groups. Review every exposed
   declaration and its premises before changing manifest status. Do not add a
   duplicate proof solely to give a private carrier or facade another marker.

For each completed boundary, the relevant evidence is the executable Lean
interpretation, a checked Haskell public contract, and focused positive/rejection
checks where a misuse must be excluded. Module counts do not prescribe one test
suite or one independent feature per row.

This audit changes documentation only. It does not change manifest coverage,
implement repairs, or run Lean/LiquidHaskell, runtime, parser/interpreter or
preprint builds. Implementation remains paused. Existing validation results in
the alignment plan are not new results from this audit. The public-import rule
remains in force; no source imports are changed here. The final preprint check
remains deferred until implementation is finished, and its content must contain
only the Lean relevant to the preprint, not the entire executable layer.
