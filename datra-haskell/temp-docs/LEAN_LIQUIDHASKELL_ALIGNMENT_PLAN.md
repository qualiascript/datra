# Lean–LiquidHaskell alignment

This is the canonical implementation plan. The objective is correspondence between
Datra's actual Haskell operations, checked LiquidHaskell contracts, executable Lean
models and the written mathematics. A matching type, marker or scalar observation
alone does not establish that correspondence.

**Alignment with DatraTopology is outside the scope of this goal.**
The current goal covers DatraCore. Existing DatraTopology results can
inform a core construction or proof. The [DatraTopology alignment notes](DATRATOPOLOGY_ALIGNMENT_NOTES.md)
describe a separate project.

The machine-readable module status and declaration inventory live in
[`lean-correspondence.json`](../../datra-lean/lean-correspondence.json). The audit
below lists unfinished modules and their closure conditions. Complete coherent
mathematical boundaries before pursuing module counts.

## Local commits

Commit new features regularly on `lean-alignment`. Check the staged
changes and run the focused checks for each feature before committing.
Always use the exact commit message `lean alignment wip`. Keep commits
local. Do not push.

## Audit and immediate priority

All 290 DatraCore modules meet their module-level criteria.
`check_alignment.py --require-complete`, the full Lean build and the
shared axiom audit pass. The focused checks cover the changed monad
and all Kleisli dependents, including the three public clients.
The 68 selected Core tests pass in 0.87 seconds in the built executable.
All 97 cross-language fixtures pass. The remaining [integration
checks](#closure-criteria) are the pinned library build and the full
public guard suite.

For any reopened modules, choose the easiest complete change across areas. Use the
[remaining module audit](#remaining-module-audit) in order, skipping a row
only when a prerequisite is still missing or a closer inspection changes
the estimate. Judge the work from the implementation, the Lean model,
the checked contracts and the public tests. A small wrapper can depend
on a missing proof about its underlying action. Count that proof in the
effort to close the wrapper.

For similar changes, prefer one that reuses a verified interface or lets
several obligations share a public client. Check the focused compiler
plan before editing a widely imported module. Use area and family totals
to report coverage. They do not determine which module comes next.
After a closure, remove its row, reconsider the cost of its dependents
and run `python3 scripts/audit_alignment.py --remaining` again.
The [DataTransformations implementation plans](#datatransformations-implementation-plans)
give the dependencies and acceptance tests for each of the five modules.

All three `Pagination` modules, the six projections of
`Atlas.Morphism.Evaluation.Internal`, all 45 `AtlasTransposals` modules
and all 72 `Charter` workers are aligned. The public `Charter` check
covers 167 interfaces. Its two clients verify the chart map, both hom
inverses and both naturalities through the actual exports. With unchanged
inputs they reuse both baselines and all 53 rejection cases.

All 95 Cartography and all 29 coalition modules are aligned. The ranked
and chained Dominion traversals share 126 modules. Their combined public
client uses exactly the 139 modules required by the two constructors.

All 62 `Atlases/Core` modules are aligned. The public Kan extension
checks the stored actions, both lookup equations and the extension
of compatible transformations. The Day operation checks lookup agreement through
`HorizontalSum`. Singleton restriction connects the confederal and stable
actions at the chosen observation. The Atlas map federation
depends on this forgotten action.

Keep a single proof cache and plan each root again before its next
batch of at most four uncached modules.

Cache timings elsewhere in this plan describe repeat runs on the same
inputs. Use the focused planner to check which certificates still match
before choosing the next batch.

All 37 `AtlasConfederations` modules are aligned. The horizontal sum
retains each component and its identity path in both directions.
Federation separation checks the two selected owners and retains the
certificate for every pair of distinct ranks. All twelve `AtlasSequence`
modules and all six `AtlasDerived` modules are aligned.
All sixteen `DataTransformations` modules are aligned.
The [stable Kan extension](#stable-lookups-and-the-kan-extension) checks
the observer at its selected action. The [forgetful functor](#singleton-reports-the-day-unit-and-forgotten-federations)
checks both singleton equations and both lookup paths at that action.
The [Atlas map federation](#atlas-map-federation) covers every semantic navigation at its actual owner.
The [Day tensor, monad and Kleisli models](#day-lookup-and-monadic-sequencing)
verify the equations for lawful actions. The Day client checks the stored
actions and the public eliminator. The Kleisli client checks the arrow
laws for the selected monad. The [program client](#program-syntax) checks
the middle action and execution order. The Fubini client checks
construction of a lawful package, the seven comparison laws and
interchange through the public module.

The owning coalition factory and Domanial producer have full proof and
public observation checks. The combined hom boundary passes all 1,319
constraints and exports its interface through the public facade.
Both public clients pass. The shared traversal worker transfers the
component law at the retained Atlas to the indexed witness.

[Coalization on stable transversals](../../datra-lean/Executable/Atlas/Coalization.lean)
is the comonad of `dominionAdjunction`. `Coa` extracts the covered
dominion and `DomInc` includes that dominion as a one-cell Atlas.
`dominionUnit_isIso` proves that extracting after inclusion recovers
the dominion naturally. `coalization_idempotent` proves that the
comultiplication is an isomorphism. `coalization_oneSlot` gives the
unique territory index and identifies the dominion there with
`Coa.obj X`. This counts outer positions independently of how many
distinct data the covered dominion contains.

Lean proves `SourceInvariant` preservation, cache equivalence, witness
range and the component premise. `Native.syntaxAtWitness`
uses those bridges and retains the complete native arrow through target
restoration. `RawCoalitionData.Produced` models the private storage paths.
`Native.PublicInsertion` uses their source invariant for the original forward
outputs. `DomanialInclusion.Hom` uses the stable raw composition exports
directly. The full public closure contains 127 modules. Consult the
focused plan before running the hom clients.

The factory consumes `OwnedPageElement` and erases its certificate into
the original raw storage.
Scalar origin equality alone does not establish payload ownership. The public
`coaToDomInc`, `coaToDomIncImage` and `coaToDomIncComponentInverse` contracts pass
156 constraints in `DomanialInclusion.Internal`. The native
`DomanialInclusion.LiquidInternal` boundary passes 322 constraints. Both
interfaces export against the owning factory. The indexed client verifies
these laws through the public facade. Re-plan after Haskell source changes.

`DomanialConstruction` retains one actual arrow, a checked image operation for
every Dominion value and a checked inverse-packet operation for every valid
source occurrence. Both observations refer to that same arrow.
`coalitionToDominionConstruction` owns the single native assembly.
`coalitionToDominionTransversal` projects its arrow. The indexed
`coaToDomIncConstruction` opens the target owner and origin while keeping this
record at the explicit native indices. `coaToDomInc` restores only the projected
arrow's nominal target through `restoreStableTarget`. The conversion preserves
the whole arrow, its lower transversal, owners, coverage and original raw inverse.

[The native Lean assembly](../../datra-lean/Executable/Atlas/DomanialInclusionNative.lean)
packages both observations in `evidence`. Opening the witness in
`evidenceAtWitness` supplies the range and component premises to that same
construction. `atWitness_constructionArrow` identifies its stored arrow with
the interpretation of the restored syntax. `atWitness_image` uses
`constructionImage_retains` and `atWitness_component` uses
`constructionComponent_retains`. The separate `syntaxAtWitness_raw_preimage`
law handles every raw target, including invalid caches and lookup failures.
`StableAtlasTransversal.Index` passes all 31 constraints and interface export.

`dominionTransversalImage` constructs the canonical source coalition and calls the
actual `mapCoalitionElement`. `coaToDomIncImage` proves that this complete result
equals `applyInsertion insertion value` for the original insertion and value.
`dominionRestoredImage` transfers that equation through the checked index
conversion. `DomanialInclusion.Forward` passes all 113 constraints and interface
export. Its owner-parametric model and the construction-evidence model build
through the production Domanial Lean target. This is a pointwise law for every
Dominion value; `dominionCoalitionReconstruct` covers the full canonical source
carrier. No equality on malformed raw source coalitions is asserted.
[Forward observation](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Forward.hs) ·
[Indexed observation](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Index.hs) ·
[Executable model](../../datra-lean/Executable/Atlas/DomanialInclusion.lean)

The returned arrow retains the complete original `coalitionInsertionPreimage`
callback, including failed lookups and successful off-image lookups. Its checked
assembly includes the actual coalition-map inverse law, owning callbacks, order,
coverage and stability. `forwardImage` is the single local proof used by both
the image operation and the inverse law. It consumes `coalitionForwardImage`,
then `coalitionInsertionLeftInverse` recovers the complete canonical source.
The insertion's forward range is canonical while its inverse domain remains raw.

Both existential eliminations retain the original witness, insertion and component
inverse premise. `coalitionWitnessValidityAt` transfers the complete validity
predicate, and the origin and datum observations retain the actual transported
payload. The witness module passes 41 constraints, its public baseline and all
11 rejection cases. The native and indexed construction modules use full
refinement inference to retain the evidence record's arrow refinements.

The indexed public client passes its positive baseline in 208 seconds and
all 22 rejection cases in a single 338-second batch. Alongside the constructor's input and owner contracts,
these cover the original raw callback, arbitrary raw target, complete reconstructed
source, complete forward result, original insertion and original Dominion value.
The component cases retain the whole observed packet, the supplied decoder among
other valid inverse choices, the original inverse premise and the valid original
source occurrence.
`stableCoalitionWitnessPreimage` continues to accept unrestricted raw targets.

The shared `orderedAtlasTransposalComponent` boundary returns the owning packet
of the actual stored primitive at native indices. It retains the entire original
component insertion at the normalized source, both actual owners, the original
source occurrence, normalized target and complete ordered data image. The full
`OrderedAtlasTransposal.Action` check passes 94 constraints and interface export
in 94.9 seconds. Its public client passes the baseline and all 13 rejection cases
in two compiler calls, including a competing action, whole inverse callback,
wrong occurrence and wrong owner. The executable `componentPacket` model proves
image, insertion and complete inverse-result retention and builds through the
production Domanial target. Use this shared boundary for the native consumer;
keep the `AtlasMappedObject` target index until the owning packet is eliminated.
[Retained component packet](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Action.hs) ·
[Packet model](../../datra-lean/Executable/Atlas/OrderedTransposal.lean)

`coalitionToDominionAction` names the single original constant primitive used by
native construction. Its contract retains the complete
`constantComponentInsertion`, including the supplied component decoder.
`coalitionOriginLeftInverse` adapts the original inverse premise to the existing
origin-forward operation. The construction's arrow contract additionally
identifies its stored primitive with this same action through the checked index
conversion. The full native module passes all 322 constraints and interface
export in 273 seconds. The retention equation is attached to the construction
record and observes its same `constructionArrow`; the arrow projection exports
that equation as well. The owner-parametric action model and its inverse-retention
theorem build. `DomanialInclusionNative` assembles this same primitive with
its object inverse, owning callbacks, order, original coverage witness, stability
and raw coalition inverse. Its production interpretation is proved under the
explicit raw-range and component-inverse premises described below.

`DomanialInclusion.ComponentInverse` observes the complete inverse of an actual
`AtlasMorphismImage`, retaining its source and target occurrences and its target
acceptance predicate. `withDomanialComponentInverse` opens the hidden cell indices
with an equation retaining the entire packet. `originalComponentInverse` names
the supplied decoder at that packet's target and the action's normalized source.
The inverse accepts target data certified by the existing `OwnedAtlasInsertion`
interface. Coverage is not required: failed and successful off-image lookups remain
observable. The observer introduces no lookup filter.

`DomanialInclusion.Components` materializes the actual retained hom;
`dominionComponentInverse` observes its complete inverse under the public target
witness. `componentOriginNormalized` retains the complete actual origin, and
`constantComponentInverseAt` retains the factory's whole inverse function at
that normalized target. `dominionComponentMapRetains` connects the supplied
component law to the original primitive through actual materialization.
`dominionNativeTransversalRestored` preserves the whole lower transversal through
`restoreStableTarget`, and `dominionRestoredComponentInverse` transfers the packet.

`constructionComponent` carries this pointwise evidence through both owning
eliminations. `coaToDomIncComponentInverse` concludes that the actual public
packet equals `originalComponentInverse` for the originally supplied decoder.
The inverse packet passes its refreshed 31-constraint check and interface
export in 68 seconds. The 108-constraint materialization check took 231 seconds.
The observation closure contains 99 modules. In Lean,
`Native.transversal_component_retains` proves whole-packet equality on the
assembled hom. `Native.atWitness_component` transfers that equality through the
witness-indexed adapter. `RawAcceptedImage` retains the accepted insertion at
the caller's raw occurrence. `PublicInsertion.rawImage` selects the component
at the normalized source and transports both directions back to that occurrence.
`rawImage_observe` gives the original decoder without requiring a genuine trace.
On genuine sources, `materialized_image` identifies the entire dependent image
of the returned arrow and `indexed_component` identifies its packet.
`observe` opens it with the unnormalized source, actual target origin and
target acceptance predicate.
Every accepted datum runs the supplied decoder. Only the forward insertion
needs `Produced.sourceInvariant`. These results do not turn a trace-valid raw
payload into an owning element.
The observer client passes its baseline and all ten rejection cases in two
compiler calls (110 and 131 seconds). They cover the entire decoder, both
occurrences, packet elimination, actual owner, valid source and the restored
arrow and result.
[Inverse packet](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/ComponentInverse.hs) ·
[Actual arrow observation](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Components.hs) ·
[Raw and materialized images](../../datra-lean/Executable/Atlas/DomanialInclusionImage.lean) ·
[Public packet elimination](../../datra-lean/Executable/Atlas/DomanialInclusionObservation.lean)

The public constructor retains the native component's supplied `backward`.
This is distinct from coalition lookup's original insertion `preimage`: their off-image choices are independent.
For doubling on naturals, two component callbacks can both recover every even
image while returning `Nothing` and `Just 42` on an odd datum. Reconstructing
an arrow with an unrelated valid callback cannot establish equality of its
complete native inverse. State the semantic hom inverse law separately; any
stronger callback-retention law requires the original callback or an explicit
agreement premise. Lean's left hom-inverse theorem concludes equality after
`toSemantics`, which does not establish raw-callback equality.

The lower `stableAtlasTransversal` constructor exports the complete original raw
callback through `stableCoalitionRawInverse`. Its public execution observation,
`stableCoalitionRawPreimage`, accepts every raw target. The full Core check passes
with 347 constraints and interface export. `CoalitionRawPreimage` is an observation
of the existing `stableCoalitionInverse` package, whose interpreter remains the
authority for lookup. `rawCoalitionInverseFor` exposes the same callback under
explicit endpoint equalities; the checked `stableActionCoalitionInverse` boundary
keeps existential index transport out of the reflected generic fold.

`stableInverseSourceOwner` records the actual source of the first restoring
inverse. Identity stores no owner. The source of each interpreted inverse
agrees with the source of its stable arrow. The Lean proof
[`inverseAgreement`](../../datra-lean/Executable/Atlas/StableInsertion.lean)
uses those indices and the injectivity of the canonical record representation.
It recovers the complete inverse from its source owner and raw callback.
The owner premise matters even when a primitive and identity agree on every
canonical target.

`NativeCoalitionSyntax.ofRawInverse` takes the actual transversal and a
callback from unrestricted targets to certified raw sources.
`ofRawInverse_retains` proves equality of the entire stored insertion after
reindexing its source. `ofRawInverse_lookup` retains both misses and successes
at arbitrary targets. `rawInsertion_produced` connects forward outputs to the
owning factory. `forwardCode_raw` and `inverseCode_raw` relate the two scalar
functions to that insertion for every candidate, including decoder aliases
and misses. `withPreimage_raw` connects certified elimination to raw lookup.
These results use the actual allocations as endpoints.
[Native stable actions](../../datra-lean/Executable/Atlas/NativeCoalitionAction.lean)

[The stable constructor projections](../../datra-lean/Executable/Atlas/StableConstructor.lean)
keep the original `NativeTransposal.Syntax` as an explicit input.
`EndpointOwners` spells out `TransversalOwners`, including compatibility
of intermediate owners. When the target is absent, the supplied endpoint
owners must agree. `EndpointOwners.included` follows the target witness
of that very tree through the included Hom. `lower_projections` requires
the interpreted tree to be the actual lower transposal. It identifies the
coverage owner, covered target, included Hom and chosen object preimage.
This last equation holds at every certified target. `witnessed_map`
compares the native map and materialized Hom on trace-valid inputs at the
matching source witness.

`ofRawInverse_owners` identifies the supplied transversal under the
constructor and both stored coalition owners, together with the unrestricted
callback. `stableAtlasTransversalSourceWitness` follows the stable syntax
itself. A primitive returns its stored source even if its lower transposal
is identity. Only an identity path uses the caller's target witness.
`sourceWitness_owner` identifies the selected owner and `sourceWitness_comp`
proves equality of the actual witnesses through normalized composition.
The audit of 13 declarations including the raw insertion and scalar
observations reports only `propext`, `Classical.choice` and `Quot.sound`.

The executable Lean `CoalitionInverse` is the single inverse interpreter for
both `StableCoalitionSyntax` and `NativeCoalitionSyntax`. The native specialization
retains actual allocations and uses full `RawCoalitionData` records. Its
`rawPreimage_identity` preserves every input field, and `rawPreimage_comp` proves
normalized composition on arbitrary occurrences, data and caches. The shared
`evaluate_comp` proves equality of the whole inverse package. The canonical
insertion and owning preimage elimination are views of this same interpreter;
`rawPreimage_stable` identifies the native lookup at canonical targets with the
production stable insertion. The witness-indexed observer is also a projection;
`witnessInverse_at` and `witnessPreimage_primitive` retain the complete raw
callback. These models build through the production Domanial target. The Haskell
public adapter carries the native worker's callback
equation through both continuations. The returned forward action has a checked
pointwise public law. The public component law is checked, and the native Lean
assembly proves both observations for the same arrow. The indexed adapter uses
the producer relation and the original witness predicate and datum observations.
`NormalizedStable` retains the complete `stableCoalitionInverse` through identity
elimination and reassociation. The public `normalizedRawPreimage` contract
observes the composition at every raw target. The 528-constraint normalization
check and interface export pass. Both public clients accept the retained
contracts and reject all 30 invalid claims.

The native assembly packages its raw morphism, owning callbacks, chosen inverse
and `singletonObjectOrder` proof in `OrderedMorphismAction`, then transports that
complete package through `orderedMorphismActionFor`. This uses the checked
index-transfer boundary already consumed by Charter. `constantObjectImage`
identifies the complete normalized target occurrence before the owning callbacks
assert raw element equality. `Native.orderedAction` retains that complete package
and its arbitrary-target object inverse. `Native.ordered_singleton` identifies
its interpreted view with `singletonOrderedTransposal` of the same action.

The owning-image model retains the complete occurrence/datum pair, the original
owning cell and the supplied coverage witness. Raw normalization covers malformed
inputs, and the raw materialized identity/composition laws preserve the complete
payload. These models build through the production Domanial adjunction. Use the
checked complete-image interfaces for the remaining interpretation and hom laws;
scalar observations alone cannot replace the dependent pair.
[Haskell ordered constructor](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Ordered.hs) ·
[Image interpretation](../../datra-lean/Executable/Atlas/Transversal.lean)

### Native model and its remaining premises

`Atlas.RawCoalitionData` stores an unrestricted raw source occurrence, raw datum,
cache code and origin rank. `HasCarrier` separately requires genuine payload
ownership and accepted data; `Valid` additionally requires the canonical cache
and origin. `canonicalEquiv` and `canonicalInsertion` preserve every stored field
and the original inverse when entering the categorical carrier. In contrast,
`Atlas.CoalitionElement` already requires a genuine occurrence and accepted datum;
its unrestricted cache fields alone do not model every Haskell raw record.

`StableTransversalConstruction` retains an arbitrary raw target carrier and the
actual transversal. `StableTransversalAction` specializes that same representation;
`toAction` derives its interpreted view without introducing another callback.
`Native.construction_raw_preimage` retains the original coalition inverse at every
`RawCoalitionData` target, including records with an invalid occurrence or datum.
The canonical restriction in `Native.toTransversal_preimage` is a separate law.

`Native.component` accepts an arbitrary raw source occurrence.
`component_interpretation` identifies its whole insertion with the retained
primitive’s accepted component. `transversal_component_retains` observes the
actual materialized hom and retains the original component packet and decoder.
`Native.evidence` packages both that law and the complete raw forward-image law
for the same `toTransversal`. `toTransversal_interpretation` connects this arrow to
the production Lean `coaToDomInc` through `sourceInterpretation` of the original
source owner; `toTransversal_semantics` connects it to the mathematical hom map.
These semantic equations do not replace either raw callback-retention law.

`Native.nativeSyntax` retains this exact Domanial construction as a primitive
of `NativeCoalitionSyntax`; `nativeSyntax_toStable` identifies its production
view. `nativeSyntax_composed_preimage` proves normalized composition with the
original supplied coalition callback at every raw final target. The native and
canonical syntax use the same interpreter, and `interpreted_comp` identifies
their normalized compositions.

The native assembly requires `insertion.HasRange RawCoalitionData.Valid` and the
original component inverse law. The public adapter derives them through
`witnessRange` and `componentLeftInverseAtWitness`. `SourceInvariant` records the
whole original owning origin and accepted datum without constraining the caches;
`valid_iff_cache` combines it with the actual trace, membership, charted-code and
rank computation. `witnessValidityAt` retains that entire predicate on representable
raw records. `witnessDatumAt` retains the original transported datum, and
`valueInsertion_presentation` identifies the complete forward record used by the
component premise.

`Native.syntaxAtWitness` uses these facts to instantiate the same native
construction and restore its target through the existing witness projection.
`syntaxAtWitness_raw_preimage` retains the original insertion's lookup at every
raw target. Its interpreted view `atWitness` has complete image, original component
packet and mathematical hom-map laws. `Native.PublicInsertion.sources` derives
the source invariant from the abstract forward carrier. Its `nativeArrow` and
`arrow` instantiate the witness adapter. The `raw_preimage`, `image`, `component`
and `semantics` proofs refer to the same insertion and target. The source
relation relies on the constructor paths below and the actual owner. Runtime
cell equality, scalar origin equality and trace validity alone leave payload
ownership open. The raw inverse domain remains unrestricted.
[Public insertion and hom laws](../../datra-lean/Executable/Atlas/DomanialInclusionHom.lean) ·
[Raw representation](../../datra-lean/Executable/Atlas/RawCoalition.lean) ·
[Shared inverse interpreter](../../datra-lean/Executable/CoalitionInverse.lean) ·
[Native raw composition](../../datra-lean/Executable/Atlas/NativeCoalitionSyntax.lean) ·
[Native assembly and interpretation](../../datra-lean/Executable/Atlas/DomanialInclusionNative.lean)

### Owning coalition construction and interpretation

`PageElements.Structure` publicly exposes raw `PageElement` and `PageElementCell`
constructors. Its `Eq PageElementCell` instance ignores the payload. The public
`Coalition.Element.coalitionElement` requires `OwnedPageElement` at the actual
page domain and origin, with accepted data and coverage of that same datum.
It preserves the raw source, datum and witness-derived caches. Meanwhile,
`coalitionElementValid` checks charted-data validity and cached rank.
`coalitionWitnessValidityAt` transfers exactly that predicate; it does not add
an owning certificate. Consequently those scalar checks alone cannot discharge
`RawCoalitionData.HasCarrier`. The checked Lean counterexample
`traceValid_normalized_not_owning` separates trace validity and normalization from
payload ownership.

The existing hidden-constructor `OwnedPageElement` provides the needed authority.
`RawCoalitionData.ofOwnedOrigin` proves that this package at the actual owner,
accepted dependent data and the original coverage witness produce a valid raw
coalition; `ofOwnedOrigin_retains` preserves the exact occurrence, datum and
witness rank. Its constructor-view, dependent-elimination and witness-independence
laws model the owning Haskell factory. `RawCoalitionData.withElement` observes
the complete raw dependent pair without restricting lookup inputs.
`Native.ownedCoalitionElement` obtains the actual Dominion origin and calls this
factory; its interpretation equals the complete erasure of the production
canonical producer, and its raw validity theorem is proved.

`dominionCoalitionElement`, the ranked/chained producers and `coalitionFromCovered`
use `withOriginPageElement`. The covered conversion transports the original
datum to that owning origin before construction. A `CoalitionView` remains a
read-only raw observation. Extensionality uses the canonical rank/decoder law;
there is no constructor from an arbitrary view. `rechartCoalition` recomputes
caches at an existing record's original source. `withCoalitionElementOf` retains
the entire reconstructed record, its exact raw view and the witness rank.

`Coalition.Element.Internal` and `Coalition.Element.Data` are private library
modules. The exposed `Coalition.Element` exports `CoalitionData` abstractly.
The only calls to the private storage constructor in production bodies are
`coalitionElement`, `coalitionFromCharted` and `rechartCoalition`.
`coalitionUnrank` passes the actual `originPageElement` to `coalitionUnrankAt`,
which invokes `coalitionFromCharted` only after successful decoding.
`rechartCoalition` takes the original stored source and datum.
`coalitionElementReconstruct` uses those same fields in its proof.

The private `Eq` and `Show` instances use the uncharted origin rank.
`RawCoalitionData.equal_iff_record` and `code_iff_record` prove that either
rank equality or code equality determines the whole record when **both**
records are valid at the same owner. The numbers need not coincide.
`independent_caches` changes each cache separately while preserving the
original owning source, accepted datum and public view. In the core test,
datum seven with cached rank eight compares equal to canonical eight and
prints as `CoalitionElement 8`. Opening the same value still returns seven.
[Storage observations and cache counterexamples](../../datra-lean/Executable/Atlas/CoalitionStorage.lean)

`RawCoalitionData.Produced` records the factory, successful decoder and
rechart cases at one fixed allocation. `Produced.valid` proves each case,
using `rechart_reconstruct` for the last. Conversely `decode_roundtrip`
recovers any valid record from its own code. Thus `produced_iff_valid`
characterizes the image of the private constructors at that allocation.
This equivalence does not apply to unchecked calls with unrelated witnesses
or to a record evaluated at a different owner.
`producedAtOrigin` connects the covered, ranked and chained producers to the
factory. `Native.ownedCoalitionElement_produced` covers the Dominion path.
`NativeCoalitionSyntax.map_produced` follows the actual stable path by induction.
Identity returns its input, a primitive applies the covered-element constructor,
and a composite passes the first output into the second action.

[The raw elimination and decoding laws](../../datra-lean/Executable/Atlas/CoalitionElimination.lean)
connect the production relation to the observations of `Coalition.Element.Data`.
With the source invariant, `produced_iff_checked` identifies the private
production range with the public cache check. `Produced.eliminate` compares
`withCoalitionElementOf` to the raw view for an arbitrary dependent consumer.
`Produced.covered` uses the witness recovered by `chartedCellCoverage`.
It covers the original occurrence and datum, has the stored origin rank,
and reconstructs the entire record through both recharting and
`coalitionFromCovered`. Reconstructing a coalition does not require equality
of all witnesses that could have justified its construction.

`coalitionElementReaches` checks page order and the transported trace.
`transport` applies the actual normalized membership insertion to the
stored datum even for a trace-valid target without owning evidence.
`transport_representable` characterizes when the complete output pair
has a certified interpretation. `Produced.transport_at` identifies the
actual result, rank and covering witness at an owning endpoint. The
[dependent laws](../../datra-lean/Executable/Atlas/Coalition.lean)
supply the view equation, composition along an arrow, normalization and
coverage transport. The constructor, covered conversion and finite decoder
supply owning evidence for the source. Transport to an arbitrary supplied
target does not establish that target's payload ownership.

`coalitionDominionAt` reindexes the same Dominion through `canonicalEquiv`.
Ranking reads the chart code. Lookup agrees with `decode` on every
candidate, including failures. `produced_iff_lookup` recovers the complete
record from its own code. `producedSemanticsEquiv` relates the private
production range to the covered Dominion at the semantic origin.

[`StableTransversal.carrier_map`](../../datra-lean/Executable/Atlas/CoalitionForward.lean)
identifies the stable insertion with the underlying covered action on every
canonical record. Both interpretations map the same source to the same
semantic extent element. Injectivity of the carrier equivalence recovers
the entire canonical record. At the retained allocations, `mapped_comp`
preserves both caches and the original dependent pair through composition.
`withAction`, `withElement` and `withCoveredImage` expose that same result.
`mapped_from_image` reconstructs it from a witness covering the actual
materialized image and the expected rank. `mapped_left_inverse` recovers
all fields of the input through the existing raw callback.

[`Native.domIncToCoa_forward`](../../datra-lean/Executable/Atlas/DomanialInclusionHom.lean)
specializes the equality to the Dominion unit. `Native.domIncToCoa_produced`
obtains the forward range from the producing covered action.
`producedRange` supplies the forward source relation to `witnessRange`.
`PublicInsertion.produced_iff_checked` identifies the range with the witness
predicate given the private source invariant. `PublicInsertion.checked`
derives that predicate for the supplied value. Callers supply the
component inverse law separately. No forward-range proof is required of an
arbitrary input to the coalition inverse.

On representable raw inputs, `witnessTarget_iff` characterizes the exact
`DomanialTarget` predicate. It combines the witness's cache check with
equality to the actual projected origin. `witnessOrigin_view` follows the
component inverse's transport to that occurrence and recovers the stored
pair. `Native.domIncToCoa_target` proves both clauses for the public result
of an arbitrary native path. The witness must retain the producing owner.
These statements give no authority to an unrelated allocation.
[Owning page elements](../src/DatraCore/Atlases/Core/PageElements/Ownership.hs) ·
[Canonical coalition factory](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Data.hs) ·
[Private coalition storage](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Internal.hs) ·
[Owning construction model](../../datra-lean/Executable/Atlas/OwnedCoalition.lean) ·
[Witness range and datum model](../../datra-lean/Executable/Atlas/CoalitionWitness.lean)

### What is verified

The inventory check passes with 2,315 registered correspondences and zero
inventoried trust directives. Each identifier occurs once in the manifest,
once in Haskell and once in Lean. The checker detects repeats within a
file and across files in the same language.
All 290 inventoried modules have executable models and pass their
module-level audit. Use the focused planner to identify which checks
need to run again after changes to shared dependencies.
[Inventory checker](../../scripts/check_alignment.py)

The native audit resolves all 2,276 distinct qualified Lean names in the
manifest and checks the axioms of 2,006 declarations. Its selection covers
Atlas merge, inclusion, transposal, sequence, confederation, federation and extent
operations, Charter, data transformations, navigations, expeditions, covered page elements, ordinal
arithmetic, natural encoding, Dominion decoding, consolidation transport, Folio
interval lookup, native trace chains, raw page elements and hidden arrows,
public page operations, page and Atlas construction, morphisms,
materialization, Atlas maps, pagination, ranked and chained Dominion Atlases
and coalization.
Across all selected declarations the only axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The [manifest](../../datra-lean/lean-correspondence.json) holds the module
families and extra declarations in `axiom_audit`. For a routine check,
`--lean shared` resolves each name and runs Lean's axiom collector with
one visited set. It reports the union across all selected declarations.
Use `--lean individual` for attribution and counts per declaration.
Both modes select the same 2,006 roots and 657 other name checks. The
shared run with 126 individual checks for Day convolution, the monad,
Kleisli arrows and program syntax takes 21.4 seconds including 9.0 seconds
of cooling.
With `--module`, either mode selects just those families and still
resolves all other names in the correspondence list.

The native Lean build passes, including the shared inverse
interpreter, full raw composition, owning coalition factory, actual Domanial
producer and witness-indexed public adapter. `RawCoalitionData.rechart_view` retains the original dependent pair;
`rechart_reconstruct` recovers the entire canonical raw record. The finite
`decode` model proves validity, complete origin retention and the exact raw
round trip. The source/cache equivalence, witness range and datum laws,
component-premise bridge and all three restored public observations build.
An axiom audit of 35 declarations, including `evidenceAtWitness`,
`atWitness_constructionArrow`, `nativeHomAt`, `foldDominionLookup`,
both raw callback laws and `domIncToCoa_scoped`,
reports only `propext`, `Classical.choice` and `Quot.sound`. The audit
finds no proof placeholders or added axioms.

`Coalition.Element.Data`, `Coalition.Action`, `Coalition.Element.Image` and
`Coalition.Element` have full-check and interface evidence of
336, 82, 43 and 13 constraints, taking 143, 133, 65 and 140 seconds. The public
factory, certified elimination and canonicalization client passes its baseline
and all 22 refinement rejection cases in two calls (84 and 81 seconds). These
cover actual domain and origin, coverage, canonical validity, the exact dependent
pair, witness rank, reconstruction and conversion in both directions. `DomanialInclusion.Coalition`
passes all 528 constraints and interface export in 100.3 seconds with 59 dependencies
reused. `Coalition.Element.Witness` has a full check
and interface export (41 constraints, 29 seconds). Its public baseline and all
11 rejection cases pass in two compiler calls, taking 17 and 19 seconds. The
native and indexed adapters consume these interfaces.

The public element client passes its baseline and 21 rejection cases
in two calls (80 and 81 seconds). It checks the validity of both operands for
rank extensionality, the exact decoded record at its charted code, the source
retained by a raw view and the transported datum and witness rank. The complete
image and owner client passes all 21 cases in two calls (82 and 90 seconds).
The axiom audit of 18 declarations covers the production range, arbitrary
dependent consumers, transport, decoder and semantic equivalence. The only
dependencies reported are `propext`, `Classical.choice` and `Quot.sound`.
The six public arrow and normalization cases pass (67 and 68 seconds).
GHC rejects a raw occurrence at the owning factory. The private reconstruction
check rejects the false carrier equation in 100 seconds.

`testAtlasConfederation` checks both orders of composition with an identity
and a stable identity wrapped as a primitive. Both paths retain one primitive.
`testAtlasFederation` selects leaves with different page counts, includes the
family on the left and applies the braider. It checks the returned tag,
both retained witnesses and the absence of a primitive on that path.
It also reassociates a family with two additional occurrences of the same
Atlas. Only the first of those two carries a primitive identity. Both
orders of reassociation preserve the returned tag, the two endpoint page
counts and the number of primitives on every path. The inverse restores
the original observations.

[The native horizontal sum](../../datra-lean/Executable/Atlas/HorizontalSum.lean)
uses `Retag.keeps` to match each source witness with the target witness
at the returned tag. Each structural arrow stores that witness in an
identity path. `Retag.naturality` compares whole component paths, including
the distinction between a primitive identity and an empty path. The
braider, associator and unitors satisfy both inverse laws and their
naturality squares. The two hexagons, pentagon, triangle and symmetry
hold before interpretation. `interpret_pair_compose` covers normalized
composition of arbitrary native family arrows. The interpretation theorems
identify both directions of each structural map with the corresponding
`StableAtlasFamily` action. The inverse braider swaps the two arguments.
The Haskell `Retag` contract equates the selected components of the two
actual presentations. `retagPath` uses this equality to build the identity
path at the original component. `reindexingHom` stores that path function
and the tag map together. The two inverse unitors use the canonical
confederation inclusions. `atlasHorizontalSumHom` requires compatible
paths for both inputs and checks their source and target owners.

`AtlasHorizontalSum.Internal` passes 105 constraints. Its public facade
re-exports the verified definitions. `AtlasHorizontalSumPublicGuard`
checks the original merge, both branches of the paired arrow and both
projections of each isomorphism. For every inhabited summand it checks
the target tag and the complete identity path independently.
One baseline and two batches of 24 rejections take 659.3 seconds,
including 193 seconds of cooling. An unchanged repeat reuses all three
checks in 0.3 seconds without invoking the compiler.

The [federation model](../../datra-lean/Executable/Atlas/FederationEvidence.lean)
checks the two owners selected by the actual tags. For unequal page orders
it compares `folioPageOrderType` on the padded spines. For equal orders it
asks both `elementAt` lookups for the same page and ordinal. Each hit
retains the complete dependent occurrence. `selected_data` identifies the
semantic dominion with the one stored at that occurrence after normalization.
`exclude_accepted_iff` expresses the singleton exclusion as a callback on
two raw values accepted by their original allocations.

[The chain proofs](../../datra-lean/Executable/Chain/OrderType.lean) use
finite Cantor coefficients to represent every position below the bound.
`Chain.positionIso` uses the checked decoder on those positions only.
`orderType_exact` identifies the entire order type and `position_exact`
identifies each ordinal position. Thus `Separation.checked_iff` proves
both directions of the correspondence, including padded pages.
`Federation.observed` keeps the caller's exact hint for distinct ranks,
and `Federation.certifies` supplies the premise of `Certifies.interpret`.
For two occurrences of the same Atlas, `self_separation_iff` requires
some cell with no accepted data.

The core fixture checks two owners that first differ at page one, with
orders two and one. It also checks two occurrences of the empty Atlas.
Forward and reverse lookups return their chosen pages zero and seven,
respectively, and both owners reject the next ordinal at those pages.
Both observers return `Nothing` for equal ranks without evaluating the
certificate callback.

[`atlasFederation`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasFederation/Internal.hs)
requires a `CheckedAtlasSeparation` for the two selected owners.
Use `differentPageOrderTypes` with the owners and a page where the orders
differ. Use `separatedCorrespondingPageElements` with two owned occurrences
at the same page and ordinal on equal-order pages. Its exclusion callback
takes any two data accepted at those occurrences and returns a contradiction.
For an empty Atlas, `absurdEmptyDatum` discharges this requirement.
The raw `AtlasFederationSeparation` constructors remain available for
observations and independent range descriptions.

`atlasFederationEvidence` observes the original certificate. Opening it
with `withAtlasSeparation` recovers the two owners and either the order
inequality or the two full lookup equations and exclusion callback.
`retainElement` keeps the lookup proofs lazy. `atlasFederationSeparation`
projects the raw hint from this same certificate. In Lean,
`CheckedSeparation.exists_iff` characterizes exactly the hints admitted
by the two constructors. `Federation.evidence_hint` proves agreement on
both rank branches without supplying a certificate at equal ranks.

`EmptyAtlas.Internal` passes 8 constraints, `AtlasConfederation.Result`
passes 11 and `AtlasFederation.Internal` passes 64. The
federation public client uses 64 interfaces. One baseline and 32
independent rejections take two compiler calls and 94.8 seconds,
including 8.2 seconds of cooling. A repeat on the same inputs takes
0.3 seconds and makes no compiler calls.

[`AtlasSequence.Resolution`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Resolution.hs)
passes 122 constraints. The supporting checks cover 84 in `Member`, 966 in
`Page`, 64 in `Data` and 132 in `Assembly`. `withMemberAt` preserves the
selected owner, the callback's claim and the exact lookup domain.
`SequenceOrigin` selects the datum's member and tests its extent.
`SequenceComponent` keeps the member index, actual owner and dependent
source together. A hit requires that member's tag and an accepted rank in
that cell. Missing lookups reject the datum.

[The native proof](../../datra-lean/Executable/Atlas/Sequence/Membership.lean)
recovers the original occurrence by decoding the ordinal sum position and
opening the selected trace. `cellContains_stored` compares padded membership
with the stored spine. `cellContains_finite` characterizes acceptance by the
member bound and the existence of a semantic value of the requested rank.
`sequenceDominionAt` takes the length of the same `memberList` used for
selection. It assigns rank `count * originRank + memberIndex` and retains
the `sequenceDatumDominion` decoder. The bound obtained from
`sequenceCellContains` supplies the premise for `dominionCoherence`.
`rawDominion_stored` proves agreement for every lookup, including misses.
`sequenceDatumInsertion` exposes both the forward function and the complete
preimage for any proof that the arrow preserves membership.

`sequenceMemberComponent` uses the owner's `atlasCellOriginRankInsertion`
in both directions. The inverse delegates to that insertion for every rank
with the chosen tag and returns `Nothing` for all other tags.
`sequenceMemberImageAt` requires that the target resolves to the very same
index, owner and source occurrence. `sequenceMemberNaturality` proves that
moving along the source arrow and then including gives the original tagged
rank. In Lean, `rawMemberComponent_indexed` identifies both operations with
the indexed component. `testAtlasSequenceOriginRanks` repeats a single
owner at up to five indices and checks each inverse against the original
lookup, including unused ranks, other occurrences and out-of-range tags.

The `Resolution` and `Data` clients reject 50 and 13 false laws respectively
in two compiler calls each. Both replay without compiling. The nominal role
guard rejects coercing a datum across cells. `testAtlasSequenceSelection`
exercises two one-cell owners with different rank images at the origin and
on pages 1 and 7. It checks the chosen decoder, the action into the fresh
origin, its inverse and rejection of a valid rank from the other member.

[`AtlasSequence.Transport`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Transport.hs)
passes 261 constraints. `sequenceFullCellLookup` and `sequenceLookupNative`
relate native member traces to lookups on every positive page, including
padding. `sequenceArrowNativeTransport` recovers the shared member index
and the suffix relation on that member's own traces.

[`AtlasSequence.Action`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Action.hs)
passes 468 constraints. `sequenceCellContainsPreserved` transports the
source rank either to the fresh origin or through the selected owner's
cell insertion. The proof argument to `sequenceDatumInsertion` stays lazy.
`sequencePresentation` provides identity, composition, normalization
and disjointness for the action used by `atlasSequence`. The client
rejects 48 false laws in two compiler calls, including a missing proof
and an empty insertion witness. A repeat uses the cached results.

[The Lean action](../../datra-lean/Executable/Atlas/Sequence/Action.lean)
relates the allocated presentation to the indexed model via
`rawIndexedEquiv`. Its map, rank, full decoder and preimage agree at
every valid occurrence. `rawInterpretationIso` then identifies the
allocated Atlas with the semantic finite sequence.
`testAtlasSequenceUnequalDepths` compares direct transport with the path
through the member origin on pages 3 and 6. Each repeated shallow member
accepts rank 8 at its origin and rejects it in the inverse image of cell 7.

[`DatraOrdinal.Addition`](../src/DatraCore/Atlases/Core/DatraOrdinal/Addition.hs)
passes 48 constraints for associativity and the zero left operand.
[`AtlasSequence.Inclusion`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Inclusion.hs)
passes 121 constraints. `sequenceMemberTracePosition` uses associativity
to identify the running prefix with the position in a nested page sum.
`sequenceMemberLookup` proves that the full folio contains the resulting
trace, including on padded pages. `memberIndexAt` identifies the complete
lookup. `memberAtIndex` changes only the phantom object parameter.
`sequenceMemberElement` fixes that parameter to the sequence carrier after
the proof has established equality of the existential occurrences.
`sequenceMemberIncludedImage` transports
the accepted rank along the identity at the selected occurrence, so the
raw caller need not identify the resolver's existential object token.

The [shared interval decoder](../src/DatraCore/Atlases/Core/DatraOrdinal/Interval.hs)
passes 16 constraints. Its [Lean specification](../../datra-lean/Executable/Ordinal/Interval.lean)
characterizes a hit by a bounded local position and exact reconstruction.
`intervalPreimage_eq` identifies the result with subtraction followed by
the local width check, including both kinds of miss. Merge and sequence
use the same decoder.
The sequence inverse checks the half-open interval starting at `prefixPageOrder`
and ending at the ordinal sum of that prefix and the member's page width.
`ordinalSubtractBetween` supplies a bounded local position together with
its reconstruction. In [Lean](../../datra-lean/Executable/Atlas/Sequence/Inclusion.lean),
`memberObjectPreimage_interval` proves equality with the semantic object
lookup, including misses. The mixed-depth test checks both endpoints
of the two-cell block starting at ω and rejects the neighboring blocks.
The inclusion client checks 33 false claims in a single batch of 33
plus a separate positive baseline. It includes an altered claim about
the complete occurrence selected by the target's index.

[`AtlasSequence.Morphism`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Morphism.hs)
passes 62 constraints. Each entry of `sequenceMemberTrace` uses the prefix
order at the page determined by its remaining suffix. The last entry is
the sequence origin. This preserves suffixes on arbitrary raw endpoints.
`sequenceMemberTraceLookup` proves equality with the whole native trace
on genuine inputs, including padded pages. A malformed endpoint has the
order type of its destination page as its position, outside every member
interval. Its shifted trace still satisfies the page law. The
[Lean model](../../datra-lean/Executable/Atlas/Sequence/Morphism.lean)
proves both directions of trace validity and equality of the full
dependent element for indexed inputs. `testAtlasSequenceRawArrows` checks
that an out-of-range position at one member's origin cannot select the next
member. The public client checks 26 false claims, including a change to
the indexed object on the valid branch.

[`AtlasSequence.MemberAction`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/MemberAction.hs)
passes 316 constraints. `sequenceMemberAccepted` transports a tagged
image to the sequence Atlas's own normalized occurrence.
`sequenceMemberAt` retains the original inverse and `sequenceMemberApply`
proves pointwise equality of the forward map. `sequenceMemberSquare` uses
the source Atlas's normalized transport and the target's retained action.
`sequenceMemberAction` supplies the page and naturality laws to the actual
primitive in `atlasSequenceMemberOrderedTransposal`. The
[allocated action in Lean](../../datra-lean/Executable/Atlas/Sequence/MemberAction.lean)
compares both insertion callbacks and transports naturality along the
equivalence of raw and indexed cell data. Both modules bound local PLE
unfolding at six. The public client rejects 32 false claims in two
compiler calls.

[`AtlasSequence.Order`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Order.hs)
passes 166 constraints. The common page is the smaller of the two page
numbers. `memberPrefixPositionAt` follows the native previous-cell maps
until it reaches that page. `sequenceMemberPositionAt` recovers the source
position and proves that the target position includes the member prefix
on that same page. `transposalOrderAt` in
[`AtlasTransposal.Element.Order`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Order.hs)
relates two successful lookups to the public comparison. The
[Lean proof](../../datra-lean/Executable/Atlas/Sequence/Order.lean)
and `sequencePrimitiveOrder` prove equality of the two comparisons,
including ties and reversed pairs. `sequenceMemberNormalized` uses the
bound on member depth to keep a genuine image fixed by normalization.
`testAtlasSequenceCommonPage` exercises the public ordered transposal
for unequal pages and a nonzero prefix. The order client rejects 32
false claims in two compiler calls.

`testAtlasSequenceUnequalDepths` checks the exact tag and rank on both
paths to the member origin and tests inverse rejection at a different
member and an unused rank. Reuse the seven sequence dependency clients
with matching batch sizes and fresh interfaces. The combined
`AtlasSequence.MemberAction` and `AtlasSequence.Order` proof check covers
81 modules. The public `AtlasSequence` root covers 82.

The [owning page lookup](../src/DatraCore/Atlases/Core/PageElements/Ownership.hs)
stores the actual domain and occurrence. Its refinement also identifies
the hidden chain and value with the cell selected by `pageElementDomainCellAt`.
Clamping the page to the end of the finite spine keeps that cell. At the
singleton prefix, the unique origin identifies the selected value.
`ownedPageElementLookup` therefore recovers the entire occurrence before
and after normalization. The proof uses the native index's stored value.
The Haskell equality instance of `PageElementCell` cannot establish this
law. The [Lean model](../../datra-lean/Executable/PageElements/OwnedLookup.lean)
proves the corresponding cell projection and round trip.

[`indexedOwnedTransposal`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Ownership.hs)
normalizes the occurrence selected by the index. `indexedElementAt`
identifies its payload inside the callback, where the object token is
still available. `ownedTransposalLookup` recovers the entire raw source
for any normalized owning input. The
[Lean lookup](../../datra-lean/Executable/Atlas/TransposalLookup.lean)
commutes with erasure and preserves absence as well as success.
The full checks pass 426 constraints in `PageElements.Internal`, 62 in
`PageElements.Ownership` and 65 in `AtlasTransposal.Element.Ownership`.
The page-element client checks 19 altered claims and four rejected
constructor or role uses. The transposal client rejects all 17 altered
claims, including one that keeps trace validity but drops cell agreement.

The [binary merge inverses](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Preimage.hs)
use this same owning lookup. The left side indexes the unshifted
position. The right side subtracts the left page's order type before
indexing. Both reject the common origin.
[`leftOwnedPreimage_agrees` and `rightOwnedPreimage_agrees`](../../datra-lean/Executable/Atlas/Merge/OwnedPreimage.lean)
use `indexed_elementAt` to prove equality with the chosen semantic inverse
after erasure, on every genuine target. `testAtlasMergeTransfinitePages`
uses the same Atlas on both sides. It checks both inverse paths at 0, 7,
ω and ω + 7 on regular and padded pages. The ordered action uses the same inverse on both paths.

The [binary merge inclusions](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Inclusion.hs)
select the member's own position on the left and add the left page's order
type on the right. `mergeFullCellLookup` applies at the resulting page
even beyond the stored spine. `mergeIndexAt` retains the selected payload,
page, position and trace. `mergeSelectedImage` uses `mergeResolvedTransport`
on the identity arrow to transfer membership to the resolver's selected
cell without identifying existential object tokens.
The [Lean model](../../datra-lean/Executable/Atlas/Merge/Inclusion.lean)
identifies the entire selected source on each side. The raw resolver
recovers the original page, including padded pages. The stored Atlas
uses `resolveStoredElement_left` and `resolveStoredElement_right` on
the clamped occurrence.

`AtlasMerge.Inclusion` passes all 112 constraints and exports the checked
interface. The public client checks both `leftMergeIncludedImage` and
`rightMergeIncludedImage`. It rejects 31 altered claims in two compiler
calls including the baseline. These cover the right offset, the selected
occurrence and its trace, membership of the tagged datum and equality
with the actual component image. The [allocated components](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Component.hs)
pass 187 constraints. The public client accepts both insertions and
rejects 31 altered claims about the original forward maps, inverses,
source and target requirements and membership after normalization.
The ordered arrows use those insertions at the
same occurrences selected by their object maps. `testAtlasMergeUnequalDepths`
checks the right offset at ω + 1 on genuine and padded pages and
compares raw and owning inverses. The
[Lean model](../../datra-lean/Executable/Atlas/Merge/Component.lean)
specifies the forward and inverse equations for every allocated owner.

The [common-page proofs](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Order.hs)
pass 136 constraints. For a pair on pages `i` and `j`, set `k = min i j`.
`mergePrefixPositionAt` follows each trace to `k`. The left inclusion
keeps both positions and the right adds the width of the left page at
`k` to both. The [Lean equations](../../datra-lean/Executable/Atlas/Merge/Order.lean)
and the two LiquidHaskell laws give equality of the source and target
strict comparisons. `mergeOrderProof` applies these laws to the mapped
pair when the order callback is demanded. `testAtlasMergeCommonPage`
checks strict pairs, reversals, ties and padding as the left width grows
from two to ω. The public client rejects 29 mutations in two compiler
calls.

The [owned merge inverses](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Preimage.hs)
use the native bound re-exported by [PageElements.Lookup](../src/DatraCore/Atlases/Core/PageElements/Lookup.hs).
The common root has no preimage. At a later page the left inverse checks
the left interval by indexing the original Atlas. The right inverse
subtracts the left width only inside the right interval. Both raw results
erase the native selection. Given an owned source and its image coordinates,
`leftMergeInverse` and `rightMergeInverse` recover the entire normalized
source. The [Lean proof](../../datra-lean/Executable/Atlas/Merge/OwnedPreimage.lean)
also identifies each projection with the semantic preimage, including
failed lookups. LiquidHaskell checks 57 constraints. The public client
rejects 30 changes to the interval, original owner, projection and image.
`testAtlasMergeTransfinitePages` checks both inverse APIs at the shared
root, on each side of ω and on a padded page.

The [merge naturality proof](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Naturality.hs)
passes 61 constraints. `mergeComponentNaturality` uses `cellOriginRankMap`
on either side, and `mergeAtlasMap` identifies the merged data map on
accepted inputs. `mergeComponentSquare` compares the two paths after
normalizing the endpoints. The [Lean square](../../datra-lean/Executable/Atlas/Merge/Naturality.lean)
retains the complete tagged datum. `testAtlasMergeNaturality` maps 3 from
padded page 5 to page 1 on two branches. The intermediate values are 6
and 3, with origin ranks 12 and 7. It checks the tag and rank on both
paths for both inclusions. The public client rejects 22 altered claims.

The [shared trace](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasInclusionTrace.hs)
passes 58 constraints. `inclusionTraceSuffix` counts the entries remaining
in a suffix to determine the page used by the shift. This preserves raw
transport even when an endpoint has an invalid position. The
[binary object maps](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Morphism.hs)
pass 99 constraints. The [Lean laws](../../datra-lean/Executable/Atlas/Merge/Morphism.lean)
relate validity in both directions and recover the exact indexed element
for each valid source. `testAtlasMergeRawArrows` and
`testAtlasSequenceRawArrows` share the same malformed source at position
one on page zero. Both send it outside the destination page. In a binary
merge the two shifted traces are `[0, 0]` and `[1, 0]`, both at position
two. The inverse rejects the endpoint and the valid source retains its
native payload. The binary public client rejects 32 changes to these
contracts.

The [allocated actions](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/InclusionAction.hs)
pass 267 constraints. `mergeComponentFor` carries the object map's result
type through to the insertion. `mergeNaturalityFor` uses the same map on
the two normalized endpoints and identifies both component applications
with their origin ranks. `leftMergeAction` and `rightMergeAction` store
the original owner, target, witness, object map and component. The
[Lean construction](../../datra-lean/Executable/Atlas/Merge/InclusionAction.lean)
proves that reindexing the accepted carrier preserves the map and
preimage, then transports the naturality equation to the allocated Atlas.

The [shared ordered inclusion](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasOrderedInclusion.hs)
passes 29 constraints. `inclusionNormalized` uses the strict depth bound
and the length of the valid target trace. `ownImage` identifies a
normalized image with the complete occurrence selected in its owner.
`indexOrderedInclusion` transports the original action and inverse through
both object indices. The [shared Lean proof](../../datra-lean/Executable/Atlas/OrderedInclusion.lean)
recovers the coordinates and trace of an owning representative from
scalar validity. A full inverse requires the original ownership witness.

The [primitive image and order laws](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Primitive.hs)
pass 60 constraints. `mergeDepth` checks that both inputs are shallower
than the allocated folio. `mergeImageAt` then identifies the normalized
image with the indexed result of the source's own inclusion. This lets
`mergePrimitiveOrder` apply the common-page comparison directly to the
two stored images. The [Lean proof](../../datra-lean/Executable/Atlas/Merge/Primitive.lean)
also covers scalar-valid sources with arbitrary payloads.

The [ordered binary constructors](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Internal.hs)
pass 217 constraints. `leftOrderedAction` and `rightOrderedAction` use the
same primitive action for data and order. `mergeForwardAt` indexes the
destination once, leaving the equality proof lazy. The raw inverse erases
the actual owning lookup. The [native ordered model](../../datra-lean/Executable/Atlas/Merge/Ordered.lean)
proves the two preimage equations for all genuine targets, including
misses. The public results retain the exact action, both owners and the
chosen partial inverse through index conversion.

The two action clients reject 16 and 32 altered contracts. All eight
merge clients cover 223 mutations in 16 compiler calls at batch size 32.
A warm run reused all sixteen results in 0.27 seconds.

The [native ordered sequence](../../datra-lean/Executable/Atlas/Sequence/Ordered.lean)
uses the same primitive morphism and inverse on the allocated Atlas.
For a scalar-valid input, `memberRepresentative` identifies the page
and trace needed for order and the entire mapped occurrence. The
source payload can still differ. `memberObjectInverse_roundtrip` requires
ownership to identify the original source after interval subtraction.
`memberOrderedAction` packages these laws with the owning callbacks.
`memberObjectInverse_agrees` compares the entire optional preimage with
the semantic member insertion on every genuine destination.
`nativeOrderedMember_preimage` carries that equality through the public
ordered transposal, including misses outside the selected interval.
`testAtlasSequenceUnequalDepths` checks the owning and raw forward and
inverse paths on the member's origin, intermediate, final and padded
pages. The comparison checks trace and cell observations alongside page
and position. The common sequence origin has no member preimage.

The [Haskell inclusion](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/AtlasSequence.hs)
passes 151 constraints. `memberImageAt` identifies the primitive image
with the result of the target index. `memberInverseAt` subtracts the
prefix at the source page and recovers the complete owning input through
`ownedTransposalLookup`. `sequenceMemberOrderedAction` stores those
proofs with the actual `sequenceMemberAction` and the chosen raw inverse.
`indexOrderedInclusion` takes the predicate on the sequence's final carrier
explicitly. Both index conversions retain that predicate, including in
contravariant positions. The public result identifies the original
primitive map, selected inverse and both owners.
The public client accepts the original contract and rejects 11 altered
claims in two compiler calls. They cover the primitive map, owners, full
occurrence, domain and each premise needed to select the member and
target. A matching warm check reuses both results.

[`AtlasExtent.Internal`](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasExtent/Internal.hs)
passes all 283 constraints and its public facade passes eight.
`atlasCellDominionObservation` retains the complete occurrence, membership
predicate and decoder. `atlasExtentObservation` specializes it to the owner's
origin. The [Lean interpretation](../../datra-lean/Executable/Atlas/CellDominion.lean)
reindexes the accepted carrier, proves equality of rank and every lookup
including misses, then identifies the whole package with the semantic extent.
The public client rejects all 24 mutations, including independent changes of
the predicate owner and decoder owner.

[`AtlasCoveredPageElement`](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasCoveredPageElement/AtlasCoveredPageElement.hs)
passes 79 constraints and its internal dependency passes 433.
`atlasCoveredAt` preserves the queried source and exactly the misses of
`atlasCoverageAt`. On a hit, `atlasCoveredAtResult` fixes both the datum and
the witness. [Lean](../../datra-lean/Executable/Atlas/CoveredObservation.lean)
checks reconstruction, the certified observation on that hit and equality
of the semantic covered elements after normalization. The cell and coverage
clients each use two compiler calls and reuse both on an unchanged replay.
The coverage client rejects all 50 mutations. Check the concrete
`CoveredPageElement a s d` before conversion to the indexed result. With
the pinned compiler a bare cast to `AtlasCoveredPageElement (AtlasObject a s d)`
can hide the witness precondition. The indexed client forces the concrete
application before returning it and also checks packaging under `Just`.
`testAtlasMembership` compares the source on pages 0, 1 and 7 with the
final region on page 0, including the accepted rank 2 and missing rank 3.

[`DataTransformation.Internal`](../src/DatraCore/DataTransformations/DataTransformations/DataTransformation/Internal.hs)
passes all 131 constraints. `presheafCompatible` requires a matching
intermediate action for two concrete paths. A shared value family alone
does not suffice. `identityAction` relates the transport of the whole arrow
to its pointwise action. `dataTransformationHomLeftIdentity` and
`dataTransformationHomRightIdentity` recover the original arrow, including
its two stored actions. `identitiesAgree` covers a pair of symbolic units.
Associativity is pointwise. The public client accepts the intended laws
and rejects 32 mutations in two compiler calls with batch size 32.
An unchanged replay needs no compiler calls.

[The Lean model](../../datra-lean/Executable/DataTransformation.lean) checks
the endpoint and component equations, naturality and Yoneda postcomposition.
`Between` allows a symbolic identity at any one action. For a concrete
arrow it requires compatibility and both actual endpoints. In the
[preprint's presheaf category](../../datra-lean/Semantics.lean#L4546),
`restrict` evaluates Atlas syntax before applying the semantic presheaf.
Given those endpoint actions, `interpret` constructs a natural transformation
from the same executable components. `interpret_identity` and
`interpret_compose` verify both category laws. This interpretation requires
the actions to agree with evaluation. Laws on syntax alone do not imply it.

At input 29, `testDataTransformationMap` distinguishes increment then
double (60) from double then increment (59). Both identities preserve the
result. `testAtlas` exercises `yonedaMapComponent` on the actual Atlas arrow.

[`DataTransversal.Internal`](../src/DatraCore/DataTransformations/DataTransformations/DataTransversal/Internal.hs)
checks the action on `identityAtlasTransversal` and
`composeAtlasTransversals` with the original indexed `DataTransversalValue`.
`dataTransversalHom` ties each component to naturality for its two stored
actions. Two concrete arrows compose naturally only when the target action
of the first equals the source action of the second. A symbolic unit can
act at any one presheaf. `UnitAction` certifies both changes of index,
and `TransversalPath` retains the complete arrow across them. Both unit
laws recover that arrow. Pointwise composition follows application order.

[The Lean model](../../datra-lean/Executable/DataTransversal.lean) treats a
whole Atlas transversal as a single input to `Action.map`. `Action.extend`
extends it to words for reuse of the data transformation Hom proofs.
`extend_injective` recovers equality of the original actions, so `middle`
checks agreement before extension. `square` specializes naturality to a
single actual arrow. The restriction of a presheaf in
[`DaTrav`](../../datra-lean/Semantics.lean#L4568) uses the identity and
composition equations of `Atlas.Transversal.toSemantics`. On semantic
arrows, `interpret` gives the natural transformation of the stated
presheaves and preserves identity and composition.
`dataTransversalHom_interpret` recovers the same component at each
executable Atlas after interpretation and restriction.

The implementation passes 110 constraints. The public client checks
the equations for the supplied action, the supplied component and the
identity component as propositions on the applications. Refinements
on the `DataTransversalValue` result alone can let false equations pass.
The client accepts the valid laws and rejects all 21 mutations in two
compiler calls. Unchanged inputs reuse all 79 module checks and both
client checks. The client replay took 0.3 seconds. On input 29,
`testRestrictedDataTransformations` distinguishes increment then double
(60) from double then increment (59) and checks both identities.

[`Navigation.Internal`](../src/DatraCore/DataTransformations/DataTransformationMaps/Navigation/Internal.hs)
requires a compatible path from the representable action. A symbolic
identity acquires that action at both endpoints. The constructor retains
the Atlas witness, the whole hom and the supplied decoder at every
component. `navigationLeftInverse` recovers the original symbolic path.
The full module passes 12 constraints. Through the public `Navigation`
module, the baseline passes and all 12 mutations fail in two compiler
calls. An unchanged replay reuses both checks.

[The executable model](../../datra-lean/Executable/Navigation.lean)
proves that `NavigationPath` gives a target action and a `Between` square.
`Navigation.injective` cancels equal images by applying the stored
decoder. Distinct paths can still denote the same semantic arrow.
To interpret a navigation into a presheaf `D`, identify the representing
object with the retained Atlas and the target action with the given
presheaf action under observation. Inserting a leading identity in a
source path must preserve the observed image. Equal target observations
must give the same optional decoded arrow after path evaluation.

Under these premises `Navigation.Presentation.app` evaluates the natural
transformation from its value at the identity and proves agreement on
every representative. For two semantic arrows, take their one-step
representatives. If their observed images coincide, the decoder gives
equal evaluated arrows by the left inverse. This proves `Mono` in
[the preprint's navigation](../../datra-lean/Semantics.lean#L4605).
`identityPresentation` satisfies the premises and interprets to the
identity. No inverse is inferred for an arbitrary semantic mono.

`testNavigationAndExpedition` embeds a path into the first of two copies
of the representable. Both decoders recover every forward input. On the
second copy, one returns `Nothing` and the other returns the original
path, which the test applies at the retained Atlas origin.

[`Expedition.Internal`](../src/DatraCore/DataTransformations/DataTransformationMaps/Expedition/Internal.hs)
requires `expeditionFromNavigation` to use the same owner for the
navigation and the supplied Atlas map. A common nominal index alone
does not identify the two witnesses. The direct constructor takes its
witness from the Atlas map. Both preserve the complete navigation,
including the original decoder on values outside its image.

[The executable model](../../datra-lean/Executable/Expedition.lean)
uses `AtlasWitness.owner_injective` to recover equality of witnesses
from the owner equation. `Expedition.represents` identifies the
representing object of the interpreted navigation with the retained
map's Atlas. `Expedition.interpret` then transports the coverage proof
`AtlasMap.isAtlasMap` to this object. Forgetting coverage returns exactly
the same semantic navigation.

The full implementation passes 26 constraints. The public client
proves both constructor contracts and uses `atlasWitnessOwnersEqual`
to compare the recovered witnesses. It rejects all 16 mutations,
including omission of the owner premise, in two compiler calls with
the baseline. The two clients together reuse four checks for 28 cases.
The core regression checks the two distinct off-image results again
after calling `expeditionFromNavigation`.

[`DataTransformationMap.Internal`](../src/DatraCore/DataTransformations/DataTransformationMaps/DataTransformationMap/Internal.hs)
specializes the stored callback to navigations into the actual presheaf.
For a concrete path, `NavigationInto` compares its target action. For an
identity, it compares the indexed action with the representable one.
`navigationInto_iff` proves that this test is equivalent to `Between`
for a checked navigation. The callback's result must have the navigation's
owner. `dataTransformationMapExpedition` uses that chosen Atlas map and
the original navigation. The inclusion forgets the object restriction and
exposes the unchanged path through `dataTransformationMapHomUnderlying`.

[The Lean model](../../datra-lean/Executable/DataTransformationMap.lean)
distinguishes the executable callback from the preprint's quantification
over all semantic navigations. To use `isDaTraMap` for a presheaf `D`,
prove `CoversRepresentatives`. For every Atlas representing a semantic
navigation into `D`, exhibit a navigation into the stored action whose
owner interprets to that Atlas. It may be a different navigation.
The proof applies the callback to the executable navigation and
transports its coverage along the owner equation. It never asks for a
partial inverse of the given semantic mono. `emptyPresentation` proves
this condition for the initial presheaf by evaluating a purported
navigation at the identity of its representing object.

An object presentation also requires a surjective observation that
commutes with the stored action. To interpret a morphism, check both
endpoints and prove that equal input observations give equal output
observations. `Descends.app` recovers the actual component on every
representative. `Descends.interpret_identity` and
`Descends.interpret_compose` verify the full-subcategory laws. Both
unit laws also hold on the original paths. Associativity is pointwise.

The implementation passes 18 constraints. The public client proves
the constructor, chosen map, expedition, naturality and inclusion
equations and rejects 19 mutations in two calls. The navigation,
expedition and data transformation map clients reuse all six checks
for 47 cases. On input 29 the wrapped composition and the category
instance give 60 for increment followed by doubling. The reverse
composition gives 59, including after forgetting the wrapper.

The 68 selected core tests include ordinals, chain sums, Folios, public page
elements, pagination, owning-folio lookup, owning transposal elements, Charter, binary merge, sequence, confederations, federations, Atlas
maps, navigations, expeditions, stable confederal restriction, the two survey
lookups, Fubini interchange and Kleisli sequencing. The merge
test uses the same Atlas twice. At ranks 0 through 8 it compares each
inclusion's inverse with the original lookup and rejects the opposite tag.
The ranked case compares the covered
image, raw action, stable insertion and `domIncToCoa` at the same target.
It observes validity, page, position, datum rank, charted code and origin rank.
The first nonzero input distinguishes doubling from identity while keeping
the canonical-code search small. The inverse test still uses 7 and 14.
The forward cases check the complete image and datum through the public
constructor into a multi-page target, execute `coaToDomIncImage`, and compare
direct and composed arrows at values 0, 7 and 100. The raw inverse cases retain
a noncanonical record with datum seven and cached rank eight through identity,
and retain both `Nothing` and a successful off-image result at 42. They compare
the identity-only path with an identity implemented as a primitive. Rebuilding
the former changes the malformed source to canonical seven. The latter already
returns canonical seven. Both agree on valid seven. They exercise
the actual Domanial hom maps and both public raw observers. The component cases
use the same forward insertion with two valid supplied decoders. One rejects
uncovered datum two and the other returns `Just ()`. On source pages 0 and 7,
`withDomanialComponentInverse` retains both outcomes, the source page and
the target's actual origin. The test compares their positions, traces, chain
order types and within-chain positions. It checks the target accepts that
datum independently of whether the decoder succeeds. All four cases execute
`coaToDomIncComponentInverse`.
The assembled hom laws exercise the real insertions and stable arrows.
The raw composite runs the increment inverse on seven and then the doubling
inverse on six, returning three. At eight the increment inverse returns seven.
The strict doubling inverse then fails and the permissive one returns 42.
The tests exercise `normalizedRawPreimage` on these records and check the
results through the public category instance. Composing the category identity
with the stable identity preserves the original malformed record.
The 68 selected tests take 0.86 to 2.00 seconds in the built test executable.
The pagination and Atlas evaluation clients reuse all 11 checks for
57 guards in 0.5 seconds.
Measure build and cooling time separately.
The Lean axiom
audit of 27 declarations covers both public insertion observations,
`materialized_image`, both functor laws, both inverse and naturality laws,
the malformed-rank counterexample, `dominionAdjunction` and `dominionLemma`.
The only dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The full `DomanialInclusion.Hom` check and interface export pass all 1,319
constraints in 310 seconds using retained interfaces. `nativeHomAt` compares the
whole hom insertion at the concrete Atlas index. `foldDominionLookup`
uses the original decoder only on a successful middle lookup. Together
they prove both naturality laws while preserving the two tuple exports.
The `DomanialInclusion` facade re-exports the checked implementations.
It adds no constraints of its own. The public clients exercise those
exports from a separate module.

`DomanialInclusion.Data` passes 33 constraints. Its client uses the exported
`constantCellRank` and `constantCellUnrank` functions to check both stored
callbacks and their results. The baseline and 12 rejections take two
compiler calls. `DomanialInclusion.Presentation` passes 108 constraints.
The allocation and transport client passes a baseline and 11 rejections
in two calls, including each endpoint's trace premise. Four isolated checks
cover private storage and the pagination recipe. The public
`pageElementSamePagePosition` client checks the two traces and page equality
independently. `testDomanialDecoder` checks the actual allocated carrier on
pages 0 and 7 at an ordinary rank, a decoder alias and a missing code.
[Carrier and inverse](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Data.hs) ·
[Presentation and allocation](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Presentation.hs)

`coalitionElementAtView` identifies the transported datum with the Atlas
action on the dependent pair from `viewCoalitionElement`. `dominionDatumAt`
uses that equality with the constant family action. `dominionViewReconstruct`
recovers the exact dependent view at the stored source and
`identityCellMapIdentity` preserves its value through transport.
`Native.checked_reconstruct` combines the producer's source invariant with
the checked cache predicate to recover the whole raw record. `Native.counit`
uses `canonicalEquiv` at its source. Its preimage returns the original
unit record and the unit accepts arbitrary raw inverse inputs.
`domIncCoaHomEquivLeftInverseCanonical` takes a certified target as a
premise and recovers the original source record. The unrestricted left
inverse law observes the original insertion's lookup at every raw target.

The `DomanialInclusion.Coalition` declaration review is complete. Lean's
`onePageCoverage_spec` uses the supplied source datum at its normalized final
region. `ownedCoalitionElement_interpretation` retains that pair through
construction. `raw_view_reconstruct` reconstructs the pair at the original
cell without a cache premise. `coaDomIncIso_retains` checks both projections
of the actual pair, including the unrestricted unit inverse.
`originForward_retains` proves both reachability and the complete original
forward result. `rawInsertionLeftInverse` reconstructs the entire valid
source at its image. Both exported clients pass, including the 15 unit,
counit, transport and coverage cases and eight raw inverse cases.
[Native unit, counit and raw reconstruction](../../datra-lean/Executable/Atlas/DomanialInclusionHom.lean)

`AtlasTransposal.Action` passes its 107-constraint check and the 20-case
public client in two compiler calls (23 and 24 seconds). The client checks
constructor premises on `transposalAction` itself. The owning composition
cases use independently opened owners, with equality of the whole middle
Atlas. `identity_owning` and `owning_leftInverse` retain the complete
source. `compAlongOwner_owning` and `compAlongOwner_erase` give both
owning operations and their raw projections, including failure and
successful off-image lookup. `compAlongOwner_interpretation` transports
the second action and its Hom using that same owner equality. Under each
action's agreement with its Hom, it identifies the complete composite
insertion and the mathematical arrow. `fromMorphism_agrees` supplies the
agreement for the normalized primitive with the original object map.
[Action and erasure](../../datra-lean/Executable/Atlas/TransposalAction.lean) ·
[Semantic interpretation](../../datra-lean/Executable/Atlas/Transposal.lean)

`AtlasTransposal.Objects` passes 112 constraints and interface export.
Five positive clients and 37 rejection cases pass in ten compiler calls.
`RawObject.materializeAt` follows the stored primitive owners, uses the
supplied witness at identity and transports a composite at the actual
middle owner. `retains` needs recursive compatibility alone. It preserves
both owner domains and the complete raw function. `objects_agree` identifies
the resulting package with indexed materialization at its actual source.
`compose` holds on every raw occurrence, including malformed inputs.
`identity` uses the normalization in the accepted source predicate.
`interpretation` connects the same execution to the mathematical arrow on
genuine elements. Each primitive retains its raw extension and proves its
agreement on owning elements.
[Raw and owning object execution](../../datra-lean/Executable/Atlas/TransposalObjects.lean)

`AtlasTransposal.Primitive.Internal` and `AtlasTransposal.Syntax.Internal`
pass their full checks and interface export. The materialized-action client
passes its baseline and all 16 rejections in two compiler calls. The native
client passes its baseline and 62 rejections in four calls. One separate
type check rejects supplying a raw element to the owning inverse law.
The data, identity, execution and inclusion clients pass four baselines and
20 rejections in eight calls. `observedTreeComposite` checks acceptance at
the intermediate owner. `observedOwnerCompositeInverse` checks recovery of
the original record with the required owning input.

In Lean, `NativeTransposal.primitive_retains` covers the supplied Hom,
owners, domains and all four callbacks. `map_agrees` follows the native
tree through identity elimination and reassociation in the included Hom.
`witnessed_map` identifies the actual materialized package at the source
witness. `preimage_retains` uses the supplied owning inverse, and
`composition_along_owner` transports the entire second tree through the
middle owner equality. It proves the raw lookup equation, equality of
owning insertions and the interpreted composition law.
[Native syntax and interpretation](../../datra-lean/Executable/Atlas/TransposalSyntax.lean)

The private `AtlasTransposal.Element.Internal` stores a single existential
page element at nominal Atlas, pagination and datum indices. Its public
constructor normalizes the occurrence. Its eliminator opens the retained
source. The public element client passes its baseline and nine rejections
in two compiler calls. `TransposalElementData.equal_iff` characterizes the
two fields used by `Eq` and displayed by `Show`. `equal_owning` proves
that these coordinates identify a genuine element at a fixed owner.
`equal_without_payload` changes the stored cell's genuine page while
preserving both coordinates, the trace and scalar validity. The resulting
record fails the payload check. The owning round trip therefore uses
the full record. `testOwnedTransposalElements` compares actual and padded
pages and varies each coordinate independently.
[Element observations](../../datra-lean/Executable/Atlas/TransposalElementOrder.lean)

`AtlasTransposal.Element.Index` passes 15 constraints and interface export.
The public client checks the baseline and 14 rejections in two compiler calls.
`TransposalElementData.identity` erases the scope while retaining the complete
occurrence. Its injectivity applies at a fixed owner. `preimageIdentity` lifts
this result through `Maybe`, so it preserves failure as well as every successful
candidate. `forIndex` transports raw and owning inputs along equality of the
indices. Indexing commutes with raw projection in both directions, and
`indexedElementWitness_agrees` requires equality of the actual owners.
[Index contracts](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Index.hs) ·
[Transport and identity](../../datra-lean/Executable/Atlas/TransposalElementIndex.lean)

The full checks for `AtlasTransposal.Objects.Index`, `.Preimage` and `.Order`
pass 73, 51 and 21 constraints respectively. Three public baselines and 27
rejection cases pass in six compiler calls. `RawObject.indexedMap_retains`
covers the Hom on arbitrary raw inputs.
`NativeTransposal.indexedMap_agrees` uses the trace and normalization checks
to identify this evaluation with the native action. `lookup_retains` preserves
every supplied inverse result, even outside the domain. On genuine elements,
`owning_map`, `owning_lookup` and `lookup_map` give raw projection and the
round trip at the original owners. `owning_semantics` identifies the map on
stored occurrences. `indexedMap_order` uses validity of both inputs and a
strict comparison. `ordered_semantics` transfers this law to the semantic Hom.
[Explicit object indices](../../datra-lean/Executable/Atlas/TransposalObjectIndex.lean)

Runtime checks use `cellObservation` because `Eq PageElementCell` ignores both
the chain and the selected value. At page zero, replace the singleton cell
by the first cell of a two-element chain. Position zero and trace `[0]` still
match. The chain order changes from one to two. Compare these observations
when testing raw Hom and inverse transport. `identity_scalar_counterexample`
shows why coordinates and a valid trace cannot establish equality of raw
inverse results. The full dependent equality comes from the owning and index
proofs.

The `Chain` client passes its baseline and 23 rejections in two compiler
calls (about four seconds). It checks boundedness, injectivity, successful
in-range lookup, the original callback, both restricted reindexing inverses,
the spine, both sum positions and the order direction. Both chains and
tagged sums recover the original value from its position. `lookup_matches`
proves that the raw result matches the requested position exactly when
the position is in range, even for a decoder with extra successes. The Lean model's
`reindex_retains` treats the selected target domain as a subtype. It
preserves a raw lookup through the supplied forward function at **every**
ordinal and proves the corresponding checked lookup separately.
`indexOf_retains` and `chainIndex_requested` connect objects and indices.
`compareInChain_lt`, `compareInChain_eq` and `compareInChain_gt` relate
length-first lexicographic comparison to the semantic order.
`hasArrow_correct` identifies the non-strict relation. `sumOrderIso`
identifies the resulting sum with the mathematical ordered sum.
[Indexed lookup and ordered sums](../../datra-lean/Executable/Chain.lean) ·
[Comparison and reindexing](../../datra-lean/Executable/ChainSequence.lean)

In Lean, `Native.domIncToCoa_coaToDomInc` identifies the entire insertion.
`Native.coaToDomInc_domIncToCoa` proves semantic equality using the forward
action at every origin datum. `Native.coaToDomInc_domIncToCoa_raw_iff`
characterizes equality of the coalition lookups at each raw target. It holds
exactly when the target is valid or the path contains a primitive, detected
by the retained source owner. `NativeCoalitionSyntax.rawPreimage_valid_iff`
proves this by following the actual inverse through composition, including
misses. `Native.coaToDomInc_domIncToCoa_canonical` uses `witnessTarget_iff`
to apply that result directly to the supplied raw target. Both its witness
check and its origin equality matter. The separately supplied component
decoder still requires its own agreement law.

`Native.domIncToCoa_naturality_left` and
`Native.domIncToCoa_naturality_right` compare whole insertions. On the right,
`stableCoalitionMapFor` acts on the certified first image. Its original raw
lookup runs first on every target, including a miss or a success outside the
image. `Native.domIncToCoa_naturality_right_image` gives the corresponding
composition on the interpreted coalition carriers.
`Native.dominionMap_identity_insertion` and
`Native.dominionMap_composition_insertion` identify the complete observed
insertions, including both optional decoders on every raw target.
`Native.dominionMap_identity` and `Native.dominionMap_composition` derive
semantic equality from their forward projections by one-page extensionality.
Before the hom map reads the datum, `Native.dominionMap_composition_raw`
proves equality of complete source records on success and preserves misses.
`Native.dominionMap_identity_raw_iff` proves that the mapped and native
identity return the same complete record exactly on valid targets.
`Native.identity_raw_counterexample` changes only the cached rank of the
original unit record. The raw identity keeps the changed record. The hom
inverse reads the same datum, and rebuilding its source restores the
canonical rank. This proves that the unrestricted equality would be false.

`Native.domIncToCoa_semantics` identifies the forward map with mathematical
coalization of that same arrow. `Native.DominionAdjunction` collects the two
inverse and two naturality equations. Its left inverse records semantic
equality, the complete `mapCoalitionElement` result and reconstruction from
the insertion's original lookup. Each Haskell law has a single refinement
alias shared by its implementation and the tuple returned by
`dominionAdjunction` and `dominionLemma`. `packAdjunction` builds the tuple
at four independent types so the solver keeps the Dominion source and
target witness distinct when instantiating the higher-rank fields.
The public client projects both
inverses from the first export and both naturalities from the second. A separate
client function checks the stronger canonical-target equation. Its rejection
cases drop the target certificate or change the recovered source.
The same client checks that the object action retains the original Atlas
owner and the arrow action returns the entire `dominionMap` result.
It checks both functor laws, separating equality of the composite forward
results from equality of the optional raw lookups. The baseline and all 15 rejection cases pass in two compiler calls
of 191 seconds each. Repeating both public Domanial clients reuses
all four results in 0.215 seconds with zero compiler calls.

| Boundary | Current evidence and remaining validation |
| --- | --- |
| Countable tags | `Dominion.Tags` passes its 16-constraint check and interface export. The positive client and ten rejections take two compiler calls. The checks cover the empty and singleton decoders, both parity branches, preservation of the original off-image results and checked round trips. The same `emptyDominion` serves the Domanial inclusion and empty confederation. The tag encoding leaves the presentation and component proofs separate. |
| Insertion range | `DomanialInsertion.Core` passes its full check (51 constraints). The range client passes its positive baseline and all eight rejection checks. It verifies canonical forward outputs, the original raw inverse, off-image success through composition and exact record retention when exposing an accepted codomain. |
| Lean production path | `Executable.DomanialInsertion`, `Executable.Atlas.DomanialInclusion`, `Executable.Atlas.RawCoalition` and `Executable.Atlas.DomanialInclusionNative` build. The coalition unit's model has a raw inverse, a separate range theorem and an unrestricted inverse-retention theorem. The complete-payload image, owning transposal, covered-application, canonical owner-transfer and actual coalition-map reconstruction models are in this build's dependency closure. |
| Coalition insertion boundary | `Coalition.Element.Insertion` passes its full check (53 constraints) and its exported-interface client passes a positive baseline plus all eight rejection cases. The three factories retain the supplied callbacks; the domain view retains the entire original raw record. |
| Dominion coalition constructors | `DomanialInclusion.Coalition` passes 528 constraints and interface export. Its public client passes the positive baseline and 15 rejections in two compiler calls (73 and 80 seconds). The checks cover the unit and counit domains, canonical forward outputs, exact one-page coverage, dependent datum transport at the origin and the unit inverse on arbitrary raw records. The Lean `unit`, `counit`, `counit_preimage` and `checked_reconstruct` connect these observations to the actual stored data. |
| Owning Domanial origin and raw inverse | `DomanialInclusion.Preimage` passes its full check (37 constraints), and its client passes a positive baseline plus all 21 rejection cases. `singletonOriginElement` retains the actual owner, page domain and complete origin occurrence; the raw inverse preserves every supplied lookup and explicitly retains the complete source in every successful result. `AtlasTransposal.Element.Order` and `DomanialInclusion.Order` pass four and 62 constraints respectively. The production Lean transposal uses the same owning-origin construction. |
| Constant object image | `DomanialInclusion.Action` passes its full check (36 constraints), reusing the refreshed 70-constraint component interface. Its available public evidence includes a positive baseline plus eight rejection cases. `constantObjectImage` retains the complete normalized target of the actual constant morphism at every raw source. `DomanialInclusion.Morphism` passes all 166 constraints and interface export for `coalitionMorphismAction` and `constantComponentValue`. The corresponding Lean theorems build in the production Domanial target. |
| Exact Domanial image coverage | `DomanialInclusion.Image` passes all 19 constraints and interface export. The 98-constraint `DomanialInclusion.Coverage` check has all 82 dependencies and targets cached. Both client baselines pass. The image client rejects six false laws and the coverage client rejects 14. The interfaces retain the complete component pair, original coalition witness, canonical origin, actual owners and the ordered arrow’s stored primitive. `AtlasTransversal.Image.Application` passes its full check (88 constraints), its positive client baseline and all 22 rejection cases. All Lean counterparts build through the production Domanial target. |
| Stable origin and indexed object image | `StableAtlasTransversal.Origin` passes its full check (17 constraints). `AtlasTransposal.Action.Index` passes all five constraints and interface export. `DomanialInclusion.Stability` passes all 14 constraints and interface export against the owning factory. Their Lean counterparts build through the production Domanial target. The indexed-image baseline and both rejection cases have been checked against the current export in 30 and 28 seconds. The origin retains its actual owner and complete normalized occurrence. Index transport keeps the action and input together; `constantOriginPreserved` establishes complete native origin equality before the page/position predicate. All three public client baselines and all 18 rejection cases pass (nine origin, two indexed-image and seven constant-origin cases), in six compiler calls. |
| Native Domanial path | `DomanialInclusion.Map.coalitionForwardImage` passes 96 constraints and interface export against the owning factory. Its public client passes the baseline plus seven rejection cases. It identifies the complete actual mapped coalition from the original source, action, target owner, component image and coverage witness. `coalitionToDominionConstruction` uses that law in both its retained image operation and raw inverse proof. The full 322-constraint native module check and interface export pass; the indexed adapter and both public observation laws pass 156 constraints. The raw Lean assembly, complete observations and production semantic bridge build. The witness-indexed model derives range and the component premise, preserves target restoration and proves all public observations. The indexed client checks the public observations of that same producer. |
| Returned Dominion image | `DomanialInclusion.Forward` passes 113 constraints and interface export. Its observer maps the canonical unit through the actual retained transversal. `DomanialConstruction` carries pointwise image and component-packet evidence for that same arrow. `dominionRestoredImage` preserves the complete result through target-index conversion. The owner-parametric observer, generic evidence record and `Native.evidence` build, including the complete raw forward result. `domIncToCoa_target` proves both clauses of the public witness predicate at the actual producing allocation. The native and indexed checks remain separate. |
| Returned component observation | `DomanialInclusion.ComponentInverse` passes 31 constraints and interface export; `DomanialInclusion.Components` passes 108. The packet retains the actual inverse, both occurrences and target acceptance. `constantComponentInverseAt` retains the whole decoder function at the actual normalized origin; `dominionComponentMapRetains` observes the original primitive through the actual hom. Target restoration preserves the whole lower transversal and packet. The executable models build through the production Domanial target, and `coaToDomIncComponentInverse` consumes these facts in the checked public constructor law. `Native.component` covers arbitrary raw sources and the assembled materialization law builds; `componentLeftInverseAtWitness` and `atWitness_component` retain the public witness datum and exact packet through restoration. `PublicInsertion.materialized_image` and `observe` instantiate the complete insertion and decoder on the actual public input. The observer baseline and all ten rejection cases pass. |
| Indexed Domanial construction | `DomanialInclusion.Internal` passes its full 156-constraint check and interface export. The 119-module closure includes the stable inverse owner contract. The constructor retains both actual owners, compatibility, coverage and the complete original raw callback. Its evidence record remains at native indices; `restoreStableTarget` names the same arrow under the target witness. `coaToDomIncImage` retains the complete original forward result. `coaToDomIncComponentInverse` retains the originally supplied decoder through the actual public component packet. The public baseline passes and the checker rejects all 22 mutations, covering a competing valid decoder, whole packet, original occurrence and inverse premise alongside unrestricted raw lookup and forward observations. |
| Raw coalition inverse | `DomanialInclusion.Coalition` owns the named raw-inverse boundary and passes its full check with 528 constraints. The public client passes its positive baseline and all eight rejection cases in two compiler calls. `coalitionInsertionPreimage` retains failed and successful lookups at every raw target and reconstructs the complete canonical source under the original owner. `coalitionInsertionLeftInverse` requires the actual forward image and recovers the entire canonical source. Both executable Lean counterparts build through the production Domanial target. The native callback consumes these contracts. |
| Indexed and ordered transposals | The native action package and exact component packet pass the full `OrderedAtlasTransposal.Action` check (94 constraints) and interface export. The packet client passes its positive baseline and all 13 rejection cases, including the entire chosen inverse. Its indexed action client passes its positive baseline and all 27 rejection cases. The indexed native and ordered constructor clients pass their two baselines and reject 20 and seven weakened contracts respectively. The ordered data-image client has 13 cases. The Domanial ordered constructor additionally has 17 one-page/order/construction cases. Preserve the entire action and original inverse at every genuine target. |
| Complete coalition image | `Coalition.Element.Data` passes 336 constraints, `Coalition.Action` 82, `Coalition.Element.Image` 43, and the public `Coalition.Element` facade 13. `coalitionTransversalImage` observes the complete input pair; the owning image elimination retains its actual target, materialized image and exact `mapCoalitionElement` result. Reconstruction requires a witness for that same normalized image. The complete-image client passes its baseline and 21 rejection cases, including the three owner checks. The coalition-action baseline and all 13 rejections pass. The focused driver schedules them in two compiler calls. `observedCoveredCoalition` permits conversion at another presentation only with equality to the retained target owner. Removing this equality fails, as does using one owner’s validity proof for another owner’s conversion. The native and indexed Domanial constructors and both public observation laws pass their full checks, and the indexed client passes its baseline plus 22 cases. The indexed client needs a rerun after the public facade is current. |
| Indexed primitive materialization | `Atlas.Materialization.Primitive` passes its full check (eight constraints). The shared materialization client passes its baseline and all 16 rejection cases. `indexedMorphismMaterialization` retains the complete primitive morphism across object indices. `materializeIndexedPrimitive` uses the actual symbolic hom's stored primitive to identify the entire raw materialization with the original action, including its component inverses. Both Lean counterparts build through the production Domanial target. Use this equality with `materializedApplicationImage` and the original coverage witness in the Domanial consumer. |
| Materialized covered application | `AtlasTransversal.Image.Materialized.Application` passes its full check (25 constraints), its public client baseline and all three rejection cases. `materializedApplicationImage` identifies the complete materialized occurrence/datum pair with `applicationImage` at the same certified input and retains its accepted-data validity. `coalitionForwardImage` consumes this equality with the original source datum and coverage witness. |
| Canonical owner transfer | `coalitionFromCoveredOwners` in `Coalition.Element.Image` passes in the full 43-constraint module check; its public client baseline and all three rejection cases pass. Equality of complete Atlas owners retains both covered validity and the entire canonical result for the same covered record. The public `Coalition.Element` facade also passes its 13-constraint refresh. |
| Actual coalition-map reconstruction | `Coalition.Action.Image` passes its full check (44 constraints), its public client baseline and all seven rejection cases in two client compiler calls. `mappedCoalitionFromImage` observes the actual public map and reconstructs the expected canonical result from a witness for its complete materialized image. Its contract requires the actual raw morphism, retained target owner, canonical source and expected result, full-image coverage and expected witness rank. `coalitionForwardImage` supplies the original Domanial component witness; its use in the complete native assembly passes the full 322-constraint check. |
| Owning image and coalition interfaces | The shared image interfaces have full-check evidence; use the cost table to identify required refreshes. The owning-image client passes its baseline and all 14 rejection cases. `Coalition.Element.Witness` has a 41-constraint full check and interface export, plus its refreshed public baseline and all 11 rejection cases. It exposes complete validity-predicate equality through `coalitionWitnessValidityAt`, alongside pointwise validity, origin and transported-datum observations. `witnessValidityAt` preserves the validity function. `witnessTarget_iff` and `witnessOrigin_view` tie the actual origin and transported datum to the abstract input. `witnessRange` and `componentLeftInverseAtWitness` consume this owner evidence in the public adapter. `coaToDomInc` consumes those checked contracts in its passing 156-constraint check. Refresh the coalition unit/counit and one-page coverage client against the complete-image dependencies. |
| Stable transversals | `StableAtlasTransversal.Core` passes its 347-constraint check and interface export. The constructor retains its original raw callback; `stableCoalitionRawPreimage` observes the same stored inverse at unrestricted targets. `.Index` passes its 31-constraint check and interface export; `stableCoalitionWitnessPreimage` retains the complete raw lookup, and `restoreStableTarget` retains the entire arrow through target-index restoration. Its executable projection and restoration models build; the indexed public client passes its baseline and all 22 cases. The Lean raw interpreter, canonical-view agreement and whole-packet normalization laws build through the production Domanial target. `.Coalition` passes its 408-constraint check and interface export. `.Normalization` passes its 528-constraint check and interface export. Both public clients pass their baselines and reject all 30 invalid composition and insertion claims. The constructor client passes its baseline and 22 rejection cases, including a competing callback with its own valid left-inverse proof. The native tree supplies the original transposal owners, chosen preimage and compatible Hom. The coverage projection identifies the same target even on an identity path. |
| Coalizing functor | [The allocation-indexed Lean model](../../datra-lean/Executable/Atlas/CoalitionFunctor.lean) transports the charted rank, optional decoder, forward action and original lookup. `hom_comp` proves equality of entire insertions, and `hom_interpretation` identifies the action with `Coa.map`. `domIncToCoa_scoped` composes that insertion with the unit. `Coalition.Internal` passes 239 constraints and interface export in 147.2 seconds. The public `Coalition` re-export passes in 121.6 seconds. The public client passes its baseline and rejects all 16 false owner, code, identity and composition claims in two compiler calls. |
| Stored convention and production behavior | All 68 selected core tests pass against the current indexed constructor, public hom exports and normalization. The direct and staged inverses recover the same complete source from the malformed rank fixture and both propagate an inner miss. The tests cover stored folio occurrences and cardinality, chain sums under fair traversal, sparse confederation tags, singleton restriction of a represented Atlas map, Domanial/ranked/chained producers, transposal action composition, Atlas transversals and stable Atlas transversals. They exercise off-image decoding, both rejecting and successful supplied component lookups on uncovered data, and failed and successful lookup through the actual Domanial hom maps at a raw coalition with mismatched cached rank. The approved stored-occurrence/page-count convention is retained. Parsing and interpreting tests remain excluded. |
| Adjunctions | `Charter.Map.Witness` and its client pass. `Charter.Adjunction` and `Charter.Internal` need current-source checks and the combined public client. Both Domanial clients pass, including all four tuple projections, the stronger canonical inverse and both functor laws. |

At a fixed Atlas, `OwnedTransposalElement.elementEquiv` identifies genuine native
and semantic transposal elements. `preimageOwned_mapOwned` recovers the complete
owning source, and `cachedOrderedConstruction_preimage` retains the original
chosen inverse at genuine targets, including off-image successes. The
native/semantic action-agreement premise remains explicit.

LiquidHaskell 0.9.14.1.1 emits `Assume Overwrites Specifications` on opaque
reflections including `transportObjectApplication`, `stableActionCoalitionInverse`,
`unindexValidTransversalImage`, `coalitionToDominionAction`,
`coalitionToDominionConstruction`, `coaToDomIncConstruction`,
`traversalLeftInverse`, `rankedDominionInsertionTraversal`,
`chainedDominionInsertionTraversal`, `canonicalPresentation`, `canonicalPagination`,
`stableCoalitionInsertionData`, `normalizedStableData`, `sequenceDataPreserves`,
`sequenceDataMap`, `sequenceDataAction`, `indexedOwnedTransposal`, `sequenceMemberObject`,
`leftMergeForward`, `rightMergeForward`, `leftMergeAt`, `rightMergeAt`,
`memberForward`, `sequenceMemberAt`, `sequenceMemberObjectPreimage`,
`sequenceMemberOrderedAction`, `leftOrderedAction`, `rightOrderedAction` and the opaque hom
helpers. The same warning applies to `atlasMorphism`,
`identityAtlasMorphismAction`, `normalizeAtlasMorphismAction`,
`composeAtlasMorphismComponents`, `composeAtlasMorphismActions`,
`atlasMorphismPagination`, `mapAtlasMorphismElement`, `mapAtlasMorphismArrow`,
the opaque Hom witnesses and evaluators, `atlasDataAt`, `atlasTerritoryChain`,
`atlasTerritoryElement`, `coverageRegionWitness`, `transportAtlasMapData`,
`chartCounit`, `chartLower` and `chartHomEquivFrom`.
`symbolicHomComposeOwned` has an unexpanded default branch at depth four.
The indexed check also leaves two default branches unexpanded
at depth three. `AtlasSequence.Transport` reports unexpanded default
branches at depths three and four in `sequenceFullCellLookup` and
`sequenceLookupNative`. `AtlasSequence.MemberAction` and `AtlasSequence.Order`
report an unexpanded default branch at depth three in `sequenceAtlasAccepts`
and `sequenceMemberNormalized` respectively. `AtlasSequence` reports
the same warning at depth seven in `memberInverseAt`. All five functions
pass their full refinements. `AtlasMerge.Primitive` also reports unexpanded
default branches in `mergeDepth`. Both strict bounds and the complete
image and order contracts pass.

The full image checks report unexpanded default branches in
`AtlasTransversal.Image.Observation` (depth 3), `Charter.Image.Composition`
(depths 3 and 8–11), `Charter.Hom.WitnessLeftInverse` (9),
`Charter.Hom.RightInverse` (6) and `Charter.Lower.WitnessObservation`
(7–9). Both witnessed naturality proofs have the same warning at
depth 6. It also occurs in the functor identity proof at depths 5
and 7 and in the composition proofs at depths 8–10. All pass their
complete module checks.

`Assume Overwrites Specifications` can also occur without an explicit
`opaque-reflect`.
`Bare.Measure.makeOpaqueReflMeasures` introduces opaque measures for free
symbols in reflected equations that have no logical definition. For example,
the reflected `yoneda` stores `yonedaIdentity` and `yonedaComposition`, and
`yonedaNatural` stores `yonedaNaturalityForAction`. For these helpers,
`Bare.addReflSigs` keeps the declared assertions and adds generated
signatures. `Bare.Check.checkDupIntersect` warns about the overlap.
`Bare.Axiom.strengthenSpecWithMeasure` strengthens the original assertion,
`Constraint.Template.varTemplate'` selects the asserted body check, and
`extender` exports the strengthened type. Full checks and public rejection
clients remain required for each affected interface.

### Where proof time is spent

These are read-only plans from `check_liquid_modules.py --dry-run` with the
pinned toolchain. Counts include the target. Times sum previous measurements
for known modules and exclude configuration, public clients and unmeasured
modules. Re-plan after changing any input. A timing can come from a GHC-only
build. The full proof of `DomanialInclusion.Hom` and its public facade
costs about 507 seconds when both need fresh interfaces.
`AtlasMerge.Internal` checks its assembly through `LiquidPlugin.h`.
The `AtlasMerge` facade re-exports those checked definitions.

The four page and Atlas public clients share 45 modules. The focused
plan for `Atlas.Ownership`, `AtlasExtent` and `AtlasTransposal` covers
55 modules. With matching interfaces the combined replay of 213
rejection cases and their four baselines takes 0.3 seconds without
invoking a compiler. Changes to these interfaces invalidate
downstream certificates. Rebuild only the roots needed for the next
observation and check the plan after each batch.

The focused checker and the public clients report elapsed wall time and
CPU time for the compiler and its children, including the solver. Cooling
and scheduling delays contribute to wall time. Only wall time enters the
plan totals. A certificate with just a wall time remains reusable. For a
small target, `COMPACT_GC=0` or `--no-compact` clears a remembered request
for in-place garbage collection on the next successful export. Leave the
setting unset to keep the per-module choice. Use `COMPACT_GC=1` for a
memory-constrained export. Resource settings alone do not force a check.

| Haskell root | Fresh checks / closure | Previous time for measured checks | Checks without timings |
| --- | ---: | ---: | ---: |
| `DatraOrdinal` | 0 / 4 | — | 0 |
| `Atlas` | 0 / 41 | — | 0 |
| `DataTransversal` | 2 / 79 | 121 s | 0 |
| `StableDataTransversal.Representative` | 0 / 41 | — | 0 |
| `AtlasCoveredPageElement` | 0 / 48 | — | 0 |
| `AtlasSequence.Inclusion` | 10 / 59 | 379 s | 0 |
| `AtlasSequence.Morphism` | 11 / 61 | 432 s | 0 |
| `AtlasSequence.MemberAction` | 12 / 62 | 491 s | 0 |
| `AtlasSequence.Order` | 15 / 80 | 831 s | 0 |
| `AtlasSequence` | 17 / 82 | 992 s | 0 |
| `AtlasMerge.Inclusion` | 1 / 56 | 41 s | 0 |
| `AtlasMerge.Component` | 2 / 57 | 118 s | 0 |
| `AtlasMerge.Order` | 3 / 69 | 161 s | 0 |
| `DatraOrdinal.Interval` | 1 / 5 | 2 s | 0 |
| `AtlasMerge.Preimage` | 3 / 50 | 31 s | 0 |
| `AtlasMerge.Naturality` | 3 / 59 | 168 s | 0 |
| `AtlasInclusionTrace` | 0 / 46 | — | 0 |
| `AtlasMerge.Morphism` | 2 / 58 | 147 s | 0 |
| `AtlasOrderedInclusion` | 2 / 61 | 260 s | 0 |
| `AtlasMerge.InclusionAction` | 5 / 62 | 345 s | 0 |
| `AtlasMerge.Primitive` | 4 / 74 | 437 s | 0 |
| `Coalition.Element` | 0 / 84 | — | 0 |
| `Coalition.Action` | 0 / 82 | — | 0 |
| `StableAtlasTransversal.Core` | 0 / 88 | — | 0 |
| `StableAtlasTransversal` | 0 / 95 | — | 0 |
| `Coalition` | 2 / 97 | 269 s | 0 |
| `DomanialInclusion.LiquidInternal` | 24 / 117 | 4,407 s | 0 |
| `DomanialInclusion.Internal` | 26 / 119 | 4,797 s | 0 |
| `DomanialInclusion` | 28 / 127 | 5,304 s | 0 |
| `Charter.Map.Witness` | 34 / 117 | 3,977 s | 0 |
| `Charter.Adjunction` | 77 / 160 | 12,206 s | 0 |
| `Charter.Internal` | 83 / 166 | 13,613 s | 0 |
| `Charter` | 84 / 167 | 13,903 s | 0 |
| `DomanialInclusion` + `Charter` | 109 / 208 | 18,785 s | 0 |
| `AtlasMerge.Internal` + `AtlasSequence` | 27 / 99 | 1,689 s | 0 |
| `AtlasMerge` | 15 / 87 | 1,017 s | 0 |
| `AtlasConfederation.Presentation` | 0 / 43 | — | 0 |
| `AtlasConfederation.Result` | 0 / 61 | — | 0 |
| `AtlasConfederation.Internal` | 0 / 93 | — | 0 |
| `AtlasConfederation` | 0 / 109 | — | 0 |
| `AtlasHorizontalSum.Internal` | 1 / 110 | 191 s | 0 |
| `AtlasHorizontalSum` | 2 / 111 | 382 s | 0 |
| `AtlasFederation.Internal` | 0 / 63 | — | 0 |
| `AtlasFederation` | 0 / 64 | — | 0 |
| `StableConfederalData.Internal` | 0 / 131 | — | 0 |
| `StableConfederalData` | 0 / 132 | — | 0 |
| `RankedDominionAtlas.Coalition` + `ChainedDominionAtlas.Coalition` | 14 / 103 | 597 s | 0 |
| `RankedDominionAtlas` + `ChainedDominionAtlas` | 43 / 139 | 6,317 s | 0 |

The evaluator depends on `AtlasMerge.Action` and `EmptyAtlas`.
`AtlasConfederation.Internal` imports
`StableAtlasTransversal.Core` directly for the stable arrow type. It needs
no coalition construction or normalization wrapper.

The indexed adapter shares the stable core and witness indices with the
public root. Plan the facade once for both constructor and hom clients.
Use the combined plan to count shared prerequisites only once.
The ranked and chained producers share
their dependencies. Include both in the same plan. Refresh the table with
the dry-run command below after editing the shared contracts.

[`ScopedInsertionData`](../../datra-lean/Executable/Atlas/StableInsertion.lean)
keeps the source and target allocations in its indices. The packet stores
the canonical insertion, its unrestricted raw inverse and both code functions.
`lookup` ties the two inverse observations together on canonical inputs.
`stableCoalitionInsertionData_primitive` identifies the actual action and
callback. `reown_retains` transports the whole packet across equal owner
descriptions. `stableCoalitionInsertionData_comp` proves equality of all
fields after normalization, including the callback outside the image and on
malformed records. `ScopedInsertionData.comp_assoc` and the two identity laws
also compare whole packets.

The Lean proof [`domIncToCoa_scoped`](../../datra-lean/Executable/Atlas/DomanialInclusionHom.lean)
identifies the entire insertion on canonical targets with the composition
used by `homAtOwner`. Both sides use the original optional decoder. On raw
targets, use `domIncToCoa_preimage` directly. In particular, the identity
path may return a record with incorrect caches unchanged.

The public hom module has refinements on the actual maps and four laws.
`atlasWitnessData` keeps the explicit carrier parameters available to the
refinements. `indexedAtlasOwner` changes the presentation of an endpoint
using its existing `AtlasObjectEquality`. `scopedMapFor` transports the
entire `stableCoalitionInsertionData` packet. `stableCoalitionMapFor`
projects the insertion only after the two owners and the original inverse
are available at the explicit indices. `nativeStableTarget` opens the same
index on the arrow. Restoring the arrow recovers its complete identity,
including its coverage observations and the raw inverse.

`homAtOwner` uses `composeUnitOn` to compose on canonical carriers while
retaining the original raw lookup. The lookup must equal the reverse
composition of both stored inverse functions. The Lean
[scoped hom law](../../datra-lean/Executable/Atlas/DomanialInclusionHom.lean)
identifies the entire insertion after the same change of index. The
[raw callback law](../../datra-lean/Executable/Atlas/StableInsertion.lean)
retains the lookup on unrestricted inputs. `domIncToCoaImageAt` compares
the complete forward results at the explicit carrier types. The public
client exercises both tuple exports. The indexed construction and hom clients
have 37 rejection cases and two positive baselines. At batch size 24 these
require four compiler calls with a fresh cache.

`witnessedInverseFor` equates the scoped inverse with the supplied
witness's entire raw callback. `reconstructLookup` needs a canonical
result only at the given target. It splits the optional result and
uses `dominionCoalitionReconstruct` on a success. The Lean
`coalitionLookupValue` law proves that projecting the rebuilt record
recovers exactly the original optional value. On a miss, both operations
return absence. The other direction requires a canonical target to preserve
the entire raw record.

`scopedCompositionAt` applies the normalized forward code twice and
uses extensionality on canonical data. `compositeRawCallback` identifies
the whole raw inverse before specializing the source to a Dominion. These
proofs use separate observations because off-image success and failure
are both observable even when the forward codes agree.

The full `DomanialInclusion.LiquidInternal` check and interface export
took 451 seconds, including 187 seconds of cooling. The indexed adapter
took 325 seconds and the traversal worker took 309. All three use
`--heap-limit 64G --compact --stack-limit 1G --heap-growth 1.5`.
`DomanialInclusion.Map` took 448 seconds at 48 GB with heap growth 1.2.
`.Stability` took 354 seconds with those settings. `.Forward` took
217 seconds at 48 GB with heap growth 1.5. `.Components` took 412 seconds
at 32 GB with heap growth 1.2. `StableAtlasTransversal.Index` took
169 seconds at 32 GB with heap growth 1.5. Retain these per-module resource
hints and confirm sufficient available memory before a necessary rerun. Re-plan
after changes to source, imports or checker artifacts and check fresh dependencies
in batches of at most four. Reuse certificates only when their dependency
fingerprints are current.

The three declarations in
[`Coalition.Element.Insertion`](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Insertion.hs)
are aligned: unit construction has canonical forward outputs and the original
inverse on every raw target; counit construction retains its canonical source;
and the domain view retains the complete original insertion. Lean's
`coalitionInsertionDomain_retains` proves equality of that raw record, and
`coalitionInsertionDomain_restricted` connects its accepted codomain view to
`restrictRange`. The full 53-constraint check and eight rejection cases cover
this exported boundary. The owner-specific coalition constructors and their
native consumers remain separate obligations.

The separate `DomanialInclusion.Coalition` module owns
canonical carriers, unit/counit construction and the origin-forward helper.
The native worker imports `StableAtlasTransversal.Core` without its composition
modules. `DomanialInclusion.Internal` owns indexed construction and its public
image and component-inverse laws; `DomanialInclusion.Forward` owns observation of the actual returned image.
`DomanialInclusion.Hom` owns the public hom maps and functor assembly and imports
the checked constructor. It imports the `StableAtlasTransversal` category
instance and refers to the defining modules for the scoped insertion selectors
and identity law. `StableCoalitionValid` retains both owner validity and origin
agreement without requiring the generic `Coalition` functor.
The unit/counit client's positive baseline and 15 rejections cover the
source certificate, transported datum, one-page coverage, raw unit inverse
and canonical forward range. Reuse this result while the interface is current.

Stable transversals retain five implementation boundaries: `.Origin` constructs
the normalized owning origin and identifies its indexed value; `.Core` owns
native construction and execution; `.Index` exposes the same raw inverse under
actual witness indices and restores the nominal target of the whole arrow;
`.Coalition` owns scoped insertion; and `.Normalization` owns composition and
its observations. `normalizedStableData` recurses on the middle subtree of
the first arrow. `reassociatedNormalization` takes that child packet directly,
retaining the subtree's original composition and all observations.
`.Internal` supplies the category instance and re-exports the public interface. The full `.Core`
check and interface export pass with 347 constraints in 144.5 seconds at a
32 GB cap, compacting GC, a 1 GB stack and `--heap-growth 1.5`.
`.Index` passes with 31 constraints and interface export in 97.2 seconds.
`.Coalition` passes with 408 constraints and interface export in 371.5 seconds.
`scopedActionForward` shares the target of the stored action between owner
transport and the result. `nativeRawCallback` specializes `composedRawCallback`
to the original carriers. The two input inverses and the result each expose
the same `RawInverseIdentity` as their indexed presentation.
`inverseAgreement` recovers the full package from the exact source owner and
raw lookup. `observedInverseComposition` joins those observations on a single
inverse. `coalitionInverseAssociative` applies the checked equality of the
callbacks before comparing the records. The full `.Normalization` check and
interface export pass with 528 constraints in 226.2 seconds.
`.Internal` and the public facade have zero local constraints. Their interface
exports took 110.8 and 96.1 seconds. The focused plan covers 95 modules.
`nativeComposedActions` takes the actual native result and its retained
transversal equality, so `nativeReassociated` preserves map, raw inverse and
path observations without relying on GADT constructor-term equality.
The checker remembers successful growth factors as
per-module resource hints; they neither change contracts nor certify a failed
check. The implementation interface and public facade forward the worker contracts and generate zero additional constraints.
Both stable clients pass. The first rejects 13 false native composition
claims. The second rejects 17 false owner, code, raw lookup and scoped
insertion claims. The four calls took 120.7, 135.4, 115.2 and 115.0 seconds.
Repeating that focused check with unchanged sources and interfaces reuses
all four results. The constructor client checks 18 owner, covered-action and
object claims alongside four raw callback claims, including substitution
of a competing valid inverse. Its baseline and 22 rejections pass in two
calls (145 and 155 seconds). Together with two associativity cases and 16
coalizing functor cases, the focused plan covers 70 rejections across five
public clients. With current interfaces it needs ten cold compiler calls,
including the five positive baselines.
The category instance delegates directly to the checked identity and composition
workers. The Lean interpretation proves the corresponding syntax and semantic
equations. Core tests exercise both operations through `Control.Category`.

Before editing a foundational module, check which unfinished clients depend
on it with `python3 scripts/audit_alignment.py --remaining --module PageElements.Internal`
or the corresponding root for `Atlas.Internal` or `DatraOrdinal`. Review
foundational contract changes together, then reuse current certificates and
finish consumers before opening unrelated proof work.
[Proof planner](../../scripts/check_liquid_modules.py)

### Shared completion gates

| Area | Concrete result | Required evidence |
| --- | --- | --- |
| DataTransformations | Presheaf actions are lawful and Kan and Day operations descend to the intended quotients. | Tie laws to the stored actions. Kan elimination respects stable reindexing. Day elimination respects reindexing in both factors. Establish the Kan universal property, the Day tensor and its unit. The Kan and navigation branch is independent of confederation tensor proofs. |
| DataTransformations | The extra executable monad and Kleisli APIs satisfy their actual laws. | After Day, check natural unit and join, monad and Fubini laws, then category and run, return and sequence equations. This code scope extends beyond the preprint's symmetric monoidal conclusion. |
| AtlasConfederations | Merge, sequence and concat consume the same owning-image contracts. Confederations carry matching presentations and selected component endpoints. | Native inclusion lookup retains the selected tag, target trace, datum and chosen inverse. Reject mismatched tags, components and composition endpoints. Preserve duplicate Atlas values at distinct tags. The public structural arrows preserve each selected witness and its complete identity path in both directions. |
| Cartography | The public adjunction retains the supplied maps, both inverses and both naturalities. Both Dominion constructors retain the original Atlas, insertion and component decoder. | Keep the two Charter clients and the shared Dominion traversal client current. Observe the raw inverse off the image. |

The indexed constructor and hom clients both import the public
`DomanialInclusion` and `StableAtlasTransversal` modules. Plan the public
`DomanialInclusion` root once and finish its closure in bounded batches
before running either client. Reuse `PublicInsertion.produced_iff_checked` at the
actual allocation. The private source invariant and the public witness
check together characterize the required forward range. An unrestricted
raw inverse argument has neither premise. The observation proof uses
`materialized_image` to transfer both directions of the dependent insertion
before opening its decoder. Keep the tests for failed lookups and successful
off-image lookups independent.

Preserve the two pointwise operations in `DomanialConstruction`.
`constructionComponent` observes the actual arrow and identifies its packet with
`originalComponentInverse` for the supplied decoder. The source occurrence,
normalized actual target and target acceptance predicate all remain observable.
The component decoder and raw coalition decoder are independent outside their
images. `Native.component_interpretation`, `transversal_component_retains` and
`construction_raw_preimage` provide separate proofs of those boundaries;
`toTransversal_semantics` supplies the mathematical forward-arrow equation.

The public client applies `domIncCoaHomEquivTo` and `domIncCoaHomEquivFrom`
on that same facade. It reads both inverse laws from `dominionAdjunction`
and both naturality laws from `dominionLemma`. The checked contracts can
be reused when refreshing Charter.

For raw composition, `NormalizedStable` and `normalizedStableData` retain the
stored coalition inverse through identity elimination and reassociation.
`normalizedRawPreimage` exposes the result at arbitrary raw targets.
`composedRawCallback` connects the full inverse package to the scoped
insertion. Both complete modules and their exported interfaces pass. The
public client rejects discarding an off-image success or using a different
second inverse. Runtime cases cover malformed records.
Use `rawPreimage_comp` and `Native.nativeSyntax_composed_preimage` for the
native interpretation.

In that bundle, connect the raw interpreter to the actual callbacks exposed by
`stableCoalitionMap` and `domIncToCoa`. The canonical insertion view accepts
certified targets; its agreement theorem alone says nothing about a malformed
raw input to the Haskell record. Keep canonical forward guarantees and export
the raw hom-map lookup equation separately. Do not infer canonical output for
an arbitrary raw identity lookup. The runtime regression distinguishes these
domains with datum seven and cached rank eight.

The native proof consumes `coalitionForwardImage`, the named raw inverse
and complete-source round trip, exact-image coverage and complete stable-origin
preservation. Reuse that certificate unless an input changes. Keep explicit
contracts and bounded SMT queries, retain per-module resource hints, and use
one compiler lane with at most four fresh modules per batch.

For the public hom laws, keep the canonical carrier and the raw inverse domain
distinct. `stableCoalitionMap` and `ScopedInsertionData` expose insertions between
canonical coalitions. `StableTransversalAction` retains a primitive inverse on
every raw target in `stableActionInsertion`, and `stableActionInsertionFor` preserves
that entire callback when exposing the canonical view. Prove retention of the
actual callback through native construction and public hom composition; a
canonical-only inverse equation does not cover malformed raw records or every
off-image success. Identity retains a raw input unchanged, so a general raw
inverse observation cannot assert canonical output without a canonical input
or a primitive source certificate. Preserve that behavior while deriving the
mathematical hom laws on their genuine carriers.

## Mathematical conventions and remaining decisions

1. **Normalized stored occurrences.** A folio retains a positive finite
   presentation and its constant extension to the full spine. A full-spine
   observation at page `n` denotes the stored occurrence at
   `min(n, length - 1)`. Atlas homs, identities and transposal injectivity
   act on these normalized occurrences. The user selected this convention.
   `Folio.collapse_include` proves the stored round trip, and
   `Atl.coherence_ne_identity` describes the comparison with the separate
   full-spine category. The preprint's Folio, Page Elements and Atlas
   definitions use this convention. [Semantic source](../../datra-lean/Semantics.lean)
2. **Stored page count.** Atlas cardinality is the positive stored folio
   length. The final page has index `|A| - 1`, and redundant final identity
   pages are admissible. A one-page dominion atlas has cardinality 1.
   Appending an identity page increases the stored count. The user selected
   this convention, which agrees with `cardinality` and `folioLengthData`.
   The core regression `stored folio occurrences and cardinality` distinguishes
   the one-page and identity-appended presentations: counts 1 and 2, equal
   full-spine chains, and distinct stored page-0/page-1 occurrences in the
   latter. Observations beyond the last page normalize to that last occurrence.
   [Folio constructor](../src/DatraCore/Atlases/Core/Folio/Presentation.hs) ·
   [Semantic cardinality](../../datra-lean/Semantics.lean)
3. **Countable tags and merge presentations.** The paper requires a countable
   tagged family *with a presentation*. Lean proves that every leaf set of
   its empty/atom/binary syntax is finite. Haskell indexes each binary
   tree by its leaf paths. An empty tree admits no tag. A binary merge
   retains two paths even for two occurrences of the same Atlas. Custom
   tags require both inverse equations. To extend
   the claim to infinite presentations, specify evaluation and prove both a
   stabilization bound and the page-chain ordinal bound. For example, the
   tag-ordered sum of chains of types `ωⁿ` for natural `n` reaches the excluded
   bound `ω^ω`. Tag countability alone cannot justify that construction.
   [Semantic presentation](../../datra-lean/Semantics.lean) ·
   [Confederation constructor](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Presentation.hs)
4. **Federation separation.** [`noCommonElement_iff`](../../datra-lean/Executable/Atlas/Federation.lean)
   proves that excluding a pair of singleton insertions requires at least
   one register to be empty. For two one-page atlases, `onePagePair_iff`
   proves this criterion for the entire federation, including all padded pages.
   Interpreting “no common element” as disjoint images would instead require
   a common ambient carrier and comparison maps. Require the page-order
   inequality or the chosen equal-order cell proof for the two selected tags.
   Use the paper's explicit no-pair clause for the current model and settle
   the intended interpretation before publishing a broader characterization.
   The Atlas horizontal sum uses confederations and is independent of
   this choice. [Federation predicate](../../datra-lean/Semantics.lean) ·
   [Haskell separation witnesses](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasFederation/Internal.hs)

## Audit across the mathematical layers

The audit compares the literate preprint definitions in `Semantics.lean`, the
executable models, the core manifest, the actual constructor/eliminator bodies,
public exports and the affected production consumers. The 28 unlisted core
files have no local function signatures and act as re-exports. Concat is a
production consumer outside the core manifest and remains in the validation
scope. Parsing and language-interpreter work are outside this alignment goal.

| Mathematical boundary | Current implementation gap | Completion consequence |
| --- | --- | --- |
| Chains below `ω^ω`, finite folios and normalized page elements | Public `DatraOrdinal` arithmetic and enumeration have executable proofs. `Consolidation.Internal` checks all three public category instances. Stored count and normalized occurrence semantics are agreed and regression-tested. | Review necessary public contracts before broad recompilation; no further folio convention decision is pending. |
| Atlas functors, dependent data and covered images | The owning path and whole-pair image laws are available. Raw scalar validity does not certify the heterogeneous cell: `Eq PageElementCell` ignores its payload. | Use original owning witnesses in production constructors. Keep generic raw-to-semantic interpretation hypotheses explicit; no fabricated-payload equality may close an ownership obligation. |
| `DomInc ⊣ Coa` and the Cartography adjunction | Lean supplies both semantic adjunctions. The native Domanial worker and indexed `coaToDomInc` adapter pass their full checks. The indexed client checks the `Produced` carrier. Both public hom clients check both inverses and both naturalities on the assembled maps. | Preserve each supplied partial inverse, including its off-image results. Semantic equality alone leaves these choices open. |
| Confederations and the Atlas tensor | `StableAtlasFamily` requires a tag-to-leaf equivalence and exact component equality. The indexed tree selects the components. The component Hom constructor and composition still admit unrelated owners. | Repair the representation before proving tensor coherence. The existing semantic result covers finite presentations; arbitrary countable merging is not established. |
| Federations | [`Separation.checked_iff`](../../datra-lean/Executable/Atlas/FederationEvidence.lean) characterizes valid hints by actual page orders, cell lookups and accepted data. `Federation.certifies` proves the predicate required by `Certifies.interpret`. | The Haskell certificate carries both owners and checks the chosen page and ordinal. Its eliminator recovers the original occurrences. Federation evidence is independent of the confederation tensor. |
| Presheaves, navigations and expeditions | `DataTransversal`, `StableDataTransversal` and `StableConfederalData.Presheaf` check identity, composition, naturality and the actual intermediate action. Navigation gives a semantic mono under its observation and decoder laws. Expeditions preserve that navigation at the actual map owner. Data transformation maps require that owner for each navigation into the stored presheaf. | Attach equations to the retained actions and exact owners. `Native.cover_navigation` gives representative coverage for the actual forgotten presheaf. |
| Stable Kan extension | [`universal` and `extensionIso`](#stable-lookups-and-the-kan-extension) identify the quotient and arrow action with `StaDaTrav.extendToDaTra`. The native test follows both presentations through a nonidentity lookup. | `withLeftKanExtensionValue` requires a `KanObserver` whose law covers both symbolic composition and presheaf composition. Apply this criterion at the chosen observation when forgetting singleton reports. |
| Day convolution and its unit | [`Model.comparison`](#day-lookup-and-monadic-sequencing) carries tensor coherence to the quotient of the two reports. `Native.factors_iff` characterizes the operations that descend to this quotient. | Require both lookup laws on public consumers and verify the stored actions against `observe_map`. `leftUnit_observe` and `rightUnit_observe` check the two unitors against the represented empty family. |
| Commutative monads and Kleisli execution | [`Effect.interchange` and `eval_compose`](#day-lookup-and-monadic-sequencing) check Fubini compatibility and sequencing for a lawful effect. `StableConfederalDataMonad` checks the five laws of unit and join. | The public constructors check Fubini coherence for the stored comparison. The Kleisli and program clients use the selected package throughout. |

The decisive regression inputs are small: a one-tag family paired with an empty
presentation; an arrow supplied for the wrong selected tag; a composite whose
middle owners differ; a false equal-order separation hint; and two Kan or Day
representatives related by a nonidentity reindexing. Certified constructors must
exclude the first four invalid packages. Quotient clients must give the same
result on the related representatives. Duplicate Atlas values at different tags
and successful native inverse results outside the forward image must remain
observable as before. These are acceptance criteria for future guards, not
claims that those guards currently pass.

The dependency order has two branches after the Atlas/presheaf foundation:
ordinary presheaves → navigation and stable Kan extension; certified finite
confederations → Atlas tensor → confederal presheaves → Day → monad/Kleisli.
Atlas map federations join the federation, navigation and Kan branches. Resolve
the confederation component endpoints before downstream tensor proofs.
Design the quotient eliminators before their consumer laws. Continue
to use a single compiler lane across both branches.

### Stable lookups and the Kan extension

[StableDataTransversal](../../datra-lean/Executable/StableDataTransversal.lean)
stores a target, an Atlas arrow into that target and a report at that target.
For a stable lookup `a`, the same value can be written as
`(u ≫ i(a), x)` or `(u, F(a)(x))`. The theorem `factors_iff` says a handler
on triples gives a unique observation on the quotient exactly when it
agrees on every such pair. The unit presents a report at the identity.
For a natural family `β` into a restricted presheaf `G`, the unique extension
evaluates `β` at the stored report and then applies `G` along the stored arrow.
`universal` proves this is a left Kan extension and `extensionIso` compares
the whole functor with `StaDaTrav.extendToDaTra`, including its arrow action.

[The representative presheaf](../src/DatraCore/DataTransformations/DataTransformations/StableDataTransversal/Representative.hs)
stores the witness, arrow and report with one common target. It uses the
same `presheafCompose` as Yoneda. For a primitive `f`, the path
`presheafCompose id f` has an extra identity node. `composeAtlasHoms id f`
returns `f`. The presheaf law requires both lookups to produce the same
representative even with identity as the stored arrow. `Raw.primitive_lookup`
proves the paths differ and their actions agree. `Raw.reindex_identity` and
`Raw.reindex_composition` establish the two laws on complete stored values.

`Raw.present_reindex` uses `finite_presheafCompose` to interpret this action.
`Raw.move_lookup` uses the underlying hom of the actual stable transversal.
`Raw.reportHom_between` fixes both presheaf endpoints. The report map
preserves the witness and path and commutes with every reindexing.
`Raw.present_map` identifies its action on lawful reports after quotienting.

The full representative check passes nine constraints and reuses all 40
interfaces on repeat. `KanRepresentativePublicGuard` checks the actual
packaged lookup and report map, both laws, both endpoints and naturality.
The positive client and its seven rejections take two compiler calls
and reuse both results on repeat. This checks the action on stored
presentations. Descending to the quotient additionally requires the
stable lookup law.

For reports that are stable arrows into a fixed target, `lookupEquiv` proves
that the full composite Atlas arrow determines the quotient value.
`checkKanLookups` follows that arrow through the public data action. Doubling
four and incrementing gives nine on either presentation. Reversing the order
gives ten. A further double and increment gives nineteen on both presentations,
whether lifted together or separately. Reversing those two maps gives twenty.
`Raw.cannot_observe_target` rules out recovering the intermediate Atlas
when a stable lookup changes it.

[`KanObserver`](../src/DatraCore/DataTransformations/DataTransformations/StableDataTransversal/Internal.hs)
pairs a handler with the selected stable action and a law for each
lookup. `withLeftKanExtensionValue` applies that handler to the stored
presentation. `kanObserverLookup` relates two ways of extending the path
to applying the stable action to the report. One path uses
`composeAtlasHoms` and the other uses `presheafCompose`. This matters
when the stable arrow is an identity and the path is a primitive.

`Raw.balanced_iff` characterizes the observations that factor through
the quotient generated by these native moves. `Raw.present_balanced`
proves both paths present the same mathematical value. The native
quotient makes no claim that every mathematical arrow is realizable.
`Raw.cannot_read_owner` excludes observing the intermediate owner.

`stableDataTransversalCompatible` requires agreement of the two actual
middle actions in a composite. `kanReindex` describes the change in the
path and `kanMapReport` describes the change in the report. Neither
operation replaces the witness. `Raw.liftHom_component` proves the latter
equation for the whole transformation tree, including symbolic units.
With the source and target actions fixed, `Raw.liftHom_lookup` takes
either lookup move to the corresponding move at the target by naturality.
Thus `Raw.observer_natural` pulls a balanced observation back to the source.

LiquidHaskell verifies 152 constraints in `StableDataTransversal.Internal`
and exports the public interface. `StableDataTransversalPublicGuard`
accepts the baseline and rejects all 36 false laws. It shares the 21
action and transformation cases of `DataTransversalPublicGuard` and adds
seven observer and eight extension cases. The constant handler returns
the same owner along both paths. A handler returning the intermediate
owner cannot discharge the lookup law. With all 103 interfaces current,
the baseline and rejection batch replay in 0.3 seconds without invoking
the compiler.

### Singleton reports, the Day unit and forgotten federations

[Confederation presheaves](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalData/Presheaf.hs)
use the normalized family composition and the supplied component at each
object. `Stored.interpret` extracts a natural transformation from a tree
with matching actions. `Stored.interpret_unit` and `Stored.interpret_compose`
identify its action on units and composites. The `Representation` proofs
recover the full arrow at each object through both inverse laws of `PathIso`.

The presheaf depends on 93 modules, including itself. The Day, monoidal,
Kleisli and syntax implementations need 111, 113, 115 and 117 respectively.
The paired survey uses the public family operation `mergeAtlasConfederationHoms`.
They can be verified independently of singleton restriction and forgetting.
`ConfederalPresheafPublicGuard` shares the 21 action and transformation
checks with the transversal clients. The four additional cases check both
inverse laws, precomposition on recovered paths and the empty map.
LiquidHaskell checks all 125 constraints and exports the presheaf interface.
The client accepts the specified operations and rejects all 25 weakened
contracts. Both the module and the client use `--etabeta` to reduce the
functions in `PathIso`. The two cold client checks take 339 seconds wall
time including cooling. With all 93 interfaces current, replaying the
baseline and all 25 cases takes 0.3 seconds and no compiler calls.

[Singleton restriction](../../datra-lean/Executable/StableConfederalData/Forget.lean)
has two separate operations. `singletonStep` uses the source witness,
the report's target witness and the transversal to build a primitive
family arrow. `SingletonArrow` retains both witnesses with the path
while the object equalities specialize its indices. The ownership proof
for a composite uses the endpoints of the raw tree, which normalization
preserves. The confederal action then runs on the lifted arrow.
`restrictStableConfederalDataHomToStableAtlases` changes the payload
at that same witness. The path can record repeated primitive identities.

`restrictStableConfederalDataToStableAtlases` takes the confederal action,
a lawful stable action, a report reader and a proof that reading commutes
with each owned singleton lookup. `Singleton.Restriction.identity` and
`composition` derive the laws after reading. Raw equality requires the
two equations in `Singleton.Compatible`. A semantic `Observation.along`
supplies the required equation on singleton lifts via `Observation.restriction`.
A reader for singletons alone makes no claim about arbitrary families.

A `SingletonPresentation` retains the Atlas path and report. By
`report_target` the report already contains the target witness.
`withForgottenStableConfederalDataValue` uses the selected reader and a
`KanObserver` for its stable action. `Restriction.lookup` covers both
symbolic and presheaf composition. `present_stored` identifies the
action of a compatible transformation tree when its components agree with
the semantic transformation under observation. `forgetIso` compares this
construction with `StaConfDa.forgetToDaTra`.

The focused Core tests observe 41 before and after the identity,
42 after incrementing and 43 after applying the increment twice.
LiquidHaskell checks all 106 constraints in `StableConfederalData.Internal`.
The public `StableConfederalData` interface exports the singleton lookup
and observer laws. `SingletonRestrictionPublicGuard` accepts its baseline
and rejects all 25 mutations in two compiler calls. The cold run takes
811 seconds, including 360 seconds of cooling. Use a 64 GB heap cap with
compacting GC, heap growth 1.5 and a 1 GB stack for this client and the
worker export. The focused root reuses all 132 interfaces. With the
same inputs the baseline and all 25 mutations replay in 0.3 seconds
with zero compiler calls. The guard cache checks the local interfaces
and recognizes `Data.Maybe` from the pinned `base` package.

[The empty map](../../datra-lean/Executable/StableConfederalData/EmptyMap.lean)
acts by precomposition into the empty confederation. `dayIso` identifies
its semantic representable with the preprint's Day unit. It exchanges the
identity report and canonical point. At each executable source, `onto`
constructs a primitive representative for every semantic observation.
An arrow into the empty family rules out every source tag, so the component
function has empty domain.

For a [forgotten federation](../../datra-lean/Executable/StableConfederalData/Federation.lean),
`routeEquiv` identifies the Kan value at an Atlas `X` with a pair
`(i, X ⟶ Sᵢ)`, where `i` is a tag and `Sᵢ` its underlying Atlas.
Read the component chosen by the singleton report and compose its arrow
with the represented arrow. The inverse uses the same tag with the identity
component. This calculation preserves distinct occurrences and works
before imposing separation. The core test follows both tags through the
actual forgotten action with the presentation order reversed.

[Atlas map federations](../../datra-lean/Executable/AtlasMapFederation.lean)
store the federation and the data transformation map built from its
canonical forgotten action. `atlasMapFederationAtlasMap` evaluates the
stored callback at the supplied navigation. Its `NavigationInto` premise
checks the concrete target or the endpoint of a symbolic identity.
`ExpeditionOwner` ties the returned Atlas map to the navigation's witness.

**Values.** At any executable source, [`fromNative_onto`](../../datra-lean/Executable/AtlasMapFederation/Routes.lean)
realizes each semantic value. The [arrow construction](../../datra-lean/Executable/Atlas/Realization.lean)
transports each map of data from the normalized source cell. The native
representative uses the chosen tag, target witness and identity report.
`Native.fromNative_reindex` checks lookup after reindexing the stored path.

**Owners.** A semantic navigation selects one component and a mono into
it. [`Atlas.Realization.onto`](../../datra-lean/Executable/Atlas/Owners.lean) reconstructs its
source with the same pagination and data functor. Ordinal coefficients
recover the original order on each chain. The prefix construction retains
every transition, including composites and repeated final pages. The
genuine cell key shares the data family across padded occurrences.
[`Native.cover_navigation`](../../datra-lean/Executable/AtlasMapFederation/Decoder.lean)
realizes the navigation at this owner. Its component agrees with the
given semantic arrow on every input. `Package.interpret` applies the stored
callback to that representative and transports the chosen map's coverage
along the owner equality.

**Decoders.** The public left inverse recovers the exact syntax of each
input. For interpretation, `Native.Presented` also requires the matching
owner and endpoint, the observed Yoneda unit and the decoder condition
from `Navigation.Presentation`. By `Native.respects_iff`, the evaluated
optional result must factor through the forgotten value. Different
presentations of a single value have to agree even on whether the
decoder succeeds. For a fresh representative of a mono, `decode` first
tries the inverse on raw syntax. On a miss it lifts the semantic inverse.
`decode_denote` verifies both cases. No supplied decoder is replaced.

**A two-page test.** [`Probe.component_criterion`](../../datra-lean/Executable/AtlasMapFederation/Probe.lean)
says that each component with nonempty extent must have exactly one cell.
To see necessity, take two pages with a datum only at the origin. The
origin is uncovered. Choose a datum in the component and send the final
cell to any cell distinct from its origin. This gives a mono because
the cells stay distinct and each map of data is an embedding. Conversely,
a mono into a one-cell component has a one-cell source. Its final cell
covers the origin. A source mapping into a component with empty extent
has no origin datum to cover. Thus `Probe.mono_test` detects every failure
using this one stored Atlas.

`Native.map_iff_callback` proves the equivalence for callbacks on presented
navigations at actual raw owners. The reverse construction uses
`findAtlasCoverage` at the supplied owner. The Haskell constructor accepts
a callback with the stronger obligation to work on all navigations into
its action. The one-cell federation of `Probe.semantic` satisfies the
paper's property. In the raw Lean model, `Native.send` can keep even a
nonmonic arrow injective on syntax by keeping identities, primitives
and composites distinct. `Probe.no_callback` rules out a callback on
all such raw navigations for the same federation. More generally,
`Native.empty_component` forces empty extent at every component under
that quantifier. `Native.map_of_raw_callback` proves the implication
to the paper's property.

This example uses classical partial inverses. `Native.kan_collision`
compares a primitive with the same path under a leading identity.
`Native.no_kan_decoder`
rules out recovering this particular syntax through any fixed singleton
reader and matching balanced Kan observer. The Core fixture
`checkForgottenTag` compares paths of sizes 3 and 5 and reads the correct
tag at both occurrences. The Lean construction gives mathematical
representatives. It does not claim all of those partial inverses are
definable by public Haskell clients.

**Verification.** LiquidHaskell checks nine constraints in
`AtlasMapFederation.Internal` and verifies the public module. The focused
plan reuses all 140 targets and dependencies. The public client passes
and all nine false laws fail. The two compiler calls take 798 seconds
including 355 seconds of cooling. A cached replay takes 0.3 seconds with
zero compiler calls. The 68 focused Core tests include the empty family
and two distinct tags.

### Day lookup and monadic sequencing

[Native horizontal sum](../../datra-lean/Executable/HorizontalSum/Native.lean)
models both stored families, their two reports and the complete survey.
The raw action uses normalized composition. Its identity and composition
equations hold before quotienting. The `paired_interpret` proof includes
the actual component paths and transports the target across the merge
equality. Given `Observation.along` for each report, `observe_lookup`
permits either office to perform its own lookup. `observe_map` checks
both components of `horizontalSumHom` at their actual families.
`Native.factors_iff` gives an exact test for a handler on semantic
generators. It must preserve each lookup separately. These two equations
suffice for a simultaneous move and yield a unique function on the quotient.

The [public Day interface](../src/DatraCore/DataTransformations/StableConfederalData/HorizontalSum/HorizontalSum.hs)
distinguishes a chosen `HorizontalSumGenerator` from a `HorizontalSumValue`.
The constructor of the value stays private through both `HorizontalSum` and
`StableConfederalDataMonoidal`. Sequential and expansion operators retain
a generator for their geometry. They use `presentHorizontalSum` to forget
that choice. Both actions use `reindexGenerator`. At each object,
`DayEncoding` uses the two inverse laws of `PathIso`. The Lean model
`Native.Encoding` checks reindexing, mapping and naturality through these
encodings.

Each `OfficeLookup` carries the actual source, target, arrow and report.
`HorizontalSumLookup` pairs two of them with one survey. A handler passed to
`horizontalSumObserver` must agree on `lookupInSurvey` and `lookupInReports`
for the selected actions. Either arrow can be an identity. The law is a
LiquidHaskell obligation. The runtime applies the handler once.

`Native.Raw.balanced_iff` proves that the joint equation characterizes
descent to the quotient generated by the executable moves.
`Raw.Lookup.reindex` preserves a move under a change of source.
`Raw.observer_natural` uses both stored transformations at their actual
endpoints. For reports with the two `Observation.along` proofs,
`present_balanced` identifies the images of each move in the semantic
quotient. The native result does not assume that every semantic family
and arrow has an executable representative.

LiquidHaskell checks all 41 constraints of `HorizontalSum.Internal`.
`--ple-local` confines proof expansion to nine definitions, including
the encoded naturality square and the public lookup equation.
`HorizontalSum` loads the plugin so its clients see the reflected
definitions through the public exports. The focused plan reuses all
112 interfaces on unchanged inputs. `HorizontalSumPublicGuard` accepts
the positive client and rejects all 14 mutations. They cover both actions, the
selected office owners, application of the handler, the full paired path,
both reindexed reports, both pairs of endpoints and rejection of a handler
that returns the raw generator. The two cold client checks take 349 seconds
including 45 seconds of cooling. Replaying both checks takes 0.3 seconds
and no compiler calls.

[The quotient tensor](../../datra-lean/Executable/HorizontalSum/Coherence.lean)
uses the empty-family representable as unit. `Model.comparison` transports
both unitors and the associator along `interpretationIso` and `dayIso`.
The faithful functor into `StaConfDa` supplies the triangle, pentagon,
hexagons and symmetry. `tensor_map` identifies the transported tensor
of arrows with the actual map of the two reports.

`Model.emptyReport` reads the path into the represented empty family.
`emptyReport_day` identifies its image under `dayIso` with the observation
of the empty map. `leftUnit_observe` and `rightUnit_observe` apply
`Native.observe_map` to that comparison and the identity on the other
report. Thus the two unitors agree with the Day unitors at every stored
survey when the other report satisfies `Observation.along`.
`checkUnitLookup` uses `emptyPath` on each side of a two-copy survey.
The inverse unitor, the paired lookup and the two separate report lookups
all recover the second copy's tag.

The [monad construction](../../datra-lean/Executable/StableConfederalDataMonoidal.lean)
takes the identity and composition equations at individual reports.
`report_ext` uses faithfulness of the two forgetful functors and
extensionality at every family to recover equality of arrows.
`MonadPackage.ofReports` builds the unit and join from the two
naturality squares, both unit equations and associativity. The
Kleisli category and program syntax use this package alone.

`Effect` extends that package with a lax braided monoidal structure
on the same endofunctor. The unit and join must both be monoidal for
that structure. `Effect.interchange` proves that combining independent
computations commutes with sequencing. The identity package realizes
these equations.

The Haskell [endofunctor and monad](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataMonoidal/Internal.hs)
check the operations used at every input report. `BetweenConfederalActions`
uses the two stored actions of a concrete arrow. A symbolic identity
requires equality of the actions supplied for its endpoints. A functor
maps those endpoints with its own object action. The identity and
composition callbacks compare results on the same transformed report.

`stableConfederalDataMonad` takes that endofunctor, the unit, join and
five proofs. The two naturality squares use the actual source, target
and arrow. Left identity inserts a unit at the transformed object. Right
identity maps the original unit. Associativity compares both ways of
collapsing a report with three layers. The identity effect uses the
underlying composition law for its arrow map and removes one wrapper
for each multiplication.

`stableConfederalBind` takes a computation into the transformed middle
object. Its continuation starts at the middle action and ends at the
transformed target. `stableConfederalBindBetween` additionally checks
the original source when the caller supplies it. The proof uses
`composedBetween` twice, so a symbolic identity can occur at either
composition. `stableConfederalBindEvaluate` applies the component law
twice to obtain the computation, mapped continuation and final join
in that order.

`commutativeStableConfederalDataMonad` takes the checked monad,
a comparison on horizontal sums and seven laws. Its source is the sum
of transformed actions. Its target is the transform of the original
sum. `selectedMonad` lets LiquidHaskell compare both endpoints without
expanding the encoding of either survey. The constructor and the public
law functions share the same refinements. `horizontalSumValueAt` exposes
the identity survey at the associated report type. `emptyMapPoint` is
the identity arrow at the empty family. `selectedOperations` identifies
the four projections with the stored comparison, arrow action, return
and join before any diagram instantiates them at a horizontal sum.

`stableConfederalInterchange` derives the equation for two independent
binds. It evaluates both first steps at their offices. `bindThrough`
uses `stableConfederalBindEvaluate` and `stableConfederalFmapComposition`
to separate the tensor of continuations from their comparison.
`stableConfederalFubiniNatural` moves the continuations to their
individual inputs. `stableConfederalFubiniJoin` then gives separate
multiplications at both targets. `ReportBasis.interchange_iff` identifies
this pointwise statement with the equation for the two whole arrows.
LiquidHaskell checks 289 constraints in the worker. The worker and
public export take 439 seconds together, including 45 seconds of
cooling. A repeat plan reuses all 116 modules. The constructor accepts
`ConfederalFubiniNatural`, `ConfederalFubiniPure`, `ConfederalFubiniJoin`,
`ConfederalFubiniLeftUnit`, `ConfederalFubiniRightUnit`,
`ConfederalFubiniAssoc` and `ConfederalFubiniBraid`. Each law refers
to the supplied monad and comparison. The aliases keep the component
selectors private.

`StableFubiniPublicGuard` constructs the package from a checked monad,
a comparison and witnesses for all seven laws. It obtains all seven
equations and interchange through the public module. GHC typechecks
the client and its 26 negative cases in 3.9 seconds. LiquidHaskell accepts
the client and rejects each mutation at its own proof site. These include
an empty proof for each law, a comparison with different endpoints, a
join law for another monad, a symmetry law for another comparison and
missing agreement between the two observations. The baseline takes
213.5 seconds and the rejection batch takes 272.4 seconds. An unchanged
rerun takes 0.4 seconds with no compiler calls.

In [Lean](../../datra-lean/Executable/StableConfederalDataMonoidal.lean),
`Effect.ComparisonLaws` checks seven equations on reports. These are
naturality, the left and right unit diagrams, associativity, braiding
and compatibility with return and join. `Effect.ofReports` constructs
the commutative monad from those equations. `Effect.reports` recovers
them for every such monad. The comparison at the tensor unit is return
at the empty family. Its compatibility with multiplication follows
from the monad right unit law.

[ReportBasis](../../datra-lean/Executable/StableConfederalDataMonoidal/ReportBasis.lean)
proves that each of the seven equations is equivalent to a test on
generators. `Family.tensor` moves both component restrictions into
the survey using the Day quotient relation. Thus a pair of generating
reports suffices even for nested sums and nonidentity surveys.
The empty family needs only its identity path.

For example, take maps `l : X ⊗ Y → D` and `r : Y ⊗ X → D` whose
results on every pair agree after pulling the second back along the
Atlas braider. `braid_iff` requires the same equality after combining
computations and mapping `l` and `r` through the monad. The forward
direction uses naturality and the functor laws. For the converse take
`D = Y ⊗ X`, the braider for `l` and the identity for `r`.
`structural_iff` justifies the same argument for both unitors and
the associator. This keeps the compared reports at the same office
without requiring syntactic equality of two raw presentations.

[Exchanging two reports](../../datra-lean/Executable/HorizontalSum/Native.lean)
postcomposes their survey with the Atlas braider. `Raw.exchange_reindex`
and `Raw.exchange_map` commute with lookup and component maps.
`exchange_balanced` identifies the observations of equivalent surveys.
[Model.exchange_observe](../../datra-lean/Executable/HorizontalSum/Coherence.lean)
identifies the resulting quotient value with the symmetry used in the
Fubini equation.

The [Kleisli wrapper](../../datra-lean/Executable/StableConfederalDataKleisli.lean)
retains the base arrow into the transformed target. For the selected
monad, `realize` identifies it with a hom in Mathlib's Kleisli category.
`eval_compose` checks the order at each report. Apply the first
component, then the mapped continuation and finally join.

The [Haskell wrapper](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataKleisli/Internal.hs)
checks `stableConfederalKleisliArrow` of the wrapped arrow and evaluates
that very arrow on the original report. `KleisliInto` checks the first
target. `KleisliBetween` checks the continuation at both actions.
`stableConfederalKleisliBetween` retains the original source when given.
The identity on the left uses the monad's right unit. The identity on
the right uses naturality of return and the monad's left unit.
For associativity, `mappedBind` moves the final continuation through
join by naturality. It uses associativity of join at the final action
and twice uses preservation of composition by the selected endofunctor.
The public law compares the two resulting reports. It permits different
arrow trees with equal components.

LiquidHaskell checks 128 constraints in the internal module. The public
module imports this worker. Its dependency closure has 118 modules.
`StableEffectPublicGuard` checks these arrows alongside
the monad with a batch size of 48. The positive baseline passes and
all 40 false laws fail at their own locations. These comprise nine
endofunctor, sixteen monad and fifteen Kleisli cases. The baseline
takes 300.8 seconds and the rejection batch takes 244.6 seconds.

Check evaluation with a separate equation on the input report.
`observedKleisliApply` states the equality as a proposition and the guard
requires its negation to fail. In the small diagnostic, attaching the
negation directly to the result of type `StableConfederalDataValue (t b) x`
allowed even `False` to pass. A type-family result alone is insufficient
evidence for that law.

[Program syntax](../../datra-lean/Executable/StableConfederalDataKleisli/Syntax.lean)
retains the intermediate target. Both builders receive the same effect.
The comparison with the canonical functor into the Kleisli category
covers lifting and composition of base arrows. The two unit laws and
associativity hold for whole programs across all choices of effect.

The [Haskell program](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataKleisli/Syntax.hs)
keeps a target and a builder. The input refinement says which choices
of monad the builder admits. The output refinement records its result
at that target. `run` chooses a single package. A `step` may then use a
concrete arrow only when its target agrees with that package's action.
A symbolic identity in the second step must connect the first stored
target to the transformed final target. The bound in `sequencePrograms`
checks this at each admitted package. Both builders receive that package.

`runObservation` identifies a run with its stored builder. `runSequence`
gives bind in execution order and composition in categorical order.
The contracts for `(>>)`, `(>=>)` and `(<=<)` identify their results
with the same program, including its final target. `returnFirst` and
`returnLast` use the two Kleisli identity laws. `sequenceAssoc` retains
the source of the inner composite before reassociating. For
`liftCompose`, evaluate the first base arrow. At that report the
remaining bind starts with return, so naturality of the unit and the
left unit of the monad give the desired equality.

LiquidHaskell checks 281 constraints in the syntax module. Its
dependency closure has 119 modules. `StableProgramPublicGuard` exercises
the operations through their public import. The positive client passes
and all eleven mutations fail at their own call sites. These include a
step checked at a different package, a different middle action, a
different final target and both reversals of the intended order.
The baseline takes 260.1 seconds and the rejection batch takes
261.6 seconds.

With the monoidal interface available, refreshing the Kleisli worker,
its public export and the syntax module takes 831.5 seconds including
60.6 seconds of cooling. A repeat plan reuses all 119 modules.
At batch size 48 the effect, Fubini and program clients cover 77 cases.
A repeat reuses three positive baselines and three rejection batches
in 0.4 seconds with zero compiler calls.

The focused tests distinguish the two orders on 29. Incrementing and
then doubling gives 60, while doubling first gives 59. Sequencing through
a distinct wrapped intermediate carrier also gives 60. Two successive
lifted doublings and a single lift of their composite both give 116.
The `stable confederal Fubini` test checks the identity effect through
the public operations. It compares joint bind with two independent binds,
incrementing 11 on the left and doubling 17 on the right. Both produce
`(12, 34)`. Unit and join preserve the two input reports. Each unitor
retains 11. Reversing the pair changes its ordered reading from 1117
to 1711. Reversing the observation as well recovers 1117. Both groupings
of 11, 17 and 23 give 111723 after reindexing along the associator.

## Using the atlas guide to choose tests

Use the [illustrated guide](../docs/atlas-guide.md) to pick two inputs that
differ in one respect. Decide which operation should see that difference,
then test it with the actual owner, arrow or tag. The figures give small
examples of the laws. The Lean predicates determine their scope.

| Figure | Change one thing | What to check |
| --- | --- | --- |
| [1. Stored pages](../docs/atlas-guide.md#from-a-register-to-an-atlas) | Compare Alder on pages 1, 2 and 12. | The first two occurrences are distinct. Page 12 selects the occurrence on page 2. Cardinality stays three. Moving the brackets changes the route to a district even with the same nine candidates. |
| [2. Two routes](../docs/atlas-guide.md#what-must-survive-a-change-of-atlas) | Translate Brine's 3 locally to 23 before ascending, or ascend first and translate nationally. | Both composites must yield 103. Check position injectivity, order, coverage and root preservation separately. Agreement here says nothing about inverse callbacks outside the image. |
| [3–4. Source and coverage](../docs/atlas-guide.md#coverage-and-totality-answer-different-questions) | Fix the target and change a national seat to a delegation with fixed positions. Separately, remove 9 from Copper alone. | The first comparison gives 9 versus 27 choices. In the second, Charter removes 9 from East and the root while retaining the tree. Coalization returns only the covered extent. Counting eight entries cannot distinguish these outputs. |
| [5. Repeated IDs](../docs/atlas-guide.md#combining-registers-while-keeping-their-origins) | Give each side a 7, then swap the sides. | Follow the two tags through the braider. For federation separation, try `{7}` and `{8}` as well. The guide's “disjoint registers” suggests success. The written singleton-map test fails because both are inhabited. Replacing either by the empty register succeeds. |

### Figure 7 as a test of public observations

In the [joint survey](../docs/atlas-guide.md#day-convolution-and-the-joint-survey),
move Brine's lookup from the survey to the election office. Keep Copper's
bus report fixed. If the survey is `u : X → L ⊗ R` and the lookup is
`a : L → L′`, the following descriptions must agree.

```text
(u ≫ (a ⊗ id), x, y)  ~  (u, F(a)(x), y)
(u ≫ (id ⊗ b), x, y)  ~  (u, x, G(b)(y))
```

The second line moves the transport office's lookup instead. Use the same
arrow on each side of a comparison. When modeling Brine by a one-page
stable source, send its root to the national root and select 2, 3 and 5
there. Sending that root directly to the district position breaks stability.

[`move_left` and `move_right`](../../datra-lean/Executable/HorizontalSum.lean)
prove these equations. The inverse in `interpretationIso` shows that the
quotient captures exactly the semantic Day values. A useful rejection
test is “how many tags did the election office send?” When a lookup changes
that number, `left_count_cannot_descend` proves that no function of the
joint report can recover it for every representative. An observer that
returns the raw generator would let callers recover that count.

The [core test `testSurveyLookups`](../test/DatraCoreTests.hs) uses two
copies of one Atlas. `withHorizontalSumValue` applies an observer that
follows the survey and both office arrows to the destination tags. Moving either or both lookups preserves those destinations.
Changing one inclusion switches just its tag. The guide's program computes
the two lookups manually, so equal printed answers alone could miss that error.

For reports given by arrows into fixed families, [`surveyEquiv`](../../datra-lean/Executable/HorizontalSum/Survey.lean)
proves a stronger statement. The full composite arrow determines the joint
report uniquely. The test checks its action on tags. In the same two-copy
example, `duplicate_tag_count` rules out observing whether the left office
sent one tag or two. Check every proposed public eliminator against both cases.

## Infrastructure patterns from DatraTypes

Use these patterns at the existing DatraCore boundaries. Each pattern has a
specific constructor or eliminator that can carry the invariant and a
corresponding proof obligation. The language layer supplies design examples.
The core contracts and Lean interpretations establish the mathematical laws.
Keep the dependency pointing from DatraTypes to DatraCore. Reuse the small
operations and laws below in Core without importing evaluation machinery.

**Start with the evidence already available at construction.** For a
confederation, select a leaf and both endpoints from the same tag. For a
wrapper, derive the action by transporting the existing one. For syntax,
write the evaluator once and prove which rewrites preserve its observations.
These three changes remove repeated searches for owners, repeated proofs
of the same action laws and parallel traversals that can disagree.

| FP concept | What Core can reuse | Smallest useful check |
| --- | --- | --- |
| Dependent pair and indexed product | Store the tag with its selected witness. Supply a component arrow for each tag. | Equal Atlas values at two leaves keep different paths. |
| Rank-2 elimination | Open a hidden owner once and use its evidence in the same continuation. | An identity at a different middle owner cannot disappear during composition. |
| Partial function composition | Bind the original inverse results in reverse order. | A failed second lookup skips the first. An off-image success survives. |
| Functor and monoid | Map payloads pointwise. Append by the left order type. State the domain on which equality holds. | At the ordinal boundary the first right value is selected. |
| Contravariant action | Transport an existing lawful action through a pair of inverses. | Two noncommuting maps expose a reversed composition law. |
| Structural fold | Define interpretation by constructors and prove each permitted rewrite separately. | Regrouping can change the tree while preserving the interpreted arrow. |

### Keep an indexed family and its observations together

**Index first, then select the fibre.** `DependentSum` and `DependentProduct`
retain a domain and a fibre function with nominal roles. `dependentSumMemberAt`
selects the fibre at the very index stored in the result. In the declaration
pipeline, `DeclarationSourceWitness` retains the branch ordinal, prepared branch
and capture tuple. The ordinal distinguishes equal payloads at different
positions. `DependentSumMember(..)` also allows direct construction, so the
selection law belongs to the smart constructor. The function `index -> fiber`
does not check membership in the retained domain. For a restricted domain,
pass the membership witness to the selector.
[Dependent families](../src/DatraTypes/DependentTypes.hs) ·
[Declaration evidence](../src/DatraTypes/Evaluation/Value.hs)

In `atlasConfederation`, the tree and Dominion share an index type.
`atlasMergePresentationComponent` follows the path in that tree. Open the selected source and target through
one continuation at `i` and `tagMap i`. Require the component arrow at those
exact owners. For composition, pass the selected middle witness to both
arrows before removing identities or reassociating. Test two leaves containing
the same Atlas under different tags, a swapped component and a one-tag family
with an empty tree.
[Confederation constructors](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Presentation.hs)

[`mapAtlasConfederationComponent`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Hom.hs)
uses the same index calculation as `mapAtlasConfederationIndex`. Given arrows
`f` and `g`, select the second component at `f i` and compose `g[f i]` after
`f[i]`. The common witness is required before
[`composeAtlasConfederationComponentHoms`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Component.hs)
discards either identity. An identity at B followed by A → C with A ≠ B
violates the join. The same requirement applies to a final identity.
The fold exposes each primitive's original arrow and both stable owners.
An identity-only stable arrow has no stored endpoints. Its supplied
witnesses must name the same owner, and wrapping it adds one primitive.

`ComponentPath.primitive_owners` derives both cases from the stable syntax.
`ComponentPath.compose_retains` proves the endpoint equations, exact primitive
count and interpretation of the composed path. The count uses the same
`foldComponent` as the singleton restriction observer. The component module
passes 54 constraints. The public client requires both stable endpoints,
compatible joins, both identity preconditions and the actual primitive
and composite counts.

At the family level, `AtlasConfederationAction` stores the two actual
families, a tag map and a component path at each source tag. Use the
same tag map in the target equation and in `mapAtlasConfederationIndex`.
An `AtlasConfederationOwner` packages a whole family at a common type.
This allows equalities across a hidden intermediate index without replacing
the owner with a cardinality or a rank. A symbolic identity stores only
the equality of its endpoints. `familyIdentity` uses it to transport the
witness and tag together, preserving the selected component.

The primitive records both owners and the exact target witness.
`indexedFamily` and `indexedAction` carry the family and action through
the associated indices together. `atlasConfederationHomLeftIdentity`,
`atlasConfederationHomRightIdentity` and `atlasConfederationHomAssociativity`
compare the complete paths under `composeAtlasConfederationHoms`. These
equations justify precomposition into a fixed family. The category
instance in [Lean](../../datra-lean/Executable/Atlas/Confederation.lean)
uses the three corresponding laws of `AtlasHom` directly.

The Core tests cover both associations and an identity in each of the
three positions. The GHC typecheck of `ConfederationArrowPublicGuard`
passes. Verify the full module and this client with LiquidHaskell,
including all 18 component and 20 family rejections.

[The four canonical arrows](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Internal.hs)
pass 73 constraints. `FamilyPrimitive` retains compatibility, both owners
and the target witness. The singleton keeps the supplied stable path.
The injections select `Left i` and `Right j` and keep the identity at the
original component. `FamilyBetween` requires each paired branch to be
compatible, to start at the supplied source when it stores an owner and
to return the supplied target witness even for an identity. This is a
sufficient whole-family condition for the selected target law below.

`indexedOccurrence` carries the source tag through the associated type.
`concreteTag` preserves the selected component when the target index
returns to its concrete type. `branchPath` uses `branchIndex` for its
destination. `pairedPath` checks both endpoints against the presentations
at the tag chosen by `pairedIndex`. The scope parameters of the singleton
and merge names have kind `Type`, as do the families they identify.

The [public client](../../scripts/check_proof_guards.py) checks the
constructor and its two projections in separate equations. Before index
conversion, `FamilyActionAt` checks each tag and path at the supplied
occurrence. `PacksFamilyAction` identifies the primitive built from those
same functions. At an arbitrary associated index, `observedProjection`
compares the two public maps with `StoredFamilyIndex` and `StoredFamilyPath`.
This avoids asking LiquidHaskell to reduce a type family cast in a
higher-order application. The client imports the public
`AtlasConfederation` facade and takes the stable input type and owner
observations from `StableAtlasTransversal.Core`. Its positive baseline
includes a mixed inclusion and identity. All 39 rejection cases fit in
one additional compiler call. The [core test](../test/DatraCoreTests.hs)
applies both maps to two occurrences of one Atlas and checks their
nested tags and paths of length two and zero. Across the tree, result,
component, family and canonical checks, 107 cases pass in ten compiler
calls. An unchanged replay reuses all ten results in 0.4 seconds.

[Canonical family arrows](../../datra-lean/Executable/Atlas/ConfederationArrows.lean)
check the native path before interpreting it. `NativeHom.singleton_component`
keeps the supplied stable syntax as one primitive. `left_component` and
`right_component` select the original witness with an identity path.
`pair_components` keeps each branch's exact tag image and component path
and gives the same typed Hom as `Hom.pair` after interpretation.

`NativeHom.pair_targets` states the condition on the two target families
supplied separately to `mergeAtlasConfederationHoms`. For each source tag,
the supplied branch must select the same witness at the image tag as the
branch arrow's actual target. This condition is necessary and sufficient
for the paired path endpoints. It permits differences at unreached tags.
Whole-family witness equality is sufficient if a caller already has it.
Check both source owners independently and reject a changed selected
witness even when the family sizes agree.

In Lean, `NativeHom.comp` obtains the middle equality from
`first.target i` and `second.source (first.index i)`. The proof
`ComponentPath.between_compose` transports the actual stored path along this
equality. `NativeHom.toHom_comp` and `NativeHom.interpret_comp` carry
the result to typed and semantic Hom composition.
`NativeHom.project_compose` shows that projection to the typed syntax
commutes with reassociation. `NativeHom.normalized_owners` covers both
endpoints and every compatibility premise. `NativeHom.path_endpoints`
also covers an arbitrarily nested tree of identities.

The executable Lean model spells out these constructor obligations.
`Family.index` is a bijection to leaf paths and `Family.agrees` identifies
the selected witness. `Family.checked_occurrence` links the Dominion lookup
to that witness. `Family.finite`, `nonempty_tree` and `two_tags` rule out an
infinite index type, a tag in the empty tree and two tags on a single atom.
`duplicate_leaves` allows the same witness on both sides of a merge.
`Hom.component` carries both selected endpoints. `pair_left` and `pair_right`
check the exact component paths through the two inclusions. `run_compose`
proves that reassociating a family arrow preserves its interpretation,
while the component operation itself only drops identities.
[`AtlasMergePresentation`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Presentation.hs)
uses `Void` for the empty tree, `()` for `atlasMergeAtom` and `Either` for
`mergeAtlasPresentations`. Only the empty constructor is public.
`reindexAtlasMergePresentation` accepts two maps and both inverse laws.
The fold ignores reindexing and retains every merge node. In Lean,
`Tagged.fold_eq` identifies every fold with the underlying presentation fold.
`Tagged.size_eq_card` gives the cardinality of the tag type.
`Tagged.selected` identifies the component with the selected occurrence
and `Tagged.family_merge` preserves the exact disjoint-union family.
`Tagged.family_empty` and `Tagged.family_singleton` recover the canonical
families. `Tagged.family_unrank` covers every raw decoder result, including
failures and aliases. The semantic family uses this same bijection composed
with `Presentation.occurrences`. Its component equality follows from
`Tagged.selected` and `Presentation.selected_interpret`.

The full `AtlasConfederation.Presentation` check passes 57 constraints.
`foldAtlasMergePresentationFusion` and `Tagged.fold_fusion` transport an
observation through the same stored tree. The observer must preserve the
empty value, each actual witness and the binary step in left-to-right
order. A reindexing changes only the path to a witness. One client checks
this law independently of the family arrows. Its baseline passes and all
five mutations fail, covering each premise, reversed operands and a
different final value.

The constructor `mergeAtlasPresentations` passes the identity bijection to
the binary node. Its two `sameTag` functions expose the branch selection to
LiquidHaskell. `withAtlasConfederationComponent` opens the exact witness.
The public client passes the baseline and rejects 16 false claims covering
both inverse requirements, both branches, the retained family, witnesses
and leaf counts. GHC also rejects a tag on the empty tree and two tags on
one atom. Recheck the public client after a change to any re-exported module.
[Checked family and arrow model](../../datra-lean/Executable/Atlas/Confederation.lean)

**Keep a range's result Atlas separate from its tagged components.**
[`RangeFederation`](../src/DatraTypes/Ellipses/RangeFederation.hs) stores the
range's indexed Dominion, member selector, separation callback and the
Atlas witness of the whole interval. The natural, integer and two valued
range constructors all use this language interface. `withRangeFederationAtlas`
opens the whole-range witness without inspecting the member domain.
It makes no claim of a finite leaf bijection for an unbounded range.

For 0 through 1, `testRangeAtlasOperand` obtains the two singleton
components at ranks zero and one, a miss at rank two and two stored
pages for the whole range. Merging those two separate Atlases would
give three pages. For the upwards range the same lookup at rank two
succeeds and the whole range still has two pages.
[Valued naturals](../src/DatraTypes/NaturalRanges/ValuedNaturalRange.hs) ·
[Natural subranges](../src/DatraTypes/NaturalRanges/NaturalRange.hs) ·
[Integer subranges](../src/DatraTypes/IntegerRanges/IntegerRange.hs) ·
[Valued integers](../src/DatraTypes/IntegerRanges/ValuedIntegerRange.hs) ·
[Sequence operand](../src/DatraTypes/MapOperators/SequentialOperator.hs) ·
[Leaf evidence](../../datra-lean/Semantics.lean)

**Open existential owners once.** `withIndexedAtlas` hands the consumer the
stored `ChainedDominionAtlas`. `withRangeAtlasWitness` handles emptiness at
one boundary and obtains the nonempty witness from that same owner.
`withConcatOrderedTransposal` supplies the full sequence, collapsed Atlas
and inclusion together. Use this continuation shape for the selected
confederation components and for merge and sequence inclusions. Check that
the stored chain, cardinality, first value and dominion agree with the
owner. In concat, inspect the genuine target trace at the final page and
the original optional inverse at an off-domain occurrence. The unchecked
callbacks in `indexedAtlasMap` and `withCollapsedSequenceAtlas` still need
independent justification for any claim that uses their laws.
[Indexed Atlas](../src/DatraTypes/MapOperators/IndexedAtlasMap.hs) ·
[Range witness](../src/DatraTypes/Ellipses/EllipsisRange/Witness.hs) ·
[Concat](../src/DatraTypes/MapOperators/ConcatOperator.hs)

### Preserve evidence through composition

**Compose the original operations.** `DeclarationCanonicalEvidence` pairs name
and value inverses over one source. `composeInverseSlotInverter` runs the outer
inverse first and continues with the recovered input only on success.
`decideDescriptorDisjointness` can pull a comparison back through a shared
injective operation and push a concrete overlap witness forward again.
Use the same structure for `stableCoalitionMap` and `domIncToCoa`. Retain
the original inverse from the stable arrow through scoped insertion and
composition with the Dominion unit. Prove the round trip on the canonical
carrier and the lookup equation on every raw target. For doubling, the two
decoders returning `Nothing` and `Just 42` at seven must remain distinguishable.
The component decoder is an independent choice. An insertion identity alone
supplies neither callback agreement nor the federation separation predicate.
[Inverse evidence](../src/DatraTypes/Evaluation/Value.hs) ·
[Inverse composition and image comparisons](../src/DatraTypes/Evaluation/ValueImage.hs)

**Distinguish a change of carrier from validation.** A wrapper with an
inverse can transport a whole `Dominion`. Compute its rank after unwrapping
and apply `fmap wrap` to the original `unrank`. This preserves failures and
all successes. For the rank function `2 * x`, a decoder may return
`Just 42` at seven. The wrapped decoder must return the wrapped 42 there.
Only `lookupRank` rejects it because its rank is 84. The same distinction
applies to `Chain` and `chainIndex`.

`Dominion.lookupRank_reindex` proves that checking before or after an
equivalence gives the same result. `cellValue_transport` proves that
unwrapping the constant action recovers identity in both directions.
For an Atlas allocated from a specific Dominion, `retained_dataAt`
recovers the **whole** Dominion at every valid occurrence, including
padded pages. A one-page certificate and identity action alone leave the
ranking undetermined. Keep the original allocation when using this law.
[Allocation and carrier transport](../../datra-lean/Executable/Atlas/DomanialInclusionData.lean)

**Use one authority for related laws.** `typeFamilyOperations` supplies both
specification and subfederation for each family. It passes recursive
operations as arguments. `specifyByDecision` preserves the distinction between
refutation and unavailable evidence. `fmap` transforms only a proved result.
On finite inputs `decideAll` collects proofs in order, with refutation taking
precedence over an unknown. `decideAny` keeps the first success and returns
unknown when no proof exists but a candidate remains undecided. The empty
cases give a proof of the empty list and a refutation, respectively.
Never use `decisionNotRefuted` to construct positive evidence. A finite fold
cannot decide absence on an unbounded domain. In the core, bind the identity,
composition and naturality laws to the stored presheaf actions and
transformation. Derive wrapper laws from those actions, including the
wrap/unwrap equations at each object. Check that the hom law uses the actual
source and target actions. Keep recursive proof calls on smaller syntax
or explicitly bounded domains. The registry guarantees paired dispatch.
Agreement and termination require their own proofs.
[Family operations](../src/DatraTypes/Evaluation/TypeFamily.hs) ·
[Decision combinators](../src/DatraTypes/Evaluation/Specification/Decision.hs) ·
[Wrapper actions](../src/DatraTypes/MapOperators/Internal.hs)

**Derive wrapper laws from one layer.** `FixedPointValue` hides a nominal
newtype. `fixedPoint` maps one layer by unrolling, reindexing and rolling.
For an action `F`, a wrapper `G` and `f : X → Y`, use the equation
`G(f) = roll_X ∘ F(f) ∘ unroll_Y`. Prove both cancellation equations at
each object. The middle pair cancels in `G(f) ∘ G(g) = G(g ∘ f)`. The
same equations give naturality of roll and unroll. For example, let two
successive reindexings on naturals add one and double. At 3 the contravariant
composite gives 7. Applying them in the opposite order gives 8.

`StableConfederalData.Presheaf` applies this proof to `PathIso`. Each
object has its own packing and unpacking functions and both inverse laws.
`representedLookup` recovers the entire precomposed arrow. This construction
applies equally to `emptyMap`, `embedAtlasMap` and `embedAtlasFederation`.
The two naturality callbacks in `rollFixedPoint` and `unrollFixedPoint`
ignore their inputs. Reusing that recursive knot would introduce a
productivity obligation beyond the one-layer transport proof.
[One-layer wrapper](../src/DatraTypes/FixedPoint.hs) ·
[Stored contravariant action](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalData/Presheaf.hs)

In Lean, `checked` and `hom` tie the laws to the stored operations.
`wrap_map` gives the equation above, `wrapIso` proves naturality in
both directions and `wrap_composition` uses Core's composition order.

**Check how the embedding acts on arrows.** `embedAtlasMap` stores
arrows into a fixed singleton family. Its action precomposes with
the supplied syntax. `singletonStep` uses `singletonAtlasConfederationHom`, which wraps even an identity
transversal in a primitive component. Starting with the identity value,
the public component fold sees **0, 1, 2** primitives after zero, one
and two identity steps. The interpreted arrow stays the same.
`testAtlasMap` and `Singleton.represented_steps` reproduce these counts.
`Singleton.represented_incompatible` rules out raw identity preservation.
The two functor laws on family syntax alone allow this distinction.

Write `L` for the singleton arrow constructor and `F` for the action.
At the chosen equality on values, restriction requires exactly two
additional equations.

- `F(L(id)) = F(id)`
- `F(L(g ∘ f)) = F(L(g) ∘ L(f))`

`Singleton.compatible_iff` reduces identity and composition of the
restricted action to these equations. `Singleton.naturality` keeps
the witness while changing the payload. `semantic_compatible` derives
both laws when the action factors through the semantic interpretation.
Use that interpretation for semantic clients. Preserve raw syntax
for clients that inspect primitive counts. The Haskell `SingletonObservation` records
the two actions and the lookup equation. Its proof callback is checked
by LiquidHaskell. Runtime elimination applies the selected reader.
[Singleton action and evidence](../../datra-lean/Executable/StableConfederalData.lean) ·
[Public observation tests](../test/DatraCoreTests.hs)

### Separate observable meaning from stored presentation

**Retain syntax and interpret it by a fold.** `AtlasMapFederationExpression`
keeps singleton, primitive, coalized, sequential, expansion and concatenated
cases distinct. `foldAtlasMapFederationExpression` supplies the recursion once.
`productFederationFormsConflict` distinguishes a sequence from a concatenation
even when the final values coincide. Use a common traversal for the core
presentation's leaves, component selection and interpretation. Keep the
actual tree for execution. Require the public Kan and Day observers to
respect each generating reindexing equation before exposing their results.
Test each factor separately with a nonidentity arrow. A structural fold
alone can count representatives and distinguish related inputs.
[Federation syntax](../src/DatraTypes/AtlasMapFederations/AtlasMapFederationExpression.hs) ·
[Structural inclusion](../src/DatraTypes/Evaluation/Specification/Subfederation.hs)

`foldAtlasMergePresentation` implements this pattern in Core. Counting
uses zero, one and addition. It never opens an atom. Evaluation uses
`emptyAtlas`, the stored witness and `atlasMerge`. The result fold reuses
`AtlasConfederationComponent` to keep a complete witness while hiding
each allocation's dependent family. The evaluator opens a single
result witness, without enumerating the family. Counting and evaluation
use the same binary grouping.

The distinction matters even for identical one-page atoms. Compare
`((A + A) + A) + A` and `(A + A) + (A + A)`. Each has four leaves.
A merge stores one more page than its taller child, so the results have
**four and three pages** respectively. A balancing rewrite would change
`atlasCardinality`. The executable `four_leaves` proof and the production
`testAtlasConfederation` cover this case with repeated witnesses.

`fold_fusion` reduces an observation law to its empty, atom and merge
cases. `withResult_eq` recovers the full allocation passed to the callback.
`Presentation.resultIso` identifies the entire recursive allocation with
the written evaluation of the same tree. `Family.forgetTagsIso` applies
that comparison through the eliminator. `Family.forgetTags_length` gives
the stored page count.

The parent uses each child's padded page equivalence and the set of ranks
reached by mapping a cell to its origin. An atom can change local ranks along
its internal arrows. `OriginComparison` therefore compares the image at the
origin. At a positive page, `bouquetCell_ranks` carries the left image to
even ranks and the right image to odd ranks. Page zero uses the tagged sum
of the two extents. `transportedComparison` composes the raw merge comparison
with these transports, preserving ranks and commuting with interval maps.
`resultIso_pages` and `resultIso_rank` identify the resulting page and data
operations. `Tagged.result_owner` uses fold fusion to identify the
complete owner with the result of evaluating the same underlying tree.
The Haskell callback for each of `withAtlasMergePresentationAtlas`,
`withAtlasConfederationResultingAtlas` and `forgetAtlasConfederationTags`
receives exactly the owner of `atlasMergePresentationResult`. The canonical
arrows preserve the selected component paths independently of this fold.

`AtlasConfederation.Result` passes 11 constraints. `withResultWitness`
opens the witness and the Atlas under the same owner equality. The fold
calls the separately checked `emptyAtlas` and `atlasMerge` allocators.
The independent client checks the three eliminators, the original leaf
witness, singleton, merge and reindexing. Ten mutations each produce a
type mismatch, including exchanged children and either missing child.
Use `--ple-local` for the atom, singleton and reindexing equations.
Global unfolding can give Liquid Fixpoint a sort error on the
rank-polymorphic callbacks of `mergeResults`. Such an error invalidates
the whole batch.

Select both result and fusion checks together to share the evaluator
imports, one positive baseline and one rejection batch. Each of the
15 mutations has a distinct diagnostic span. With warm module interfaces,
a cold client run took 63.4 seconds, including 28.6 seconds paused for
cooling. The two compiler calls used 34.5 CPU seconds in total and peaked
at about 10 GiB. An unchanged replay took 0.225 seconds with no compiler
calls. For a fusion-only edit, `^confederation fusion ` uses the 42-module
presentation closure and its own certificate.

In `testAtlasConfederation`, merging the populated atom on the left with
the empty tree on the right admits origin ranks 0, 2 and 4 among the
first six codes. Reversing the tag bijection leaves them unchanged.
Swapping the children admits 1, 3 and 5 instead. This distinguishes two
evaluations with identical page and leaf counts.
[Stored tree](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Presentation.hs) ·
[Eliminator](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Result.hs) ·
[Bouquet comparison](../../datra-lean/Executable/Atlas/Merge/BouquetComparison.lean) ·
[Fold and observations](../../datra-lean/Executable/Atlas/ConfederationResult.lean)

**Keep tree evaluation separate from presheaf restriction.** The empty
family and its merge with itself are isomorphic by the left unitor.
Their results have one and two pages. Every page has a cell. The first
Atlas has a single stored occurrence, and the second has distinct
occurrences on pages zero and one. An Atlas isomorphism would give
inverse functions on those occurrences. Thus `no_result_functor`
rules out extending this object operation to all family arrows, even
up to objectwise isomorphism. Use `forgetAtlasConfederationTags` to
evaluate a stored object. For data transformations, restrict along
`stableAtlasAtomFunctor` and then left Kan extend as in
`StaConfDa.forgetToDaTra`.
[Semantic functors](../../datra-lean/Semantics.lean)

**Make equality evidence explicit.** `decideCanonicalEquality` checks
`canonicalResultComparable` recursively before using structural equality.
An opaque function inside a composite can leave the decision undecidable.
In DatraCore, distinguish the stored occurrence, complete raw record and
interpreted arrow in each contract. Use the owning cell for payload
equality, the canonical rank law on certified coalitions and semantic
equality for the adjunction. Require explicit agreement for any stronger
claim about native inverses.
[Comparable semantic results](../src/DatraTypes/Evaluation/Value/Semantics.hs)

**Keep optional capabilities and demand local.** `ValueCarrier` distinguishes
non-map, total-map and federation-map cases. `DependentDeclarationFamily`
keeps lookup separate from optional enumeration. `OrdinalFamily` gives an
order type, checked lookup and optional reverse positions. Its product uses
the tail order as the block size and its sum shifts the right positions.
Follow this pattern for countable tags and ordinal-indexed lookup. Require
finite presentation evidence for a finite traversal. Keep missing positions,
absent enumeration and failed computation distinct where the interface
supports them. Exercise a transfinite lookup and a repeated value at two
positions without enumerating the entire carrier. Keep proof construction
out of ordinary lookup and test execution.
[Value capabilities](../src/DatraTypes/Evaluation/Value.hs) ·
[Ordinal families](../src/DatraTypes/Evaluation/OrdinalIndexedFamily.hs) ·
[Checked finite materialization](../src/DatraTypes/Evaluation/Federation/Structure.hs)

**State the observation domain of an FP law.** `OrdinalSequence` maps
successful lookups and preserves the order type. For two chains, erase each
to checked lookup, tag the payloads with `fmap Left` and `fmap Right`, then
append with `(<>)`. Compare with `chainIndex (sumChains left right)` at
the same ordinal. Check the upper bound as well as both summands.
The exported sequence constructor admits a zero-length sequence whose
callback always returns `Just a`. At zero that callback succeeds, but
appending `mempty` gives `Nothing`. Right identity at **all** raw positions
therefore needs an out-of-range failure law. `sumChainLookup` checks the
upper bound explicitly.

The Lean proofs identify exactly where to require the extra premise.

| Operation | Law on the entire lookup function |
| --- | --- |
| `map` | Identity and composition hold for every callback. Mapping preserves bounds and distributes over append. |
| `append` | Left identity and associativity hold for all inputs. The result is bounded exactly when the right input is bounded. The left callback only runs below its bound. |
| `append s empty` | `right_identity_iff` proves equality with `s` precisely when `s` is bounded. |
| Erase a chain | `erase_bounded` and `erase_sum` give the lawful domain and ordered sum equation at every ordinal. |

Use checked lookup when erasing a chain to a sequence that needs monoid
laws. Preserve the original callback separately for raw observations.
[Sequence laws](../../datra-lean/Executable/ChainSequence.lean)

`EnumerationRank` gives a useful separate type for fair traversal.
On `ω + ω`, the first four traversal positions are `0, ω, 1, ω + 1`.
Position 1 precedes ω in the chain even though traversal visits ω first.
Use the ordinal for order comparisons and the rank only to schedule access.
[Pointwise map and append](../src/DatraTypes/OrdinalSequence.hs) ·
[Fair enumeration](../src/DatraTypes/OrdinalEnumeration.hs) ·
[Sum lookup](../src/DatraCore/Atlases/Core/Chain/Sum.hs)

**Keep rank and order separate.** Borrow the lookup interface from
`ordinalIndexedSumFamily`. Its right-hand offset models ordinal addition.
In `mergeAtlasConfederations`, `sumDominions` instead uses `2 * rank i` for
the left branch and `2 * rank j + 1` for the right. For three singleton
leaves `A + (B + C)` the ranks in leaf order are **0, 1, 3**. Rank 2 is
absent. For `(A + B) + C` they are **0, 2, 1**. Enumerating a tree by ranks
below its size loses C in the first tree and swaps B and C in the second.
Use the leaf equivalence to traverse the presentation. `tagRoundTrip` proves
each parity branch's round trip from the selected child Dominion law.
`lookupRank_sum` proves that checked lookup tests the selected child's
actual rank. An arbitrary `unrank` may return a candidate at an unused rank.
`testAtlasConfederation` checks both trees through the associator and a
child decoder that returns the tag at both zero and two after merging.
[Checked tags](../src/DatraCore/Atlases/Core/Dominion/Tags.hs) ·
[Lookup and three-leaf proofs](../../datra-lean/Executable/DominionTags.lean) ·
[Rank and decoder contracts](../src/DatraCore/Atlases/Core/Dominion/Dominion.hs) ·
[Tagged merge](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Presentation.hs)

### Using the main paper at the current merge boundary

The [merge definition](../../datra-docs/paper/reports.tex#L100) fixes
two different maps. An ordered inclusion takes page `n` to page `n+1`.
The right position is `left page width + source position`, in that
order under ordinal addition.
The insertion at the new root uses the original origin rank with a side
tag. On a padded page the stored Atlas normalizes the occurrence.
`mergeCellContainsPreserved` transports the tagged image along that
normalization arrow. `leftMergeAt` and `rightMergeAt` use the source's
original inverse. Neither the numerical rank nor the page offset by
itself identifies the leaf.

The [realization theorem](../../datra-docs/paper/folios.tex#L180) gives
a construction for finite occupied sets. Use a leaf's original occurrence
and local component tag as its identity. Follow the sum injections through
the two right-associated folds. The empty list contributes no tags, and a
singleton retains its entire input presentation. An atom carrying the
empty Atlas still has a tag. Adding a trailing empty merge changes depth.

The [executable realization](../../datra-lean/Executable/Atlas/ConfederationRealization.lean)
uses `ofTree`, the supplied family and `merge` at those three cases.
`interpret` compares the resulting family to `Shape.realize`. `tags` and
`selected` recover the exact input Atlas witness, even when two inputs are equal. `lookup_selected`
checks that same component through the stored Dominion rank.
`forgetIso` and `pageCount` compare the allocated result and its depth
with the same tree evaluated in the paper. `binary` specializes the
two-slot realization to `AtlHorSum`. The Haskell
[`testAtlasConfederationRealization`](../test/DatraCoreTests.hs) supplies the
paper's occupied blocks `A / BD / CEF / G` directly. Their leaves have
tree ranks `0, 1, 5, 3, 11, 27, 7` in that order. Page widths are
`1, 2, 3, 5, 6, 7` and then stay at seven. These are tree ranks,
distinct from the enumeration used to choose blocks.

For `mergeAtlasConfederationHoms` use
[`move_origin`, `move_component` and `transport_comp`](../../datra-lean/DatraTopology/MergeDiagram.lean)
as the identity-path case. Select endpoints through the input and output
presentations. For a general pair of arrows, keep each supplied component
path and check that its destination is the component at the mapped tag.
The paper allows distinct tags to share a destination. Forgetting tags
therefore supplies an object operation. A comparison of layouts in
`AtlConf` gives no equality of stored pages, and the Haskell endpoint
and fold proofs remain separate obligations.

### Rechecking a changed target

[OccurrenceIndex](../../datra-lean/DatraTopology/OccurrenceIndex.lean)
uses [addressed buckets](../../datra-lean/DatraTopology/Addressed.lean)
to index a fixed tag map by destination. Build the index once from a complete
enumeration of source occurrences and an injective address for each target
tag. Keep the original tags in each bucket. Two equal Atlas values can
have different paths.

* For a replacement target, supply a list covering every changed observation.
  `reached` drops unused targets from that list. With distinct entries,
  compare the old and proposed observations once per remaining tag.
  `recheck_iff` proves equivalence with checking every original endpoint
  under the old endpoint certificate and the unchanged-outside premise.
  `necessary` shows that skipping any of these tags can miss a change even
  for Boolean observations.
* For a source-dependent obligation, use `affected` to recover all original
  occurrences. `bucket` preserves their order within a destination.
  `affected_comp` pulls changes back through two indexes when the intermediate
  enumeration covers every selected tag. It proves equality of membership.
  Reordering the complete trace requires a separate order proof.
* For [native confederation arrows](../../datra-lean/Executable/Atlas/ConfederationRecheck.lean),
  `recheck_pair` proves the exact target condition from the two branch
  indexes. Neither a new index for the sum nor equality at unused tags is
  required. Arbitrary Atlas witnesses still need equality evidence. Rebuild
  the index if the source enumeration or tag map changes. Revalidate a changed
  path even when its endpoints stay fixed.

For example, map source tags `0,1,2` to `1,0,1`. If target tags `1,2`
may have changed, there is one target comparison at `1` and two possible
path checks at `0,2`. The Lean examples evaluate both lists. The index
is useful for repeated checks with a known change list. A one-off check
may cost less as a direct scan. For sparse Dominion ranks, supply a compact
injective layout or pay for every hole in the table. Never infer a changed
tag set from equal page counts or erase a raw inverse result. The proof
checker still requires the full source and interface fingerprints.

### Where graph constraints help

[StrictOrder](../../datra-lean/DatraTopology/StrictOrder.lean) can refute
inconsistent comparisons on a finite set of occurrences. Enumerate every
vertex before applying `checkConsistent_iff`. A strict edge `x < y` and a
return edge `y ≤ x` fail the check. Two weak edges allow a tie. Even a
single `x < y` passes when the proposed positions are `x = 1` and `y = 0`.
With a ranking, `satisfiable_iff_consistent` gives existence of a natural
number assignment. Verifying the supplied assignment requires `Satisfies`.
For a merge, compare traces at the earlier page and use the actual ordinal
width there. The graph alone cannot supply a position, a page lookup or a
witness of membership.

[ForcedLiterals](../../datra-lean/DatraTopology/ForcedLiterals.lean) can
eliminate alternatives in a satisfiable binary implication system. It
requires involutive negation, the dual of every edge and distinct ranks
for each literal and its negation. Under those hypotheses
`forced_iff_reach_self` detects a forced literal `p` by a path from `¬p`
to `p`. A new assertion `q` is admissible exactly when there is no path
from `q` to `¬q`. To use this for a choice of two components, first prove
that the alternatives exhaust the valid choices. The selected occurrence
and its owning inverse still require a lookup.

[IncrementalLevels](../../datra-lean/DatraTopology/IncrementalLevels.lean)
applies when inserting edges into a dependency graph. Given `WeakTopo`,
a strictly increasing level rules out a return path. For an acyclic graph
`addEdge_acyclic_iff` reduces the remaining cases to reachability. Level
promotion and contraction preserve the weak ordering under their stated
hypotheses. `bfgt_sqrt_bound` assumes bounds on both forward and backward
work. It gives no timing estimate for a compiler invocation or a change
that removes dependencies. Keep source and interface fingerprints as the
test reuse criterion.

### Pushing observations through graph propagation

[ProjectedPropagation](../../datra-lean/DatraTopology/ProjectedPropagation.lean)
gives two ways to run `StrictOrder.propagateForward` on smaller data.
For a fixed vertex list and edge list, `project_propagation` lets a
caller compute an observation directly. Supply an `InfHom` preserving
the meet of constraints and prove that observing the full transfer on
each edge equals transferring the observation. The proof covers initial
values, incoming edges and every block update. It needs no injectivity.
The consistency and enumeration premises of `propagateForward_spec`
still apply when claiming a greatest valid refinement.

`propagate_coordinate` specializes this to a family of independently
updated fields, possibly of different types. A caller interested in a
single field can run just its transfer. A caller needing all fields can
share the block traversal. This is a candidate for checking a bundle of
owner, tag and raw lookup observations after proving the two local laws
for each field. The theorem concerns the graph pass. A full interface
check is still needed for the Haskell implementation.

A set of correlated choices is a useful refusal case. Project
`{(owner,0)}` and `{(owner,1)}` to their owners. The projected sets
intersect at `owner`, but projecting their intersection gives the empty
set. For an owner-dependent inverse result keep the joint witness or
work in its fixed fiber. Separate projections could accept an impossible
answer. Similarly, avoid using the SCC rank as an occurrence key.

For repeated changes, start with the occurrence index when the tag map
is fixed. Use the projected graph pass when a transfer law factors.
Combining the two requires proving that the selected change set covers
all inputs to the projected transfer. Neither result gives a compiler
speedup estimate. The broader techniques of
[demand-driven incremental computation](https://www.cs.umd.edu/~mwh/papers/hammer13adapton.html)
and [incremental view maintenance](https://arxiv.org/abs/2203.16684)
motivate these questions. The local Lean proofs establish the Datra cases.

## Dependencies between constructions

Use these dependencies when estimating the work for a module in the
[effort queue](#remaining-module-audit). Only the relevant prerequisites
need to be in place to begin a particular proof.

-  **Apply the checked owning-image entry path.** The public client begins at
   `OwnedPageElement`; native `withIndexedPageElement` supplies its original
   occurrence in the production transversal test. Use the same entry from
   `withOriginPageElement` for Domanial Inclusion. Follow that occurrence
   through its actual action and materialization to the covered image.
   Reuse `indexedTransversalImage_representable`, `indexInFolio_owning`,
   `owning_iff_trace_payload` and `traceValid_normalized_not_owning`.
   Haskell's `Eq PageElementCell` returns `True` for every pair. Use the owning
   eliminator to recover the original heterogeneous cell, its datum and the
   chosen witness at the actual target. `indexInFolio_elementAt` preserves
   the complete optional lookup, including absence. The raw materialized
   identity/composition proofs and public client retain the complete pair;
   `traceValid_normalized_not_owning` excludes a fabricated matching-trace
   cell. The canonical coalition factory consumes this package; its actual
   origin producers and original-record reconstruction must pass their exported
   checks. `RawCoalitionData.ofOwnedOrigin_valid` supplies the corresponding
   native range proof. The generic interpretation
   for other Atlas constructors can continue separately.
   [Lean ownership lemmas](../../datra-lean/Executable/PageElementOwnership.lean) ·
   [Cell representation](../src/DatraCore/Atlases/Core/PageElements/Structure.hs)

-  **Reuse the checked insertion laws at the stable constructors.**
   Use Domanial's checked `PublicInsertion` assembly
   for the ranked and chained traversals. Its reconstructed arrow agrees
   after semantic interpretation. Callers can supply partial inverses that
   agree on the image and differ elsewhere. Preserve each supplied inverse
   separately, including off-image successes.
   [Domanial hom laws](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Hom.hs) ·
   [Charter bundle](../src/DatraCore/Atlases/Derived/Cartography/Charter/Adjunction.hs)

-  **Apply the shared proof to merge, sequence and concat.** In
   [`AtlasMerge.Source`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Source.hs),
   `mergeComponent` composes the original cell's rank insertion with a
   side tag. Its inverse rejects the opposite tag and otherwise returns the
   original lookup, including a miss. The two image lemmas establish membership
   in the selected source cell and the precise tagged rank. Lean's
   [`rawComponent_operations`](../../datra-lean/Executable/Atlas/Merge.lean)
   gives the same equations for every target. The full module passes 121
   constraints. A separate client accepts the lookup and both images, and
   rejects 12 false claims in two compiler calls including the baseline
   (`GUARD_FILTER='^merge component '`).

   [`AtlasMerge.Page`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Page.hs)
   passes 650 constraints. [`pageContains_iff`](../../datra-lean/Executable/Atlas/Merge/TraceChain.lean)
   characterizes accepted cells by the full trace at the chosen component's
   page. `nativeCellEquiv` retains the list and tag in both directions.
   The reindexed transition preserves the supplied target, predecessor
   and selected preimage. The client exercises both stored callbacks on
   each side and rejects 16 incorrect claims in two calls including the
   positive baseline.

   [`AtlasMerge.Resolution`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Resolution.hs)
   checks 99 constraints. A successful `resolveMergeCell` identifies a
   valid source at the requested page and encoded position. For a valid
   merge trace, `mergeOccurrenceResolvable` in `AtlasMerge.Transport`
   guarantees success. [`resolveCellAt_valid` and `resolvedContains_iff`](../../datra-lean/Executable/Atlas/Merge/Transport.lean)
   identify the owning occurrence and characterize raw membership by a
   successful lookup and a value in the selected root map's image.
   [`resolveCellAt_normalized`](../../datra-lean/Executable/Atlas/Merge/Arrows.lean)
   identifies the exact stored cell after normalization. A separate client
   checks both owners, native traces, location, disjointness, membership and
   both lookup outcomes. The baseline and 16 rejection cases take two
   compiler calls.

   [`AtlasMerge.Action`](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Action.hs)
   passes 230 constraints. `mergePresentation` takes the actual pagination
   and packages the membership predicate, Dominion assignment and insertion
   with their identity, composition, normalization and disjointness laws.
   The continuation in `atlasMerge` retains the exact folio and all three
   operations through `atlasDescription`. The positive client and 16
   rejections check these observations, the filtered decoder, retagging and
   the chosen inverse in two calls.

   [`rawDominion_functions` and `allocatedAction`](../../datra-lean/Executable/Atlas/Merge/Action.lean)
   identify the parity rank and filtered lookup for every occurrence and
   retain the same action under a fresh scope.
   [`rawInterpretationIso`](../../datra-lean/Executable/Atlas/Merge/DataInterpretation.lean)
   uses the finite page equivalence and rank-preserving carrier equivalence
   to interpret that allocation as the written bouquet. The two component
   inclusions are separate operations in `AtlasMerge.Internal`.

   The merge and confederation audit covers both image lemmas, both
   restricted insertions, resolution, the presentation fold and composition
   of the selected component paths. Its 12 axiom-free declarations
   include `rankLookup_tag` and `rankInsertion`.

   The checked binary actions identify the native lookup of the normalized
   image, then prove the inverse and common-page laws for the stored maps. Binary merge and sequence member
   inclusions send page 0 to page 1. Their API promises an ordered transposal.
   Origin stability applies later to confederation arrows *between the selected
   components*. For concat, check the full trace at the deeper sequence page
   and a successful off-domain inverse through `withConcatOrderedTransposal`.
   This production entry point is outside the core manifest.
   [Binary inclusion](../../datra-lean/Executable/Atlas/Merge/InclusionInterpretation.lean) ·
   [Sequence inclusion](../../datra-lean/Executable/Atlas/Sequence/InclusionInterpretation.lean) ·
   [Concat](../src/DatraTypes/MapOperators/ConcatOperator.hs)

-  **Preserve component paths when reindexing confederations.**
   The public horizontal sum uses `AtlasConfederation.Internal` for
   injections and paired branches. `horizontalLemma` returns the merged
   object. Both arrows in each isomorphism package retain the tag maps
   and identity paths of [the structural arrows](../../datra-lean/Executable/Atlas/HorizontalSum.lean).
   Keep the two owner checks for each input of `atlasHorizontalSumHom`
   independent of the federation separation condition.
   [Component paths](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Component.hs) ·
   [Family paths](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Hom.hs) ·
   [Atlas horizontal sum](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasHorizontalSum/Internal.hs)

-  **Prove presheaf laws and the two quotient constructions.** Attach
   identity, composition and Hom naturality to each stored action. The
   data transformation map callback supplies the navigation's actual
   owner at the stored target action. For the forgotten Atlas federation,
   `Native.cover_navigation` realizes each semantic navigation at its owner.
   The stable extension uses the public eliminator checked by `factors_iff`.
   On the Day branch, instantiate
   [the generator quotient](../../datra-lean/Executable/HorizontalSum.lean) with checked
   Haskell actions, enforce descent on public consumers and check the unitors
   against `EmptyMap.dayIso`. Check the `KanObserver` passed to
   `withLeftKanExtensionValue` and the `HorizontalSumObserver` passed to
   `withHorizontalSumValue` on representatives related by a nonidentity
   reindexing.
   In the Kan case, for a stable arrow `h : B → C`, an Atlas arrow
   `g : A → B` and a value `v ∈ F(C)`, the two presentations
   `(h ∘ g, v)` and `(g, F(h)(v))` must have the same observable result
   (using the underlying Atlas arrow of `h`). For Day, apply the corresponding
   check once to the left factor and once to the right factor. Use the
   [survey comparison](#figure-7-as-a-test-of-public-observations) to test
   the actual lookup arrows and reject consumers that inspect source size.
   Atlas map federation brings the federation, navigation and Kan results
   together. [Kan extension](../src/DatraCore/DataTransformations/DataTransformations/StableDataTransversal/StableDataTransversal.hs) ·
   [Day generators](../src/DatraCore/DataTransformations/StableConfederalData/HorizontalSum/HorizontalSum.hs)

-  **Check the Fubini comparison.** The preprint culminates in a
   symmetric monoidal category. The codebase also exposes commutative
   monads and Kleisli syntax. The [effect laws](#day-lookup-and-monadic-sequencing)
   connect the comparison on horizontal sums to the same unit and join
   used to evaluate the programs.

The [public Atlas observations](#public-atlas-observations) cover the
local implementations. Review re-exports with their defining workers.

### Public implementations and re-exports

The manifest includes the public `DatraOrdinal` workers and the checked
`Consolidation.Internal` instances. The 28 Haskell files under
`src/DatraCore` outside the inventory define no separate operations.
Following their re-exports reaches 38 distinct inventoried modules.
In particular, `StableConfederalDataMonoidal` exposes operations from
`HorizontalSum.Internal`, `StableConfederalData.Presheaf` and
`StableConfederalDataMonoidal.Internal`.

- The exposed `DatraOrdinal` module defines 11 public operations and seven
  private workers. Its full 89-constraint check and the public client pass,
  including sixteen rejection cases. `naturalsFrom_bounds` and `finitePositions`
  establish the finite enumeration bounds. `splitCoefficients_exact` proves
  exact coefficient reconstruction, width, leading coefficient and the
  `hasZeroTail` predicate. `splitFiniteTail_zeroTail` preserves the predicate
  through normalization. `zeroCoefficients_length`, `multiplyByFiniteOrdinal_length`
  and `multiplyCoefficients_width` cover the multiplication helpers, including
  zero factors. `multiplyOrdinals_denote`, `powerOrdinal_denote` and
  `splitFiniteTail_reconstruct` prove the public arithmetic laws below `ω^ω`.
  [Executable ordinal arithmetic](../../datra-lean/Executable/Ordinal/Public.lean) ·
  [Public ordinal operations](../src/DatraCore/Atlases/Core/DatraOrdinal/DatraOrdinal.hs)
- `Consolidation.Internal` supplies the public `Category` instances for
  consolidation, coconsolidation and transport. The public client verifies
  identity and composition for each instance, including the reversal
  under `op`. [Category instances](../src/DatraCore/Atlases/Core/Consolidation/Internal.hs)

## Mathematical boundary to preserve

`OwnedTransposalElement` retains the actual Atlas owner and native owning page
element. Forward maps preserve that evidence; owning inverse callbacks erase to
the complete original raw lookup. The inverse law consumes an owning source and
composition passes the actual owning intermediate image to the next law. Owning
operations erase to their complete raw counterparts. Preserve whole source values
and every chosen inverse result, including successful off-domain inverse lookups.
A trace/page/position validity predicate cannot manufacture the missing dependent
cell payload. Sequence and concat images require the actual target trace; a
collapsed source trace alone does not establish membership at a deeper page.

Charter's unit, counit, mapped arrows and adjunction must keep their original
owners, inverse callbacks, chosen coverage witnesses and complete dependent
images. The executable interpretation states its native/semantic action-agreement
premises explicitly. Closing Charter does not discharge the generic reverse
owning-payload interpretation for every Atlas construction.

### Partial inverse associativity

[`DomanialInsertion.Associativity`](../src/DatraCore/Atlases/Core/DomanialInsertion/Associativity.hs)
checks the pointwise equation on every input, splitting on each partial lookup
that can stop the computation. `associatedPartialInverse` uses that checked
rewrite to establish equality of the entire callbacks. Function extensionality
is confined to this module and its unrestricted argument types.
[Lean](../../datra-lean/Executable/DomanialInsertion/Associativity.lean)
uses `Option.bind_assoc` and `funext` on the same types. The scoped insertion
associativity proof applies this equation to the stored raw inverses.
The eight-constraint check and interface export took 1.6 seconds. The client
checks both signatures and rejects replacing either the first callback or
the original input. Run it with `GUARD_FILTER='^inverse associativity '`.

### Page and Atlas recipes

[`constructPageElements`](../src/DatraCore/Atlases/Core/PageElements/Construction.hs)
takes its entire folio from `pageElementsRecipe`. The Lean
[`constructPageElements_folio`](../../datra-lean/Executable/PageElements/Construction.lean)
equation and `Pagination.fromPageElements_folio` preserve the selected
occurrences through pagination. The interface fixes the recipe and both page
indices in `ConstructedPageElementsScope`. Generative allocation instead
passes the supplied folio to `withPageElements`.

[`constructAtlas` and `constructAtlasData`](../src/DatraCore/Atlases/Core/Atlas/Construction.hs)
allocate complete presentations, including the chosen actions. The Lean
[`constructAtlas_eq` and `ofPresentations_construct`](../../datra-lean/Executable/Atlas/Construction.lean)
equations identify the resulting Atlases. The fixed recipe determines the
pagination. A derived recipe must preserve its source pagination, as in
`Charter.Allocation.chartedPresentation`. `FixedAtlasScope` records every
recipe index and `ConstructedAtlasScope` records the construction and source.
Their nominal roles prevent changing these choices by coercion.

The page and Atlas modules pass one and four LiquidHaskell constraints
respectively. `ConstructionPublicGuard` checks the recipe, selector, allocation
and pagination observations together and rejects eight mutations. Seven GHC
checks reject scope changes. LiquidHaskell warns about overlapping specifications
for the opaque selector `atlasDataPresentation`. The public client proves
its pagination law and rejects its negation. An isolated class with the same
opaque selector pattern rejects an instance that violates its method contract.

### Chained Dominion construction and coverage

The [two-page presentation](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Presentation.hs)
uses the origin for the extent. A positive page selects a region through
the supplied chain. A valid two-page folio, valid endpoint traces and
acceptance in the appropriate cell justify the forward and inverse
observations. The final chain must match for `chainedRegionPosition` and
the disjointness proof. [`chainedDominionAction`](../../datra-lean/Executable/Atlas/ChainedDominionPresentation.lean)
packages the occurrence domain, membership, the selected Dominion and the
whole insertion. `chainedIdentity`, `chainedComposition`, `chainedCoherence`
and `chainedDisjoint` discharge its four allocation laws. The inverse
observation retains the original `Maybe` result on every accepted target.

[`OwnsChainedAllocation.of_action`](../../datra-lean/Executable/Atlas/ChainedDominionOwner.lean)
derives the retained presentation from the actual pagination, cell family and
action. The law fields are propositions. `retainChainedDominionAtlas_fields`
recovers the first value, chain, Dominion and allocated Atlas.
`withChainedDominionAtlas_inputs` verifies the generative callback.
`chainedDominionMembership` and `chainedDominionTransport` transfer the
cell predicate and forward action through normalization. The
[canonical recipe](../../datra-lean/Executable/Atlas/ChainedDominionCanonical.lean)
uses one dictionary for the same three inputs. Its fixed folio and Atlas
scopes recover the exact pagination and presentation.

[`chainedDominionCoverage`](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Coverage.hs)
selects the final region at the datum's chain position. `chainedOriginImage`
identifies both images at the origin. [`chainedDominionCoverage_spec` and
`chainedDominionAtlasMap_retains`](../../datra-lean/Executable/Atlas/ChainedDominionCoverage.lean)
verify the resulting witness and its use on the map's extent.
`atlasWitnessOwner (atlasMapAtlas result)` equals the owner of the original
chained Atlas. [`testCanonicalChainedAtlas`](../test/DatraCoreTests.hs) uses
the public facade with opposite chain and Dominion orders. It checks the
final page in chain order and consumes the map's coverage in rank order.

The full LiquidHaskell checks cover 198 constraints in `Presentation`,
239 in `Owner`, 75 in `Canonical` and 406 in `Coverage`. The checker warns
about overlapping specifications for some opaque function names. The
public clients check the corresponding map, membership, action, cell
Dominions, pagination and presentation directly. Use the exposed workers
for these checks. The outer insertion traversal imports Domanial Inclusion
and is a separate boundary.

Run the 46 worker guards with `GUARD_BATCH_SIZE=20` and
`GUARD_FILTER='^(chained (region selection|presentation|assembly|owner|canonical|coverage|Dominion) |two-page coverage )'`.
The five public clients and four GHC scope checks take 14 compiler calls
on a cold guard cache and none on an unchanged replay.

### Consolidation and the chosen preimage

[`Consolidation.Core`](../src/DatraCore/Atlases/Core/Consolidation/Core.hs)
retains the map and a chosen section. The monotonicity witness computes
the actual image of the right input and relates it to the left image.
`restrictedConsolidation` restricts both directions to the accepted
carriers. The constructor and identity laws retain both functions.
For `composeConsolidations g f`, the map is `g.map ∘ f.map` and the chosen
section is `f.preimage ∘ g.preimage`. `composeMonotone` applies the second
witness at the first images. `composePointSurjective` uses the two section
equations at the target and its selected intermediate preimage.

The [executable consolidation](../../datra-lean/Executable/Consolidation.lean)
compares both functions in its identity and associativity laws.
[Transport and opposite arrows](../../datra-lean/Executable/ConsolidationTransport.lean)
connect this composition to `ConHom`, `CoCon` and `ConTra`.
`op` and `unop` recover the original consolidation. Opposite composition
reverses the order of the underlying arrows and still retains the entire
chosen section. `transport_preimage` recovers the original target by
transporting its chosen preimage. The forward function alone cannot
recover this choice. `transport_does_not_determine_preimage` exhibits two
collapses onto the singleton with identical semantic arrows and transports
whose chosen preimages are 0 and 1.

LiquidHaskell checks 98 constraints in the worker. The public core client
has one baseline and two batches for 32 rejections, including each function
equality and each restricted carrier. The three `Category` instance
refinements in `Consolidation.Internal` give the kind argument `Type`
explicitly. Their six method checks tie `id` and `(.)` to these workers.
Carrier transport uses `identityMap` and `composeFunctions` directly.
The [public re-export](../src/DatraCore/Atlases/Core/Consolidation/Consolidation.hs)
publishes those refinements. A separate client imports the instances from
`Consolidation` and only the two carrier helpers from `Consolidation.Core`.
It checks the six overloaded calls and rejects each reversed equality.

Lean proves `identity_comp`, `comp_identity` and `comp_assoc` for all
three arrow types. For `Coconsolidation`, applying `op` exchanges the
two identity proofs and reverses the order in associativity.
For `ConsolidationTransport`, all three proofs reduce by definition.

In the core test, `nonzero` and
`chooseSeven` agree on their forward map. Precomposing them with `halve`
yields chosen preimages 2 and 14 at `True`. The opposite arrow and
`Category` instances preserve the same observations.

### Folio constructors, padding and interval transport

[`Folio.Presentation`](../src/DatraCore/Atlases/Core/Folio/Presentation.hs)
checks the exact result of `pageOrder` in both directions. A singleton
has one genuine page. Appending preserves the origin and advances the
stored length by one. The [constructor proofs](../../datra-lean/Executable/Folio/Presentation.lean)
recover the entire supplied transition by reading the last generating
interval. `identityFolioMap` and `composeFolioMaps` retain the underlying
consolidations, including the preimage functions. For `composeFolioMaps g f`
the map runs `g` then `f`. The chosen preimage runs `f` then `g`.

[`Folio.Internal`](../src/DatraCore/Atlases/Core/Folio/Internal.hs) ties
`folioOriginToFinal` to the exact ordered map. Its constructor refinements
expose the identity and the composite at each append. The proof arguments
are lazy so constructing a page never forces the map through its prefix.
`folioPageOrderType` is shared by `Folio` and `PageElements`. The prefix
eliminator retains both requested page orders. `mapFromIndex` handles
indices at or beyond the final page by returning the identity there.

The [lookup proofs](../../datra-lean/Executable/Folio/Lookup.lean)
identify the cached clamp with the structural index and the origin
fold with transport to zero. `withFolioMap_eq` holds for every callback,
fixing the two actual pages and the complete consolidation. The later
page is the domain of that consolidation. The earlier page is its
codomain. The runtime checks distinguish choices 0 and 7 at the origin,
1 and 7 from the intermediate page, and identity between padded pages
100 and 101.

LiquidHaskell checks 46 presentation constraints and 96 implementation
constraints. Two public clients cover 21 and 25 rejections, respectively.
They include inconsistent cached lengths, missing order evidence, the
chosen inverse and swapped endpoints. At batch size 16 the two baselines
and four rejection batches are reusable with current interfaces.

### Raw page elements and hidden arrows

[`PageElements.Structure`](../src/DatraCore/Atlases/Core/PageElements/Structure.hs)
builds an occurrence with `pageElementAt`. Its position is the position
of the supplied cell. The trace starts there and retains the supplied
history as its tail. The [Lean reconstruction](../../datra-lean/Executable/PageElements/Structure.lean)
recovers the complete raw occurrence from the cell and that history.
`normalizePageElementAt` clamps the page and trims the trace to a signed
limit. It preserves the position and the actual cell. After hiding the
object token, any observation of the cell returns the same value.

`somePageElementArrowSource` and `somePageElementArrowTarget` retain both
packed endpoints. The callback of `withPageElementArrow` sees those same
endpoints and the arrow between them. Lean uses `CategoryTheory.Arrow`
to prove that packing followed by elimination agrees with calling the
callback directly, and that repacking returns the original arrow.

Raw Haskell equality ignores the cell. In `sameScalars_different_payload`,
the unique singleton element and zero on the natural-number spine agree
on page, position and trace. Their chain order types differ. The core
test `testPageElementPayload` uses `withPageElementValue` to observe that
difference through normalization, including a negative limit and both
endpoints of a hidden arrow. Proving that a cell belongs to a particular
owner still requires the lookup evidence in `PageElements.Internal`.

The implementation checks 230 LiquidHaskell constraints. A public client
checks 89 constraints and rejects 56 incorrect laws in one batch.

### Public page elements

[`PageElements`](../src/DatraCore/Atlases/Core/PageElements/PageElements.hs)
retains the supplied folio through `pageElements`. The two eliminators
`withPageElement` and `withPageElementValue` let a caller observe the
same cell after unpacking the occurrence and then its carrier and value.
The caller can choose any observation of the repacked cell. The public
tests import only exposed modules and use the raw observers from
`PageElements.Structure`. They never construct a private index.

The [Lean proofs](../../datra-lean/Executable/PageElements/Public.lean)
show that erasing the position proof in `prefixTraceLookupObject` gives
the value selected by the final chain. `lastElement_payload` and
`lastElement_lookup` identify the whole native cell at that position.
On one page the only possible cell uses the origin chain and origin
value. On a longer spine it uses the last chain and the indexed value.
`FinalValueCell` records both cases. The trace and cell lookups agree on
the same prefix. In the other direction, `finalPageElementIndex` accepts
a raw occurrence on the final genuine page with a valid trace. Its
decoder finds the requested position. To identify the supplied payload
as well, the caller must establish a native hit.

`normalizePageElementIdempotent` proves the public normalization equation
for every raw input. Both typed and hidden observations check the trimmed
trace against `pageElementDomainTraceLimit` and retain the cell. The
Haskell operation uses a machine `Int`. Identifying that limit with the
unbounded Lean folio depth requires a representable length.

The public module checks 30 constraints. `PageElementsPublicGuard`
rejects all 57 mutations in one batch. The final-index cases remove
each premise separately. Two more cases change the final payload on a
singleton and a longer folio. A fresh check of this client with current
interfaces takes 24 seconds including cooling. It reuses both checks in
0.3 seconds. The core tests compare the selected chain and value through
the public eliminators on one and three pages.

### Native trace lookup and the chosen successor

[`PageElements.TraceChain`](../src/DatraCore/Atlases/Core/PageElements/TraceChain.hs)
uses `pageTraceLookup` as the lookup function of `pageTraceChain`.
It returns the same result as `folioTraceLookup`, including absence.
Successful results belong to the requested page and start at the requested
position. The proof of that head equation is lazy, so the caller pays for
one native lookup.

The [recursive lookup proof](../../datra-lean/Executable/Folio/TraceLookup.lean)
matches the branches of `folioNextLookup`. Before the new edge, recurse
on the preceding folio. At the new edge, use the stored preimage and
build the complete trace. On padded pages, look up the same position
on the next page. `folioNextLookup_eq` proves that this computation
agrees with the chosen section of the interval on the infinite spine.
`traceNext_complete` rules out the fallback for an accepted trace.
`traceChainOrderIso`, `previous_encodeTrace` and `next_encodeTrace`
relate both directions to the [original dependent page](../../datra-lean/Executable/Folio/TraceChain.lean).

The implementation passes 276 LiquidHaskell constraints. Its public
client checks 55 constraints and rejects 32 incorrect laws in two
batches. `testNativeTraceConsolidation` compares both lookups with
`folioTraceLookup` at four positions on each of pages 0, 1, 2 and 9.
Use `pageElementDomainCellAt` for the separate payload check at a
successful native lookup.

### Ordinal order, intervals and fixed-width lookup

[`DatraOrdinal.Internal`](../src/DatraCore/Atlases/Core/DatraOrdinal/Internal.hs)
uses a single `Natural` length for comparison, addition, subtraction and
padding. The `Ord` instance delegates to `compareOrdinal`. It tests
`ordinalLT` before structural equality of the canonical lists.
[`compareOrdinal_correct`](../../datra-lean/Executable/Ordinal/Observations.lean)
identifies all three outcomes with comparison of the denotations.
`ordinalLT_irrefl` and `ordinalLT_asymm` follow from `ordinalLT_correct`.
The runtime fixture checks all 64 ordered pairs from eight increasing
coefficient lists, inserting a leading zero on one side.

The [ordinal model](../../datra-lean/Executable/Ordinal.lean) normalizes
by dropping just the leading zeros. Zero has an empty list.
`omegaPower n` has a leading one and exactly `n` zeros.
Addition preserves the maximum width and discards lower terms of the
left operand according to the right width. The public
[`DatraOrdinal.Laws`](../src/DatraCore/Atlases/Core/DatraOrdinal/Laws.hs)
checks that translation by a fixed prefix preserves and reflects strict
comparison and is injective. The two summands occupy disjoint intervals.
`ordinalSubtractBetween` needs both bounds on the right interval. Its
result is below the suffix and reconstructs the input after translation.
`addCoefficients_lift` needs the actual lower sum and unchanged width
even for raw lists. `ordinal_add_lift` proves the public constructor
version for a positive leading coefficient.

`naturalAtOrdinal_some_iff` and `naturalAtOrdinal_none_iff` identify
finite lookup with the finite embedding and failure with length above
one. `long_notBelowOmega` uses canonicality. The empty tuple admits
only code zero. `ordinalAtNaturalRank_none_iff` proves that this accounts
for all decoding failures. `naturalRankOfOrdinal_none_iff` identifies
the exact excluded range at and above `omegaPower width`.
`naturalRankOfOrdinal_decode` and `ordinalAtNaturalRank_encode` prove both
round trips for successful results, including normalization and padding.

The full checks pass 105 constraints for the internal operations, 452 for
the laws, 89 for the public facade, 48 for addition and 16 for intervals.
The two public clients selected by `GUARD_FILTER='^ordinal (public |law )'`
check 16 and 24 rejections respectively. They use two baselines and
three batches at the default size. The subtraction and lifting cases
remove one premise at a time.

### Natural encoding and ordinal coefficients

[`NaturalEncoding`](../src/DatraCore/Atlases/Core/NaturalEncoding.hs)
uses triangular diagonals with the first coordinate as the offset.
`unpairNaturalFrom` subtracts the current diagonal's width until the
remaining offset fits. [The Lean pairing model](../../datra-lean/DatraMath/Pairing.lean)
uses the same recursion. `unpairNaturalGo_bounds` bounds both coordinates.
The triangular step, strict growth and injectivity proofs justify the
two inverse directions.

| Haskell law | Lean theorem | Input recovered |
| --- | --- | --- |
| `unpairPair` | `unpairNatural_pair` | Both coordinates in their original order |
| `pairUnpair` | `pair_unpairNatural` | Any natural code |
| `decodeEncode` | `decode_encode` | The full list, including leading zeros |
| `encodeDecode` | `encode_decode` | Any list code, including zero |
| `ordinalDecodeEncode` | `ordinal_decode_encode` | An ordinal from its canonical coefficients |

The [list model](../../datra-lean/Executable/CoverageEnumeration.lean)
reserves zero for the empty list. Every positive code unpairs its
predecessor, so the recursive tail code is smaller. The ordinal wrapper
normalizes only after decoding. For example, 7 decodes to `[0, 1]`, whose
ordinal has coefficients `[1]`. Fixed-width enumeration instead takes
its width separately. `coefficientTuple_encode` and
`encode_coefficientTuple` recover the padded tuple and its code on that
domain. Width zero admits only code zero.

The [ordinal client](../../scripts/check_proof_guards.py) checks both
coordinate bounds, both directions for pairs and lists and the public
ordinal round trip. Its seven encoding cases share the baseline and batch with the other
nine ordinal observations.
The focused [fixture runner](../../scripts/check_fixtures.py) checks nine
pairs and nine lists in both languages, including ordinal normalization.
Run `python3 scripts/check_fixtures.py --natural-encoding` after the
focused core build. Both use `dist-runtime` by default and respect
`RUNTIME_BUILD_DIR`.

### Dominion decoding and enumeration

[`Dominion.Internal`](../src/DatraCore/Atlases/Core/Dominion/Internal.hs)
stores the two supplied functions and the proof that decoding a value's
rank recovers it. `MembershipDominion` restricts the carrier to the stored
predicate. The [public constructor and eliminators](../src/DatraCore/Atlases/Core/Dominion/Dominion.hs)
preserve that predicate and the supplied Dominion.
`Dominion.mk_functions`, `rank_injective`, `MembershipDominion.package` and
`unrank_accepted` give the corresponding [Lean statements](../../datra-lean/Executable/Dominion.lean).

`elementAt (embed owner)` returns the entire raw decoder. In the
[lookup model](../../datra-lean/Executable/DominionLookup.lean),
`embed_elementAt` is equality of functions. `lookupRank_some_iff` and
`lookupRank_none_iff` characterize the checked result by the forward
rank and its image. `lookupRank_reject` covers the case where the raw
decoder succeeds at the wrong index. `lookupRank_semantics` identifies
successful lookup with the rank of the embedding in the written category.
The core fixture doubles ranks and decodes by division. Both 2 and 3
decode to 1. Only 2 gives a successful checked lookup. A decoder that
rejects odd indices returns no candidate at 3 through either interface.

The full LiquidHaskell checks pass 3, 12 and 16 constraints for
`Dominion.Internal`, `Dominion` and `Dominion.Tags`. The public client
checks the constructor, coherence, rank and both decoders, including
failure, and rejects widening the membership carrier. Its 13 rejections
and the ten tag cases share two baselines and two batches, with all four
results reused in 0.3 seconds on a warm run.

### Chained coalition insertion

[`chainedDominionCoalitionElement`](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Coalition.hs)
builds an extent datum at the owning origin and supplies the coverage
witness there. `chainedCoalitionValue` reads the datum without consulting
the caches. Reconstruction uses validity and the owning origin together.
[`rawCoalition_reconstruct`](../../datra-lean/Executable/Atlas/ChainedDominionCoalition.lean)
recovers the full raw record, including the charted code and origin rank.

`rawCoalitionInsertion_valid` proves the range condition on forward
outputs. The inverse applies the supplied `preimage` to the stored value
on every raw input, even when the occurrence or cache is invalid.
`rawCoalitionInsertion_canonical` proves equality of both functions after
restricting to certified elements. `chainedCoalitionInsertion_reindex`
identifies that insertion with transport along the exact value equivalence.
The core test uses two insertions that both map unit to 3. On the element
for 4, one inverse fails and the other returns unit.

`chainedComponentBackward` applies `preimage` to the supplied datum.
`chainedComponentLeftInverse` recovers the forward extent datum at the
owning origin using `chainedCoalitionOriginView`, `atlasIdentityWitness`
and `coalitionElementAtView`. It then applies `insertionLeftInverse`.
The component proof needs both a valid trace and the owning origin.

`ChainedDominionAtlas.Coalition` passes 330 constraints.
`ChainedCoalitionPublicGuard` checks 13 coalition claims and three
component claims in two compiler calls. They take 413.4 seconds together,
including 186 seconds of cooling. Running them separately takes 816.2
seconds. `RankedDominionAtlas.Coalition` passes 335 constraints.
`RankedCoalitionPublicGuard` checks six coalition claims and three
component claims. Both clients check the decoder on arbitrary data,
the transported round trip and the need for the origin restriction.
A cached repeat of both baselines and all 25 cases takes 0.3 seconds
with zero compiler calls.

### Ranked and chained insertion traversals

[The native constructions](../../datra-lean/Executable/Atlas/DominionTraversal.lean)
use the same `OriginTraversal` for both constructors. It packages the
raw insertion, its forward range, a decoder for each cell type and a
left inverse at the owning origin. `traversalBackward` selects the datum
type from the occurrence. `traversalLeftInverse` uses `witnessDatumAt`
to transfer the original component law to the retained Atlas witness.
`toPublic` supplies that law to the native arrow constructor.

`dominionTraversal_insertion` recovers the complete insertion, including
the inverse on arbitrary raw data. `dominionTraversal_component` recovers
the target acceptance predicate and decoder at every valid source.
The ranked case supplies `rankedComponentLeftInverse` at the origin.
The chained case uses `chainedOriginImage` to show that transport
preserves the extent value before applying the insertion's inverse.

For any public insertion, `PublicInsertion.storedLeftInverse` recovers
the source directly from the stored occurrence and datum of a forward
output. The proof uses `witnessOrigin_view` to identify the complete
dependent pair. The inverse remains unrestricted on other inputs.

`domIncToCoa_ranked` and `domIncToCoa_chained` recover the full insertion,
including its inverse on every raw target. Ranked lookup decodes the
stored origin rank before applying the supplied inverse. Chained lookup
reads the stored datum directly. The component equations retain the actual
target acceptance test and decode the datum in both constructions.

`rankedTraversal_interpretation` identifies the semantic map with the
covered-value `rankedValueTraversal` after interpreting the source.
`chainedTraversal_interpretation` uses the certified chained insertion
transported to coalition values. Both use the same native arrow as the
raw lookup and component equations.

[`checkDominionTraversal`](../test/DatraCoreTests.hs) uses the public
constructors with two decoders that agree on the image. It checks
`domIncToCoa`, `stableCoalitionRawPreimage` and the component packet at
the actual source and target origins. With the strict decoder a ranked
datum of 0 carrying rank 1 gives no source. A chained datum of 3 carrying
rank 4 returns the source. The permissive decoder succeeds in both cases.
Both component decoders read the datum at the target origin.

[`dominionTraversal`](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Traversal.hs)
takes the original target Atlas. The range of `OriginInsertion` requires
valid forward data at its origin. `OriginComponentLaw` relates the
decoder to the actual transported datum there. `traversalLeftInverse`
opens the indexed witness and uses `coalitionWitnessDatumAt` to transfer
that equation. The `DominionTraversal` contract fixes both owners, the
primitive map, the whole raw inverse and the arrow built by `coaToDomInc`.

`DominionTraversalPublicGuard` calls both public constructors and
`stableCoalitionRawPreimage` on an arbitrary raw target. It imports the
stable projections from `StableAtlasTransversal.Core`, which the public
facade re-exports unchanged. The runtime test uses that facade.

The shared worker passes 41 constraints. The ranked constructor passes
63 and the chained constructor passes 57. The public client checks a
valid example for each constructor and rejects changes to each owner,
the coalition insertion, the component decoder and the raw inverse.
One baseline and one batch cover all ten cases in 662.5 seconds,
including 298.1 seconds of cooling. The cached repeat takes 0.3 seconds
with zero compiler calls.

### Endpoint transport and raw materialization

[`Atlas.Morphism.Index`](../src/DatraCore/Atlases/Core/Atlas/Morphism/Index.hs)
uses `atlasObjectEquality` to witness the actual object indices.
[`indexEvidence` and `forIndices`](../../datra-lean/Executable/Atlas/MorphismIndex.lean)
interpret the constructor and `atlasMorphismActionFor` by equality elimination.
`forIndices_retains` and `forIndices_identity` preserve both owners, the object
map witness and the entire action. `AtlasMorphismActionIdentity` hides the two
indices in a dependent pair. Its agreement lemma recovers the object and
component callbacks, including each chosen partial inverse at the same types.

[`Atlas.Materialization.Index`](../src/DatraCore/Atlases/Core/Atlas/Materialization/Index.hs)
uses the same construction on whole morphisms. `TransversalIndex.identity`
and `identity_agrees` interpret `materializedMorphismIdentity` and its equality
eliminator. [`Morphism.transport_retains`](../../datra-lean/Executable/Atlas/MaterializationIndex.lean)
covers `transportMaterializedMorphism` and the reverse `indexMaterializedMorphism`.
Transport preserves the entire tree, both owners, the identity case and
compatibility. The round trip recovers the original morphism.
`owners_do_not_determine_syntax` distinguishes the identity constructor from
a primitive identity action with the same owners.

`Hom.materialize_forIndices` interprets `materializeAtlasObjectHom` when the
supplied witness denotes the actual source. This premise matters for an
identity hom. The public raw contract checks the ownership equivalence against
the supplied witness even before that premise is known.
[`Hom.indexedPrimitive_owners` and `indexedPrimitive_materialize`](../../datra-lean/Executable/Atlas/Materialization.lean)
interpret `atlasObjectHom` and `atlasObjectHomMaterializes`. They recover
the entire morphism supplied to the constructor.

The three public clients reject 33 false claims, including agreement from
owners alone and ownership without the supplied witness. Run them with
`GUARD_FILTER='^indexed (ordered (action|component)|primitive hom|materialization) '`
and `GUARD_BATCH_SIZE=16`.

### Public pagination and finite semantics

[Pagination](../src/DatraCore/Atlases/Core/Pagination/Pagination.hs)
opens a fresh scope over the supplied folio. `paginationFromPageElements`
preserves an existing scope. The folio and cardinality come from the
retained category. The two scopes of `PaginationMorphism` are nominal.
The public `mapPaginationObject` observes the whole raw callback.
The fields remain private so callers cannot replace that callback
independently of its proof.

[The checked action](../src/DatraCore/Atlases/Core/Pagination/LiquidInternal.hs)
requires preservation of precedence and trace transport. The typed map
applies the stored callback and the existential arrow has the two mapped
endpoints. The named identity and composition and the `Control.Category`
instance have the same whole-function contracts. The identity fixes padded
occurrences. `paginationCoherence` clamps their pages and trims their traces.
[The owner](../src/DatraCore/Atlases/Core/Pagination/Internal.hs) supplies
both limits from a single page-element domain.

[Executable pagination](../../datra-lean/Executable/Pagination/Public.lean)
uses raw page-element functors. Coherence is idempotent on every input.
The last page is the natural length minus one. Only the trace count narrows
to a signed machine word, modeled by `ISize.ofNat` at the same platform
width. When the length fits, `coherence_restricts` identifies that action
with normalization on genuine cells. For other callbacks `Restricts`
requires agreement on the full owning occurrence. Its arrow law follows
from thinness. Trace validity alone cannot establish that agreement.

`Restricts.finite_obj` identifies the finite output with the normalized
raw result when the target length fits. On the tall spine, coherence
collapses and then includes. In `Datra.Semantics.Pag` it is the identity.
`descends_iff` characterizes when collapsing the input before applying
a morphism preserves its finite result. `finite_comp` uses this condition
only on the second morphism. Identities and coherence satisfy it and
composition preserves it.

The three full module checks pass 56, 13 and 2 constraints respectively
in worker, owner and public order. The public client checks 30 positive
constraints, rejects 31 false contracts and rejects five invalid type uses.
The focused runtime case compares both orders of padding and coherence,
including page, position, trace and cell. It checks the packed arrow
endpoints through the category instance.

### Public Atlas observations

[The Atlas facade](../src/DatraCore/Atlases/Core/Atlas/Atlas.hs) exports
99 functions. The inventory test separates 13 local implementations from
86 re-exports. The latter forward 35 functions from `Atlas.Internal`, 21 from
`Atlas.Morphism`, seven from `Atlas.Witness`, four from `Atlas.Materialization`,
eleven from `Atlas.Morphism.Internal`, six from `Atlas.Morphism.Evaluation.Internal`
and two from `Atlas.Morphism.Data`. The defining modules own the proofs for
those functions. Every local implementation has a public positive example,
a negative test and a checked Lean declaration.

[`AtlasAllocation.dataAt_description`](../../datra-lean/Executable/Atlas/Public.lean)
identifies the returned dominion with the stored action at the normalized
occurrence. `dataAt_indexed` recovers the full indexed dominion at the
input occurrence, including the decoder on ranks outside the image.
`withStored_description` recovers the exact presentation before interpreting
its membership action. `withStored_ofAction` proves that the continuation
sees the canonical Atlas for that action. These observations require the
stated trace and carrier premises. They give no ownership certificate for
an arbitrary raw payload.

The [action contracts](../src/DatraCore/Atlases/Core/Atlas/LiquidInternal.hs)
share `PacksAtlasAction`. Both constructors retain the exact domain,
membership, Dominion assignment and insertion. `packageAll_retains`
recovers the complete functions after removing the trivial membership
proof, including unranking outside the image and inverse misses.
`TraceLaws.owned` specializes the four callbacks on trace-valid endpoints
to the actual folio's occurrences. Their normalized data stay in the
accepted carriers. The shared endpoints supply the required equalities.
This provides the `Laws` used by `toIndexedData` and `toCanonicalAtlas`.

`Atlas.LiquidInternal` passes 60 constraints. Its four negative checks
cover invalid domains, missing membership and manufactured laws.
`Atlas.Internal` checks 311 constraints and `Atlas` checks 186.
`AtlasFacadePublicGuard` verifies the domain, membership, both callbacks
and all four laws at their public constructors and eliminators. The
continuations in `atlas` and `atlasForPredicate` see the exact pagination
and action, as in `withStored_action`. The client also checks the two
projections under `withAtlasPresentation`, normalized lookup, hidden
occurrences, insertion transport, page selection and order. Its positive
baseline passes and one batch rejects all 76 mutations.

`mapData_indexed` transports the complete insertion along the two
accepted-carrier equivalences for an owned arrow. The preimage agrees at
every target, including misses. `atlasCoherenceWitness` uses the stored
law and the insertion's left inverse to check both directions of the
normalization arrow. `normalizeAtlasDatum` keeps an accepted datum even
when the caller has no ownership certificate. `coherence_preimage` relates
the stored normalization arrow at the owned source to that identity
operation. The inverse takes the same value with its normalized
membership certificate back to the original datum.

`withAtlasPageChain` selects the chain through `withPageAt` and retains
its order type. `atlasElementLT` first normalizes both inputs.
`atlasTransposalElementLT` receives already normalized elements.
Both use `PageElements.Structure.pageElementLT`, comparing the two trace
positions on the earlier page. A missing position yields false on either
side. `elementLT_valid` identifies the order on owned elements with the
semantic transposal order. The core tests cover all three genuine chains,
page 100, distinct positions and missing traces.
`testAtlasMembership` checks both restricted constructors and the stored
presentation on pages 0, 1 and 7, including the decoder miss at rank 3.
`testAtlas` checks the unrestricted callbacks on padded page 100. They
map 3 to 103, recover 3 at 103 and return no preimage at 99. The allocated
Atlas then uses the normalized page.

[The Atlas ownership proofs](../../datra-lean/Executable/Atlas/Public.lean)
also check lookup before and after normalization and at the actual origin.
`ownedElement_lookup_iff` allows a candidate to supply the same page and
position. Lookup returns that candidate exactly when the entire occurrence
agrees with the owned input. The public client checks the distinction even
when the trace matches. `testAtlasOwnedElements` uses the cell from page 1
in place of the padded page 100 payload, keeping its coordinates and trace.
Trace validation succeeds. The native lookup keeps the original value on
page 100 and on its normalized page 2.

`atlasPageCell` requires a hit from the owner's `pageElementIndex`.
Its result is the entire occurrence from that index, including the
selected chain and value. `atlasOriginCell` uses the actual origin.
`atlasCellAt`, `withAtlasCellAt` and `withAtlasCellTrace` preserve that
native lookup. `AtlasOwnedElementPublicGuard` rejects 24 false claims.
The tests reopen the payload through the public callbacks, independently
of `Eq PageElementCell`.

### Public Atlas morphisms and materialization

[`Atlas.Morphism`](../src/DatraCore/Atlases/Core/Atlas/Morphism.hs)
applies the mapping retained by the packet. In the
[executable public laws](../../datra-lean/Executable/Atlas/PublicMorphism.lean),
`applyRawInsertion` and `rawPreimage_iff` use the acceptance predicate at
each raw endpoint. This requires no native lookup evidence. At owning
endpoints `OwnedAtlasInsertion.accepted` changes the membership proofs
on both carriers. `applyOwnedInsertion_accepted` identifies the returned
datum and proves the left inverse. `accepted_preimage` compares the stored
inverse on every accepted target, including off-image successes.

[`Atlas.Materialization`](../src/DatraCore/Atlases/Core/Atlas/Materialization.hs)
preserves the source and target, compatibility, nonidentity flag and
raw object function of a promoted action. `RawObject.primitive_fields`
also retains the entire dependent action. `materialize_symbolic` compares
the direct traversal with materialized execution even on malformed
occurrences. `symbolic_compose` gives sequential execution through removal
of identities and reassociation. With compatible joins and the actual
recovered source owner, `materializeAt_retains` restores the exact syntax
and both owners. A primitive can ignore the supplied witness. An identity
uses that witness. On owning elements `symbolic_owning` uses the primitive
agreement premise. [`Morphism.mapObject_interpretation` and
`Hom.finiteSemantics_compose`](../../datra-lean/Executable/Atlas/Morphism.lean)
connect those actions to the written category.

[Raw morphism construction](../../datra-lean/Executable/Atlas/RawMorphism.lean)
uses the stored page law on raw arrows and naturality on valid endpoints
and accepted data. `traceInsertion_owned` and `mapData_indexed` identify
the two vertical arrows after changing the carrier proofs. Under those
laws, `realizes_iff` gives the exact additional premise for an indexed
primitive. Every owned input must map to the payload stored at its target
occurrence. This is required even when the input carrier is empty. Other
raw occurrences need only the original trace and membership contracts.

`PacksMorphismAction` retains both owners, the map witness and the
original object and component functions. The public `observedNative`
client uses two independent native lookups and equality of the mapped
target with the whole second occurrence. Agreement of page, position
and trace alone cannot identify the target payload. `Realizes` compares
the target and the complete dependent insertion together. Identity,
normalization and composition preserve this equality through the actual
middle allocation. The Core test composes two doubling maps whose
inverse callbacks differ on odd inputs. The composite sends 13 to
52 and decodes 53 through 19 to 7. The direct morphism, its selected
primitive and the public callback must all give those results.

`completeMorphismSyntax` returns the expression that was evaluated.
`completeMorphismPrimitive` returns its selected action as one primitive.
Both `withAtlasMorphismAction` and `withCompleteAtlasMorphismAction`
retain that exact primitive. The joint callback also retains both factors
and their composite. Two actions can have the same owners and object map
and disagree on the inverse. The public client rejects that substitution.
[Complete actions](../src/DatraCore/Atlases/Core/Atlas/Morphism/Complete.hs)

`complete_observations` identifies the erased expression, the page
callback on arbitrary inputs and the full insertion on genuine inputs.
The premise `RetainsComponents` applies separately to each leaf.
`ofAction_retains` supplies it for the primitive built from the raw laws
and target payload certificate. `materialize_image` and `compose_image`
carry the insertion through materialization, identity removal and
reassociation of symbolic arrows.

The full checks pass 514 constraints in `Atlas.Morphism.LiquidInternal`,
four in `Atlas.Morphism`, 402 in `Atlas.Morphism.Internal`, 79 in
`Atlas.Morphism.Complete`, 126 in `Atlas.Morphism.Data`, nine in
`Atlas.Materialization` and 188 in `Atlas.Materialization.Composition`.
The six public clients check primitive and identity actions, complete
evaluation, composition, dependent images, materialization and syntax
elimination. They reject 59, 15, 33, 43, 78 and 15 false claims respectively.
With a batch size of 78 the 243 cases require six positive baselines and
six rejection batches. An unchanged replay takes 0.3 seconds with zero
compiler calls. The naturality checks remove individual premises at the
public operation.

### Evaluating Atlas morphisms on padded pages

[The evaluator](../src/DatraCore/Atlases/Core/Atlas/Morphism/Evaluation/Internal.hs)
returns the entire raw callback of `mapAtlasMorphismObject`. A primitive
uses its stored arrow law, identity uses `atlasCoherence`, and composition
uses `composeFunctions` in first-then-second order. The element projection
applies the same callback. The packed arrow has both mapped endpoints.
Each of the three Hom projections agrees with its materialized counterpart
using the same witness. Raw execution requires no owner premise. Equating
the supplied witness with the actual source and asserting compatible joins
requires `SymbolicHomOwned`.

[The Lean comparison](../../datra-lean/Executable/Atlas/Evaluation.lean)
uses `RawObject.spine`. At each owner the machine trace count agrees with
the mathematical depth when the length fits. The identity and primitive
equations state this condition explicitly. The restricted action on
owning elements descends to finite pages. `evaluated_at` reindexes the
whole spine at the recovered owners. `evaluated_tall` and `evaluated_finite`
identify the resulting functors with the written semantics. On a three-page
folio the runtime case checks both routes for the arrow from page 100 to
page 1. Only the padded source moves, to page 2.

The full module passes 19 constraints and the public `Atlas` facade passes
184. The dedicated client rejects 21 false claims in two batches after
its positive baseline, including dropped ownership and swapped endpoints.

### Atlas witness declaration review

[`Atlas.Witness.Internal`](../src/DatraCore/Atlases/Core/Atlas/Witness/Internal.hs)
owns the witness. [`Atlas.Witness`](../src/DatraCore/Atlases/Core/Atlas/Witness.hs)
delegates its ten contracts and re-exports the owner, validity and normalization
observations. The [executable model](../../datra-lean/Executable/Atlas/Witness.lean)
uses two levels of ownership.

* `AtlasObject` fixes the Atlas scope, pagination scope and cell family.
  Its three type families recover those indices. `AtlasObjectEquality`
  supplies the actual index proof. The `AtlasWitness` alias fixes these
  parameters on `AtlasWitnessData`, which stores that proof and the Atlas
  with hidden endpoints. `atlasOwner` and `atlasWitnessOwner` package the
  entire Atlas. Sharing an object index does not imply owner equality.
* `atlasWitnessFor`, `atlasWitnessData` and `atlasWitness` retain that owner
  by `atlasWitness_owner`. `withAtlasWitnessData` fixes the carriers while
  `withAtlasWitness` opens them. Both pass the stored equality and owner.
  `atlasObjectEqualitiesEqual` uses uniqueness at fixed endpoints.
  `atlasWitnessOwnersEqual` corresponds to `AtlasWitness.owner_injective`.
  Thus reconstructing the witness inside the callback returns the whole
  original witness.
* `atlasWitnessOwnerAgrees` identifies `atlasWitnessElementValid` and
  `normalizeAtlasWitnessElement` with the owner's trace test and normalization.
  `AtlasWitness.owner_agrees` and `normalizeElement_laws` give
  `atlasWitnessNormalizeValid` its two different domains. Preservation needs
  a valid input. Idempotence holds for every raw occurrence.
* `atlasOwnersMembershipAgrees` and `atlasOwnersMapDataAgree` use equality
  of complete `RawAtlasOwner` values. `membership_agrees` identifies the
  accepted-data predicate at the same occurrence even outside the folio.
  `mapData_agree` requires matching valid endpoints and retains the entire
  normalized insertion, including its chosen inverse. The
  [accepted carrier](../../datra-lean/Executable/Atlas/Membership.lean)
  interprets the data functor of [`Atl`](../../datra-lean/Semantics.lean)
  under the stored folio and action laws. `interpretation_agrees` transports
  raw equality to that interpretation. The converse is not used.

The [materialization laws](../../datra-lean/Executable/Atlas/Materialization.lean)
`sourceWitness_owner` and `targetWitness_owner` cover morphisms and symbolic
homs. Identity keeps the supplied witness. A primitive uses its stored owners.
A composite takes its source from the first arrow and supplies that arrow's
recovered target to the second. These observations require no choice of a
replacement owner.

These clients share a 48-module dependency closure.
The four baselines pass and reject 34 false claims across witness operations
(15), owner agreement (6), equality and hom observations (8), and source
and target recovery (5). `observedSourceWitness` uses the explicit carrier
parameters of `atlasMorphismSourceWitness` to preserve its owner equation.
Run the [public clients](../../scripts/check_proof_guards.py) with
`GUARD_FILTER='^(atlas witness |atlas owner data |witness equality |equal owner evidence |constructing two witnesses |Hom witness |materialization (source|target|morphism) witness )'` and `GUARD_BATCH_SIZE=24`.

### Witness projection declaration review

[`Atlas.Witness.Projection`](../src/DatraCore/Atlases/Core/Atlas/Witness/Projection.hs)
passes the complete stored Atlas to `projectAtlasWitness`.
`projectAtlasWitnessOwner` recovers equality of those Atlases by projecting
`AtlasOwner.value` from the owner equality. The observation can return any
result, including an insertion with its original inverse.

`projectAtlasWitnessWithIndex` gives the callback the stored
`AtlasObjectEquality` and the Atlas at that same owner.
`projectAtlasWitnessWithIndexAt` uses the private `objectEqualitiesAgree`
to identify two proofs at the same endpoints. In the
[Lean projection](../../datra-lean/Executable/Atlas/WitnessProjection.lean),
`projectAtlasWitnessWithEqualityAt` supplies the existing index equality
to the callback and uses proof irrelevance to compare its entire result.
It requires evidence of the equality. The
[stable insertion](../../datra-lean/Executable/Atlas/StableInsertion.lean)
law `witnessInverseObservation` applies this to the raw inverse on every
input, including records outside the canonical range.

The focused check covers 28 modules. The public client passes its baseline
and rejects changing the owner or the complete
result for either projection. The two calls took 14.9 and 13.7 seconds.
Select the four cases with `GUARD_FILTER='^Atlas witness (indexed )?projection '`.

### Stable transversal declaration review

Use [the native insertion model](../../datra-lean/Executable/Atlas/StableInsertion.lean)
with [the inverse interpreter](../../datra-lean/Executable/Atlas/NativeCoalitionSyntax.lean)
and [the stable syntax](../../datra-lean/Executable/Atlas/StableTransversal.lean).
The allocation indices identify actual endpoints. A scoped operation needs
the stored owner at every join. An unrestricted inverse lookup takes no
validity premise. Only the canonical forward map is interpreted as the
Coalizing action in the preprint, by
[`hom_interpretation`](../../datra-lean/Executable/Atlas/CoalitionFunctor.lean).

| Haskell operations | Interpretation and premises |
| --- | --- |
| `checkedStableOrigin`, `stableTransversalFor`, `stableAtlasTransversal`, `retainStableCoalitionTarget`, `stableActionNextSourceValid` | `stableOriginPreserved_interpretation` identifies the extent hypothesis. `ofRawInverse_owners` and `ofRawInverse_retains` keep the supplied transversal, forward action, endpoint owners and raw inverse. `forward_valid` and `next_source_valid` transfer the actual output only at a matching owner. |
| `indexedRawInverse`, `rawCoalitionInverse`, `stableActionCoalitionInverse`, `stableCoalitionRawInverse`, `stablePrimitiveRawPreimage`, `stableCoalitionRawPreimage` | `NativeCoalitionSyntax.rawPreimage_primitive` applies the stored function on unrestricted records. `rawPreimage_identity` preserves the entire input. `rawPreimage_composite` binds the second lookup into the first. `rawPreimage_valid_iff` distinguishes the identity path from a restoring path. |
| `composeCoalitionInverseData`, `composeStableCoalitionInverses`, `composedRawCallback`, `stableCoalitionInverse`, preimage and inverse eliminators | `inverse_comp` identifies the retained packet. `withPreimage_raw` specializes the callback to a genuine target and observes the restored record with its certificate. The syntax size bounds structural descent. |
| Transversal, ordered transposal, transposal and Hom projections, source witness, object map and preimage | `lower_projections` identifies the lower Hom and preimage from the original tree. `sourceWitness_owner` and `sourceWitness_comp` recover the source through stable composition. `witnessed_map` covers admitted occurrences at the actual witness. A structural identity takes its Atlas from the caller. |
| Identity, native actions and owner summaries, compatibility and associativity | `stable_native_owner_summary`, `stable_normalized_native_actions`, `stable_normalized_native_owners`, `owners_empty` and `owners_associativity` retain the optional endpoints and the evidence at each join. |
| Pagination, elements, arrows, data, coverage, order and left inverse | These functions delegate to the retained transversal. The ordered insertion supplies the left inverse and order law. The covered action uses a compatible path and the covered source at its actual owner. `semantic_stable` and `preservesExtent` propagate the primitive stability law through identity and composition. |
| `withScopedInsertionPayload`, `stableActionForwardCode`, `stableActionInverseCode`, `coalitionCodeFunctions` | The eliminator opens the stored payload at the same owner. `forwardCode_raw`, `inverseCode_raw` and `codeFunctions_observations` compare the actual functions on every candidate, including failures. |
| `retainScopedInsertion`, `retargetScopedInsertion`, `reownScopedData`, `withStableScopedPackage`, `withStableAtlasTransversalCoalitionInsertion` | Retain the whole `ScopedInsertionData` and eliminate its actual source index. `reown_retains` uses equality of the stored descriptions. `insertionForOwners_agrees` and `scopedInsertion_agrees` identify the scoped value under those endpoints. |
| `scopedCoalitionInsertion`, `scopedActionForward`, `stableActionInsertionFor`, `primitiveScopedInsertion`, primitive forward and inverse observations | `stableCoalitionInsertionData_primitive` gives the original map on certified sources and the original inverse at every raw target. `hom_forward_code` and `hom_inverse_code` apply on canonical records. `coalitionCodeExtensionality` requires both records to be canonical. |
| `scopedIdentityOn`, `scopedCoalitionIdentity`, `identityScopedInsertion`, `scopedCompositionOn`, `composeScopedCoalitionInsertions`, `composeScopedData` and their observations | `stableCoalitionInsertionData_identity` preserves the complete input, including incorrect caches. `stableCoalitionInsertionData_composite` threads the same middle allocation through both functions. `stableCoalitionInsertionData_normalized` identifies that packet with the normalized result. |
| `NormalizedStable`, both identity branches, reassociation, `normalizedStableData` | `normalizedData` compares the original syntax with `AtlasHom.composeAtlasHoms`. Its owner, compatibility and code fields use `normalized_owners`, `forwardCodes_comp` and `inverseCodes_comp`. `inverse_comp` retains the full native inverse before application. |
| `composeStableAtlasTransversalsRetains`, `stableAtlasTransversalComposeOwned` and native action helpers | `stable_normalized_native_actions` compares map, partial inverse and path acceptance. `stable_normalized_native_owners` preserves both owners and compatibility. `stable_compose_owned` uses the recovered middle witness. |
| `normalizedForwardCodes`, `normalizedInverseCodes`, `nativeRawCallback`, `composedArrowRawPreimage`, `normalizedRawPreimage` | The two code equations hold at every natural number. The separate `rawPreimage_comp` equation binds the second lookup into the first, preserving every failure and every chosen result. |
| `Category StableAtlasTransversal` | `id` dispatches to `identityStableAtlasTransversal` and `(.)` to `composeStableAtlasTransversals` in second-then-first argument order. The two `composeAtlasHoms` identities and `composeAtlasHoms_assoc` cover syntax. `toStable_comp` identifies the actual normalized stable syntax. `toSemantics_identity` and `toStable_comp_interpretation` interpret these operations, and the packet laws retain the raw callbacks. |

### Coalizing functor declaration review

[`coalizingFunctorObject`](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Internal.hs)
uses the canonical coalition Dominion. [`object_rank` and
`object_unrank`](../../datra-lean/Executable/Atlas/CoalitionFunctor.lean)
identify its rank and decoder on the actual allocation. `coalizingFunctorHom`
delegates to `stableCoalitionMap`, which opens `indexedRawInverse` to recover
`RawInverseIdentity` before projecting the insertion from
`stableCoalitionInsertionData`. Opening the package does not evaluate the
callback at any target. The owner premises at both ends are required.
`hom_map` follows the stored map and `hom_preimage` restricts the input of
the original lookup to a canonical target. The unrestricted callback is
retained separately by the packet's `raw` field.

`coalizingIdentityMap` and `coalizingFunctorIdentity` use `hom_identity`.
`coalizingMapForwardCode` and `coalizingMapInverseCode` are the two
observations `hom_forward_code` and `hom_inverse_code`. Both inputs of
`coalitionMaybeCodeExtensionality` must be optional canonical records for
`maybe_code_injective` to apply. The two composition laws are projections
of `hom_comp` at the same intermediate owner. The inverse projection uses
the chosen middle value if lookup succeeds and stops if it fails.
`hom_interpretation` identifies the forward action with `Coa.map`.

### Ordered primitive declaration review

The [ordered composition client](../../scripts/check_proof_guards.py)
`observedComposedLaws` keeps the left element with its source owner.
It projects `ownedTransposalElementRaw` for the order and path proofs,
then gives the original owned element to `orderedAtlasTransposalLeftInverse`.
The positive client checks the mapped order and the recovered raw element
together. All 16 weakened contracts are rejected in one batch. The baseline
and batch replay with no compiler calls. The pagination, element and arrow
projections still need matching contracts.

[`OrderedAtlasTransposal.Action`](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Action.hs)
stores the primitive morphism and raw object inverse in `orderedMorphismAction`.
The two owning callbacks must agree with the original map and inverse on
their own domains. The inverse returns a valid source for every successful
lookup on a valid target. It is a left inverse on owned sources. The order
callback applies to valid strictly ordered pairs. `orderedMorphismActionFor`
transports the record and `orderedObjectPreimageFor` retains the entire
lookup function across the two object equalities.

[`OrderedMorphismAction.native_atIndices`](../../datra-lean/Executable/Atlas/OrderedMorphism.lean)
identifies both source and path validity with membership at the source.
The one primitive is compatible. Its raw map and inverse survive at the
new indices, including failed lookups and successes outside the image.
`native_retains` fixes both owners. `toOrderedTransposal_retains` relates
the assembled arrow to that syntax on owning objects, compares the selected
preimage after forgetting its proof, and identifies its primitive and
ordered interpretation. [Domanial assembly](../../datra-lean/Executable/Atlas/DomanialInclusionNative.lean)
uses this construction for its actual singleton action.

`orderedAtlasTransposalActionDataAgrees` requires the included primitive
at a valid occurrence. `orderedAtlasTransposalComponent` additionally
requires that the source witness owns the action. The
[packet equations](../../datra-lean/Executable/Atlas/OrderedTransposal.lean)
identify the complete accepted image, insertion at the normalized source,
and selected component inverse on every accepted target datum. The raw
object inverse and the component inverse have different domains.

The complete check passes 94 constraints and exports the interface. The two
public baselines and all 40 rejection cases pass in four calls. These cover
the 13 image and component observations and 27 indexed action observations.
The ten audited Lean declarations, including `ordered_singleton`, use only
`propext`, `Classical.choice` and `Quot.sound`.

### Image payload and evaluation declaration review

[`AtlasTransversal.Image.Payload`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Payload.hs)
keeps the cell index common to the occurrence and datum. The
[raw model](../../datra-lean/Executable/Atlas/Transversal.lean) checks the
trace and membership at that occurrence. Normalization changes only the
occurrence. The raw identity hides the carrier of the whole pair and
`rawTransversalImageIdentity_iff` reflects its equality at common indices
even for malformed inputs. On genuine cells, `transversalImageIdentity_raw`
relates this test to equality of the certified packages.

`transversalImageWitnessCovers` uses both fields of the same image.
`coveredDatumImage` and `coveredTransversalImage` forget the witness.
`coverTransversalImage` packages the exact supplied witness.
`coveredWitnessAt` and `coveredTransversalImageWitness` use its original
coverage evidence for both the original and normalized occurrences.
`coveredTransversalImage_repackage` recovers the entire certified input.
The normalized pair has exactly the normalized raw occurrence and unchanged
datum, with the same chosen witness. Interpreting a raw value additionally
requires the original cell payload. `indexedTransversalImage_representable`
supplies it for an actual successful folio lookup.

[`AtlasTransversal.Image.Evaluation`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Evaluation.hs)
applies the stored insertion to admitted data at the packet's actual source.
[`acceptedTransversalPayload_owner`](../../datra-lean/Executable/Atlas/ImagePayload.lean)
uses the common presentation and occurrence to transfer the original datum
across nominal scopes. Its inverse law concerns the actual mapped result.
The packet alone supplies membership at the target. Recovering a certified
image is equivalent to trace validity and payload ownership at that target,
as proved by `acceptedTransversalPayload_iff`. The raw evaluator needs neither
of those premises to return the pair.

`acceptedTransversalImage_raw` opens the hidden target and applies the same
packet. `actionTransversalImage_raw` interprets the primitive result through
the finite semantic map, including non-normalized source presentations.
The public client checks each evaluator's domain directly, then compares
the hidden packet, stored target and applied insertion. Both the
[covered primitive application](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Application.hs)
and the [ordered materialization](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Native.hs)
use this dependent image.

[AtlasTransversal.Image](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image.hs)
opens the original covered input. `transportCoverageOwner` and
`nativeCoverageEquality` reduce the nominal equality. `coverageSourceWitness`
uses that same owner. `coveredPageElementIdentity_reindex` keeps the
complete argument of `transportCoverageInput`. `transversalImageFor_identity`
preserves the resulting pair through the target equality.

[Image elimination](../../datra-lean/Executable/Atlas/ImageElimination.lean)
requires the raw arrow to interpret the supplied ordered Hom.
`coveredResult_image` identifies the actual evaluated result of
`transversalImage`. `coveredResult_insertion` compares both fields with
the original ordered insertion used by `transversalDatumImage`.
`coveredResult_eliminate` gives the callback equation for
`withTransversalImage` at any result type. `transversalImageCoveredFor`
compares the coverage test on this exact image with the test at the
transported indices, keeping the caller's target witness.
The ten audited declarations report only `propext`, `Classical.choice`
and `Quot.sound`.

The focused plan reuses the complete 70-module closure. The four public
baselines and all 56 rejection cases pass in eight cold calls. These
include 11 direct evaluator cases, 11 coverage cases, 20 index and
elimination cases and 14 owning image cases. The indexed client took 60
and 56 seconds. The warm plan reuses all eight calls. A covering witness
already establishes trace validity and datum acceptance for its pair.
The substitution cases keep the witness fixed and change the occurrence
or the datum separately. The 13 audited payload and evaluator declarations
use only `propext`, `Classical.choice` and `Quot.sound`.

### Action and normalization declaration review

[Raw image actions](../../datra-lean/Executable/Atlas/RawImageAction.lean)
work on exactly the trace and membership checks of `transversalImageValid`.
An `AdmittedImage` retains the occurrence and dependent datum. The action
uses the actual insertion at that occurrence. `representable` identifies
the additional condition for interpreting its result as a certified image,
namely that the target payload matches the folio. `Extends` compares a
raw implementation to the primitive on genuine inputs only.

[Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Action.hs)
has three observations. `actionTransversalImageAgrees` opens the normalized
packet and reads its actual target and applied component. `Extends.evaluator`
identifies the whole result. `identityTransversalPayload` needs only datum
acceptance, as proved by `identityRawPayload` on arbitrary occurrences.
The normalized identity also preserves the datum and normalizes its trace.
`compositeTransversalPayload` applies the second insertion at the occurrence
normalized by both middle owners. `composite_apply` proves this equation
on admitted inputs and `Extends.composite` transfers it to genuine inputs.
All three observations compare the complete dependent pair.

[Normalization](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Normalization.hs)
normalizes the input before the action and the output afterwards.
`normalization_apply` and `Extends.normalized` implement `normalizedActionPayload`.
`normalized_along_owner` identifies the exact intermediate image used by
`normalizedCompositePayload` under equality of the retained presentations.
`normalized_input` and `normalized_composite` give
`actionTransversalImageNormalizedInput` and `compositeActionTransversalImage`
for all admitted inputs. `Extends.atRaw` relates this execution to the
materialized arrow when the original cell belongs to the folio.

The focused check reuses all 52 module interfaces. The identity client
checks three cases with proof by logical evaluation. The second client
checks seven composite payload, eight normalization and 11 evaluated image
cases together. Both baselines and all 29 rejections pass in four calls
(27, 24, 32 and 32 seconds). The warm plan needs zero compiler calls.
The 23 audited Lean declarations use only `propext`, `Classical.choice`
and `Quot.sound`.

### Materialized and symbolic image declaration review

[Materialized images](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Materialized.hs)
use the complete action at the stored endpoints. `acceptedImageOwnersAgree`
and `acceptedPayloadOwnersAgree` transport admission at the same occurrence.
`normalized_owners` preserves both raw pairs under equality of the source
and target descriptions. `normalizedInputWithAction`, `normalizedImagePayload`
and `validImageWithAction` use the same action as `mapMaterializedTransversalImage`.
The [raw evaluation laws](../../datra-lean/Executable/Atlas/RawImageAction.lean)
prove validity in the output type. `normalized_input` and `normalized_output`
apply before any lookup of the submitted cell. The corresponding map
observations therefore cover padded occurrences and preserve the datum.

[Raw image syntax](../../datra-lean/Executable/Atlas/RawImageSyntax.lean)
retains each primitive's implementation on the whole runtime domain.
`identity` normalizes its input and preserves the dependent datum.
`composite` passes the complete first result to the second action.
These implement the cases of `identityImageWithOwner` and
`compositeImageWithActions` under their actual owners. `action_extends`
derives agreement for an entire materialized action from agreement of
its primitives on owning inputs. `execute_representable` gives the converse
test for whether a particular output is a certified image.
`execute_certified` identifies the exact raw image of the caller's input
with the erasure of the interpreted action. `mapData_finite` then gives its
finite semantic interpretation.

[Symbolic images](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Symbolic.hs)
materialize a primitive as its complete stored operation. `owners` identifies
the actual target witness from a matching source. `compose` handles the two
identity branches of `symbolicCompositeTransversalImage` with input and output
normalization. The `reassociatedImage` case applies the induction hypothesis
to the actual first result. This gives equality on all admitted images.
`compose_certified` interprets the same equation after recovering the original
input payload. It reopens the exact intermediate result, whose ownership now
follows from the first primitive interpretation. These proofs do not identify
arbitrary raw implementations solely from equality of finite semantics.

The 57-module focused plan is current. The materialized client passes its
baseline and 43 rejection cases (35 and 36 seconds). The symbolic client
passes its baseline and seven rejection cases (33 and 33 seconds). Including
the 14 owning-image cases, the warm plan reuses six compiler results.
The audit of 25 declarations reports only `propext`, `Classical.choice` and
`Quot.sound`.

### Native image declaration review

[`AtlasTransversal.Image.Native`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Native.hs)
opens a covered input at its actual source owner. `orderedMaterializedImageAt`
requires that the occurrence, accepted datum and witness reconstruct that input.
It compares the ordered observation to the materialized hom at the same
occurrence. `orderedMaterializedImage` gives the complete image equation,
target validity and normalized output. `orderedMaterializedImageFor` retains
the equation and normalization after transporting the owner and covered input.
The indexed contract uses the original hom's target owner.

[`AtlasTransversal.Image.Validity`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Validity.hs)
derives validity at the actual target in `transversalImageValidAtTarget`.
`transversalImageForValid` needs genuine source and target equalities and
the owning ordered arrow. Its private `unindexValidTransversalImage` removes
the target index while preserving the whole payload and validity.
[The indexed interpretation](../../datra-lean/Executable/Atlas/CoveredApplication.lean)
uses the two image identities to compare the unindexed native result with the
public result. `transversalImageFor_unindex` derives trace validity and datum
acceptance at exactly that occurrence.

`orderedMaterializedImageFor_ofRaw` proves that raw normalization leaves
the pair unchanged and that certifying it recovers the symbolic hom's
semantic image. The [raw conversion](../../datra-lean/Executable/Atlas/Transversal.lean)
needs both the executable validity check and agreement of the stored page
payload. The latter follows from the genuine output occurrence. Neither
predicate supplies a chosen covering witness.

The pinned check reuses all 73 certificates through `Image.Native`.
`Image.Validity` passes 26 constraints and exports its interface in 62.8
seconds. The two public clients pass both baselines and reject all nine
materialization and eight validity mutations in four calls. The seven
audited Lean declarations use only `propext`, `Classical.choice` and `Quot.sound`.

### Covered application declaration review

[`AtlasTransversal.Image.Application`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Application.hs)
pairs the original action and certified covered input. `applicationImage`
opens the input at the action's source. `applicationDatumImage` uses the
stored occurrence and accepted datum. The witness certifies coverage,
so the evaluator needs no second search. `applicationImageAt` requires the
supplied occurrence, datum and covering witness to reconstruct that same
input. `orderedApplicationImageAt` uses pointwise agreement at that occurrence.
`orderedApplicationImageAgrees` discharges the premise for the stored input.

`coveredMorphismApplicationIdentity` hides both indices together with the
complete application. `applicationIdentityImage` evaluates that package.
`transportCoveredMorphismApplication` retains the complete action, source,
input and evaluated image at the native indices. The public
`primitiveApplicationImageAgrees` uses the actual primitive of the compatible
ordered arrow at its owning source. The [Domanial coverage proof](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Coverage.hs)
and the Charter [unit](../src/DatraCore/Atlases/Derived/Cartography/Charter/Unit/Coverage.hs)
and [counit](../src/DatraCore/Atlases/Derived/Cartography/Charter/Counit/Coverage.hs)
consume these observations.

[The executable model](../../datra-lean/Executable/Atlas/Transversal.lean)
keeps the covering witness in `CertifiedCoveredElement`. The
[interpretation](../../datra-lean/Executable/Atlas/CoveredApplication.lean)
preserves both owners and uses the original action at the recovered indices.
`applicationImage_accepted` selects the carrier at the retained occurrence.
`primitiveApplication_interpretation` relates the resulting dependent pair to
the semantic map, using normalization on the original covered input.
The result concerns the image. A claim of target coverage additionally needs
a covering witness.


The full LiquidHaskell check passes 88 constraints and exports the interface
in 126.7 seconds. The public client passes its baseline and rejects all 22
mutations in two calls (71.7 and 68.3 seconds). The Lean build passes. All
nine audited declarations use only `propext`, `Classical.choice` and `Quot.sound`.

### Covered actions and their consumers

[`CoveredActionData`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/CoveredAction.hs)
stores a source witness, the symbolic Hom and a callback between the two
actual allocations. The [raw model](../../datra-lean/Executable/Atlas/CoveredAction.lean)
indexes each endpoint by its full allocation. In `composeCoveredActionData`,
the equality of intermediate owners justifies using the same allocation
for both maps. Sharing the Haskell object index alone would be insufficient.
`witness_eq` uses the complete stored presentation. `endpoints` recovers the
target witness of the interpreted Hom.

* `AdmittedCovered` stores the source and chosen region with their data,
  trace and membership evidence, plus the region page and origin rank.
  `coveredTransversalImageValid` exposes the source pair's admission.
  `admittedOriginRank` runs the allocation's own normalized insertion to
  the origin. `admittedOriginRank_certified` relates that rank to the one
  in the indexed Atlas. `representable` identifies exactly when both
  original pairs can be recovered, including a padded source.
* `composeCoveredMap` passes the first result directly to the second map.
  `CoveredAction.comp` uses input normalization and symbolic composition
  on the whole admitted domain. `source_owned` derives ownership of the
  returned occurrence on genuine inputs because clamping preserves the
  expected cell. The image equation leaves the chosen region free.
  `certifiable_iff` shows why that region must have its own matching cell
  on genuine inputs. Replacing it by an equal-rank region could change
  the caller's observation. `OwnsRegions.comp` propagates this premise.
* `certify_comp` proves equality of the two complete certified records,
  including the reassociated Hom and selected witnesses. `interpretation`
  identifies the normalized dependent output with the finite semantic map
  under the same primitive agreement and folio laws as raw image execution.

[`coveredActionConsumer`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/CoveredAction/Consumer.hs)
packages the original endpoints, materialized operation and result-refined
callback. [`CoveredConsumer.transport`](../../datra-lean/Executable/Atlas/CoveredConsumer.lean)
preserves the operation and callback under genuine index equalities.
`transportCoveredConsumer` fixes the source. `nativeCoveredConsumer` moves
both indices. The [certified transport laws](../../datra-lean/Executable/Atlas/Transversal.lean)
preserve application to the same forward function with its image law.
`coveredActionWitnessAgrees` compares full source allocations before
opening the callback.

`IdentityCoveredConsumer` requires the actual identity at the matching
owner. `identityCoveredConsumerMap` returns the unchanged covered value,
while its image observation normalizes the pair. `CoveredConsumerMatches`
requires both owners and the whole materialized operation.
`mappedCoveredConsumerMap` uses that operation's stored forward map.
`CoveredImageAgrees` compares the complete normalized pair. The raw
`useIdentity` and `useMapped` laws cover every admitted argument.
`identity_result` and `mapped_result` preserve arbitrary observations
of the complete output on genuine arguments, including the chosen region.
They make no claim that an observer inspecting non-owning arguments
factors through the certified carrier.

The focused check reuses 58 current module certificates. Both public
baselines pass and reject 11 action and 16 consumer mutations, including
independent owner, morphism and result-refinement changes. The warm run
reuses four results in 0.21 seconds. All 21 audited declarations use
only `propext`, `Classical.choice` and `Quot.sound`.

### Transversal inclusion and covered paths

[`AtlasTransversal.Internal`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Internal.hs)
has two different ways to see an identity. An unchanged coverage action
returns its input without inspecting the record. A coverage primitive whose
underlying Hom is identity still calls its witness selector. The
[covered path model](../../datra-lean/Executable/Atlas/CoveredPath.lean)
keeps the outer syntax until the entire operation is resolved.

* `atlasTransversal`, `nativeTransversalAction`, `mapTransversalAction`
  and `mapPrimitiveCoveredAction` use the stored ordered arrow at its
  genuine source and target. The primitive packages the choice of region
  with the exact raw result of that arrow. `exact_image` uses the retained
  Hom and the raw materializer on the original covered input.
  `map_interpret` reconstructs the certified output with the same selected
  witness. The region premise is exactly the one in `certifiable_iff`.
* `transversalCoveredAction` and `composeTransversalCoveredActions` resolve
  a path against the caller's allocation. `unchanged` works for arbitrary
  records, even those outside the coverage predicate. The mapped branch
  requires `atlasTransversalCoveredSourceValid` at the actual source.
  `resolve_comp` preserves every admitted output through identity removal
  and reassociation. `owns` propagates both cell proofs on genuine inputs.
  `mapCovered` and `eliminate` compare the complete output and the whole
  reusable callback respectively. This covers both public eliminators and
  the operational alias `atlasTransversalPreservesCoverage`.
* `coverage_indexed_owners`, `normalized_coverage_owners` and
  `compose_coverage_owned` handle empty owner observations, endpoint
  recovery, compatibility and the actual intermediate owner. The two
  `TransversalIdentity*Proof` records and their raw and Hom laws implement
  the identity branches of the same recursion on the first argument.
  `resolve_arrow`, `included`, `interpret_comp` and
  [`comp_hom`](../../datra-lean/Executable/Atlas/TransversalHom.lean)
  retain the symbolic arrow before evaluating it. The composition and
  associativity steps use the actual first result, including its owner.
* `transversal_normalized_owners`, `transversal_normalized_actions` and
  `transversal_compose_owned` cover the two inclusions into ordered and
  native transposals. They preserve the raw map, every partial lookup and
  the path domain. `hom_objects` identifies the action at an owning
  element. Left inverse and strict order use the included ordered arrow's
  own evidence. The [semantic proofs](../../datra-lean/Executable/Atlas/Transversal.lean)
  use `mapCovered_interpretation` and `semantic_preservesCoverage` to
  obtain the transversal in the written category. The category instance
  uses structural identity and normalized composition as in
  `toSemantics_identity` and `toSemantics_comp`.

[Included pagination](../../datra-lean/Executable/Atlas/IncludedPagination.lean)
interprets the pagination, element and arrow projections shared by all
three transposal wrappers. A primitive supplies its stored arrow law on
the entire padded spine. Identity normalizes the page and trace, and a
composite maps the arrow through both stages. `preserves_compose` derives
the law for normalized composition. `spine_compose` identifies the full
functor even outside trace validity. Restriction to the original owning
occurrences gives `pagination_element` and `pagination_arrow`.
`pagination_interpretation` commutes with the semantic page functor.
`transposal_target` identifies the page reached by `mapAtlasTransposalData`
at that occurrence. Both `acceptedImage_underlying` projections keep the
entire insertion, including the chosen preimage, through the ordered and
transversal wrappers.

In [`AtlasTransposal.Internal`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Internal.hs),
`atlasTransposalPagination`, `mapAtlasTransposalElement` and
`mapAtlasTransposalArrow` return the exact results of the included Hom
on every input. In [`OrderedAtlasTransposal.Internal`](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Internal.hs),
`orderedAtlasTransposalPagination`, `mapOrderedAtlasTransposalElement` and
`mapOrderedAtlasTransposalArrow` preserve those results through the
underlying transposal. Both public modules export the same projections.
The full checks pass 146 constraints in `AtlasTransposal.Internal`
and 100 in `AtlasTransposal`, including the shared order comparison.
The public native data wrapper also retains its source and target witness
observations. The public ordered constructor retains the supplied transposal
and its order law applies on both valid paths.

The Lean comparison assumes `RawObject.PreservesArrows` on the entire
padded spine. `NativeTransposal.pagination_map` recovers the stored action
on normalized valid inputs. `pagination_edge` identifies both actual
endpoints and the mapped edge at their dependent types.
`ordered_pagination` compares the functors on the owning domain.
`ordered_element` and `ordered_edge` recover the occurrences selected
by the ordered insertion and the actual edge between them.
`pagination_order` transfers the stored strict comparison to the two
actual page images. `pagination_preimage` needs the owning source for its
round trip. `OrderedTransposal.comp_insertion` and
`Transversal.comp_insertion` retain the chosen lookup on the entire
owning carrier, including values outside the forward image.
The [core fixture](../test/DatraCoreTests.hs) maps an arrow from page 8
to the origin through identity, a primitive and a composite. It checks
the element and both arrow endpoints against page 2 and the origin,
including traces and cell observations, through all three wrappers and
their projected pagination morphisms.

LiquidHaskell checks 146 and 100 constraints in the native implementation
and facade, and 250 and 19 in the ordered pair. The four checks export
interfaces and reuse 51 dependencies. The public client selected by
`GUARD_FILTER='^(transposal projection |exact data image )'` passes its
baseline and rejects all 16 mutations in two compiler calls. It compares
the ordered projections at both lower interfaces and checks the chosen
inverse on an arbitrary raw target. Together with the native data, syntax,
ordered and owning-input type checks, the 102 cases reuse ten cached
results in 0.3 seconds with `GUARD_BATCH_SIZE=32` and
`GUARD_FILTER='^(native transposal |ordered transposal (constructor|composition|owning|inverse|proof)|transposal projection |exact data image )'`.

The [public clients](../../scripts/check_proof_guards.py) check the owner
conditions separately from the image and callback laws. The
`checkCoveredOwner` callback uses `coveredPageElementOwnersAgree` to check
the image against a caller-supplied Atlas with the same owner. The
corresponding rejection case removes just that equality and calls
`withAtlasTransversalCoveredImage` with the same callback. The 30 audited
Lean declarations use only `propext`, `Classical.choice` and `Quot.sound`.

The focused check reuses all 77 certificates for `AtlasTransversal`.
The five public clients pass their baselines and reject 34 mutations
across owned elimination (11), coverage joins (6), native composition (10),
action execution (3) and included Hom observations (4). Each client uses
one baseline and one batch with the default batch size of 16. With the
two covered action clients, the warm check of 61 guards reuses all 14
results in 0.24 seconds.

### Map wrapper declaration review

[`AtlasMap.Internal`](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/Internal.hs)
stores the owning Atlas, the genuine origin and its coverage callback.
The [public constructor](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/AtlasMap.hs)
requires coverage at that origin for each accepted datum.
`atlasMapCoversDatum` transports an accepted source datum to the stored
extent, applies the callback there and transfers coverage back along the
same arrow. [`coversDatum_spec` and `isAtlasMap`](../../datra-lean/Executable/Atlas/Map.lean)
prove the corresponding witness law and object restriction on the owning
carrier. `atlasMapRegionValid` requires trace validity and the last genuine
page. A trace alone gives no certificate of cell origin.

[The full-subcategory laws](../../datra-lean/Executable/Atlas/MapHom.lean)
make `atlasMapHom` and projection of the underlying Hom inverse operations
on the entire syntax. The inclusion fields retain the same object witness
and the same arrow. `materialize_included` identifies the operation and its
owners at the included source. `Hom.Presentation` records the actual raw
callbacks and the stored proof that they preserve arrows. On this input
`raw_object` and `raw_arrow` recover the complete raw cells and arrow,
`pagination_comp` proves composition on the full spine and
`pagination_included` identifies the functor on the owning carrier.
`acceptedImage_included` compares the entire dependent image, including
the chosen inverse. The wrapper contracts identify the calls to
`atlasHomPagination`, `mapAtlasHomElement` and `mapAtlasHomArrow` exactly.
Their underlying evaluator still needs independent contracts.

The full checks pass 82 constraints in `AtlasMap.Internal` and five in
`AtlasMap`. One public client checks the construction, extent, coverage,
owner agreement, included arrow and all five projections. Its positive
baseline and 32 rejections pass in three calls at batch size 16. The two
private storage checks reject unrelated extent data and nonorigin cells.
Run those separately because each checks a changed implementation.
The padded Charter example compares complete occurrences across the
materialization, pagination and data paths, including both endpoints of
the arrow to the origin. It tests the chosen inverse on even and odd data.

[`TotalAtlasMap.Internal`](../src/DatraCore/Atlases/Derived/Cartography/TotalAtlasMap/Internal.hs)
stores one `AtlasMap` and a family of singleton certificates indexed by
that map's genuine final regions. `SingletonDominion` gives equality to
the selected datum only on the accepted carrier. `totalAtlasMapUnderlying`
returns the stored owner. The package carries `AtlasObjectEquality` for the
native indices. Its two owner references must have the same `atlasMapIdentity`,
which retains the complete map. `atMapIndex` preserves `TotalIdentity` across
the index change, including the entire singleton family. `totalMapData`
recovers that package and `withTotalAtlasMap` opens it.
`totalAtlasMapEliminate` relates opening a fresh package to calling the
same observer directly. The selected-datum client uses a guarded
lookup, so it can compare the actual selected value while leaving padded
occurrences outside the singleton operation's domain.
[The executable model](../../datra-lean/Executable/Atlas/TotalMap.lean)
retains this accepted datum in `withTotalAtlasMap_selected` and transports
it through `acceptedCarrierEquiv` in `selectedDatum_preserved`.
`singleton_roundTrip` recovers the complete singleton certificate.
Totality is a property of the stored map. It does not follow from membership
in a federation.

The full module passes 25 constraints. The two interfaces export with 50
of 52 modules reused. The public client proves the package, owner, callback
and selected-datum observations. Both the point-free and applied forms of the
constructor reject unchecked families. The baseline and all 12 rejection cases
pass in two compiler calls. The Lean build and axiom audit cover seven total-map
and ten transversal-map declarations, with only `propext`, `Classical.choice`
and `Quot.sound`.

[`AtlasTransversalMap.Internal`](../src/DatraCore/Atlases/Derived/Cartography/AtlasTransversalMap/Internal.hs)
stores exactly one transversal. The two inclusion fields return the source
witness and that original arrow. Projecting to `AtlasMapHom` or directly
to `AtlasHom` uses the same symbolic Hom. The object and inverse functions
operate on unrestricted records. The left-inverse law needs an owning
source and compatible path, and the order law uses two valid paths.
The pagination, element, page arrow, covered result and dependent image
operations each retain their inherited result. `Category` delegates to
the structural identity and normalized composition.
[The Lean projections](../../datra-lean/Executable/Atlas/MapProjection.lean)
track composition of the complete object insertion and covered action
through identity removal and reassociation. The accepted image carries
the same component inverse through both inclusions.
The full transversal-map check passes 32 constraints, exporting both
interfaces with 79 of 81 modules reused. Local proof expansion is confined
to the constructor and order law. The public client passes its baseline
and all 27 rejection cases. Together the two map clients cover 39 cases
in four cold compiler calls at batch size 27. With current certificates
the same plan reuses both baselines and both batches.

### Charter declaration review

The [owned relabelling operation](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Reindex.hs)
requires equal paginations and the actual source owner. Its result keeps
the target owner, the entire raw relabelling action and the original page
occurrence. [`relabel_occurrence`](../../datra-lean/Executable/Atlas/TransposalElementIndex.lean)
uses the owning element's normalization evidence to establish the last
equation. An arbitrary raw input can still require normalization.
`chartCounitOrderedAction` shares the charted owner across forward
and inverse callbacks. Both callbacks compare the complete occurrence
before identifying their returned element with the native action.
`AtlasTransposal.Element.Reindex` and `Charter.Counit` pass 16 and 438
constraints respectively and export their interfaces. The relabelling
client passes the baseline and all 12 rejections in two compiler calls.
The combined warm run with the two Domanial clients reuses all six results
for 49 rejection cases in 0.215 seconds.

`Charter.Lift.Inverse`, `Charter.Coverage`, `Charter.Coverage.Image` and
`Charter.Coverage.Ordered` pass 11, 113, eight and 11 constraints respectively.
Their four clients and the two indexed constructor clients accept all six
baselines and reject all 48 weakened contracts. The twelve compiler calls
take 654 seconds in total. With the same inputs the driver reuses all twelve
results in 0.205 seconds.

[`chartObjectLeftInverse`](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Preimage.hs)
validates the owning charted source, relabels it to the original owner
and takes the raw value from that same owning element. It checks the
original arrow's left inverse before relabelling the result back to the
complete charted source. The unrestricted inverse still delegates to the
original lookup. `chartOwnedObjectPreimage` relabels its owning counterpart
and preserves the entire optional result under erasure. It calls the original
owning lookup once. The Lean laws `chartedPreimage_raw` and
`mappedTree_ownedPreimage` retain the same choice of inverse, including a miss.
`Charter.Map.Order` passes 160 constraints, `Charter.Map.Preimage` passes
74 and `Charter.Map.Ordered` passes 298. The two public clients accept
both baselines and reject 15 incorrect lookup and ownership claims and
12 incorrect claims about the assembled ordered action in four calls.

[`Charter.Map.Witness`](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Witness.hs)
opens the two actual witnesses and wraps `chartMapWitnessConstruction` at
their indices. `ChartMapWitnessOwners` requires both coverage endpoints to
be present, even for an identity input. It also requires compatible coverage
and transposal paths with the same charted owners. `chartMapAt` preserves
the whole transversal identity. `charterFunctorHom` is `chartMap` with the
same supplied inverse and left-inverse evidence.
The focused `Charter.Map.Witness` root includes `chartMapFor` and
the witness construction. The full modules pass 33 constraints in
`Charter.Map.Construction`, 29 in `Charter.Map.WitnessDomain`, three in
`Charter.Owner.Witness`, 264 in `Charter.Map.WitnessConstruction` and 50
in `Charter.Map.Witness`. The root reuses all 117 interfaces on an
unchanged run. Its public client accepts the baseline and rejects 11
incorrect claims about the owners, construction, supplied inverse and
functor arrow in two calls. The baseline took 240.7 seconds and the batch
209.1 seconds. The 450.1 seconds elapsed included 192.3 seconds of cooling.
An unchanged replay together with the public Atlas facade, owned element
and data transversal clients reused all four baselines and four rejection
batches. It checked 83 cases in 0.3 seconds with no compiler calls.

The unit construction passes 161 constraints in `Charter.Unit.Action`, 73 in
[`Charter.Unit.Ordered`](../src/DatraCore/Atlases/Derived/Cartography/Charter/Unit/Ordered.hs),
76 in `Charter.Unit.Image`, 67 in `Charter.Unit.Coverage` and 18 in
`Charter.Unit.Construction`. The inverse callback uses the same
`chartAtlas owner` as the candidate's ownership proof. The ordered client
checks the baseline and 25 rejections in two calls. Both checks are reusable.
The full lift checks pass 27 constraints in `Charter.Lift`, 172 in
`Charter.Lift.WitnessConstruction` and 41 in `Charter.Lift.Witness`.
`Charter.Functor.Object` passes both constraints. `Charter.Counit` passes
438 constraints and `Charter.Counit.Coverage` passes 98. The checked
`chartCounit` and `chartLower` assemblies pass 27 and 43 constraints.
`AtlasTransversal.Index.Laws` passes eight and `Charter.Image` passes six.

The complete native image of a composite agrees with the two successive
images at the actual intermediate owner. `Charter.Image.Composition`
passes 203 constraints. Forgetting the charted cache recovers the original
action and the image of the materialized arrow. The full checks pass 39
constraints in `Charter.Map.Image.Forget`, 101 in `Charter.Map.Observation`
and 142 in `Charter.Map.Forget`.

The native evaluator and full materialized insertion pass 44 constraints
in `AtlasTransversal.Image.Observation`. The unit preserves the normalized
owning input. Its full Hom and payload checks pass 15 constraints in
`Charter.Unit.Observation` and both output equations pass 30 in
`Charter.Unit.Output`. Forgetting the chart cache preserves the actual
lifted image in `Charter.Lift.Output` (96). The counit returns the
underlying normalized datum in `Charter.Counit.Observation` (73).
`Charter.Lower.Output` verifies the complete lowered image (70).

`chartLowerLiftForImage` recovers the original native output (39).
`chartLiftWitnessAt` retains the chosen owners when opening the lift
(26). The public `chartHomEquivLeftInverse` passes 89 constraints.
In the other direction, `Charter.Image.Equality` uses canonical ranks
to identify full charted images (38). `chartLiftLowerForImage` recovers
the original charted output (122). `chartHomEquivFromAt` identifies
the public lowering at the supplied witnesses (64). The public
`chartHomEquivRightInverse` passes 93 constraints.

Source-side naturality passes 158 constraints for the complete lifted
image and 129 for the witnessed equation. Target-side naturality passes
194 on the lifted image, 40 on the actual map in `chartMapWitnessAt`
and 188 for the witnessed equation. `Charter.Adjunction` checks all four
methods together (69). The functor preserves identity and composition
on complete output data (119 and 216) and through the public witnesses
(74 and 246). The full interface export for the witnessed identity and
composition proofs uses a 64 GB heap cap and compacting GC.

In [Lean](../../datra-lean/Executable/Atlas/CharterTransversal.lean),
`cachedMapForWitness` retains the raw order, inverse and coverage operation.
`chartMapAt_retains` identifies the Hom, the selected witness for each input
and the inverse on every genuine target, including off-image targets.
`cachedMapFor_operations` covers unrestricted raw lookups.
`cachedFunctorHom_owners` proves both stored
endpoints and compatibility on each of the coverage, native transposal and
materialized paths. The full-subcategory interpretation, identity and
composition use this actual `AtlasTransversalMap`.

`cachedFunctorHom_preimage` identifies the materialized target occurrence
and the entire component inverse as a dependent pair. The original
insertion first decodes the underlying target datum. A successful lookup
passes its exact value to the supplied chart decoder at the normalized
source. A failed lookup stays absent. This holds on every charted target
datum, including those outside the forward image.

[The native chart construction](../../datra-lean/Executable/Atlas/CharterNativeMap.lean)
derives the agreement premises of `cachedFunctorHom` from a native path.
`Represents` relates the path to the entire stored transposal, including the
chosen insertion, and keeps its order certificate on trace-valid inputs.
It holds for a covered ordered primitive, identity, normalized composition,
the unit and the counit.
`raw_object` preserves the materialized object operation on arbitrary inputs.
`preserves_arrows` transfers the original padded arrow laws to the actual
charted primitive. `spine` identifies the complete pagination functor,
including arrows whose endpoints lie outside the owning domain.
`forward_matches` proves the relabelling equation on normalized trace-valid
inputs. `native_agrees` identifies the owning action. `map_represents` gives
the charted result its own native path, so it can be composed or charted again.
`observations` retains the selected witness, unrestricted native lookup and
chosen inverse at every owning target. `NativeMap.map_component_preimage`
specializes the component equation to that same native construction.

[`checkCharterMapPreimages`](../test/DatraCoreTests.hs) applies both
`chartMap` and `charterFunctorHom` to two arrows that double every input.
Both recover 4 from 8. On the off-image datum 3, one inverse fails and
the other returns 9. The test checks the charted rank alongside each
recovered value.

[The lift](../../datra-lean/Executable/Atlas/CharterLift.lean) composes
that same chart map with `cachedUnit`. `cachedLiftMap_retains` identifies
the whole covered action with the raw construction and proves equality
of the native forward and inverse functions on unrestricted inputs.
`ChartMapOwners` checks both paths across the charted middle owner and
retains the original source and the charted target.
`NativeMap.lift_observations` identifies the witnessed lift with the semantic
hom correspondence and preserves the raw partial inverse. In
`lift_comp_preimage`, only the endpoints are relabelled. The first inverse
receives exactly the result returned by the second. This holds even when
the target has no owning certificate. In [`testCharter`](../test/DatraCoreTests.hs),
two arrows with identical forward actions differ only in their inverse outside
the domain. One returns the original extent and the other rejects the target.
Composing in the two orders yields the recovered occurrence and a failed lookup.

[`Charter.Adjunction`](../src/DatraCore/Atlases/Derived/Cartography/Charter/Adjunction.hs)
assigns the two inverse and two naturality laws to the four fields of
`CartographyAdjunction`. Each field has a matching higher-rank Haskell
type and LiquidHaskell alias. `cartographyLemma` returns the same record
as `cartographyAdjunction`. [The executable law bundle](../../datra-lean/Executable/Atlas/CharterAdjunction.lean)
applies the witnessed lift, lower and naturality proofs to the complete
dependent input. `NativeMap.lower_lift`, `lift_lower`, `naturality_left` and
`naturality_right` specialize these four fields using the original native
presentations. `lift_represents` identifies the lift with composition through
the unit. The reverse direction builds the presentation of the lower map by
composing with the counit. Neither direction needs a caller to supply a new
forward function or order evidence for the composite. Axiom audits of
16 Charter declarations and 21 native chart declarations find only
`propext`, `Classical.choice` and `Quot.sound`.

[`Charter.Internal`](../src/DatraCore/Atlases/Derived/Cartography/Charter/Internal.hs)
re-exports the data and object types, cell construction and observations,
counit, map, functor, lift, lower, hom maps, laws and bundle projections.
It defines no additional operations. The public
[`Charter`](../src/DatraCore/Atlases/Derived/Cartography/Charter/Charter.hs)
also exposes allocation and coverage operations and keeps `chartedDatumValid`
internal. Both re-export modules pass their interface checks. Through
`Charter` alone, the client applies `charterFunctorHom`, `chartHomEquivTo`
and `chartHomEquivFrom`. It compares their results with `chartMap`,
`chartLift` and composition with the counit. Each operation also has a
case that drops the required owner or inverse evidence. For
`charterFunctorHom`, two independent cases remove the requirement that
the decoder return certified data and the law that it recover covered
inputs. The same client projects all four laws from both
`cartographyAdjunction` and `cartographyLemma`. LiquidHaskell accepts the
baseline and rejects all 42 incorrect claims across two batches of 21.
The witness client covers 11 further claims. All 53 cases and the two
baselines reuse their checked results in 0.3 seconds with zero compiler
calls. With the map client cached, checking the adjunction takes 1,112.7
seconds, including 500.8 seconds of cooling.

`checkCartographyLaws` applies both inverse laws and both naturality laws
from each export. It checks the actual images independently, including
validity, page occurrence, datum and rank. Incrementing zero then doubling
gives two. Reversing the arrows gives one. The Charter and coalition
tests share the `onePageTransversal` fixture.

### Indexed-constructor declaration review

`AtlasTransposal.Objects.Construction` and `OrderedAtlasTransposal.Index` retain
the actual endpoint Atlases in the Lean indices. LiquidHaskell checks 192
and 109 constraints respectively and exports both interfaces.
`AtlasTransposal.Objects.Preimage` passes 51 constraints and
`AtlasTransposal.Objects.Order` passes 21. The constructor adapters use
the supplied owning callbacks and `TransposalAction.Agrees`. Raw validity
alone cannot establish ownership of an arbitrary payload.

| Haskell declarations | Complete-value interpretation |
| --- | --- |
| `ObjectPreimage`, `ObjectLeftInverse`, `ObjectOwnedMap`, `ObjectOwnedPreimage` | The corresponding `TransposalAction` validity, owning erasure and owning-source inverse fields. The raw inverse is unrestricted on invalid targets and retained on every input. |
| `indexAtlasObjectPreimage`, `indexedHomLeftInverse` | `indexedPreimage_retains` and `indexedLeftInverse`, using genuine index equality and retaining the entire optional raw result. |
| `indexAtlasObjectOwnedMap`, `indexAtlasObjectOwnedPreimage` | `indexedConstruction_owningMap`, `indexedConstruction_owningPreimage`, and `indexedConstruction_eq`; no owning occurrence is reconstructed from scalar observations. |
| `indexOwnedPreimage`, `indexedOwnedPreimageRaw`, `indexedPreimagesEqual` | Identity transport of each optional owning value, `Option.map OwnedTransposalElement.raw`, and equality of the complete optional raw value. The Haskell equality witness eliminates the carrier index before transport. |
| `emptyOwnedPreimage`, `singletonOwnedPreimage`, `emptyPreimage`, `singletonPreimage` | `Option.none` and `Option.some` at the retained source Atlas; neither branch filters or replaces a chosen result. |
| `atlasObjectTransposal` | `indexedConstruction_eq` and `indexedConstruction_toTransposal`, followed by `toTransposal_preimage_raw` and `indexedConstruction_interpretation`. The entire Hom and both owning callbacks are retained. |
| Re-exported `mapAtlasObjectHom`, `unindexAtlasObjectElement`, `atlasObjectHomIdentity` | Existing `indexedHomObject_source`, `TransposalElementData.unindexed_retains` / `unindexed_valid`, and `indexedHomObject_identity`; the imported workers are unchanged. |
| `ObjectOrder`, `indexedHomOrder` | `TransposalAction.PreservesOrder` and `indexedHomOrder`, with validity of both original inputs and strict input order. |
| `orderedAtlasObjectTransposal` | `indexedOrderedConstruction_eq`, `indexedOrderedConstruction_toOrderedTransposal`, and `indexedOrderedConstruction_interpretation`, retaining the same native insertion before establishing semantic order. |
| Re-exported ordered/native types, owner/domain/Hom/map/inverse observers | Projections of the retained construction; the full equalities above preserve them without introducing another implementation. |

## Validation without avoidable waiting

- Inspect the affected dependency plan before starting a compiler. Reuse valid
  proof interfaces and choose the smallest downstream roots that cover the edit.
- Use one compiler lane. Run LiquidHaskell in bounded batches of at most four
  uncached modules; its budget-exhausted exit code means unfinished, not failed.
  Continue independent implementation or documentation while a batch runs.
- Do not edit a running check's source closure. Stop that check before changing
  its inputs, or work outside the closure. Cache results only for the exact
  source, toolchain and dependency state actually checked.
- Build the pinned LiquidHaskell release independently of the enclosing Git
  checkout. [`stable-release-version.patch`](../../scripts/liquid-toolchain/stable-release-version.patch) makes `CmdLine.gitInfo` and
  `SimpleVersion.simpleVersion` report release metadata without reading the
  application's Git index. Both rebuilt interfaces must omit enclosing Git
  dependencies. Keep actual checker artifacts in the certificate fingerprint;
  changing the toolchain still requires genuine proof refreshes.
- Use `make prepare-liquid-toolchain` for a standalone focused setup.
  `make -C datra-haskell verify-liquid` prepares the dependencies and
  configures Datra once as part of the full library build. The checker's
  custom `Setup` rejects compiler runtime options. The dependency step
  clears `GHCRTS` and uses the pinned packages' own compiler limits.
  The library build keeps the caller's settings.
- [Compress the LiquidHaskell interface](../../scripts/liquid-toolchain/zlib-interfaces.patch)
  before GHC expands each annotation into a list of bytes. The compressed
  payload includes the complete specification, dependencies and name table.
  Both readers decompress it before decoding. The plugin fingerprints the
  format and its options so GHC rechecks modules when the format changes.
- Finish a module's full proof/interface export before checking downstream public
  clients. The default batch of 16 independent public cases schedules 852
  compiler calls across 4,073 guards. Batches of 48 schedule 762 calls
  and batches of eight schedule 1,074. These are fresh plan counts.
  Each case must produce its own mismatch. A partial batch lists the cases
  missing a mismatch. A solver failure or a diagnostic outside the case spans
  invalidates the entire batch. Use `GUARD_BATCH_SIZE=1` to isolate a failure. Keep the same obligations at every batch size.
- Preview focused public checks with `make verify-proof-guards-plan` using
  the same `GUARD_CLIENTS`, `GUARD_FILTER`, `GUARD_INTERFACES` and
  `GUARD_BATCH_SIZE` as the run. Supply space-separated Haskell module
  names in `GUARD_CLIENTS` to select complete clients. An optional
  `GUARD_FILTER` restricts the descriptions within each selected client.
  Each requested client must contribute at least one case. These selectors
  share cached results when they produce the same ordered checks.
  A filtered plan prints the local `verify-liquid-plan` command. It takes the
  union of the clients' imports and any mutated production modules, then drops
  modules reached through another selected root. The 88 Domanial and Charter
  cases need just `DomanialInclusion` and `Charter`. Check their dependency
  plan before running the clients. The [guard driver](../../scripts/check_proof_guards.py) reuses a valid fixture
  separately from each exact ordered batch. It checks the source, diagnostic
  spans, compiler command and the current transitive module certificates and
  interfaces, including the verification toolchain. A changed batch needs a
  fresh mismatch for every case. Isolated GHC type guards omit plugin startup,
  require the expected diagnostics in the added code and include those diagnostics
  in their cache keys. An incomplete proof closure disables reuse.
  The 18 confederation tree cases take four calls on a cold client cache and
  zero on an unchanged run. The latter takes about 0.2 seconds.
  The 18 component cases and 20 family arrow cases use the same public
  imports and baseline. Select both with a batch size of 38 to check each
  rejection in one additional compiler call.
  The ten `Dominion.Tags` cases took 2.2 seconds for the baseline and 2.5 seconds
  for the batch. An unchanged rerun took 0.18 seconds with zero compiler calls.
  At batch size 27 the two map clients, two ordered-action clients,
  covered application and two native-image clients total 118 rejections.
  An unchanged run reused all seven baselines and seven rejection batches
  in 0.24 seconds with zero compiler calls. Use the filters below to keep
  those batches intact.
  At batch size 24 the four public coalition clients check 70 refinement
  rejections in eight calls including their positive baselines. GHC checks
  the raw-occurrence type error separately. With current interfaces the plan
  reuses all eight LiquidHaskell results and schedules only GHC. Keep the
  private `coalitionElement` reconstruction case separate. It needs the
  actual production module and cannot use a public fixture certificate.
  With the image, stable constructor and coalition clients together, an
  unchanged run of 227 public refinement cases reused 13 baselines and
  13 rejection batches in 0.27 seconds. The separate GHC and private
  reconstruction checks are excluded from that timing.
  With the same verified inputs the four merge clients and three Charter map
  clients reuse all 14 checks for 98 rejection cases in 0.206 seconds. The
  planning roots are `AtlasMerge.Action` and `Charter.Map.Witness`.
  Use `GUARD_FRESH=1` for a fresh focused run. Unfiltered audits, production
  mutations and isolated cases always run the compiler.
- For quick feedback on public clients, use `make typecheck-proof-guards`.
  One GHC invocation compiles the selected public clients' positive baselines
  and refinement cases against the current sources. It skips production
  mutations and intentional GHC type errors. It leaves proof certificates
  untouched. Run `verify-proof-guards` with current interfaces to establish
  the actual refinement rejections. GHC checked both Charter clients and
  their 53 cases in 3.0 seconds, excluding Cabal setup.
- Report the limits of targeted Lean builds and GHC typechecks explicitly.
  Binder checks and source typechecks cannot close proof work.
  Use `--binder` for selected definitions or `--diagnose-module` for every
  definition in one temporary source. Both use `-fno-code` and leave the
  target's proof and interface files untouched. Diagnostics suppress temporary
  annotation reports while still running the LiquidHaskell plugin.
- If a full check reports an unbound `lq_ext$lq_anf$##…` with no source
  location, look up the inner `lq_anf$##` and its numeric identifier in
  that run's `.liquid/<Module>.hs.vim.annot` beside the prepared source.
  Use a fixed-string search. The leading span identifies the expression
  that introduced the temporary. Check the timestamp and source before
  using the span. A different run can assign the same number elsewhere.
  Binder diagnostics omit these reports.
  Add `--cached-interfaces`
  for early feedback from an existing Cabal plan and possibly stale imports.
  This skips Cabal setup and dependency refresh. Full verification holds the
  compiler lock across setup, checker fingerprinting and all module exports.
  A relinked checker can invalidate the dry-run estimate. Re-plan after setup
  if the real check needs dependencies the preview marked reusable.
- Run scoped core-library runtime cases after a coherent construction change,
  including owning composition and original off-domain inverse behavior. Do not
  run parsing, interpreting, CLI or mixed suites for this goal. Do not investigate
  `ModuleRequiresBlock` here.
- Reserve the whole Lean build and broader affected proof closure for integration.
  Repeat a passing check only after a relevant edit, failure or unresolved issue.
  Split independent proof leaves to reduce invalidation where the semantic
  interface supports it; preserve a single authority for each capability.
- Do not rebuild the preprint after every proof leaf. Rebuild when its selected
  semantic source or rendering changes, then inspect the rendered artifact.

Useful commands, run from the repository root:

```bash
python3 scripts/check_alignment.py
# Check the open rows and report aligned, partial and pending counts by source area.
python3 scripts/audit_alignment.py --remaining
# List open modules in effort order with source links, closure conditions and coverage totals.
python3 scripts/audit_alignment.py --remaining markdown
python3 scripts/audit_alignment.py --remaining markdown --module Charter
# List open workers in each family separately from the downstream impact.
python3 scripts/audit_alignment.py --remaining --module DomanialInclusion --module Charter
python3 scripts/audit_alignment.py --remaining --module Folio.Presentation --module Folio.Internal
python3 scripts/audit_alignment.py CoalitionElement coalitionElement rechartCoalition coalitionFromCharted coalitionUnrankAt
python3 scripts/audit_alignment.py normalizedRawPreimage --contracts --affected
python3 scripts/audit_alignment.py dominionAdjunction --module DomanialInclusion.Hom --contracts
CABAL_PROJECT="$PWD/.tools/liquid-toolchain/cabal.project" \
  python3 scripts/check_liquid_modules.py StableAtlasTransversal.Normalization \
  --cached-interfaces --binder nativeRawCallback --binder composedArrowRawPreimage --binder normalizedRawPreimage \
  --build-dir "$PWD/.tools/liquid-toolchain/dist-newstyle"
CABAL_PROJECT="$PWD/.tools/liquid-toolchain/cabal.project" \
  python3 scripts/check_liquid_modules.py DomanialInclusion.Hom \
  --diagnose-module --cached-interfaces --heap-limit 48G --compact --stack-limit 1G --heap-growth 1.5 \
  --build-dir "$PWD/.tools/liquid-toolchain/dist-newstyle"
CABAL_PROJECT="$PWD/.tools/liquid-toolchain/cabal.project" \
  python3 scripts/check_liquid_modules.py MODULE --dry-run \
  --build-dir "$PWD/.tools/liquid-toolchain/dist-newstyle"
CABAL_PROJECT="$PWD/.tools/liquid-toolchain/cabal.project" \
  python3 scripts/check_liquid_modules.py MODULE --compact --stack-limit 1G \
  --max-checks 4 --build-dir "$PWD/.tools/liquid-toolchain/dist-newstyle"
ELAN_HOME="$PWD/.elan" LEAN_NUM_THREADS=1 .elan/bin/lake build TARGET
# After building datra, resolve all names and check the shared axiom set.
python3 scripts/audit_alignment.py --lean shared > /tmp/DatraAuditNames.lean
ELAN_HOME="$PWD/.elan" LEAN_NUM_THREADS=1 .elan/bin/lake env lean /tmp/DatraAuditNames.lean
# To inspect individual proofs, replace shared with individual.
# Append --module RankedDominionAtlas --module ChainedDominionAtlas to focus on the two constructors.
# Check the finite family and native syntax models
ELAN_HOME="$PWD/.elan" LEAN_NUM_THREADS=1 .elan/bin/lake build \
  Executable.StableConfederalData Executable.Atlas.ConfederationResult \
  Executable.Atlas.TransposalObjectIndex Executable.Atlas.DomanialInclusionObservation \
  Executable.Atlas.DominionTraversal \
  Executable.Atlas.TransposalElementOrder Executable.ChainSequence \
  Executable.Atlas.DomanialInclusionData
make verify-proof-guards GUARD_FILTER='^chain public ' GUARD_BATCH_SIZE=24 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make verify-proof-guards GUARD_FILTER='^constant (Dominion preserves|cell (insertion|projection|mapping|hom))' \
  GUARD_BATCH_SIZE=16 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(Dominion owner (observation|accepts)|canonical Dominion allocation|Dominion presentation retains|constant Atlas presentation|Dominion transport |Atlas transport retains the exact normalized)' \
  GUARD_BATCH_SIZE=16 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(Dominion owner storage |Dominion pagination recipe |same-page position requires )' \
  GUARD_BATCH_SIZE=16 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(transposal elements |transposal owner transfer )' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make verify-proof-guards GUARD_FILTER='^Dominion tags ' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(native transposal |native inclusion |identity inclusion |composite inclusion |observedNative |native identity )' \
  GUARD_BATCH_SIZE=21 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(materialized transposal |primitive native/Hom )' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Owning and raw transposal actions
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^indexed transposal element ' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(indexed transposal (object |preimage |order )|indexed owning (map |inverse ))' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^owned transposal action' GUARD_BATCH_SIZE=24 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Coalition constructors, dependent datum and original raw inverse
GHCRTS='-M24G -c -K1G -F1.2' make verify-proof-guards \
  GUARD_FILTER='^(Dominion coalition|one-page coverage|Domanial raw inverse)' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Ranked and chained coalition insertions with their component laws.
make -C datra-haskell verify-liquid-plan MODULES='RankedDominionAtlas.Coalition ChainedDominionAtlas.Coalition'
GHCRTS='-M32G -c -K1G -F1.3' make verify-proof-guards \
  GUARD_CLIENTS='ChainedCoalitionPublicGuard RankedCoalitionPublicGuard' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# The stable constructors and the public observations share every dependency.
make -C datra-haskell verify-liquid-plan MODULES='RankedDominionAtlas ChainedDominionAtlas'
make -C datra-haskell verify-liquid-focused MODULES='RankedDominionAtlas ChainedDominionAtlas' MAX_CHECKS=4
make typecheck-proof-guards GUARD_CLIENTS=DominionTraversalPublicGuard GUARD_BATCH_SIZE=16
# Run the client after the combined plan has no fresh checks.
GHCRTS='-M64G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_CLIENTS=DominionTraversalPublicGuard GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Both indexed and hom clients need the DomanialInclusion facade.
make -C datra-haskell verify-liquid-plan MODULES=DomanialInclusion
# For a nonempty plan, run one batch and resume after each incomplete batch.
make -C datra-haskell verify-liquid-focused MODULES=DomanialInclusion MAX_CHECKS=4
# Two public baselines, 22 indexed constructor cases and 15 hom cases.
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^Domanial (indexed|hom) ' GUARD_BATCH_SIZE=24 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=Pagination
make -C datra-haskell verify-liquid-focused MODULES=Pagination MAX_CHECKS=3
make verify-proof-guards GUARD_CLIENTS=PaginationPublicGuard GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Map observations share 49 dependencies. Check the two facades first.
make -C datra-haskell verify-liquid-plan MODULES=AtlasMap
make verify-proof-guards GUARD_CLIENTS=AtlasMapPublicGuard GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make verify-proof-guards GUARD_CLIENTS=AtlasMap.Internal \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES='TotalAtlasMap AtlasTransversalMap'
make -C datra-haskell verify-liquid-focused MODULES='TotalAtlasMap AtlasTransversalMap' MAX_CHECKS=4
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(total map |transversal map )' GUARD_BATCH_SIZE=27 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Relabelling retains the complete owning occurrence in both directions.
make -C datra-haskell verify-liquid-plan MODULES='AtlasTransposal AtlasTransposal.Element.Reindex'
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(relabel |owning transposal relabel )' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Check both public clients against the current sources before verifying proofs.
make typecheck-proof-guards \
  GUARD_CLIENTS='CharterAdjunctionPublicGuard CharterMapWitnessPublicGuard' GUARD_BATCH_SIZE=21
# Re-plan after each batch. Skip a focused build when the plan has no misses.
make -C datra-haskell verify-liquid-plan MODULES=Charter.Map.Witness
make -C datra-haskell verify-liquid-focused MODULES=Charter.Map.Witness MAX_CHECKS=4
# Four public baselines and 83 rejections with current witness and DataTransversal interfaces.
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_CLIENTS='AtlasFacadePublicGuard AtlasOwnedElementPublicGuard DataTransversalPublicGuard CharterMapWitnessPublicGuard' \
  GUARD_BATCH_SIZE=37 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=Charter.Adjunction
make -C datra-haskell verify-liquid-focused MODULES=Charter.Adjunction MAX_CHECKS=4
make -C datra-haskell verify-liquid-plan MODULES=Charter
make -C datra-haskell verify-liquid-focused MODULES=Charter MAX_CHECKS=4
# Six baselines and 48 rejection cases for the chart and indexed constructors.
make -C datra-haskell verify-liquid-plan \
  MODULES='Charter.Coverage.Ordered Charter.Lift.Inverse OrderedAtlasTransposal.Index'
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(indexed (native|ordered) construction |charted (ordered|image) coverage |[Cc]harter (coverage |lift inverse ))' \
  GUARD_BATCH_SIZE=20 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Both clients need five cold calls. Repeat runs reuse both baselines and all three rejection batches.
GHCRTS='-M64G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_CLIENTS='CharterAdjunctionPublicGuard CharterMapWitnessPublicGuard' GUARD_BATCH_SIZE=21 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Exact primitive image and retained owning component (two compiler calls)
GHCRTS='-M32G -c -K1G -F1.2' make verify-proof-guards \
  GUARD_FILTER='^ordered (primitive data image|native component)' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Public coalition constructors, observations, decoding and transport
make -C datra-haskell verify-liquid-plan MODULES=Coalition.Element
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(coalition (transport |dominion |finite decoding |extensionality |constructor view |normalization |canonicalization |covered conversion |complete image |image owners )|canonical coalition construction |certified coalition elimination |public coalitions? |owned coalition (factory|certified elimination) )' \
  GUARD_BATCH_SIZE=24 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# The private reconstruction check needs the original module.
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^canonical coalition reconstruction ' \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Actual Domanial component restoration
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^Domanial component observation' \
  GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Stable constructor, compatible owners, covered action and raw callback
make -C datra-haskell verify-liquid-plan MODULES=StableAtlasTransversal
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^stable (covered mapping|coverage preservation|construction (requires|retains (its coalition|the supplied|included))|object agreement|raw construction) ' GUARD_BATCH_SIZE=24 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Stable action, raw constructor, inverse associativity and coalizing functor
# 70 cases in ten cold calls. Use verify-proof-guards-plan to preview reuse.
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(stable (normalization|code normalization|raw composition|scoped insertion|transversal (normalization|composition))|normalizing a stable transversal|owned stable transversal composition|composed stable transversal agreement)|^stable (covered mapping|coverage preservation|construction (requires|retains (its coalition|the supplied|included))|object agreement|raw construction) |^inverse associativity |^coalizing ' \
  GUARD_BATCH_SIZE=24 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# One-page ordered constructor (refresh its closure first)
make verify-proof-guards GUARD_FILTER='^dominion ordered construction' \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# The covered application reaches the ordered action. Three baselines and
# 62 rejections take six cold calls. Keep the same batches for cache reuse.
make -C datra-haskell verify-liquid-plan MODULES=AtlasTransversal.Image.Application
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(ordered primitive data image|ordered native component|indexed ordered (action|component|packet|reindexing|native arrow)|covered (primitive )?application)' \
  GUARD_BATCH_SIZE=27 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Raw covered actions and their consumers share a 58-module closure.
make -C datra-haskell verify-liquid-plan MODULES=AtlasTransversal.CoveredAction.Consumer
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^covered (action|consumer) ' GUARD_BATCH_SIZE=27 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Whole transversal path, coverage joins, native execution and included Hom
make -C datra-haskell verify-liquid-plan MODULES=AtlasTransversal
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(transversal (normalization |composition |Hom observation )|normalizing a transversal |owned transversal (composition |operation |elimination |identity )|composed transversal agreement |coverage (normalization |composition ))' \
  GUARD_BATCH_SIZE=27 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Native materialization and target validity share a 74-module closure.
make -C datra-haskell verify-liquid-plan MODULES=AtlasTransversal.Image.Validity
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^native (covered image |image validity )' GUARD_BATCH_SIZE=27 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Complete Domanial images
make verify-proof-guards \
  GUARD_FILTER='^dominion (image coverage|covered coverage|component image)' \
  GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Owning origin, complete indexed object image and actual native stability
make verify-proof-guards \
  GUARD_FILTER='^(stable origin|indexed object image|constant origin)' \
  GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Coalition action and complete image reconstruction (two baselines and two batches)
GHCRTS='-M24G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(owned coalition (image |operation |insertion |mapping )|raw coalition mapping |coalition action |mapped coalition image )' \
  GUARD_BATCH_SIZE=16 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Materialized, symbolic and owning image observations
make -C datra-haskell verify-liquid-plan MODULES='Atlas.Ownership AtlasExtent AtlasTransversal.Image.Symbolic'
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_CLIENTS='PageStructurePublicGuard PageElementsPublicGuard AtlasFacadePublicGuard AtlasOwnedElementPublicGuard' GUARD_BATCH_SIZE=76 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(materialized (image |identity image |output normalization )|symbolic composite image |owning image )' GUARD_BATCH_SIZE=43 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Action image, composition and normalization
make -C datra-haskell verify-liquid-plan MODULES=AtlasTransversal.Image.Normalization
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^((identity|composite|normalized (action|composite)) payload|evaluated (action|composite) image) ' GUARD_BATCH_SIZE=27 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Raw packet evaluation, indexing, chosen coverage and materialization
make -C datra-haskell verify-liquid-plan MODULES='AtlasTransversal.Image AtlasTransversal.Image.Materialized'
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(covered image |transversal image (index |identity )|owning image |image evaluation )' GUARD_BATCH_SIZE=20 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=Charter
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^unit ordered ' GUARD_BATCH_SIZE=25 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=AtlasFederation
make typecheck-proof-guards GUARD_CLIENTS=AtlasFederationPublicGuard GUARD_BATCH_SIZE=32
GHCRTS='-M64G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_CLIENTS=AtlasFederationPublicGuard GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=AtlasHorizontalSum
make typecheck-proof-guards GUARD_CLIENTS=AtlasHorizontalSumPublicGuard GUARD_BATCH_SIZE=24
GHCRTS='-M64G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_CLIENTS=AtlasHorizontalSumPublicGuard GUARD_BATCH_SIZE=24 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=AtlasConfederation
GHCRTS='-M48G -K1G -A32m' make verify-proof-guards \
  GUARD_FILTER='^canonical confederation |^confederation (tree|component|hom|fusion|result) ' \
  GUARD_BATCH_SIZE=39 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^charted (object preimage |ordered construction |map witness )' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=AtlasMerge.Action
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^merge action |^merge data insertion |^public Atlas predicate construction ' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^merge (stored |transitions |preimages |predecessors |page chains |component |cell disjointness |resolution )|^native merge resolution ' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES='AtlasMerge.Component AtlasMerge.Order AtlasMerge.Preimage AtlasMerge.Naturality AtlasMerge.Morphism AtlasMerge.InclusionAction AtlasMerge.Primitive'
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^merge (inclusion|owner|order|inverse|naturality|morphism|allocated|ordered) ' GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES='AtlasSequence'
make verify-proof-guards GUARD_FILTER='^(owned page-element |same-page position )' GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make verify-proof-guards GUARD_FILTER='^owning transposal (indexing|reindex |construction|singleton|elimination)' \
  GUARD_BATCH_SIZE=32 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^ordered transposal (constructor|composition|owning|inverse|proof)' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make verify-proof-guards GUARD_FILTER='^sequence ordered ' GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^sequence order ' GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^sequence allocated ' GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^sequence morphism ' GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^sequence inclusion ' GUARD_BATCH_SIZE=33 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^sequence action ' GUARD_BATCH_SIZE=48 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(sequence selection |sequence member |native sequence resolution |sequence resolution )' \
  GUARD_BATCH_SIZE=50 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(sequence datum |sequence decoding |sequence roundtrips |sequence unranking |sequence insertions )' \
  GUARD_BATCH_SIZE=16 GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=AtlasCoveredPageElement
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^cell dominion ' GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^(covered observation |covered owner domain |covered payload identity |certified covered payload |public coverage transport |certified covered elimination |covered decoding |coverage elimination |coverage decoding |covered-element packaging |covered result )' GUARD_BATCH_SIZE=50 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=Atlas.LiquidInternal
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_CLIENTS=Atlas.LiquidInternal GUARD_BATCH_SIZE=4 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES='DataTransversal StableDataTransversal.Representative'
make -C datra-haskell verify-liquid-focused MODULES='DataTransversal StableDataTransversal.Representative' MAX_CHECKS=2
GHCRTS='-M30G -K1G' make verify-proof-guards \
  GUARD_CLIENTS='DataTransversalPublicGuard KanRepresentativePublicGuard' GUARD_BATCH_SIZE=21 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=StableConfederalData.Presheaf
make -C datra-haskell verify-liquid-focused MODULES=StableConfederalData.Presheaf MAX_CHECKS=4
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=25 \
  GUARD_CLIENTS=ConfederalPresheafPublicGuard \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=StableConfederalData
make -C datra-haskell verify-liquid-focused MODULES=StableConfederalData MAX_CHECKS=4
GHCRTS='-M64G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=32 \
  GUARD_CLIENTS=SingletonRestrictionPublicGuard \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=HorizontalSum
make -C datra-haskell verify-liquid-focused MODULES=HorizontalSum MAX_CHECKS=4
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=16 \
  GUARD_CLIENTS=HorizontalSumPublicGuard \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=StableDataTransversal
make -C datra-haskell verify-liquid-focused MODULES=StableDataTransversal MAX_CHECKS=4
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=78 \
  GUARD_CLIENTS=StableDataTransversalPublicGuard \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=DataTransformationMap
make -C datra-haskell verify-liquid-focused MODULES=DataTransformationMap MAX_CHECKS=4
make verify-proof-guards GUARD_BATCH_SIZE=19 \
  GUARD_CLIENTS='NavigationPublicGuard ExpeditionPublicGuard DataTransformationMapPublicGuard' \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=StableConfederalDataMonoidal
make -C datra-haskell verify-liquid-focused MODULES=StableConfederalDataMonoidal MAX_CHECKS=4
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=48 \
  GUARD_CLIENTS=StableFubiniPublicGuard \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=StableConfederalDataKleisli
make -C datra-haskell verify-liquid-focused MODULES=StableConfederalDataKleisli MAX_CHECKS=4
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=48 \
  GUARD_CLIENTS=StableEffectPublicGuard \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=StableConfederalDataKleisli.Syntax
make -C datra-haskell verify-liquid-focused MODULES=StableConfederalDataKleisli.Syntax MAX_CHECKS=4
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=48 \
  GUARD_CLIENTS='StableEffectPublicGuard StableFubiniPublicGuard StableProgramPublicGuard' \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=AtlasMapFederation
make -C datra-haskell verify-liquid-focused MODULES=AtlasMapFederation MAX_CHECKS=4
GHCRTS='-M64G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=32 \
  GUARD_CLIENTS=AtlasMapFederationPublicGuard \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=DataTransformation
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards \
  GUARD_FILTER='^presheaf hom ' GUARD_BATCH_SIZE=32 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES=Atlas
make -C datra-haskell verify-liquid-focused MODULES=Atlas MAX_CHECKS=4
make verify-proof-guards GUARD_BATCH_SIZE=16 GUARD_CLIENTS=AtlasEvaluationPublicGuard \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES='Atlas Atlas.Materialization.Composition'
GHCRTS='-M48G -c -K1G -F1.5' make verify-proof-guards GUARD_BATCH_SIZE=78 \
  GUARD_CLIENTS='PrimitiveMorphismPublicGuard CompleteActionPublicGuard CompositeActionPublicGuard CompleteImagePublicGuard MaterializationPublicGuard SyntaxIdentityPublicGuard' \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell verify-liquid-plan MODULES='Folio PageElements PageElements.TraceChain PageElements.Ownership'
make verify-proof-guards GUARD_FILTER='^(page public |public page allocation |public normalization retains |final region indexing |public final page lookup )' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make verify-proof-guards GUARD_FILTER='^(page structure |arrow position requires )' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make verify-proof-guards GUARD_FILTER='(^(folio (presentation |public |steps |origins |append )|opaque folio accessors )|^(trace public |padded trace lookup |trace consolidations |trace monotonicity |trace preimages |trace predecessors |native trace chains ))' GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell check-alignment \
  CORE_TEST_PATTERN='$$NF == "atlas" || $$NF == "folio" || $$NF == "pagination" || $$NF == "coalition" || /consolidation/ || /atlas cell membership/ || /atlas merge/ || /atlas sequence/ || /domanial inclusion/ || /ranked dominion/ || /chained dominion/ || /transposal action composition/ || /transposal target witness/ || /charter/ || /horizontal sum survey/ || /atlas federation/ || /navigation and expedition/ || /data transformation map/ || /restricted data transformations/ || /coalition canonicalizes duplicate decoder codes/ || /atlas owned elements/ || /ordered atlas transposal/ || /atlas transversal/ || /stored folio occurrences and cardinality/ || /page elements/ || /page lookup owning folio/ || /owning transposal elements/ || /ordinal/ || /chain sum/ || /atlas confederation/ || /atlas map/ || /forget stable confederal data/ || /stable confederal Kleisli syntax/ || /stable confederal Fubini/'
```

Use `DomanialInclusion.Internal` for work confined to the indexed constructor.
The public root also covers `StableAtlasTransversal` and `DomanialInclusion.Hom`.
If a relevant edit invalidates `DomanialInclusion.LiquidInternal`, use its verified
`--heap-limit 64G --compact --stack-limit 1G --heap-growth 1.5` configuration
with sufficient available memory. Use
`Executable.Atlas.DomanialInclusionHom` as `TARGET` for its production Lean
assembly, or `Executable.Atlas.CharterAdjunction` for the shared image path's
other adjunction consumer. Run the convention regression separately with
`CORE_TEST_PATTERN='/stored folio occurrences and cardinality/ || /page elements/ || /page lookup owning folio/'`.

## Preprint and semantic source

The written definitions are in the literate blocks of
[`Semantics.lean`](../../datra-lean/Semantics.lean). Keep implementation and
interpretation claims within the scope of their actual hypotheses. The semantic model
already supplies `stableConfederalDataSymmetricCategory` for the finite presentation.

[`datra-docs/Makefile`](../../datra-docs/Makefile) selects only `Semantics.lean` for
the preprint appendix. The extractor's `--exact-sources` mode does not expand
imports. `make preprint-full` builds the complete selected source appendix;
`lake build` separately checks all executable alignment models. The appendix must
correspond to the written sections without copying the entire `Executable` tree.
The regenerated six-page preprint and 66-page version with the selected source
appendix have been rendered and inspected. Their Folio, Page Elements and
Atlas definitions state the normalized stored-occurrence and stored-count
conventions. The appendix remains limited to `Semantics.lean`.

## Closure criteria

Completion requires the DatraCore checks below. DatraTopology alignment
adds no inventory rows, proof obligations, fixtures or completion gates
to this goal.

An aligned module has a complete declaration inventory, checked implementation
contracts, an executable Lean counterpart for its actual cases, and an explicit
semantic interpretation with justified premises. All relevant raw observations,
owners, chosen inverse results and dependent payloads must agree. Public clients
must accept the intended contracts and reject materially weakened ones.

No `sorry`, unchecked axiom, LiquidHaskell assumption, omitted law callback or
representation mismatch may be hidden by an aligned status. Runtime tests support
implementation behavior; they do not substitute for these proofs. Update the
manifest and remove a row below only after the full boundary is closed. For final
integration, close the public-worker rows and review the re-exports above, run
`python3 scripts/check_alignment.py --require-complete`, the full Lean build,
the pinned full library LiquidHaskell check, public proof guards and the
cross-language core fixtures. Run the alignment core tests with the applicable
core-only selection. Record which preprint hypotheses each interpretation uses.
An unresolved choice about the written model limits the corresponding final claim.

## Remaining module audit

No module rows remain. `python3 scripts/audit_alignment.py --remaining`
checks the inventory against this section. A reopened module needs a
source link, the work required, an effort estimate and a closure
condition. Order reopened rows by implementation effort across areas.
The [closure criteria](#closure-criteria) also cover integration checks.

## DataTransformations implementation plans

Use the [remaining module audit](#remaining-module-audit) for live status.
Each numbered step below is a focused change that can be checked on its own.
The two chains share the checked confederal presheaf interface.

| Chain | Start here | What it unlocks |
| --- | --- | --- |
| Forgetting | [Singleton restriction](#singleton-restriction) | [Atlas map federation](#atlas-map-federation) uses the checked forgotten action and the Lean arrow construction. |
| Effects | [Monad and horizontal sum](#monad-and-horizontal-sum) | [Kleisli arrows](#kleisli-arrows) use its bind law. [Program syntax](#program-syntax) uses the verified Kleisli operations. |

### Singleton restriction

**StableConfederalData.Internal** · [Haskell](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalData/Internal.hs) · [Lean](../../datra-lean/Executable/StableConfederalData/Forget.lean)

1. Keep the source witness, target witness and transversal together in
   `SingletonArrow` while opening the Atlas indices. Check
   `StableComponentOwners` at construction and at the call to
   `singletonAtlasConfederationHom`. Prove `singletonCompositeOwners`
   on the composition tree, then use the endpoint equalities exported by
   `composeStableAtlasTransversals`. Cover both empty paths, either empty
   path and two concrete paths sharing the middle owner.
2. Check `singletonStep` and `singletonNaturality` on the stored report.
   `Singleton.represented_incompatible` rules out general equality of raw
   reports. Require the reader in `SingletonObservation` to commute with
   every owned step. Derive `singletonIdentity` and `singletonComposition`
   through `singletonLookup` at that reader.
3. Tie `withForgottenStableConfederalDataValue` to the same observed
   action in the `KanObserver`. Prove `forgottenLookup` for both
   `composeAtlasHoms` and `presheafCompose`. Check `forgottenReindex`,
   `forgottenMapReport` and the two represented lookups
   `embeddedAtlasMapLookup` and `embeddedAtlasFederationLookup`.

**Acceptance.** Check the worker and `StableConfederalData` facade.
`SingletonRestrictionPublicGuard` must accept its baseline and reject all
25 mutations. In the focused Core fixtures, distinguish the three raw
lookup counts 0, 1 and 2, preserve both federation tags, and read 41,
42 and 43 through the actual forgotten transformations.

### Atlas map federation

**AtlasMapFederation.Internal** · [Haskell](../src/DatraCore/DataTransformations/DataTransformationMaps/AtlasMapFederation/Internal.hs) · [Lean](../../datra-lean/Executable/AtlasMapFederation.lean)

1. Check that `atlasMapFederationForgottenMap` stores
   `forgetAtlasFederationToDataTransformation` of the retained federation.
   Restrict the callback to `NavigationInto` that action. Check
   `atlasMapFederationAtlasMap` at the very same navigation and require
   `ExpeditionOwner` of its result.
2. Use `fromNative_onto` and `Native.fromNative_reindex` for values and
   actions. Reconstruct each semantic Atlas at its original indices with
   `Atlas.Realization.onto`. Use `Native.cover_navigation` for owners and
   routes, including the data on repeated final pages.
3. Test the full optional result of a supplied decoder via
   `Native.respects_iff`. Use `Native.mono_route` to choose a fresh
   representative only when constructing a witness. Verify
   `Package.interpret` at the selected owner.
4. Use the [two-page test and one-cell example](#singleton-reports-the-day-unit-and-forgotten-federations)
   to distinguish presented navigations from arbitrary raw syntax. Keep
   the callback domain unchanged. A fixed balanced observer cannot
   implement the separating decoder of `Native.send`.

**Acceptance.** Exercise an empty family, distinct occurrences and the
one-cell example. Distinguish symbolic and primitive identities. Check
both kinds of navigation target. Reject a substituted federation, a
different forgotten action, a changed callback result and a different
owner. Verify representative coverage and the observed optional results.
Keep the implication for arbitrary raw callbacks separate from the
equivalence on presented navigations.

### Monad and horizontal sum

**StableConfederalDataMonoidal.Internal** · [Haskell](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataMonoidal/Internal.hs) · [Lean](../../datra-lean/Executable/StableConfederalDataMonoidal.lean)

1. Refine `StableConfederalDataEndofunctor` first. Reuse
   `BetweenConfederalActions` for concrete arrows and symbolic units.
   Give `mapStableConfederalDataArrow` endpoints obtained by applying
   the stored object map. Check `fmap_identity` and `fmap_comp` at each
   input report, including an identity at the intermediate action.
2. Tie `stableConfederalReturn`, `stableConfederalFmap` and
   `stableConfederalJoin` to that endofunctor. Give each law callback
   the arrows, actions and input report needed to state its equation.
   Check `pure_natural`, `join_natural`, both unit laws and associativity.
   For `stableConfederalBind`, derive `bind_evaluate` by applying
   the computation, mapping the continuation from the middle action to
   `mapMonadObject monad target`, then joining at the target.
3. Require `stableConfederalFubini` to take the horizontal sum of the
   two transformed actions into the transform of their horizontal sum.
   On two input reports at their own offices, use `horizontalSumValue`
   for the identity survey. Check naturality with `horizontalSumHom`.
   Check return on this pair and compare joining each input first
   with combining the nested inputs, mapping the original comparison
   and joining at the sum.
4. Check the four [structural equations](../../datra-lean/Executable/StableConfederalDataMonoidal/ReportBasis.lean)
   with two transformations into a common action. Require agreement on
   every generating input after reindexing the right result by the
   corresponding [Atlas arrow](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasHorizontalSum/AtlasHorizontalSum.hs).
   Use `atlasBraiderHom` for the exchanged pair and `atlasAssociatorHom`
   for the right-associated triple. Use `atlasLeftUnitorHom` and
   `atlasRightUnitorHom` with the identity path at the empty family.
   The unit comparison is return at `emptyMap`.
5. Require the lifted transformations to agree after combining the
   computations at the same offices and restricting along the same
   structural arrow. Use `ReportBasis.structural_iff` to recover the
   full equation. Derive `Effect.interchange` from naturality and the
   join diagram.
6. Give the identity effect genuine witnesses for the strengthened
   constructors. Migrate `identityStableConfederalEndofunctor` and
   `identityStableConfederalMonad` together with their callers. Keep the
   proof parameters out of ordinary evaluation.

**Acceptance.** A public client must construct a lawful package and
reject an unconstrained proof, a law for another action, a reversed
composition and a Fubini operation with a wrong endpoint or missing
coherence law. Check both orders on the inputs 11 and 17. Each must
observe `(12, 34)` after incrementing the left and doubling the right.

### Kleisli arrows

**StableConfederalDataKleisli.Internal** · [Haskell](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataKleisli/Internal.hs) · [Lean](../../datra-lean/Executable/StableConfederalDataKleisli.lean)

1. Check the `stableConfederalKleisliHom` and `stableConfederalKleisliArrow`
   round trip. Prove that `mapStableConfederalKleisliHom` evaluates the
   retained arrow at the original family and input. These checks can run
   before the full monad laws are available.
2. For a selected monad, require the first arrow to end at the transformed
   middle action and the second to start at that middle action and end at
   the transformed target. Prove `stableConfederalKleisliReturn` using
   `eval_return` and `composeStableConfederalKleisliHoms` using
   `eval_compose`. Reuse the checked bind equation. Establish
   `stableConfederalKleisliBind m y z f g = composeStableConfederalKleisliHoms m y z g f`.
3. Transport the two identities and associativity through `realize` for
   that same effect. Check them pointwise on Haskell reports using the
   stored naturality and monad laws. The proof must work even when the
   two sides have different syntax trees.

**Acceptance.** Test the public wrapper, return and composition with an
intermediate carrier different from the final one. Reject a substituted
middle action of the same type, an exchanged argument order and a lost
join. Incrementing 29 before doubling must give 60. Reversing the order
must give 59.

### Program syntax

**StableConfederalDataKleisli.Syntax** · [Haskell](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataKleisli/Syntax.hs) · [Lean](../../datra-lean/Executable/StableConfederalDataKleisli/Syntax.lean)

1. Give `ProgramResult` a checked observation of its stored target and
   a builder contract indexed by the supplied package. At each run, check
   that the arrow supplied to `step` ends at the transform of its stored
   target under the chosen monad. Two packages may share a carrier type
   while using different actions.
2. Prove `run_step`, `run_return` and `run_lift`. The lifted arrow runs
   the base transformation followed by the selected unit at the stored
   target. Prove `lift_compose` via naturality and the Kleisli unit laws.
3. In `(>>)`, pass the very same monad to both builders, feed the first
   target into bind and keep the second target in the result. Check
   `target_sequence` and `run_sequence` first. Derive the equations
   for `(>=>)` and `(<=<)`, then prove `return_first`, `return_last`
   and `sequence_assoc` by comparing runs for every lawful package.

**Acceptance.** Use the `stable confederal Kleisli syntax` Core fixture
to compare qualified do notation, both composition operators and both
parenthesizations. Retain 60 through the wrapped intermediate carrier.
The public client must reject mixing two packages with the same carrier,
replacing the intermediate action and reporting the first target as final.

### Verification for each plan

- Start with `verify-liquid-plan` on the public module and reuse current
  interfaces. Limit `verify-liquid-focused` to four stale modules per
  batch. Use small diagnostics for failed laws and the full worker and
  public interface checks for closure.
- For each public client, require a passing baseline and a mismatch at
  every mutated contract. Reuse the client cache on identical inputs.
  Run only the relevant Core fixtures. Exclude parsing and interpreting.
- Build the affected Lean declarations, check their axioms, refresh the
  Haskell declaration inventory and link each obligation in
  `lean-correspondence.json`. Apply the [closure criteria](#closure-criteria)
  and rerun `scripts/check_alignment.py` and
  `scripts/audit_alignment.py --remaining` before recording a closure.
