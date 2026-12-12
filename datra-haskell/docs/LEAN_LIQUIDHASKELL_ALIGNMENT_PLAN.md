# Lean–LiquidHaskell alignment: remaining work

This is the canonical implementation plan. The objective is correspondence between
Datra's actual Haskell operations, checked LiquidHaskell contracts, executable Lean
models and the written mathematics. A matching type, marker or scalar observation
alone does not establish that correspondence.

The machine-readable module status and declaration inventory live in
[`lean-correspondence.json`](../../datra-lean/lean-correspondence.json). The audit
below lists unfinished modules and their closure conditions. Complete coherent
mathematical boundaries before pursuing module counts.

## Audit and immediate priority

**Finish the Domanial public boundary, freeze its shared contracts, then refresh
Charter.** After those adjunctions, prioritize the confederation and quotient
representations before their downstream laws. This closes a small production
consumer of the owning-image interface first and avoids refreshing Charter's
large dependency closure while that interface is changing. Module counts alone
are not a measure of distance to the finished mathematical goal.

The immediate implementation is `coalitionToDominionTransversal` in
`DomanialInclusion.LiquidInternal`, called by the public `coaToDomInc` adapter.
The native assembly has an explicit proposed contract for the canonical
insertion, component inverse and retained owners; its full LiquidHaskell proof
is still outstanding. `Coalition.Element.Witness` passes its full check and
projects validity, the actual origin and the transported datum at a retained
Atlas witness. Integrate these observations into the indexed adapter's contract;
the raw `CoalitionElement` type synonym does not establish canonicality.

`singletonOrderedTransposal` now compares source validity at the retained
`AtlasWitness` index and transports both inputs with the checked owning-index
and order observations. Its full LiquidHaskell proof and exported interface
pass. The positive public client and all 17 one-page/order/construction rejection
cases pass, including whole-arrow and inverse retention. The production Lean
`coalitionOrdered` calls the same constructor.

The raw image conversion states ownership of the original cell as a
separate premise. `rawTransversalImage_ofRaw` and
`transversalImageOfRaw_raw` retain the complete occurrence/datum pair.
`rawTransversalImage_iff` characterizes exactly the representable raw pairs.
`coverTransversalImage_ofRaw` also retains the supplied witness.
`indexedTransversalImage_representable` discharges the ownership premise from
successful native lookup. Raw normalization also models malformed inputs;
its interpretation commutes with certification on the entire dependent pair.
The raw materialized identity and composition lemmas preserve the original
datum and the erased intermediate pair. These proofs compile through both
production Lean adjunction models.
`AtlasTransversal.Image.Payload`, `AtlasTransversal.Image.Evaluation`,
`Atlas.Morphism.Index`, `AtlasTransversal.Image`, `DomanialInsertion.Accepted`,
`AtlasTransversal.Image.Action`, `AtlasTransversal.Image.Normalization` and
`AtlasTransversal.Image.Materialized` pass their full LiquidHaskell checks
and export current interfaces. The downstream `AtlasTransversal.Image.Symbolic`,
`AtlasTransversal.CoveredAction`, `AtlasTransversal.CoveredAction.Consumer` and
`AtlasTransversal.Image.Native` checks also pass. The owning public client passes its baseline
and all 14 rejection cases for the actual folio, accepted datum, exact image,
chosen coverage witness, normalized identity and compatible composition.
The generic raw-interface declaration review remains separate from applying
this evidence to the constructor-controlled origin of `coaToDomInc`.
[Haskell constructor](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Ordered.hs) ·
[Image interpretation](../../datra-lean/Executable/Atlas/Transversal.lean)

### What is verified

The audit covers the working tree on 2026-12-12, including the approved
stored-occurrence and page-count conventions in the regenerated preprint.
The inventory check passes with
1,493 registered correspondences and zero inventoried trust directives.
Of 246 inventoried modules, 133 are marked aligned, 99 partial and 14 pending.
All 14 pending entries need executable models. The 113 module rows at the end cover the
partial and pending entries. The inventory checker verifies names, markers,
declarations and trust directives. Interpretation requires the proofs and
public clients listed here. [Inventory checker](../../scripts/check_alignment.py)

| Boundary | Evidence in the audited working tree |
| --- | --- |
| Indexed transposals | The indexed constructor, ordered constructor and ordered data-image clients passed their positive baselines and respectively 20, 7 and 13 rejection cases. The targeted Lean builds of `CharterAdjunction` and `DomanialInclusion` passed. The constructor equalities below retain the entire action, including successful off-image inverse lookups. |
| Domanial one-page helpers | The object preimage passed its baseline and 13 rejection cases. `AtlasTransposal.Element.Order` and `DomanialInclusion.Order` have full proofs, matching Lean lemmas and 12 passing rejection cases with a baseline. `DomanialInclusion.Ordered` passes its full module check and the expanded public fixture passes all 17 rejection cases, including its five construction cases. |
| Production behavior | The eight Domanial/ranked/chained/action-composition/transversal/stable-transversal tests pass against the current constructor and stable implementation modules, including off-image and uncovered inverse rejection. The nine selected Charter/concat/Domanial cases also passed at their affected boundaries; the transversal coverage case enters through `withIndexedPageElement` and retains its owning cell through identity/composition and coverage elimination. |
| Shared image interfaces | The twelve full module checks named above passed. The owning-image public client passes its positive baseline and 14 rejection cases. Native lookup, complete raw/certified round trips, normalization, coverage-witness retention and raw materialized identity/composition compile through both production Lean adjunction models. Remaining generic declaration interpretations keep the image modules partial. |
| Canonical coalition inputs | `Charter.Data`, `Coalition.Element.Data` and `Coalition.Element.Witness` pass full checks. The public witness client passes its baseline and all nine rejection cases for complete owner agreement, validity, canonical origin and the original transported datum. Its integration into `coaToDomInc` and complete declaration interpretation remain unfinished. |
| Native Domanial dependencies | `DomanialInclusion.Data`, `PageElements.Construction`, `DomanialInclusion.Presentation`, `DomanialInclusion.Component`, `DomanialInclusion.Action` and `DomanialInclusion.Morphism` pass full checks. `AtlasTransversal.Internal`, `AtlasTransversal`, `AtlasMap.Internal`, `AtlasMap`, `Coalition.Action` and `Coalition.Element` also export current checked interfaces. The three stable-transversal implementation modules and both re-export interfaces pass full checks. `Coalition.Internal`, `Coalition` and the native constructor remain to be checked. |
| Stable transversals | `StableAtlasTransversal.Core`, `StableAtlasTransversal.Coalition` and `StableAtlasTransversal.Normalization` pass full checks, as do both re-export interfaces. The normalization, code-order and scoped-insertion public clients pass all three baselines and all 15 rejection cases. Complete declaration interpretation remains open. |
| Stored convention | The `stored folio occurrences and cardinality` and `owned page elements` core tests pass. Identity append preserves the full-spine chain and increases stored length; normalization preserves the original owning cell and distinguishes the two stored occurrences. |
| Adjunctions | `Charter.Map.Witness`, `Charter.Adjunction` and `Charter.Internal` still need their current-source LiquidHaskell proofs and public clients. Domanial Inclusion's public hom laws still project pointwise helper functions. Both adjunctions require checks through the actual public hom maps. |

At a fixed Atlas, `OwnedTransposalElement.elementEquiv` identifies genuine native
and semantic transposal elements. `preimageOwned_mapOwned` recovers the complete
owning source, and `cachedOrderedConstruction_preimage` retains the original
chosen inverse at genuine targets, including off-image successes. The
native/semantic action-agreement premise remains explicit.

The pinned LiquidHaskell 0.9.14.1.1 opaque-reflection warnings on
`mapOrderedAtlasTransposalData` and `orderedAtlasObjectTransposal` have been
reviewed. `Bare.Axiom.strengthenSpecWithMeasure` strengthens the original
assertion, `Constraint.Template.varTemplate'` selects the asserted body check,
and `extender` exports the strengthened type. The public ordered-constructor
and data-image clients above exercised these interfaces.

### Where proof time is spent

These are read-only plans from `check_liquid_modules.py --dry-run` with the
pinned toolchain. Counts include the target. Times sum previous measurements
for known modules and exclude configuration, public clients and unmeasured
modules. Re-plan after changing any input. The driver also compiles modules
that omit `LiquidPlugin.h`, including the unfinished Domanial, merge and
sequence assemblers. Their cached compilation stamps establish GHC interface
availability. Activate LiquidHaskell and add checked assembly contracts before
counting those modules as proved.

| Haskell root | Fresh checks / closure | Previous time for measured checks | Checks without timings |
| --- | ---: | ---: | ---: |
| `DomanialInclusion.Ordered` | 0 / 62 | — | 0 |
| `AtlasTransversal.Image` | 0 / 66 | — | 0 |
| `Coalition.Element.Witness` | 0 / 52 | — | 0 |
| `DomanialInclusion.Morphism` | 0 / 57 | — | 0 |
| `DomanialInclusion.LiquidInternal` | 1 / 104 | — | 1 |
| `DomanialInclusion.Internal` | 4 / 107 | — | 4 |
| `Charter.Internal` | 80 / 166 | 7,368 s | 0 |
| `AtlasMerge.Internal` | 13 / 71 | — | 13 |
| `AtlasSequence` | 11 / 69 | — | 11 |

Charter and Domanial Inclusion currently share **no uncached modules**.
Their combined plan needs 84 distinct checks: 80 Charter-only and 4
Domanial-only. The witness leaf is checked but not yet imported by the public
adapter, so its future integration requires a fresh plan. The combined merge
and sequence closure needs 19 fresh checks out of 77 modules; their separate
counts above overlap and must not be added.

Check `DomanialInclusion.LiquidInternal` directly: all 103 dependencies are
current. Refresh `Coalition.Internal` and `Coalition` when integrating the outer
public adapter. Its
`coalitionOriginForward` retains the original insertion value and supplies the
origin-reachability premise; explicit raw-image equalities connect the owning
object callbacks to the constant action. The helper and its production use in
Lean's `coaToDomInc` pass the targeted build. The public `coalition witness`
fixture passes its nine rejection cases and separate positive baseline. The
complete native proof remains required before the indexed adapter and its
public hom maps. Stable transversals have three implementation modules:
`StableAtlasTransversal.Core` owns construction and native execution,
`StableAtlasTransversal.Coalition` owns scoped coalition insertion, and
`StableAtlasTransversal.Normalization` owns composition and its observations.
`StableAtlasTransversal.Internal` re-exports the same public interface and
supplies its category instance. All three implementation modules pass their full
checks (316, 393 and 493 constraints respectively), and both re-export modules
export current checked interfaces. `withNormalizedStable` explicitly retains its
continuation's result refinement. The normalization algorithm and public
interface retain the same operations. The implementation checks use a
one-second timeout per SMT query; a timeout cannot certify a proof. These are
compilation plans, not counts of closed mathematical obligations. A source edit to
`PageElements.Internal` reaches 96 other unfinished modules through transitive
imports; `Atlas.Internal` reaches 89 and `DatraOrdinal` reaches 105. Review any
necessary foundational contract changes together before starting the 80
Charter-only checks. Retain current certificates when no changed premise calls
for reopening their source. [Proof planner](../../scripts/check_liquid_modules.py)

### Next completion gates

| Priority | Concrete result | Gate before moving on |
| --- | --- | --- |
| 1 | `coalitionToDominionTransversal` and `coaToDomInc` carry checked contracts for the actual one-page source, target origin, canonical coalition insertion and native backward callback. | Reuse the checked component/action/morphism and stable-transversal leaves to certify the native worker directly; refresh the coalition interfaces for the outer adapter. Use the owning-image entry to prove exact coverage, stable origin and complete owner/inverse retention. Integrate `Coalition.Element.Witness`, activate the outer adapter's plugin and check a public constructor client. |
| 2 | The public `domIncCoaHomEquiv*` functions carry checked contracts for the actual hom maps. | Prove both inverses and both naturalities through public clients, retaining the supplied native partial inverse on off-image inputs. Replace the pointwise helper projections with laws about the assembled maps. Check the source changes before refreshing downstream interfaces. |
| 3 | `Charter.Map.Witness`, `Charter.Adjunction` and `Charter.Internal` export the completed public adjunction. | Reuse the shared payload evidence, check the current source in bounded batches, and validate the real public hom maps. Do not equate cached GHC compilation or pointwise helper laws with the assembled adjunction. |
| 4 | Merge, sequence and concat consume the same owning-image contracts; confederations carry matching presentations and selected component endpoints. | Native inclusion lookup retains the selected tag, target trace, datum and chosen inverse. Reject mismatched tag/component and composition endpoints; preserve duplicate Atlas values at distinct tags. Prove horizontal-sum laws only after these constructors enforce their premises. |
| 5 | Presheaf actions are lawful and Kan/Day operations descend to the intended quotients. | Tie laws to the stored actions. Kan elimination respects stable reindexing; Day elimination respects reindexing in both factors. Establish the Kan universal property, the Day tensor and its unit. The Kan/navigation branch does not depend on confederation tensor proofs. |
| 6 | The extra executable monad and Kleisli APIs satisfy their actual laws. | After Day, check natural unit/join, monad and Fubini laws, then category and run/return/sequence equations. This code scope extends beyond the preprint's symmetric monoidal conclusion. |

Close observation rows with the production constructor that consumes them.
The completed goal requires every remaining row, but closing unrelated facade
rows first does not unblock the public adjunctions or repair the quotient APIs.

Within priority 1, keep the remaining proof work at these concrete boundaries:

1. Check `DomanialInclusion.LiquidInternal` directly against its current
   dependency interfaces. Its native assembly contract is still unverified.
   `Coalition.Internal` and `Coalition` belong to the outer adapter's additional
   closure and do not block this worker.
2. Prove coverage for the actual `coalitionMorphismAction` image. Use
   `constantComponentValue`, `normalizedActionPayload` and
   `actionTransversalImageAgrees` to identify the complete normalized pair.
   Then use `coveredMorphismApplication`, `applicationImageAt` and
   `orderedApplicationImageAgrees` to connect that pair to the ordered arrow.
   Eliminate the input with `withAtlasCoveredPageElementOf`, preserving its
   reconstruction and original coverage witness. The existing
   `Charter.Counit.Coverage` proofs show this interface in use.
3. Supply stable-origin preservation and the inverse law for the actual
   `mapCoalitionElement` result. Review the raw backward callback separately
   from the canonical forward domain: the stored inverse must remain usable
   on its entire supplied domain, including successful off-image lookups.
4. Transfer the canonical input and component equations through the retained
   `AtlasWitness` using `Coalition.Element.Witness`, then certify and exercise
   the public `coaToDomInc` adapter. Only then refresh its hom-equivalence laws
   and the downstream Charter closure.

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
   its empty/atom/binary syntax is finite. Haskell accepts a tag family and
   a tree independently. One tag with an empty tree must fail. Two occurrences
   of the same Atlas must remain distinguishable. Certify the occurrence
   bijection and component equality for finite presentations now. To extend
   the claim to infinite presentations, specify evaluation and prove both a
   stabilization bound and the page-chain ordinal bound. For example, the
   tag-ordered sum of chains of types `ωⁿ` for natural `n` reaches the excluded
   bound `ω^ω`. Tag countability alone cannot justify that construction.
   [Semantic presentation](../../datra-lean/Semantics.lean) ·
   [Confederation constructor](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Internal.hs)
4. **Federation separation.** `NoCommonElement X Y` in Lean excludes a pair
   of maps from the singleton dominion. Two disjoint, inhabited singleton
   sets each admit such a map, so they fail that branch of the predicate.
   Interpreting “no common element” as disjoint images would instead require
   a common ambient carrier and comparison maps. Require the page-order
   inequality or the chosen equal-order cell proof for the two selected tags.
   Use the paper's explicit no-pair clause for the current model and settle
   the intended interpretation before publishing a broader characterization.
   The Atlas horizontal sum is defined on confederations and can proceed
   independently of this choice. [Federation predicate](../../datra-lean/Semantics.lean) ·
   [Haskell separation witnesses](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasFederation/Internal.hs)

## Audit across the mathematical layers

The audit compares the literate preprint definitions in `Semantics.lean`, the
executable models, the core manifest, the actual constructor/eliminator bodies,
public exports and the affected production consumers. The 27 unlisted core
files have no local function signatures and act as re-exports. Concat is a
production consumer outside the core manifest and remains in the validation
scope. Parsing and language-interpreter work are outside this alignment goal.

| Mathematical boundary | Current implementation gap | Completion consequence |
| --- | --- | --- |
| Chains below `ω^ω`, finite folios and normalized page elements | Public `DatraOrdinal` arithmetic/enumeration workers and `Consolidation.Internal` category instances still need declaration-level correspondence. Stored count and normalized occurrence semantics are agreed and regression-tested. | Review necessary public contracts before broad recompilation; no further folio convention decision is pending. |
| Atlas functors, dependent data and covered images | The owning path and whole-pair image laws are available. Raw scalar validity does not certify the heterogeneous cell: `Eq PageElementCell` ignores its payload. | Use original owning witnesses in production constructors. Keep generic raw-to-semantic interpretation hypotheses explicit; no fabricated-payload equality may close an ownership obligation. |
| `DomInc ⊣ Coa` and the Cartography adjunction | Lean supplies both semantic adjunctions. Native `coaToDomInc` assembly is not yet checked; `domIncCoaHomEquiv*` still delegate to pointwise helpers. Charter has substantial checked helper work but its current public bundle needs verification. | Close Domanial's real maps first, then Charter's. Semantic arrow equality does not identify all native choices of partial inverse. |
| Confederations and the Atlas tensor | `StableAtlasFamily` requires a tag-to-leaf equivalence and exact component equality. Haskell `atlasConfederation` accepts an independent family and tree; component Hom composition accepts unrelated middle owners. | Repair the representation before proving tensor coherence. The existing semantic result covers finite presentations; arbitrary countable merging is not established. |
| Federations | The semantic `NoCommonElement` is the explicit no-pair-of-singleton-maps predicate. `DifferentPageOrderTypes` and `SeparatedCorrespondingPageElements` carry only numerical hints. | Require evidence about the actual two selected components. Preserve the written predicate unless a separate semantic decision changes it. This branch does not block the confederation tensor. |
| Presheaves, navigations and expeditions | `DataTransversal`, `StableDataTransversal` and `StableConfederalData` store unrefined law callbacks. Navigation's executable inverse needs a proof that its interpreted arrow is mono; representing owners must agree. | Attach equations to the retained actions and exact owners. Navigation and ordinary presheaf work can follow the Atlas boundary without waiting for Day. |
| Stable Kan extension | `StaDaTrav.extendToDaTra` is a genuine left Kan extension. `withLeftKanExtensionValue` accepts any representative handler, with no invariant under stable reindexing. | Provide respectful public elimination and the universal property. Keeping representatives internally is compatible with the mathematics only when their observable use descends to the relation. |
| Day convolution and its unit | Lean constructs `stableConfederalDataSymmetricCategory`. Haskell publicly exports `HorizontalSumValue(..)` and does not enforce either coend relation. | Repair both-factor descent, then prove tensor laws and the natural identification of `emptyMap` with the represented empty-family unit. |
| Commutative monads and Kleisli execution | `CommutativeStableConfederalDataMonad` accepts bare `()` law callbacks; naturality and Fubini coherence are not checked. Bind already evaluates join after fmap. | Strengthen this law package after Day, then prove Kleisli equations. Do not rewrite the evaluation order to compensate for missing laws. |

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
the confederation endpoint and presentation contracts before downstream tensor
proofs, and design the quotient eliminators before their consumer laws. Continue
to use a single compiler lane across both branches.

## Order of implementation

1. **Apply the checked owning-image entry path.** The public client begins at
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
   cell. If the existing owning API supplies these
   premises to an adjunction client, certify that client immediately. Open
   a shared implementation only when a specific premise is missing. The
   generic interpretation for other Atlas constructors can continue separately.
   [Lean ownership lemmas](../../datra-lean/Executable/PageElementOwnership.lean) ·
   [Cell representation](../src/DatraCore/Atlases/Core/PageElements/Structure.hs)

2. **Close Domanial Inclusion, then Charter.** Finish `coaToDomInc` with
   the actual insertion, component preimage, exact covered image and stable
   origin. Connect its public adjunction tuple to the two actual hom maps,
   then use its constructor in the ranked and chained traversals. Resume
   Charter at `Charter.Map.Witness`, `Charter.Adjunction` and `Charter.Internal`.
   Each adjunction needs both hom inverses and both naturalities through
   production clients. For Domanial Inclusion, Lean's reconstructed arrow
   agrees *after semantic interpretation*. A caller can supply different
   partial inverses that agree on the image. At the native level, prove that
   each adapter preserves the particular inverse it receives, including
   off-image successes. [Domanial hom laws](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Internal.hs) ·
   [Charter bundle](../src/DatraCore/Atlases/Derived/Cartography/Charter/Adjunction.hs)

3. **Apply the shared proof to merge, sequence and concat.** Use the existing
   Lean inclusion interpretations. Prove that native lookup returns the
   selected tagged cell and datum under the correct owners, preserves order,
   and retains the raw and owning inverse results. For valid sources, prove the
   inclusion's target lookup succeeds. Binary merge and sequence member
   inclusions send page 0 to page 1. Their API promises an ordered transposal.
   Origin stability applies later to confederation arrows *between the selected
   components*. For concat, check the full trace at the deeper sequence page
   and a successful off-domain inverse through `withConcatOrderedTransposal`.
   This production entry point is outside the core manifest.
   [Binary inclusion](../../datra-lean/Executable/Atlas/Merge/InclusionInterpretation.lean) ·
   [Sequence inclusion](../../datra-lean/Executable/Atlas/Sequence/InclusionInterpretation.lean) ·
   [Concat](../src/DatraTypes/MapOperators/ConcatOperator.hs)

4. **Fix confederation endpoints and presentation evidence together.** Eight
   other unfinished modules transitively import `AtlasConfederation.Internal`.
   Reject a wrong selected component, a mismatched middle in composition
   and a family/tree mismatch. Accept duplicate Atlas values under distinct
   tags. Then certify the Atlas horizontal sum on those components.
   Haskell's `horizontalLemma` returns the merged object, and the isomorphism
   package stores a pair of arrows. Prove functoriality, inverse, naturality
   and coherence for their actual actions. Federation separation can proceed
   on the same owners without blocking the Atlas horizontal sum.
   [Component paths](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Internal.hs) ·
   [Atlas horizontal sum](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasHorizontalSum/Internal.hs)

5. **Prove presheaf laws and the two quotient constructions.** Attach
   identity, composition and Hom naturality to each stored action. The
   navigation, expedition and data transformation map work can proceed once
   the ordinary presheaf and representing owner are checked. Prove that
   the executable navigation inverse implies semantic monicity. The stable
   extension branch needs a public eliminator invariant under stable
   reindexing and the Kan universal property. The Day branch needs the
   confederation tensor, descent in both presheaf variables, and a natural
   identification between `emptyMap` and the Day unit. Today
   `withLeftKanExtensionValue` accepts an arbitrary handler and
   `HorizontalSumValue(..)` exposes its representatives. Test the respective
   public APIs with two representatives related by a nonidentity reindexing.
   In the Kan case, for a stable arrow `h : B → C`, an Atlas arrow
   `g : A → B` and a value `v ∈ F(C)`, the two presentations
   `(h ∘ g, v)` and `(g, F(h)(v))` must have the same observable result
   (using the underlying Atlas arrow of `h`). For Day, apply the corresponding
   check once to the left factor and once to the right factor.
   Atlas map federation brings the federation, navigation and Kan results
   together. [Kan extension](../src/DatraCore/DataTransformations/DataTransformations/StableDataTransversal/StableDataTransversal.hs) ·
   [Day generators](../src/DatraCore/DataTransformations/StableConfederalData/HorizontalSum/HorizontalSum.hs)

6. **Finish the executable monad and Kleisli layer.** The preprint culminates
   in a symmetric monoidal category. The codebase also exposes commutative
   monads and Kleisli syntax. After Day, prove the endofunctor laws, natural
   unit/join, monad laws and Fubini coherence. Then prove category and
   run/return/sequence equations with the same monad and intermediate objects.
   Preserve the existing join-after-fmap evaluation order. Complete remaining
   observations and public facades by dependency group.

Close each of the 80 P-only rows alongside the constructor that consumes its
observations where possible. A pure re-export can share its worker's evidence.

### Public implementations and re-exports

The manifest includes the public `DatraOrdinal` workers and
`Consolidation.Internal` instances as partial. The remaining 27 unlisted
Haskell files under `src/DatraCore` expose re-exports. Review those exports
against their defining modules at final integration.

- The exposed `DatraOrdinal` module defines 12 local functions, including
  exported finite enumeration, comparisons, finite-tail splitting,
  `multiplyOrdinals` and `powerOrdinal`. Connect these inventoried workers
  to ordinal denotation below `ω^ω`. The core
  runtime examples distinguish left/right multiplication and cover finite
  powers. Decide the necessary public-interface changes before a broad proof
  refresh, since 102 unfinished modules import this module transitively.
  [Public ordinal operations](../src/DatraCore/Atlases/Core/DatraOrdinal/DatraOrdinal.hs)
- `Consolidation.Internal` supplies the public `Category` instances for
  consolidation, coconsolidation and transport. Verify their dispatched
  identity and composition equations, including opposite composition order,
  against the checked workers. Review the other 27 files as re-exports against
  their actual defining modules. [Category instances](../src/DatraCore/Atlases/Core/Consolidation/Internal.hs)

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

### Indexed-constructor declaration review

`AtlasTransposal.Objects.Construction` and `OrderedAtlasTransposal.Index` retain
the actual endpoint Atlases in the Lean indices. Their existing full
LiquidHaskell certificates are current. The constructor adapters are interpreted only
under the supplied owning callbacks and `TransposalAction.Agrees`; this review
does not infer arbitrary payload ownership from raw validity.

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
- Finish a module's full proof/interface export before checking downstream public
  clients. Batch related rejection checks, normally eight per invocation, and
  reuse a passing baseline. Never weaken obligations to make a check finish.
- Use GHC typechecks and targeted Lean builds for quick feedback; report their
  limits explicitly. Binder checks and source typechecks cannot close proof work.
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
CABAL_PROJECT="$PWD/.tools/liquid-toolchain/cabal.project" \
  python3 scripts/check_liquid_modules.py MODULE --dry-run \
  --build-dir "$PWD/.tools/liquid-toolchain/dist-newstyle"
CABAL_PROJECT="$PWD/.tools/liquid-toolchain/cabal.project" \
  python3 scripts/check_liquid_modules.py MODULE --compact --stack-limit 1G \
  --max-checks 4 --build-dir "$PWD/.tools/liquid-toolchain/dist-newstyle"
ELAN_HOME="$PWD/.elan" LEAN_NUM_THREADS=1 .elan/bin/lake build TARGET
# Public regression for the completed one-page ordered constructor
make verify-proof-guards GUARD_FILTER='^dominion ordered construction' \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Shared owning-image construction, coverage and materialization client
make verify-proof-guards GUARD_FILTER='^owning image' \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell check-alignment \
  CORE_TEST_PATTERN='/charter/ || /concatenation owning transposal/ || /domanial inclusion/'
```

Use `DomanialInclusion.LiquidInternal` as `MODULE` for the native constructor,
then `Coalition` for the outer adapter's remaining coalition interfaces and
`DomanialInclusion.Internal` for the indexed public adapter after its contracts
are in place. Use
`Executable.Atlas.DomanialInclusion` as `TARGET` for its production Lean
assembly, or `Executable.Atlas.CharterAdjunction` for the shared image path's
other adjunction consumer. Run the convention regression separately with
`CORE_TEST_PATTERN='/stored folio occurrences and cardinality/ || /owned page elements/'`.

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

P means proof/observation coverage; C means construction, contract or dependent
interpretation work; R means an interface admits mathematically invalid data or
representatives. M additionally means an executable model is missing. These are
work categories, not claims that the implementation is defective in every row.

| Module | Work | Closure condition |
| --- | --- | --- |
| [DatraOrdinal](../src/DatraCore/Atlases/Core/DatraOrdinal/DatraOrdinal.hs) | P | Certify the public arithmetic, comparison, finite enumeration and finite-tail workers, including multiplication and finite powers below the chain bound. |
| [Consolidation.Internal](../src/DatraCore/Atlases/Core/Consolidation/Internal.hs) | P | Connect all three public Category instances to checked identity/composition workers, retaining the opposite composition order and transport action. |
| [Atlas.Internal](../src/DatraCore/Atlases/Core/Atlas/Internal.hs) | C | Finish the complete dependent-payload interpretation and propagate owning-cell premises through remaining action/coherence assembly; scalar trace validity alone is insufficient. |
| [Atlas.LiquidInternal](../src/DatraCore/Atlases/Core/Atlas/LiquidInternal.hs) | C | Close its full dependent action and law boundary against the retained owner and accepted carriers; keep this separate from scalar normalization lemmas. |
| [Atlas.Morphism.Internal](../src/DatraCore/Atlases/Core/Atlas/Morphism/Internal.hs) | C | Close the remaining carrier/payload interpretation and generic construction boundary. |
| [Atlas.Morphism.Evaluation.Internal](../src/DatraCore/Atlases/Core/Atlas/Morphism/Evaluation/Internal.hs) | C | Give their results the same ownership, compatibility and action-agreement contracts as the checked materializer/data evaluator. |
| [Atlas.Morphism.LiquidInternal](../src/DatraCore/Atlases/Core/Atlas/Morphism/LiquidInternal.hs) | C | Finish the dependent-payload bridge and any remaining identity/composition assembly contracts over the actual owners. |
| [Chain.Internal](../src/DatraCore/Atlases/Core/Chain/Internal.hs) | P | Close declaration coverage for order/lookup observations and their Chain interpretation. |
| [Chain.Sum](../src/DatraCore/Atlases/Core/Chain/Sum.hs) | P | Close position, lookup and comparison correspondence for the complete exposed sum operation. |
| [Consolidation.Core](../src/DatraCore/Atlases/Core/Consolidation/Core.hs) | P | Close the remaining observation/interpretation coverage, preserving the exact chosen preimage as well as forward action. |
| [DatraOrdinal.Internal](../src/DatraCore/Atlases/Core/DatraOrdinal/Internal.hs) | P | Audit remaining arithmetic/comparison/encoding declarations and their normalization equations, rather than treating existing marker coverage as complete. |
| [DatraOrdinal.Laws](../src/DatraCore/Atlases/Core/DatraOrdinal/Laws.hs) | P | Close coverage of the exported laws and their precise domains. |
| [Dominion.Internal](../src/DatraCore/Atlases/Core/Dominion/Internal.hs) | P | Close constructor/observation correspondence, including off-image decoder behavior. |
| [Folio.Internal](../src/DatraCore/Atlases/Core/Folio/Internal.hs) | P | Close all exposed lookup/transport observations against the exact stored spine. |
| [Folio.Presentation](../src/DatraCore/Atlases/Core/Folio/Presentation.hs) | P | Close constructor/eliminator and interval-transport coverage, including the chosen inverse operations. |
| [PageElements.Internal](../src/DatraCore/Atlases/Core/PageElements/Internal.hs) | C | Complete the raw-interface review and propagate genuine native lookup/origin evidence through remaining Atlas constructors and eliminators. Trace validity and normalization do not certify an arbitrary cell payload. |
| [PageElements.Structure](../src/DatraCore/Atlases/Core/PageElements/Structure.hs) | P | Close their full scalar-operation coverage and payload-retention equations; this does not by itself solve the owning-payload gap in PageElements.Internal. |
| [Pagination.Internal](../src/DatraCore/Atlases/Core/Pagination/Internal.hs) | C | Close the public map/coherence/identity/composition wrappers so their observable contracts retain the same owner and action. |
| [Pagination.LiquidInternal](../src/DatraCore/Atlases/Core/Pagination/LiquidInternal.hs) | C | Finish exact map/normalization/identity/composition result contracts and full correspondence; lack of a local ALIGN marker is not itself a missing algorithm. |
| [AtlasMerge.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Internal.hs) | C | Supply checked membership, object lookup, inverse, owner and order certificates using the existing merge interpretation. |
| [AtlasSequence](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/AtlasSequence.hs) | C | The top-level Atlas and member-inclusion assemblers still use unannotated callbacks. Connect checked folio/data helpers to exact membership, arrow, inverse, order and Atlas-law obligations. |
| [AtlasExtent.Internal](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasExtent/Internal.hs) | P | Close full cell/extent interpretation and observation coverage through the public owner-preserving eliminators. |
| [AtlasTransposal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Internal.hs) | P | Close remaining pagination/arrow observations and complete representation coverage; caller assembly and the shared payload bridge remain separate dependencies. |
| [AtlasTransversal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Internal.hs) | P | Close remaining wrapper/interpretation coverage against the exact retained actions. |
| [OrderedAtlasTransposal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Internal.hs) | P | Close remaining order/pagination/inverse observations and full interpretation coverage. |
| [StableAtlasTransversal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Internal.hs) | P | Close category-instance correspondence and public-client coverage through the checked construction, coalition and normalization modules. |
| [StableAtlasTransversal.Core](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Core.hs) | P | Complete declaration interpretation for certified native construction, owner and action observations, and the complete supplied coalition inverse. |
| [StableAtlasTransversal.Coalition](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Coalition.hs) | P | Complete declaration correspondence and public-client coverage for certified scoped insertion, owner transport, composition and exact forward/inverse observations. |
| [StableAtlasTransversal.Normalization](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Normalization.hs) | P | Complete declaration correspondence and public-client coverage for certified normalization and composition, retaining owners, native actions, accepted paths and original inverse lookups. |
| [AtlasMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/Internal.hs) | P | Close complete public observation/full-subcategory correspondence; derived Atlas-map factories are separate assembly obligations. |
| [AtlasTransversalMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/AtlasTransversalMap/Internal.hs) | P | Close projection/inclusion and full-subcategory coverage using those checked wrappers. |
| [ChainedDominionAtlas](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas.hs) | C | Thread the retained target, coalition insertion and component inverse evidence through the completed stable constructor. |
| [RankedDominionAtlas](../src/DatraCore/Atlases/Derived/Cartography/RankedDominionAtlas.hs) | C | Transfer the checked ranked coalition/component inverse and retained target into its stable assembly contract. |
| [TotalAtlasMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/TotalAtlasMap/Internal.hs) | P | Expose the exact Haskell construction/observation equation, including the selected accepted datum. |
| [Coalition.Internal](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Internal.hs) | P | Close the complete functor/interpretation inventory over canonical, owning coalition values. |
| [Coalition.Element.Internal](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Internal.hs) | P | Close its correspondence to canonical certified elements through Coalition.Element.Data; do not claim arbitrary raw records satisfy the certified laws. |
| [DomanialInclusion.Internal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Internal.hs) | C | Refine coaToDomInc and higher functor/hom-equivalence assembly. Prove all primitive inverse, order, coverage and stability obligations, then both hom maps, their inverse laws and naturalities using retained native origin evidence. |
| [DomanialInclusion.LiquidInternal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/LiquidInternal.hs) | C | Check coalitionToDominionTransversal's actual action, object inverse, exact coverage and stable-origin assembly. Retain both owners and original inverse results; the indexed public adapter and hom laws remain in DomanialInclusion.Internal. |
| [DataTransformation.Internal](../src/DatraCore/DataTransformations/DataTransformations/DataTransformation/Internal.hs) | C | Finish symbolic Hom naturality/category and Yoneda-map wrapper contracts, retaining their actual presheaf actions through identity/composition. |
| [AtlasTransposal.Element.Index](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Index.hs) | P | Review complete declaration correspondence for genuine raw and owning index transport, preserving whole occurrences and owners. |
| [AtlasTransposal.Objects.Index](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Index.hs) | P | Close explicit-carrier map and owning-map correspondence, including whole raw erasure, actual target ownership and the Hom interpretation. |
| [AtlasTransposal.Objects.Preimage](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Preimage.hs) | P | Close whole raw/owning inverse correspondence at explicit indices, including original off-domain results and the owning round trip. |
| [AtlasTransposal.Objects.Order](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Order.hs) | P | Complete owning-carrier interpretation and declaration review, preserving both input validity premises and strict input order. |
| [Atlas.Witness.Projection](../src/DatraCore/Atlases/Core/Atlas/Witness/Projection.hs) | P | Complete declaration/interpretation review of owner projection and genuine index elimination, retaining the entire callback result. |
| [Charter.Map.Witness](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Witness.hs) | C | Complete current-source proof and public-client validation of chartMap, chartMapAt and charterFunctorHom after owning inverse integration. |
| [Charter.Adjunction](../src/DatraCore/Atlases/Derived/Cartography/Charter/Adjunction.hs) | C | Complete current-source validation of both hom inverses and both naturalities through the public CartographyAdjunction bundle. |
| [Charter.Internal](../src/DatraCore/Atlases/Derived/Cartography/Charter/Internal.hs) | C | Complete current-source facade validation and declaration review of its re-exported Charter constructors and adjunction laws. |
| [AtlasMerge.Resolution](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Resolution.hs) | P | Close all resolver correspondence and owning-input coverage needed by inclusion assembly. |
| [AtlasSequence.Resolution](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/Resolution.hs) | P | Close full tag/member/trace observation and interpretation coverage before using it in member inclusions. |
| [PageElements.TraceChain](../src/DatraCore/Atlases/Core/PageElements/TraceChain.hs) | P | Close the complete scalar-trace/lookup interpretation; this is not certification of an arbitrary existential cell payload. |
| [AtlasMerge.Page](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Page.hs) | P | Close the remaining native page/transition correspondence to the merge model. |
| [AtlasMerge.Action](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Action.hs) | P | Close full action/observation coverage; do not reopen this assembly merely because AtlasMerge.Internal inclusions are unfinished. |
| [PageElements](../src/DatraCore/Atlases/Core/PageElements/PageElements.hs) | P | Close public-interface coverage and prove retained observations without exposing private constructors. |
| [Atlas](../src/DatraCore/Atlases/Core/Atlas/Atlas.hs) | P | Close the complete public-observation inventory; core payload and derived assembly obligations remain in their owning modules. |
| [Pagination](../src/DatraCore/Atlases/Core/Pagination/Pagination.hs) | P | Close public constructor/observation coverage after the internal morphism-wrapper contracts are complete. |
| [Chain](../src/DatraCore/Atlases/Core/Chain/Chain.hs) | P | Close public observation coverage against the retained order and lookup operations. |
| [Dominion](../src/DatraCore/Atlases/Core/Dominion/Dominion.hs) | P | Close public lookup/decoder observations, including rejected candidates and off-image results. |
| [AtlasExtent](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasExtent/AtlasExtent.hs) | P | Close facade observations and their relation to the existing cell-Dominion model. |
| [Coalition.Element.Data](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Data.hs) | P | Close the complete canonical-carrier interpretation and public observation inventory. |
| [Coalition.Element.Witness](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Witness.hs) | C | The full module check passes. Connect witness validity, actual-origin equality and exact transported datum to the indexed coaToDomInc input contract and the existing witness-projection/coalition interpretations; add a public client rejecting wrong-owner and noncanonical inputs. |
| [AtlasCoveredPageElement](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasCoveredPageElement/AtlasCoveredPageElement.hs) | P | Close its complete construction/elimination and normalization correspondence. |
| [NaturalEncoding](../src/DatraCore/Atlases/Core/NaturalEncoding.hs) | P | Close the encoding inventory and ordinal integration. |
| [Atlas.Construction](../src/DatraCore/Atlases/Core/Atlas/Construction.hs) | P | Close correspondence for the retained recipe/presentation and its consumers. |
| [PageElements.Construction](../src/DatraCore/Atlases/Core/PageElements/Construction.hs) | P | Close the public allocation/retained-folio correspondence. |
| [DomanialInclusion.Data](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Data.hs) | P | Close all forward/inverse observation coverage without silently filtering the original decoder. |
| [DomanialInclusion.Presentation](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Presentation.hs) | P | Close their allocation/action interpretation and exact retained observations. |
| [AtlasMap](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/AtlasMap.hs) | P | Close public observation coverage using the existing checked owner/coverage interface. |
| [Coalition.Action](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Action.hs) | P | Close full forward-action interpretation and observations over owning input coverage. |
| [ChainedDominionAtlas.Presentation](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Presentation.hs) | P | Close complete presentation/action correspondence. |
| [ChainedDominionAtlas.Owner](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Owner.hs) | P | Close exact constructor/observer correspondence. |
| [ChainedDominionAtlas.Canonical](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Canonical.hs) | P | Close their public observation and interpretation coverage. |
| [ChainedDominionAtlas.Coverage](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Coverage.hs) | P | Close complete coverage-witness and retained-owner correspondence. |
| [ChainedDominionAtlas.Coalition](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas/Coalition.hs) | P | Close full carrier and inverse observations; the outer insertion traversal is a separate C entry. |
| [AtlasTransposal.Element.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Internal.hs) | P | Close its representation correspondence through the checked Element interface; do not require duplicate law workers in the carrier module. |
| [AtlasTransposal.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Action.hs) | P | Complete declaration/interpretation review of owning forward/inverse agreement and composition through the actual intermediate owner; preserve raw lookup behavior. |
| [AtlasTransposal.Objects](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects.hs) | P | Close their complete construction/elimination correspondence under the actual compatibility premises. |
| [AtlasTransposal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/AtlasTransposal.hs) | P | Close full exported-observation coverage without duplicating the private implementation's proofs. |
| [Atlas.Witness.Internal](../src/DatraCore/Atlases/Core/Atlas/Witness/Internal.hs) | P | Close witness observation coverage, including the cross-carrier owner agreement laws already provided. |
| [Atlas.Witness](../src/DatraCore/Atlases/Core/Atlas/Witness.hs) | P | Close the facade inventory and source/target witness observations. |
| [AtlasTransposal.Syntax.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Syntax/Internal.hs) | P | Complete semantic/declaration coverage for owning recursive execution and the inverse law, including symbolic identity and compatible composite owners. |
| [AtlasTransposal.Primitive.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Primitive/Internal.hs) | P | Complete primitive interpretation and public-constructor coverage of actual owners, retained Hom, raw inverse and owning callbacks. |
| [OrderedAtlasTransposal](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/OrderedAtlasTransposal.hs) | P | Close public observations against the internal ordered-action model. |
| [Atlas.Materialization](../src/DatraCore/Atlases/Core/Atlas/Materialization.hs) | P | Close complete facade correspondence under compatibility and source-owner agreement. |
| [Atlas.Materialization.Index](../src/DatraCore/Atlases/Core/Atlas/Materialization/Index.hs) | P | Complete declaration/interpretation review of genuine-index transport, whole-morphism identity and exact raw materialization. |
| [Atlas.Morphism](../src/DatraCore/Atlases/Core/Atlas/Morphism.hs) | P | Close facade observation coverage rather than bypassing it through LiquidInternal. |
| [Atlas.Morphism.Index](../src/DatraCore/Atlases/Core/Atlas/Morphism/Index.hs) | P | Close all index-transport observations needed by dependent image assembly. |
| [OrderedAtlasTransposal.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Action.hs) | P | Close complete forward/inverse/path and primitive-image observation coverage. |
| [AtlasTransversal.Image](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image.hs) | P | Complete observation/interpretation coverage of runtime image operations and exact payload retention. |
| [AtlasTransversal.Image.Payload](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Payload.hs) | P | Close the raw-to-certified dependent-payload interpretation and declaration review for whole image pairs and their chosen coverage witness. |
| [AtlasTransversal.Image.Evaluation](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Evaluation.hs) | P | Close raw-to-certified interpretation and declaration review for the actual evaluated owning insertion and complete image. |
| [AtlasTransversal.Image.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Action.hs) | P | Close raw-to-certified interpretation for identity/composition and their complete normalized payload equations. |
| [AtlasTransversal.Image.Normalization](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Normalization.hs) | P | Close interpretation and declaration coverage of complete payload retention through normalization and composition. |
| [AtlasTransversal.Image.Materialized](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Materialized.hs) | P | Close the raw-to-certified interpretation of complete occurrence/datum pairs through materialized identity and composition under actual owners. |
| [AtlasTransversal.Image.Validity](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Validity.hs) | P | Complete declaration/interpretation review of genuine-index image transport, target trace validity and admitted datum. Coverage remains a separate chosen witness. |
| [AtlasTransversal.Image.Symbolic](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Symbolic.hs) | P | Close the reverse owning-payload interpretation and declaration coverage of complete dependent images through symbolic normalization. |
| [AtlasTransversal.CoveredAction](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/CoveredAction.hs) | P | Close raw-to-certified interpretation and declaration coverage of the retained Hom, both actual owners and the normalized dependent image. |
| [AtlasTransversal.CoveredAction.Consumer](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/CoveredAction/Consumer.hs) | P | Close declaration/interpretation review of whole-morphism transport and arbitrary-result elimination under genuine indices and owner agreement. |
| [AtlasTransversal.Image.Native](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Native.hs) | P | Close the raw-to-certified interpretation and declaration review of the complete native occurrence/datum pair. |
| [AtlasTransversal.Image.Application](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Application.hs) | P | Close declaration/interpretation coverage of the retained indexed action, original source/input and complete evaluated image. |
| [AtlasConfederation.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasConfederation/Internal.hs) | R + M | Tie component arrows to their selected source/target tags and enforce compatible composition. Require a presentation certificate matching the tagged family, corresponding to StableAtlasFamily.presentationIndex/presentationComponent; arbitrary countable merging remains a separate specification obligation. |
| [AtlasFederation.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasFederation/Internal.hs) | R + M | A page/ordinal hint is accepted as separation without a proof about either actual component. Introduce checked separation evidence tied to the two components and the written predicate. |
| [AtlasMapFederation.Internal](../src/DatraCore/DataTransformations/DataTransformationMaps/AtlasMapFederation/Internal.hs) | C + M | Require the exact retained federation/forgotten object and navigation-owner contracts after federation and Kan-extension repairs. |
| [DataTransformationMap.Internal](../src/DatraCore/DataTransformations/DataTransformationMaps/DataTransformationMap/Internal.hs) | C + M | Require the actual navigation owner and underlying presheaf action to agree, then prove the full-subcategory/expedition observations. |
| [Expedition.Internal](../src/DatraCore/DataTransformations/DataTransformationMaps/Expedition/Internal.hs) | C + M | Establish actual representing-owner agreement and retained-observer contracts. |
| [Navigation.Internal](../src/DatraCore/DataTransformations/DataTransformationMaps/Navigation/Internal.hs) | P + M | Build its executable model and prove interpretation into semantic Mono, plus constructor/eliminator observations; do not assume every semantic mono has an executable partial inverse. |
| [DataTransversal.Internal](../src/DatraCore/DataTransformations/DataTransformations/DataTransversal/Internal.hs) | C + M | Add checked law packages tied to the stored actions, and model the presheaf/Hom syntax. An indexed value-family refactor may help but is not established as mandatory by this audit. |
| [StableDataTransversal.Internal](../src/DatraCore/DataTransformations/DataTransformations/StableDataTransversal/Internal.hs) | R + M | Supply quotient-respecting equality/elimination and the extension universal property. |
| [HorizontalSum.Internal](../src/DatraCore/DataTransformations/StableConfederalData/HorizontalSum/Internal.hs) | R + M | Define the relation, respectful operations/elimination and Day interpretation, including the required monoidal structure. |
| [StableConfederalData.Internal](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalData/Internal.hs) | C + M | Add checked packages and exact singleton-family/owner contracts; forgetting also depends on the repaired stable Kan extension. |
| [StableConfederalDataKleisli.Internal](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataKleisli/Internal.hs) | P + M | The wrapper and composition implement join after fmap after the first arrow. Once the monad is lawful, model them and prove category/evaluation equations. |
| [StableConfederalDataKleisli.Syntax](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataKleisli/Syntax.hs) | P + M | ProgramResult retains the target and passes the same supplied monad through composition. Model and prove run/return/sequence equations, retaining intermediate objects; correctness depends on the repaired monad interface. |
| [StableConfederalDataMonoidal.Internal](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataMonoidal/Internal.hs) | R + M | Endofunctor/monad laws are unrefined unit callbacks; unit/join families lack checked naturality in presheaf arrows and Fubini lacks checked coherence. Strengthen the law-bearing API and model the resulting lawful monad; bind's evaluation order itself is standard. |
| [AtlasHorizontalSum.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasHorizontalSum/Internal.hs) | C + M | Certify each selected component's actual endpoints through the repaired confederation API, then prove inverse, naturality and coherence laws. |
