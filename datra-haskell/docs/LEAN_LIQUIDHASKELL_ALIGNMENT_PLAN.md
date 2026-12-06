# Lean/LiquidHaskell alignment plan and audit for `DatraCore`

## Purpose

This is the canonical implementation plan, status and remaining-work audit for
Lean/LiquidHaskell alignment. It specifies the alignment of Lean with the **current executable
representation** in `../src/DatraCore`. The executable model connects that
representation to the preprint's mathematics and guides checked LiquidHaskell
contracts for both primitive operations and their derived construction packages.
Removing trust directives is one completion requirement; it does not establish
the missing representation bridges or assembly contracts.

The governing rule is:

> Haskell defines the executable representation; Lean proves that representation
> correct and relates it to the abstract mathematics in the preprint.

This is deliberately stronger than renaming Lean declarations to resemble the
Haskell API. In particular, the new Lean layer must model Haskell's finite folio
GADT, full-spine page-element traces, normalization idempotent, dependent Atlas
data action, and symbolic `AtlasHom` syntax. The existing Mathlib-based model
should remain as the denotational specification.

There is no expectation that Lean proof terms can be pasted into
LiquidHaskell. Proof transfer means aligning definitions and theorem statements,
proving the result in Lean, and then porting the same structural argument to a
LiquidHaskell-friendly first-order proof function. Lean is the reference model
and regression oracle; LiquidHaskell remains the checker for the Haskell code.

Use the following sections to navigate the implementation and its evidence:

- [Mathematical priorities and work after Charter](#mathematical-priorities-and-work-after-charter)
- [Current implementation priorities](#current-implementation-priorities)
- [Verification waiting-time audit](#verification-waiting-time-audit)
- [Remaining modules and concrete repair findings](#remaining-module-audit)
- [Definition of done](#definition-of-done)

## Remaining work

The [remaining-module audit](#remaining-module-audit) in this document classifies
all 95 partial and 14 pending manifest entries by their actual completion gate.
The manifest also contains 128 aligned modules and 1,487 theorem correspondences.

| Remaining work | Partial | Pending | Total |
| --- | ---: | ---: | ---: |
| Proof/coverage closure candidates | 75 | 3 | 78 |
| Checked-contract or assembly work | 20 | 6 | 26 |
| Identified representation/API repairs | 0 | 5 | 5 |
| **Total** | **95** | **14** | **109** |

All 14 pending entries additionally need dedicated executable Lean models;
related abstract mathematics does not replace that work. These are static
classifications, not completion percentages or a guarantee that the proof
candidates will require no source changes. Several modules share one underlying
obligation. Some small helpers and facades may need only a closure review;
others still need substantial interpretation or observation proofs.

The contract/assembly group includes the outer Charter and Dominion-inclusion
constructions, their chained/ranked callers, merge/sequence inclusions, and
remaining pagination/morphism or presheaf law boundaries. Their existing runtime
algorithms may survive unchanged, but they need checked Haskell refinements,
evidence propagation or assembly helpers. A Lean theorem about a lower helper
does not automatically certify an unannotated caller.

The five representation/API repair entries have concrete missing invariants:

- `AtlasConfederation.Internal`: existential component arrows are not tied to
  the selected source and target tags; component composition accepts unrelated
  endpoints. The tagged family and merge presentation are also independent.
  `Semantics.StableAtlasFamily` repeats the latter independence, so aligning
  those records alone would not connect the presentation to the stated family.
  Resolve that relation in code on both sides, including the countable-family
  versus finite-presentation boundary, without rewriting the prose definition.
- `AtlasFederation.Internal`: separation is supplied as a page/ordinal hint
  without a checked inequality or no-common-element certificate about the
  actual components. Distinct tags alone do not establish separation.
- `StableDataTransversal.Internal`: the Kan-extension representation has no
  enforced coend relation, and its public eliminator accepts arbitrary consumers
  of representatives. Add quotient-respecting operations/elimination and prove
  the extension's universal property, alongside checked presheaf laws.
- `HorizontalSum.Internal`: raw Day generators are publicly exposed without
  the coend relation; `horizontalSum` ignores its input presheaf dictionaries.
  Establish the relation, respectful operations and actual Day/monoidal
  interpretation. Presheaf laws on free representatives are insufficient.
- `StableConfederalDataMonoidal.Internal`: unit-returning callbacks do not
  check the endofunctor/monad laws, unit/join naturality in presheaf arrows, or
  Fubini coherence. Supply the complete checked law interface. The existing
  Kleisli bind order itself is not an identified algorithm defect.

These repairs need stronger interfaces or admissibility conditions, not
necessarily different runtime storage in every case. In addition, the core
owning-payload bridge remains an explicit contract gate: scalar trace validity
cannot stand in for agreement of the cached dependent cell. Prove preservation
through the exposed constructors or strengthen their boundary where needed;
the audit does not establish that proof additions alone suffice everywhere.

The [detailed audit](#remaining-module-audit) gives all 109 entries exactly once, with source links,
completion gates and dependencies. Keep manifest statuses unchanged until their
complete obligations are checked. An ALIGN marker or absence of trust directives
does not establish semantic alignment.

## Mathematical priorities and work after Charter

Charter is central to the cartography and coalition branch: it realizes the
right adjoint in `AtlTravMapInc ⊣ Chr`, and the coalizing functor is
`Coa = Ex ∘ Chr` on stable Atlas transversals. Its universal property connects
covered data to Atlas maps and supplies the foundation for the subsequent
Dominion-inclusion adjunction. The core dependent-carrier interpretation,
confederation category, and Kan/Day universal properties each remain separate
mathematical completion obligations.

Prioritize the remaining obligations by their mathematical dependencies and
completion milestones. The 109 unfinished module entries have different scopes;
closing more entries does not necessarily settle the most central problems.
The ranking below measures mathematical importance. The implementation order
also accounts for work already checked: finish Charter and its bounded
Dominion-inclusion follow-through, then make the owning-payload interpretation
the main sustained focus.

| Mathematical priority | Remaining gap | Mathematical significance |
| --- | --- | --- |
| 1 | Owning payloads and the Atlas interpretation | Connect each executable cell's actual datum to the dependent cell in the semantic Atlas. Matching page, position and trace alone is insufficient. This bridge supports the interpretation of downstream constructions. |
| 2 | Confederations and federation evidence | Tie component arrows to their selected endpoints, require the merge presentation to assemble the stated family, and prove separation about the actual components. These establish the category underlying later presheaf constructions. |
| 3 | Kan extension and Day convolution | Enforce the identifications between representatives, respectful operations and elimination, and the defining universal properties. Presheaf laws on free representatives alone do not identify the intended Kan extension or Day tensor. |
| 4 | Dominion inclusion and coalition | Complete executable alignment with `DomInc ⊣ Coa`, including the natural hom equivalence and inverse laws. This is the next major adjunction to close using Charter and the existing coalition components. |
| 5 | Presheaf, navigation and monad interfaces | Check functoriality, naturality, the interpretation of navigation into monomorphisms, and monad/Fubini laws and coherence against the stored operations. These give the higher-level APIs their categorical meaning. |

The confederation family/presentation gap also occurs in
`Semantics.StableAtlasFamily`. Agreement between Haskell and Lean alone would
therefore leave that specification obligation open. Repair both models against
the unchanged written definition, including the countable-family versus
finite-presentation boundary.

Finish Charter through three explicit proof boundaries:

1. Prove the complete dependent-image equation through symbolic identity
   removal and composition reassociation, retaining the actual source,
   intermediate and target owners and the datum as well as its occurrence.
2. Carry that equation through `CoveredActionData`, its primitive constructor,
   composition and the owned eliminators. Index the retained operation directly
   by its source and target objects; preserve the complete record when genuine
   object equalities refine those indices. Identify
   the normalized covered output with the native image, preserving the chosen
   coverage witness. Use that agreement at `chartMapValue` before reusing the
   witness for the selected dependent morphism image.
3. Close the executable object and morphism maps, lift, functor laws, unit and
   counit, and both directions of the natural hom equivalence with their inverse
   laws and written interpretation. Preserve the complete forward and
   partial-inverse agreements. The outer callers must carry checked contracts
   in addition to the checked lower components.

These boundaries define Charter's completion gate. Closing them does not close
the separate reverse owning-payload interpretation required by the core bridge.
At the second boundary, compare complete occurrence/datum pairs after target
normalization. Structural identity can retain a padded input occurrence while
native evaluation returns its normalized occurrence. Preserve the selected
coverage witness and prove that it covers that exact normalized pair. A proof
about the Hom stored in `CoveredActionData` must also identify its action with
the transversal's actual native action before the outer caller can use it.

`chartMorphism` retains the complete-data agreement callback from
`withAtlasMorphismDataAction` and passes the original complete action to
`Charter.Map.Value.chartMapValue`. That leaf constructs the normalized action
and uses `actionTransversalImageAgrees` to identify its complete component
output, avoiding a second normalization of the supplied image law. Its explicit
premises require the transversal's actual owners and complete materialized-image
agreement. `withAtlasTransversalCoveredImage` supplies the selected covered
output, and `coveredTransversalImageWitness` certifies the exact normalized
occurrence/datum pair passed to `chartCellData`. The leaf's full 65-constraint
Haskell check exports successfully; its public baseline, six rejection checks
and targeted Lean build pass. `Charter.Map.Morphism` equates the original
materialization witness with the witness of the recovered action owner and
discharges those premises.
`chartHom` retains both source and target Atlases and passes them with the
transversal to `Charter.Map.Morphism.chartMorphism`, which derives its
materialized morphism internally. The transversal is the single authority for
the mapped morphism. This focused module depends on `Charter.Map.Action` and
`Charter.Map.Value`, keeping unit, counit and lift assembly outside its proof
closure. `Charter.Owner` checks that equal complete owners preserve canonical
cache validity, the allocated charted owner, every partial-inverse lookup and
the left-inverse law. Its full 32-constraint check exports in 30 seconds. The
mapping assembly retains the exact allocated source/target, object-map witness,
normalized object function and complete component function, including the
transferred inverse. `chartMorphism` derives the actual transversal's
materialization and retains compatible charted owners. `ChartedMorphism` stores
the original source and inverse, normalized action, cached forward callback,
transferred inverse and its laws alongside the exact constructed morphism.
`chartMorphismObjects` observes its complete native object action, including
padded occurrences. `withChartMorphismImage` opens that same retained
construction and exposes the exact evaluated insertion packet, the native
complete-image equation and pointwise agreement with the original inverse.
The consumer's result refinement survives elimination.

`Charter.Map.Image` checks the exact dependent insertion evaluated by
`chartMapAction`, its complete cached forward output and every partial-inverse
lookup at the normalized source. Its full 181-constraint LiquidHaskell check
exports in 107 seconds, reusing 53 dependencies. Its public baseline and twelve
packet, application and inverse rejection checks pass in three compiler calls.
The corresponding Lean image, application and preimage theorems build.
The retained morphism construction and eliminator also build in Lean:
`ChartedMorphism.image_exact` identifies the returned morphism's complete image,
`ChartedMorphism.image_preimage` preserves the original inverse callback, and
`withCachedMorphismImage` retains those facts through elimination.
`cachedMorphism_mapData` preserves the complete native datum after forgetting
the cache, and `cachedMorphism_interpretation` identifies the actual constructed
morphism with the written Charter arrow under both cached-carrier interpretation
isomorphisms. The Haskell assembly passes its full 412-constraint check and
interface export in 95 seconds, reusing all 83 dependencies. Its public baseline
and all fourteen construction/object/image rejection checks pass; the complete
fixture plans three compiler calls. All 26 scoped Atlas/Charter runtime cases
and 48 tooling tests pass; parsing and interpreting tests are excluded.
`Charter.Map.Hom.chartHom` wraps that exact morphism using the shared
`Atlas.Materialization.Index.atlasObjectHom` constructor. The core adapter
preserves the whole morphism across genuine carrier equalities and proves exact
materialization, with a full 28-constraint check and interface export in 14
seconds. Construction remains lazy. `chartHomMaterializes`, `chartHomObjects`
and `chartHomData` expose the exact morphism, native object action and complete
insertion. Their Lean counterparts and `cachedHom_interpretation` build, and the
production Haskell typecheck passes. The full 105-constraint Hom LiquidHaskell
check and interface export pass in 87 seconds, reusing all 84 dependencies.
Its public baseline and all nine construction, owner, object and insertion
rejection checks pass in three compiler calls. All 26 scoped Atlas/Charter runtime
cases pass through the production integration. Propagate these complete
contracts through `chartMap` and `chartLift`, retaining the exact
construction at every boundary. Equality of forward evaluated data alone does
not identify the complete insertion.

The checked foundation and remaining assembly boundaries are:

1. The object inverse and order laws for the actual Hom are checked.
   `Charter.Map.Preimage.chartObjectPreimage` uses explicit carrier
   indices: it relabels the charted target, retains the original native inverse
   lookup, and relabels the exact successful candidate. Its full 57-constraint
   check and interface export pass in 49 seconds. The shared
   `AtlasTransposal.Objects.Preimage` leaf retains every raw lookup, conditional
   owning validity, and the native left inverse; its full 26-constraint check
   exports in 30 seconds. Neither helper filters off-domain results.
   `AtlasTransposal.Element.Index` preserves the complete element in both index
   directions and its witness domain; its full ten-constraint check exports in
   19 seconds. `AtlasTransposal.Objects.Index` preserves both the entire native
   result and the complete occurrence equation, using the shared materialized
   morphism transport. It also owns `atlasObjectTransposalMapValid`, which
   certifies the native output's owning target domain. Its full 62-constraint
   check exports in 32 seconds. The bidirectional owning-element transport and
   `atlasObjectHomIdentity` retain the complete raw/native Hom result.
   The native adapter is opaque-reflected: downstream proofs consume both
   complete equations without unfolding its evaluator; its implementation is
   checked in the lower module.
   `Charter.Map.Objects.chartHomObjectRelabel` identifies the actual `chartHom`
   output with the relabeled native action. The object equality's full
   74-constraint check and interface export pass in 91 seconds at 40 GiB.
   `Charter.Map.Order` re-exports that equality and its operations alongside
   the checked order law. `Charter.Map.Ordered.chartHomObjectLeftInverse`
   transfers the inverse over the same equality at the consuming native
   constructor, using the original `chartObjectPreimage` without filtering any
   lookup. This constructor imports one upper Hom proof branch, and the order
   leaf remains independent of inverse assembly. Its full 232-constraint proof
   and interface export pass in 87.1 seconds at 48 GiB with the strict-serialization
   toolchain, reusing all 96 dependencies. The ordered-construction and relocated
   inverse/order public baselines and all 22 rejection cases pass in four
   compiler calls.
   All 32 lower inverse/index public rejection cases pass in eight compiler
   calls at 24 GiB; their cached interfaces remain reusable.
   Lean's complete owning-element equality, strict-order preservation and
   actual Hom inverse retain the native-syntax agreement premise. Native
   ownership must still be discharged at the outer constructor. Carrier-index
   transport does not close the separate dependent-payload interpretation.
2. Check the ordered and covered map constructors. The order proof transfers
   `orderedAtlasTransposalOwnedOrder` through the checked whole-element and
   relabel equations, retaining both valid-input premises and the strict-order
   premise. `AtlasTransposal.Objects.Order` and `Charter.Map.Order` isolate this
   transfer. The production order callback uses the checked leaf; its full
   160-constraint proof and interface export pass in 90 seconds at 40 GiB,
   with all 90 dependencies reused. All six public rejection cases pass. The production
   GHC typecheck, targeted Lean build and all 26 scoped runtime cases pass,
   including the stored order callback and inverse on normalized padded input.
   The shared native-order leaf passes its full 21-constraint check and export
   in 37 seconds. Its Lean model, public baseline and all six rejection cases
   pass. The opaque native-map boundary
   also passes its seven public whole-value/occurrence/domain/owner checks.
   The upper order proof imports forward validity from `Objects.Index`; neither
   native nor charted inverse assembly belongs in its dependency closure.
   `AtlasTransposal.Objects.Construction` transports the callbacks across
   genuine carrier indices with whole-element and complete `Maybe` identities.
   It retains the owning source and target predicates and every off-domain
   inverse result. Its full 108-constraint check and interface export pass in
   68 seconds at 24 GiB. `OrderedAtlasTransposal.Index` installs the raw order
   certificate on that same native Hom and inverse; its full 91-constraint
   check and export pass in 49 seconds at 24 GiB. The production `chartMap`
   delegates to this shared constructor. The targeted Lean build passes, including
   the retained raw inverse and semantic order under owning-cell agreement.
   Both public baselines and all 25 rejection cases pass in four compiler calls.
   The production GHC typecheck and all 26 scoped Atlas/Charter runtime cases pass,
   including the stored order callback and successful off-domain inverse lookup.
   Discharge the Charter-specific ownership and callback premises at the outer
   checked call. Prove that the selected coverage witness covers the exact
   `chartHom`'s normalized occurrence/datum pair. Export these properties from
   the actual returned `AtlasTransversalMap`.
The executable covered-map model now exports `cachedMapFor_operations`,
`cachedMapFor_agrees`, `cachedMapFor_identity` and `cachedMapFor_composition`.
These retain the actual constructed Hom and both complete native operations,
including every off-domain inverse lookup. Identity and composition concern
the interpreted Hom; agreement of raw execution with that Hom retains the
explicit owning-action premise. `cachedMapForSemantics` packages that same
construction in the full subcategory of Atlas maps; its interpretation,
identity and composition theorems retain the native agreement premise.
The CharterTransversal and dependent CharterLift Lean targets build in 2.8 and
2.9 seconds. The public Haskell identity and composition laws are aligned on
complete returned-map outputs. The checked lift/lower inverse and naturality
contracts are described below; the affected proof closure is being refreshed.

3. Close the public witness observation for `chartLift` over its checked raw
   map/unit composite. Retain both component arrows and their actual owners.
   `chartHomEquivToForgets` carries the raw lift projection to the actual public
   forward hom map through `chartLiftWitnessAt` and whole-arrow identity
   agreement. Both observation leaves pass full proof/export. The public
   left-inverse replacement also passes full proof/export, retaining both actual
   public constructor results and transporting the complete counit composition
   through genuine endpoint equalities. Their public positive baselines and
   rejection checks pass. The witnessed right-inverse implementation and its
   lowering/index support pass the combined source check and dedicated Lean
   builds. All three pass full proof/export, external-client checks and
   declaration review; these leaves are aligned. The witnessed
   source/target naturality statements in `CharterHomWitnessNaturality` retain
   both actual lifts and the actual mapped target arrow and build in 3.1 seconds.
   Both Haskell public naturality wrappers pass source checking, their Lean
   builds and full proofs/interface exports. The source-naturality client
   baseline and all seven rejection cases pass; the target-naturality baseline
   and all nine rejection cases pass. Both leaves complete declaration review.
4. `Charter.Adjunction` packages both inverse laws and both naturality laws in
   `CartographyAdjunction`. Its four refined methods state equations about the
   actual public constructions, retaining their complete outputs and original
   ownership and callback premises. Source checking, the Lean model and full
   proof/interface export pass. The public `Charter` client accepts all four
   methods and rejects all thirty invalid claims: its baseline takes 144.9
   seconds and the two rejection batches take 143.8 and 141.9 seconds. Together
   with the naturality clients, all 46 rejection cases pass in seven compiler
   calls. `Charter.Internal` and `Charter` export these checked laws and bundle.
   The completed declaration reviews cover `Charter.Data`, `Charter.Allocation`,
   `Charter.Counit`, `Charter.Map.Witness`, `Charter.Adjunction` and
   `Charter.Internal`. The data model explicitly checks raw trace validity,
   admission and both cache predicates; the witnessed-map interpretation names
   the actual returned map. The Lean statements, production source and all 26
   scoped Atlas/Charter runtime cases pass. Refresh the affected full proof
   closure before closing Charter. Functor and hom-equivalence correspondences
   refer to the actual witnessed laws and complete semantic arrows.

Charter's implementation and declaration reviews are complete. Its source
checks, focused Lean models, all 26 scoped Atlas/Charter runtime cases and all
46 adjunction/naturality rejection cases pass for the assembled interface.
The current-source Haskell proof closure also includes the strengthened native
one-page ownership contract. Its current plan reuses 44 of 164 modules and
refreshes 120; previous timings total 9,073.9 seconds of compiler work, excluding
configuration and diagnostics. This is not a completion-time promise.

Refresh the core dependencies needed for the next implementation step before
resuming the broad Charter closure. Coalesce shared ownership and constructor
changes before checking dependent Charter modules again. Use one compiler lane,
bounded batches and remembered per-module resource limits, and continue
independent implementation between checks. The singleton helper, native index,
public page-elements interface and owning package have focused full proofs.
The strengthened invariant is refreshed through the Atlas materialization,
morphism data and public Atlas interfaces, `Atlas.Ownership`, and
`AtlasTransposal.Element`. `Atlas.Construction` is the next uncached module
in the Charter closure. Finish the accepted-source/action interface changes
before repeating the expensive downstream Charter checks.

Of the 72 Charter inventory entries, 69 are aligned. `Charter.Map.Witness`,
`Charter.Adjunction` and `Charter.Internal` await their downstream proof refresh.
Their implementation and declaration reviews are complete; close these entries
only after the affected public `Charter` proof closure passes on the current
source. The owning-payload interpretation remains a separate completion gate.

For these outer laws, reuse the aligned `chartMapForForgets` equation and
canonical complete-image injectivity. The unit and counit output observations
are aligned. Prove lower-after-lift in three steps: forgetting
the actual lift output recovers the original normalized arrow output; lowering
an actual charted arrow projects that arrow's complete cached output through the
counit; composing those equations recovers the original complete output.
The shared `Charter.Image.Composition` leaf owns the native-image composition
proof consumed by the functor, lift-output and lowering-output laws. Its full
check, functor caller refresh and public-client checks pass.
`chartLiftForForgets` is aligned, including full export and all public-client
checks. `chartLowerForgets` uses the checked counit output and normalized-image
equations; its source, Lean model, full Haskell proof/export and five public
rejection cases pass. `chartLowerLiftForImage` composes the two equations into
lower-after-lift; its source, matching Lean proof, full Haskell proof/export and
seven public rejection cases pass.
`chartLiftLowerForImage` uses canonical complete-image injectivity for the other
inverse direction; its source, matching Lean proof and full Haskell proof/export
pass, as do its seven public rejection cases. All three public baselines pass;
the 19 rejection cases complete in six compiler calls. Declaration review closes
these three leaves as aligned, including both typed retained-result helpers. The raw source- and
target-naturality leaves use complete-image composition, projection and cache
injectivity. Their combined source check passes in 2.5 seconds and both Lean
models build in 2.7 seconds each. Both full Haskell checks and interface exports
pass: 158 constraints in 202.8 seconds for source naturality and 194 constraints
in 225.8 seconds for target naturality, reusing all 126 dependencies. Their public clients and all four witnessed wrappers pass. Keep occurrence equality and genuine
dependent indices explicit. These categorical equalities concern normalized
owning outputs; they do not identify unrelated raw partial-inverse callbacks.

The `CharterLift` model also checks six construction-level laws:
`cachedUnit_homEquiv` identifies the actual
unit as the image of identity; `cachedLiftForSemantics_identity` identifies the
returned identity lift with that unit; `cachedLiftForSemantics_factor` retains
the actual unit and covered-map composite; `cachedLower_unit` proves the first
triangle; and `cachedLiftForSemantics_counit` with `cachedUnit_mapCounit` gives
the other triangle through the returned map of the counit. These equations
concern the full semantic arrows. The separate raw-operation equations retain
every partial-inverse lookup, including off-domain behavior. The focused
`Executable.Atlas.CharterLift` build passes in 3.1 seconds, and
`Executable.Atlas.TransversalIndex` builds in 2.7 seconds. The current production
source also compiles through the runtime library build; all 26 scoped
Atlas/Charter runtime cases pass with the whole-arrow index transport.

The eleven public map/lift, functor, hom-equivalence and naturality
correspondences name the cached construction theorems in `CharterTransversal`
and `CharterLift`. `cachedLiftFor_subcategory` supplies the explicit
full-subcategory inclusion equation for the returned lift;
`cachedLiftForSemantics_lower` composes that lift with the actual cached counit
and recovers the complete original semantic transversal. Both statements and
the updated correspondence targets compile: the selected rebuild checks
`Charter`, `CharterMap`, `CharterTransversal` and `CharterLift` in 7.4, 3.8, 2.8
and 2.0 seconds respectively. The public construction contracts, clients and
declaration reviews are complete. `Charter.Map.Witness`, `Charter.Adjunction`
and `Charter.Internal` remain partial until the affected current-source proof
closure passes; the model equations alone do not discharge that boundary.


The implementation sequence is **finish Charter → Dominion inclusion and
coalition → owning-payload/Atlas interpretation → confederations and federations
→ presheaves, Kan extension and Day convolution → dependent higher-level
constructions**. This sequence accounts for the components already checked as
well as mathematical priority. Keep the immediate Dominion-inclusion work scoped
to assembly over Charter's checked components. If it exposes a missing
foundational invariant, close that part of the core bridge first, then return
to the adjunction. The full dependent-carrier interpretation is the next
sustained focus after that bounded follow-through.

1. **Complete Dominion inclusion and coalition.** Finish `coaToDomInc`, both
   hom maps, their inverse and naturality laws, and the chained/ranked callers
   using the checked lower components. Retain the actual owners, canonical
   coalition carrier and explicit component inverses. The completion milestone
   is a checked executable interpretation of `DomInc ⊣ Coa` together with its
   construction callers. If a shared payload obligation blocks this assembly,
   resolve that dependency before continuing.
   Start with the actual `coaToDomInc` assembly: retain the selected target
   origin and the complete `coalitionMorphismAction`, then check its object
   inverse, order, coverage and stable-coalition inverse callbacks.
   `atlasTransposalFromAction` requires recovery of the entire original source
   element. The one-page uniqueness proof must therefore cover that complete
   normalized source; `constantObjectPreimageAt` only establishes a successful
   coordinate match and does not supply this equality. Its raw inverse must
   retain successful lookups even outside the target domain. Keep the supplied
   data-component inverse and the coalition insertion's inverse distinct and
   preserve both lookup functions. Carry the resulting constructed arrow
   through genuine nominal owner equalities before proving the public hom laws.
   Lean's `DominionAtlas.element_unique` now proves one-page uniqueness for
   the actual retained allocation. `DominionAtlas.rawElement_unique` and
   `constantObjectPreimage_leftInverse` recover the entire raw source from
   scalar validity plus explicit payload agreement, preserving every matching
   off-domain inverse lookup. They build with the dependent Dominion-inclusion
   target. `Atlas.ElementOwnership.toElement` carries that exact raw record
   into the normalized owning carrier; both conversion round trips and the
   `owning_iff_valid_payload` characterization are checked. Carry this payload
   evidence through the transposal construction and elimination boundaries
   before using it in `coaToDomInc`. The checked `Atlas.Ownership` interface
   already retains the actual domain and original dependent cell through
   Atlas normalization. `constantObjectPreimage_not_rawLeftInverse` proves that
   the constant inverse fails for some scalar-valid raw source of the retained
   Dominion allocation. The accepted-source and inverse-law interfaces must
   carry owning evidence; wrapping an origin and then discarding its evidence
   does not discharge the current universal raw-source contract.
   `ownedPageElementSingleton` now exposes complete one-page normalization
   to the retained domain's origin. The native index constructor establishes
   this equality before hiding the selected carrier; the private package
   retains it and normalization preserves it by idempotence. That checked
   evidence is retained by `OwnedTransposalElement`, whose constructor
   normalizes the actual native source and whose eliminator returns the same
   owner, domain and complete source. Its one-page law equates that source with
   the retained domain's origin. `constantObjectPreimageOwnedLeftInverse`
   consumes this evidence and recovers the whole source for every matching raw
   target, including off-domain targets.
   Replace the scalar accepted-source premise in `TransposalAction` and
   `atlasTransposalFromAction` with this owning evidence. Retain the raw forward
   and preimage functions, and require ownership-preserving observations of
   both functions on owning inputs. Composition must carry the first action's
   actual owning result into the second inverse law. Propagate that contract
   through native syntax, genuine index transports and the ordered/Charter
   callers, then install the checked one-page inverse in `coaToDomInc`.
   Scalar membership alone still cannot prove the source law.
   Its full retained-allocation hom construction and
   interpretation remain open; the owning-carrier model alone does not prove
   a law about every raw cached source.
2. **Close the core representation bridge.** Audit exposed cell construction
   and elimination, then finish the Atlas, pagination and morphism boundaries.
   Prove preservation of exact payload and owner agreement, strengthening a
   boundary where its current premises are insufficient. Retain the observable
   forward and partial-inverse behavior. The completion milestone is the full
   dependent-carrier interpretation and checked action/coherence contracts at
   these boundaries, rather than scalar validity alone.
3. **Establish the confederation foundation.** Finish merge/sequence inclusions,
   repair component endpoints and the family/presentation relationship, then
   certify federation separation and base Atlas horizontal-sum coherence.
   Settle the countable-family representation obligation before building
   dependent confederal abstractions. The completion milestone is a faithful
   executable category of confederations, checked federation evidence, and
   horizontal-sum associator, braider and unitors with their required laws.
4. **Complete the presheaf packages, then Kan extension and Day convolution.**
   Give data-transversal and stable-confederal actions and Hom packages checked
   laws and dedicated executable Lean models. Make the representation relations
   and allowed eliminators explicit. Prove the Kan extension's universal
   property, then the Day tensor interpretation and monoidal coherence. Reuse
   relation/elimination machinery where the mathematics supports it; hiding
   constructors alone does not discharge either universal property. The
   completion milestone includes the actual stored presheaf actions and
   quotient-respecting public operations.
5. **Finish the dependent higher-level constructions.** Navigation, expedition
   and Data Transformation Maps can proceed against the checked presheaf core,
   retaining actual representing owners and actions. Prove the executable
   navigation's interpretation into a semantic monomorphism without assuming
   every semantic mono has a computable partial inverse. Complete forgetting
   and federation maps after their federation/Kan dependencies. Check monad
   laws, unit/join naturality and Fubini coherence/commutativity before closing
   Kleisli category and evaluation laws. Close remaining declaration inventories
   in the corresponding dependency groups.

Each milestone requires a named executable Lean interpretation, checked Haskell
public contracts, and focused positive/rejection checks where misuse must be
excluded. Keep manifest statuses unchanged until the full obligations are met.
Use small cohesive proof modules, dependency-cache previews and focused binder
checks during development. Run the full selected public-module checks at a
completed boundary and refresh only its required stale dependencies. Select
Lean targets from their actual import closures: `Executable.Atlas.Transversal`
does not build the separate `Executable.Atlas.CompleteAction` model. Check each
changed model directly when it is outside the selected closure. Keep at
most one compiler process active; continue independent source, model or
documentation work while it runs. Do not let waiting for tests serialize work
that does not depend on their result. Before launching a longer check, identify
the next independent task and keep edits to the checked boundary stable until
its result is recorded. Split proof modules along reusable mathematical
interfaces when that reduces dependency invalidation; retain the complete
construction check at each milestone. Add the module registration and ALIGN
markers before the full interface export so subsequent inventory work does not
invalidate an otherwise unchanged proof closure. Reserve broad validation and the preprint
build for completion, and keep runtime tests within the core-library scope.

## Current state

### Lean

`datra.lean` imports the formalization from `datra-lean`. The written preprint
sections and their mathematical definitions live in `datra-lean/Semantics.lean`,
under `Datra.Semantics`. This denotational layer is mostly extensional:

- `Dominion` stores a carrier and an embedding into `Nat`.
- `Chain` stores a linearly and well-founded ordered carrier with order type
  below `omega0 ^ omega0`.
- `Folio` stores a positive finite diagram `Fin length -> CoCon` and obtains the
  infinite spine by padding with the final page.
- `Folio.El` is Mathlib's category of elements of the page diagram.
- `Pag` wraps a folio; pagination morphisms are arbitrary functors between the
  stored element categories.
- `Atl` stores a pagination, a functor `Pa.El -> DomIns`, and pagewise
  disjointness.
- `AtlHom` stores a page functor and a natural transformation.
- `TallAtlas` and `Atl.coherence` expose the padded-spine presentation and prove
  that its coherence map is idempotent and not generally the raw identity.
- `DaTra` is then the ordinary Mathlib presheaf category `Atl^op -> Type`.

The `datra-lean/Executable` modules model the executable representations and
prove their interpretations into this denotational layer. Executable Dominion is
universe-polymorphic, accommodating dependent carriers that retain their page
presentation. Its conversion to the written Dominion applies to small carriers;
coalition's canonical carrier is equivalent to its small covered-data carrier.
Derived construction bridges still need work; the correspondence manifest records their coverage
separately. Presheaf and Yoneda packages have checked construction and elimination
laws in both languages, with no LiquidHaskell trust directives. The executable coalition-to-inclusion
arrow and inclusion action on insertions have interpretation theorems, including
identity and composition in the stable-transversal category. The one-page
interpretation lifts to a stable-transversal isomorphism. It transports the
written Dominion-inclusion hom equivalence, and both executable hom maps have
full interpretation and inverse laws. The forward naturality laws also preserve
the stored partial inverses. Haskell assembly certificates still need checking.
The public Atlas interface exposes the exact normalized insertion from its
retained presentation. The Dominion-inclusion owner uses this equation to prove
that transport has the constant identity forward map and decoder on every valid
owning arrow. Lean proves equality of the entire insertion after the carrier
identification, including inverse lookups. These source-action equations combine
with coalition transport laws: evaluation at an arrow's target agrees with the owning Atlas action on evaluation at its
source, and normalizing the target preserves the transported datum. Checked
public wrappers retain both laws for callers, including their owning validity
and reachability premises.
The exposed `DomanialInclusion.Action` interface owns the constant object-map
symbol and callback. The callback retains every target field, the complete untyped occurrence, and its owning
trace validity. Its checked page-arrow certificate sends every source pair,
including raw source occurrences, to the same normalized target identity.
Both callbacks are used by the inclusion assembler, and Lean's constructor uses
the corresponding constant object and identity-arrow operations. Public-client
checks require the valid target, preserve its fields, and prevent switching its
owner or contradicting the page law.
The component helper constructs directly at the selected dependent target while
keeping the object-map symbol abstract. It retains membership in both owning
Atlases, the forward callback, and the original decoder's result on every raw
target value. Source-membership evidence wraps successful decoded values without
filtering or changing them. Lean models this through the retained owner's accepted
constant carrier and proves that erasing the evidence recovers every original
lookup. The inclusion assembler uses this shared helper, with rank-polymorphic
inverse evidence at occurrences equal to the selected target. Public-client
checks reject missing constant-target, reachability, or inverse premises and
contradictions of the retained callbacks.
The exposed `DomanialInclusion.Morphism` constructor checks the complete primitive
morphism assembly while keeping the object-map symbol abstract. Its pointwise
component equation connects the stored forward callback to coalition evaluation.
Naturality follows from the retained Dominion's identity transport, the coalition
transport law, and normalization at both target endpoints. Construction retains
the actual source and target owners, object-map witness, object callback, and
entire component callback. The inclusion assembler consumes this constructor.
Lean builds the corresponding morphism over the retained owner's accepted
carrier and proves that every inverse lookup recovers the supplied decoder after
erasing source-membership evidence. Public-client checks reject missing inverse,
constant-target, validity, or page-law premises and contradicting retained owners
or callbacks.
The outer `coaToDomInc` contract still needs to connect canonical-origin
elimination and its supplied callbacks to this constructor. Transposal inverse
and order, coverage, and stable-owner construction contracts remain separate
obligations.
The object inverse delegates to `DomanialInclusion.Preimage.constantObjectPreimage`.
Its `sameObjectPosition` predicate retains the page/position comparison of
`Eq TransposalElementData`. It can return the complete canonical source for a raw target with matching
coordinates and an invalid trace; its contract must retain that lookup without
adding target-validity filtering. The coalition inverse separately retains every
supplied lookup, including successful results outside the forward image as well
as failures. Both focused Domanial Inclusion runtime cases pass, including
regressions for these raw object and coalition inverse observations. These tests
establish the behavior to preserve; the outer assembly proof remains open.
`constantObjectPreimageOwnedLeftInverse` now consumes an actual
`OwnedTransposalElement` from a one-page domain and the complete original
origin equation. It derives full source recovery using
`ownedTransposalElementSingleton` and `transposalElementsEqual`, retaining
every matching raw target without requiring target validity.
The dedicated `DomanialInclusionPreimage` Lean model builds in 2.9 seconds,
and the dependent `DomanialInclusion` model builds in 5.0 seconds. Its owning
interpretation preserves the original source and identifies the raw lookup
with the actual `coalitionTransposal` inverse. The 46-module Haskell closure
excludes native/transversal assembly and Charter. Its full eight-constraint
proof/interface export passes in 17.2 seconds at 24 GiB, reusing all 45
dependencies. The public baseline and nine rejection cases pass in three
compiler calls, covering complete recovery, one-page ownership, the exact
origin, matching target coordinates, and both raw lookup branches.
The focused runtime run passes all three owning-transposal and Dominion-inclusion
cases, including the new proof call on an actual owning source before the
existing off-domain inverse lookup. The dependency-boundary regression passes.
This leaf is aligned; `coaToDomInc` still needs the owning accepted-source
interface before it can consume this inverse law.
Atlas object names and witnesses live in the exposed `Atlas.Witness` interface.
`AtlasWitnessData` retains the actual Atlas and explicit GHC type-equality
evidence; `AtlasWitness` is its object-indexed alias. The checked `atlasWitness`
constructor returns that alias directly while preserving the complete owner
package. `withAtlasWitness` keeps all recovered carrier parameters abstract in
its rank-polymorphic callback and supplies the package equation alongside its
type-equality evidence. The explicit-carrier helpers `atlasWitnessData` and
`withAtlasWitnessData` support raw-owner proofs without crossing the alias
boundary. Public-client checks construct a concrete indexed witness through
`Atlas`, eliminate it, and recover exactly the original owner. They reject
owner substitution even when the nominal scopes agree. Lean proves the same
construction/elimination round trip. Consuming the type-equality evidence to
specialize a callback's carrier parameters still needs care: LiquidHaskell
can lose the owner equation across the resulting type-family coercion. Equality of the
complete owner packages gives checked agreement of trace validity, raw
normalization, accepted-data predicates, and the entire normalized data
insertion, even when the hidden origin and final carrier types differ. The
data agreements are exposed through `Atlas.Witness`. Lean retains the raw
membership action in `RawAtlasOwner` and interprets it through the canonical
accepted-carrier Atlas; agreement of raw predicates is proved from equality of
that complete package. Public-client checks derive pointwise membership and
both insertion directions, and reject missing owner equality, contradictory
observations, invalid arrow endpoints, and a false conclusion from self-owner
agreement. Normalization
preserves the witnessed trace domain and is idempotent on every raw occurrence.
The native transposal-element constructor uses that normalization directly,
retains its exact raw output, and certifies membership when the input belongs to
the witnessed owner. Lean models the owner package and witness operations and
identifies this constructor with the certified constructor on genuine owning
cells.
Transposal elements use one private raw carrier with explicit Atlas scope,
page scope, and datum-family parameters. The exposed `AtlasTransposal.Element`
interface checks normalization and trace validity against the actual supplied
Atlas, retains the exact normalized occurrence, and gives both certificates to
its rank-polymorphic eliminator. The native transposal, ordered-transposal, and
stable-transversal wrappers share this carrier. Lean models the raw package and
its checked operations, and proves that constructing it from an owning indexed
cell agrees with the certified transposal-element constructor.
`AtlasTransposal.Action` retains both actual Atlas owners and the raw forward
and inverse callbacks. Their owning-validity guarantees are conditional on
accepted inputs; the left-inverse law is required on the accepted source domain.
The accepted insertion view retains both callbacks without filtering lookup
results. Lean derives that view from the raw action and proves that erasing
successful inverse evidence recovers the original lookup. Identity preserves raw
values. Public observation laws expose identity and composed forward/inverse
equations without requiring access to private helpers. Composition retains both
raw callbacks and requires equality of the complete middle-owner packages.
The hidden origin and final carrier types may differ. A checked domain-transfer
lemma uses the owner equality to carry normalized trace membership through
the forward middle value and every successful intermediate inverse lookup.
Matching nominal scopes cannot replace that premise. Lean transports the
middle carrier along the same complete-owner equality and retains both raw
callback equations, including off-image inverse results.
Public-client verification composes identity actions recovered by two independent
witness eliminations, whose hidden carrier types are unrelated to the type
checker. A runtime regression exercises that same construction on both an
accepted origin and a raw element outside the owner's domain.
Lean interprets the raw action as a written transposal when its forward
map agrees with the Hom on genuine owning cells; this agreement is preserved by
identity and composition, and the resulting interpretation preserves both
categorical operations. The materialized object package retains the exact
normalized map, both complete owner packages, and both owning predicates across
construction and dependent elimination. The native primitive constructor requires
its materialized source owner to equal the supplied witness's owner, and retains
that owner and the materialized target owner in its result. Native primitive
construction also retains the exact source and path predicates, forward function,
and supplied inverse. The checked witness bridge identifies its source predicate
with witnessed normalized membership when the complete source owners agree.
For a checked materialized action, `atlasTransposalFromAction` builds the included
symbolic Hom and native raw transposal from that same action. It retains the
actual source and target owners, the owning source and path predicates, the
normalized raw object map, and every result of the supplied partial inverse.
Its inverse callback must preserve membership and recover every accepted source
image. The two Atlas witnesses recover only the nominal indices; the actual
owners come from the action. Charter's unit and counit and the Dominion-inclusion
hom construction use this interface directly. Their remaining inverse, order,
coverage, and stable assembly obligations still require checked caller proofs.
Lean constructs the same raw primitive and proves its retained owners and
callbacks. When the raw object callback represents the primitive morphism's
object function, its normalized map agrees with the owning-cell interpretation.
Public-client checks retain all of these observations and derive owning-domain
evidence from the actual action's source-owner equation. Rejection checks prevent
substituting owners, maps, inverses, or source predicates, omitting either inverse
certificate, and treating an unrelated source witness as the owner. Focused
Charter and Dominion-inclusion runtime checks retain their map, inverse, and
uncovered-input rejection behavior through this construction.
The target-witness bridge identifies the materialized target domain in the same
way. `atlasWitnessFor` preserves an existing object index alongside the actual
owner, without specializing the carrier parameters. Target type evidence is
recovered structurally from the Hom; it does not assert equality of owner
values. `atlasHomTargetWitness` uses the checked structural target recovery and
retains its actual owner equation without evaluating a complete action.
The public wrapper also retains the exact witness value, so later materialization
uses the same witness as the checked composition helper.
`Atlas.Materialization` exposes checked endpoint observations of the actual
symbolic materializer. A primitive retains its stored materialized owners,
an identity retains the supplied witness's owner, and a composite follows the
first subtree's recovered target witness into the second subtree. The resulting
morphism retains the symbolic source and target observations, and both witness
recovery functions retain the actual target owner. The syntax, materializer,
and complete-action evaluator live in the checked `Atlas.Morphism.Internal`
module. Raw dependent object/data observations live in
`Atlas.Morphism.Evaluation.Internal`. The equality-evidence datatype is shared with
the checked presheaf laws through its private representation module.
Public-client checks retain the materialized endpoints, target witnesses, and
primitive/identity/composite endpoint equations. They reject substituting the
supplied witness for a primitive's stored source, substituting an intermediate
target for the final target, and contradicting any retained owner. The shared
equality representation also passes the presheaf consistency rejection checks.
Lean models these structural owner observations and proves the materialization
bridge with explicit agreement between the supplied source witness and the
interpreted source Atlas. Complete-action evaluation retains the syntax's source
and target owners under a recursive compatibility premise. Primitive and
identity nodes are compatible; composition requires both subtree certificates
and equality of their actual intermediate owners. The public
`MorphismCompatible` predicate exposes this premise without a runtime equality
test on function-valued owners. Materialization requires compatibility and
source-owner agreement; native and ordered inclusion derive both from their
retained owner certificates. Their checked object observers equate raw execution
with the included Hom under compatibility, source-owner agreement, and accepted
source-input premises. Nominal type equality alone does not establish these
agreements.
The complete-action evaluator also supplies a pointwise certificate equating
its normalized object map with `mapAtlasMorphismObject`, the recursive observer
of materialized syntax. Composition derives this certificate from the actual
combined action and the two subtree certificates. The public evaluator callback
retains the certificate alongside its source and target owners. Lean proves the
corresponding projection of complete-action evaluation. `Atlas.Morphism.Data`
evaluates dependent images through this same complete action. Each image keeps
its original source occurrence, existential target, and actual source and target
owners in an `OwnedAtlasInsertion`; the insertion's domain and codomain are the
owners' accepted data carriers. The public image constructor and checked
eliminator retain the whole packet: repacking the exposed packet recovers the
original image. Primitive promotion retains the actual primitive node, and
evaluating that node yields exactly the normalized action's dependent image,
including its selected insertion and both callbacks. The public
`Atlas.Morphism.applyOwnedInsertion` applies this
retained insertion with an explicit accepted-source premise and preserves both
target membership and equality with the stored forward function. Materialized
evaluation requires a valid source occurrence and compatible intermediate owners;
symbolic evaluation additionally requires its supplied source witness to own the
Hom. Lean's `Morphism.AcceptedImage` fixes these allocations and occurrences in
its indices. Reindexing through `acceptedCarrierEquiv` preserves both raw
callbacks, including failed preimages. Lean proves equality of the whole image
from the normalized complete action and the recursive model, and connects its
forward data action to finite semantics. Derived coverage and Charter assembly
must still establish their callers' compatibility and accepted-input premises.
The checked data module verifies 82 constraints, and the public Atlas facade
verifies 184. Public-client baselines and rejection cases cover
image observations, accepted forward and inverse data, the left inverse, and
owner compatibility, including symbolic evaluation with its owning witness. The
public Atlas interface re-exports these contracts directly from the checked data
module. Twenty-seven focused Atlas, Charter, and Dominion-inclusion
runtime tests pass, including retained source occurrences and inverse lookups.
Primitive components, materialized data images and symbolic data evaluation
require trace validity for the actual source owner. Normalization and composition
preserve that domain. Datum acceptance alone does not imply it. Complete owner
agreement transfers validity from a supplied witness to the materialized source;
Lean proves this with transport of the occurrence. Raw object evaluation remains
total and uses the object evaluator directly. Forty-four public primitive and
composition rejection checks pass in seven compiler calls. Dependent image and
Charter fixtures retain valid-source premises when testing separate ownership,
acceptance or inverse requirements.
Native and ordered data-evaluation wrappers also retain the original source
occurrence and both owners under the public `TransposalOwnedBy` premise. The
native facade states its target equation using the public target-witness
function. Their full implementation checks verify 119 and 232 constraints;
the facades verify 86 and 19. Two public payload baselines and twelve rejection
cases check owner retention and accepted input/output data through the returned
insertion. Abstract cell-data families carry their source-membership premise as
an explicit proposition, so the premise survives type-family refinement
handling. Lean's native and ordered accepted-image definitions use the included
Hom and prove agreement with its normalized complete action. Coverage,
transversal, stable, and cartographic callers still need their assembly contracts
and a dependency refresh against this image layer.
The typed normalized primitive output retains its exact erased object image.
Materialized identity observation uses the owner's raw normalization directly;
the complete identity action is proved to produce the same occurrence. A
checked identity-case observation retains this equation for the actual stored
owner, and materialization preserves the identity-case classification. Dependent
image elimination retains the source, target, and both owners through the public
interface; the object projection of the data evaluator uses the target observation.
`atlasMorphismSourceWitness` and `sourceAtlasWitness` recover the actual source
structurally, without evaluating a complete action or requiring compatible
intermediate owners. Primitive syntax supplies its stored source, identity
supplies its owner or input witness, and composition follows its first subtree.
Their checked owner equations allow callers to inspect source membership before
discharging evaluation compatibility. Public-client checks reject replacing
these recovered owners or substituting a supplied witness for a primitive's
stored source. Lean proves the corresponding source-witness equations.
Hom source and target domains use these structural witnesses. Equality of
complete owners preserves the entire normalized transposal-domain predicate;
the checked predicate bridge retains that equality through public witness
elimination. `HomCompatible` requires recursive compatibility of the materialized
Hom. `homTransposalObjects` consumes this evidence and retains both structural
owners. Its elimination proof identifies both complete domain predicates and
the object map with their public Hom observations. Object mapping, construction
of a native transposal from a Hom, and propagation through an evaluated first
Hom require this certificate. Source and target owner/domain observations and
their agreement proofs do not require evaluation compatibility.
The transposal object package retains the structural object observer and its
pointwise agreement certificate when hiding the complete action's dependent
indices. Its actual raw output is proved equal to that observer at the source
occurrence. `mapAtlasHomObject` consequently retains an equation with the
materialized Hom's recursive object map. Lean retains the same package equation
and connects raw complete-action mapping to materialized object evaluation on
owning elements. This does not yet identify a native transposal's separately
stored action with its included Hom.
Public-client checks require the supplied pointwise map-agreement certificate,
retain the raw output observation, and reject contradictory output equations.
The Hom-facing observation requires recursive compatibility and cannot be used
to prove `False`.
Public-client checks retain both complete domains and the object map, reject
missing Hom compatibility, and reject substituting an unrelated owner or
witness. The domain-agreement certificate cannot prove `False`. Native
construction and composition checks require compatibility separately from
source-owner agreement and source membership.

Symbolic Hom ownership now supplies a checked route to that compatibility
premise. Optional owner observations retain the first concrete source and last
concrete target, with identities carrying no owner. `SymbolicHomOwned` requires
compatible primitive syntax, matching concrete intermediate owners, and agreement
between the supplied witness and the first concrete source. The actual
materializer proves that this certificate is equivalent to `HomCompatible`
together with agreement between its actual source and the supplied witness.
`identityAtlasHom` and `atlasHomFor` retain their ownership facts;
`composeAtlasHoms` preserves both symbolic endpoints and compatibility while
removing identities and reassociating composites. `symbolicHomComposeOwned`
combines certificates using the actual recovered intermediate witness. Lean
checks the same optional-owner observations, normalization laws, and recursive
materialization-compatibility equivalence.
Public-client checks establish identity, primitive, and composite ownership and
both directions of the compatibility equivalence. Eleven rejection cases
require primitive compatibility, source ownership, both composition certificates,
and the actual intermediate owner; they also reject contradictory compatibility
and a false owner-agreement conclusion.

Native primitive construction retains `HomOwners`, which relates its stored Hom
to the object action's concrete source and target. This also covers an
identity-only Hom, whose concrete endpoints must agree. `atlasHomFor` carries
explicit object-index equalities through primitive construction without losing
the supplied morphism's owners. It is the single primitive Hom constructor;
canonical callers supply `AtlasObjectEquality` for both endpoints. Primitive
payloads use the source and target's projected carrier types directly, and the
materializer retains the exact stored morphism. This transfers its raw object
map through the indexed wrapper without imposing an input membership premise.
Construction from an existing compatible Hom
uses the materialization equivalence to recover the same certificate.
`atlasTransposalHomOwned` derives symbolic ownership of the included Hom from
the native tree's recursive compatibility and source owner, and identifies its
target with the native target witness. Ordered inclusion consumes the retained
native certificate through the exposed interface. Lean proves this inclusion
over the shared native syntax and its ordered expansion. Agreement of the
native executable object map with the included Hom remains a separate obligation.
Public-client checks cover native, ordered, identity, and composite inclusion;
nine rejection cases require source and intermediate-owner evidence and reject
false target or compatibility claims. The existing native and materialized-action
construction checks retain their public contracts under the constructor invariant.
For the canonical native identity, raw execution and its included Hom agree on
accepted, normalized elements. The proof uses the retained materialization case,
actual source ownership, and normalization of the supplied occurrence. Its
statement does not extend to arbitrary raw inputs. For primitives built by
`atlasTransposalFromAction`, `atlasTransposalActionHomObject` proves that the
native map and included Hom agree on every raw source occurrence. Construction
retains both the actual action map and the exact primitive Hom payload; the
public `atlasMorphism` constructor retains the supplied action's complete raw
object map. Equal complete owners determine equal witnesses, and
`atlasHomWitnessObjectsAgree` retains the entire mapped element under that
substitution. Equality of raw occurrences also determines equality of complete
transposal elements. Primitive syntax stores a checked native/Hom mapping
certificate on accepted sources; construction from either an action or an
existing Hom supplies it. The identity packet retains its included Hom and a
checked normalized-source mapping certificate alongside its insertion and
witness transport. The materializer has a checked pointwise object-map agreement with a direct
symbolic traversal. Identity index transport is shared by both traversals,
and the composite materializer retains checked ownership evidence without
evaluating those proof terms. Lean proves the same recursive object-map
equation. Simplifying symbolic composition preserves the complete recovered
target witness. The materialized and symbolic object maps have checked source
normalization and target fixed-point laws at their actual owners. Lean also
proves symbolic object execution under identity removal and reassociation.
Haskell checks the same law by transporting checked identity-law records through
the equality indices. Materialized composition consequently agrees with sequential
execution, including equality of whole Hom-mapped elements. Native execution
agrees with the included Hom by induction over the retained primitive and identity
certificates; the composite case uses the actual intermediate owner and the
checked Hom-composition equation. Ordered inclusion reuses this theorem on its
expanded native syntax. Native and ordered agreement require compatible owners,
the caller's actual source owner, and an accepted normalized source element.
Public-client checks exercise the indexed
constructor, its exact materialized payload, and construction followed by the
native/Hom agreement proof. The five execution-agreement entry points pass public
checks; seventeen rejection checks enforce both composition ownership premises,
compatible native and ordered owners, the actual source witness, accepted
normalized inputs, and the stated execution equalities. Rejection checks require both the native-map and
included-payload certificates, preserve the inverse obligations, and reject
contradictory observations and false conclusions.

Complete-action identity uses the checked `identityAtlasMorphismAction`
constructor. It retains both actual owners, the raw identity object callback,
and the accepted coherence insertion. Identity and composition share an
`OwnedAtlasInsertion` package retaining both owners and endpoint cells through
an explicit type-equality witness; a checked naturality
certificate carries the normalized data equation through the same change of
phantom indices. The evaluator consumes this constructor directly. Lean uses
the corresponding transported coherence insertion and proves its naturality
at the selected normalized cells. Composite data components use the checked
`composeAtlasMorphismComponents` operation. It requires equality of the complete
middle owners, transfers membership across both middle normalizations, and
retains the exact composed insertion, including its partial inverse. The
evaluator delegates to this operation. `composeAtlasMorphismNaturality` proves
that these components commute with owning Atlas data transport: the first
action's naturality equation feeds the second's through the complete
middle-owner data-map agreement. Source membership transfers through
normalization before the component is applied, and the middle arrow is
constructed only after its page law is established. Lean's composition
constructor uses the corresponding standalone theorem. The checked
`composeAtlasMorphismActions` constructor transports the accepted insertion and
its naturality certificate to the composite object-map symbol. Transport at an
unchanged index preserves the entire insertion, so the raw composition law
applies to the stored callback. The constructor retains both endpoint owners
and the exact object and component callbacks. Complete-action evaluation uses
these checked identity and composition constructors directly; the recursive
compatibility certificate supplies the actual middle-owner equation.
Public-client checks retain the complete composite's endpoint owners and both
callbacks and recover its accepted component carriers. They reject a missing
middle-owner equation, unrestricted source data, a contradictory target domain,
and deriving `False` from two identities. Complete-evaluation checks retain the
syntax's actual owners and reject missing compatibility of either subtree or
the actual join, as well as a false conclusion from identity evaluation.
Public composite-component checks retain the entire insertion and inverse,
reject missing middle-owner equality and source membership, and reject a
contradictory target predicate or a false conclusion from composing identities.
Public-client checks retain both identity owners and both callbacks, require
accepted source data, and retain target membership. Consistency checks reject
deriving `False` from either the insertion or naturality certificate.

The middle-domain lemma carries a witnessed source through the first map
into the second map's source domain using equality of the complete middle
owners. The derived version obtains its middle witness from the first package,
so the public two-stage inverse proof needs no separately supplied middle
witness or equality premise for that witness. It still requires the second
materialization's source owner to agree with this recovered target owner.
Combined with the retained primitive path predicates and raw map, this supplies
the stage-acceptance premises of the native composite inverse law. Public-client
checks also establish membership in the recovered target witness and reject
owner substitution or missing source ownership and membership premises. Raw syntax
and recursive laws live in the private syntax module; the private primitive
builder checks the stored action's observations, and the public construction
layer connects those observations to materialization and the witness.
Native primitive transposals store this checked action; native identity and composition retain
symbolic structure. Identity retains its total raw identity insertion together
with a checked witness transport and owning-membership law. The native recursive
`atlasTransposalTargetWitness` follows the stored actions: a primitive recovers
its actual target, an identity preserves the supplied owner, and a composite
threads the first recovered witness into the second subtree. Its contract
identifies the result with the last retained target owner, or with the supplied
owner for an identity-only tree. It does not rematerialize the included Hom or
compare function-valued owners at runtime.
The recursive map-validity proof establishes owning membership in this recovered
target from witnessed source membership and acceptance by the complete path.
The matching Lean theorem is generic over indexed witnesses and raw carriers;
it does not require that nominal indices determine owner values. Public-client
checks use the result to compose an arbitrary accepted first subtree with a
second materialized transposal. They reject loss of either membership premise,
replacement of a stored target owner, and substitution of the source witness in
an identity-only tree. A focused runtime regression exercises nested identities
and primitives, verifies the recovered target domain, and checks that
identity-only raw callbacks still preserve out-of-domain inputs.
`atlasTransposalOwnedPath` derives path acceptance from witnessed source
membership and a recursive complete-owner compatibility certificate. Each
materialized join equates the first subtree's retained target owner with the
second subtree's retained source owner; identity-only subtrees preserve the
supplied witness. The source owner, when present, must also equal that witness's
owner. Compatibility is a logical measure, so no runtime equality operation on
function-valued Atlas owners is introduced.
`atlasTransposalComposeOwned` propagates this certificate through the existing
syntax composition when the second subtree is owned by the first's recovered
target witness. Primitive construction and symbolic identity retain their
compatibility certificates. Public clients use the `TransposalCompatible` and
`TransposalOwnedBy` predicates through the exposed interface. The native inverse
law consequently follows from owning source membership and owner evidence,
without a separately supplied path-acceptance premise. Rejection checks require
both subtree certificates, the complete middle owner, the actual source owner,
and witnessed source membership.
The native recursive inverse law is checked under `atlasTransposalPathValid`, which requires
acceptance by every primitive reached during the forward calculation. This
execution premise is distinct from `atlasTransposalSourceValid`; it does not
redefine the declared source domain. Lean proves the same raw syntax calculation
and the same recursive owner-compatibility implication, with indexed witnesses
that retain actual owner values. With actual owners as the syntax indices,
Lean proves that owning membership propagates through every stage, including
symbolic identities. Public observation laws retain raw identity and both
composed callbacks, including every inverse lookup and the exact path-acceptance
condition. Separate identity laws preserve the raw forward map, every inverse
lookup, path acceptance, and both retained endpoint owners when composing any
subtree with a symbolic identity on either side. They require no input membership
premise and do not identify the total source predicate of a leading identity
with the actual owning domain. Associativity preserves both raw callbacks, the
declared source domain, path acceptance, and endpoint owners under regrouping,
without introducing a middle-membership premise. The ordered-transposal
constructor restricts its supplied certificate to accepted source elements and
stores the transposal and checked callback in one private action record. Its
public result retains the exact underlying transposal, including any native
owner-compatibility evidence. Identity stores the canonical native identity and
its checked order law; a separate type-equality witness supports the existing
identity simplification without casting raw elements during order elimination.
The recursive order theorem retains a conditional guarantee: both raw inputs
must follow the complete underlying path and be ordered at the source.
Path acceptance implies the primitive's declared source predicate, so its stored
callback applies; the native composition equations propagate both domains and
the intermediate order to the next subtree. The inherited inverse has the same
path-dependent contract. The owning-domain wrapper uses native owner evidence
to establish both path premises from witnessed source membership. Lean proves
the raw relation-preservation induction and its owning-domain specialization
alongside the certified-cell semantic interpretation.
Ordered composition retains both endpoint owners and an equivalent recursive
compatibility certificate when simplifying identities and reassociating trees.
The identity constructor stores checked ownerless native syntax. Native owner
composition and associativity laws carry the certificate through normalization;
no element-domain premise is needed for these structural laws. Lean expands
each ordered primitive into its complete native tree before proving the same
normalization result, including primitives that wrap identity-only native trees.
Public-client checks derive the composed order and inverse guarantees from the
owning source domain. Rejection checks require both subtree certificates and
the actual source and intermediate owners, and reject an incompatible result.
The focused runtime test checks both identity simplifications, reassociation,
wrapped native identities and compositions, and an identity-only native tree,
retaining forward results, strict order, and inverse recovery.
Scalar trace validity alone does not identify an arbitrary stored dependent
payload with the owning cell. That payload bridge, agreement with the included
Atlas morphism, and discharging source and join owner equations at materialization
callers remain explicit obligations. The recursive native proof propagates the
accepted domain through arbitrary trees once those owner equations are supplied;
matching nominal scopes alone does not discharge them. Stable-transversal
assembly must retain this evidence so its certificates apply to every accepted
intermediate value. A leading symbolic identity has a total raw source predicate and no stored owner, so the witness
bridge supplies actual source membership rather than using that predicate as an
owning certificate.
Derived inclusion callbacks must still discharge their accepted-domain
certificates. Charter's checked callers retain the explicit owner and inverse
premises of their construction contracts.
The Charter object has an executable
coverage-enumeration Dominion, guarded data-arrow inverses, and an isomorphism
to the written covered-subtype Atlas. The complete-action helper preserves
the dependent cell and both directions of its insertion, including under
padding normalization. Charter's runtime arrow action restricts that complete
action and uses checked source-inclusion inverse evidence. The complete Charter
arrow, unit, counit, lift, and lower operations have semantic bridges. Its full
identity, composition, inverse, and naturality laws follow through a transported
hom equivalence. The Atlas-map and transversal-map wrappers preserve their
stored arrows, and their inclusion actions agree with the semantic full
subcategories. Charter coverage witnesses reuse the original Atlas decoder's
region and recompute the charted caches, matching the Haskell algorithm.

Primitive Atlas morphism actions retain their page-arrow and data-naturality
laws in a checked record tied to the stored owners, object map, and dependent
components. Public observations expose the normalized page action and invoke
those same certificates. Construction retains both owners and the exact
callbacks, including each component's entire partial inverse. Lean retains the
same operations and laws in its primitive morphism structure. Public-client
checks consume these contracts through the checked `Atlas.Morphism` interface
re-exported by `Atlas`. Rejection checks prohibit replacing a stored callback
without its certificates and contradicting the observed laws or retained owners,
object operation, forward component, or partial inverse. Matching the
intermediate owner of composed stable insertions remains a separate contract.
Primitive action normalization also uses this checked interface. It retains the
source and target owners, normalizes the object operation at both boundaries,
and selects the original complete insertion at the normalized source cell.
Idempotence proves the page-arrow and naturality laws for the rebuilt callbacks.
The chosen partial inverse is retained for every target datum, including failed
lookups. Lean proves the same callback retention and equality of the complete
normalized morphism image. Charter consumes this shared normalization operation
before restricting the complete action.
The primitive object callback retains owning trace validity: a source passing
the stored source Atlas's trace test maps to a target passing the stored target
Atlas's test. The checked record, constructor, and public observation retain
this conditional contract. Normalization carries it through both boundary
normalizations; its certificate remains unevaluated at runtime. Lean proves
the corresponding trace tests for the original and normalized object maps.
Identity assembly uses a checked raw object callback preserving its page,
position, trace, and cell, and a checked page-arrow preservation certificate
for the normalized callback. Lean proves the matching identity-object and
page-arrow laws. Identity data-naturality is checked through the coherence-naturality packet.
Its law is proved at identical cell indices and retained in a dependent record
field when transported to the mapped-object types.
Primitive components are insertions between their stored owners' accepted
carriers. The forward map preserves target membership, and successful inverse
lookups preserve source membership. The record, constructor, and public
component observation retain these predicates. Normalization retains the same
entire insertion and transports both membership predicates by Atlas coherence.
Naturality requires valid owning source arrows and accepted source data, matching
Lean's accepted-carrier action. Lean explicitly reindexes each primitive
component through the actual allocations' accepted-carrier equivalences and
proves preservation of both callbacks. Public-client checks enforce membership
in both directions, the retained target owner, and naturality's domain premises.
Constructor checks retain both morphism-law certificates while independently
rejecting either missing component-membership guarantee. The module remains partial: the full
carrier interpretation must also retain dependent payload invariants, and
generic identity/composition assembly and matching intermediate owners remain
separate obligations.

Primitive transversal actions store their exact-image coverage law and complete
ordered-map ownership in a checked record. The record retains the source and
target object indices, with explicit equality evidence for its raw Atlas scopes.
The constructor requires compatible ordered owners and the actual source and
target allocations; an identity-only ordered map retains equal endpoint owners.
Its result retains the exact supplied ordered map. Public Hom observers derive
symbolic ownership and native/Hom object agreement from the included transposal's
owner certificate, with normalized accepted input required for object agreement.
Public checks construct a transversal and recover its exact ordered map and
included Hom owners. Fifteen rejection checks protect the endpoint, coverage,
map-retention, accepted-input, and stored-witness obligations. The five focused
transposal and transversal runtime tests pass with the same indexed action record.
Transversal composition retains the native source owner, target owner, and full
compatibility certificate while removing identities and reassociating syntax.
The owning-composition lemma requires the second arrow to belong to the first
arrow's recovered target. It supplies the ownership premise of the included
Hom and execution observers. Ten public rejection checks protect normalization
owners, compatibility, both owning premises, the recovered middle witness, and
accepted-input execution agreement. Lean models normalization of the ordered
inclusion followed by native expansion that retains composition nodes. It
proves owner preservation for this exact inclusion and proves that ordered
normalization preserves raw forward execution, partial inverse lookup, and path
acceptance.
The checked ordered-composition observer equates normalized execution with
native sequential execution for every raw input: it preserves the forward map,
partial inverse (including failure), and exact path acceptance. Public-client
checks derive all three sequential-execution equations and reject a contradiction
of each. The focused ordered runtime check invokes the law through both
identity cases, reassociation, wrapped identities, and wrapped native composites;
all five transposal/transversal runtime tests pass. The ordered identity stores
its exact native identity through the same endpoint equality;
checked proof records transport the identity cases across those indices. The
transversal action-composition observer carries these same raw equations through
the outer normalizer. Its identity cases transport checked laws across the
endpoint indices; its structural lemmas use the actual retained identity value
and checked normalization branches. Lean proves the matching equations by
combining ordered normalization with the exact two-stage native inclusion.
Public-client checks derive all three sequential equations and reject a
contradiction of each. The focused runtime regression checks identity removal
and reassociation on accepted and out-of-domain inputs, including rejected
inverse lookups. All five transposal/transversal runtime tests pass.
Stable inclusion and normalization retain these constructor and execution
contracts through all three layers. Derived callers still need their assembly
contracts, including compatibility and accepted-input premises for the checked
dependent data-image evaluator.
The image operation retains the dependent target cell and datum before
the public coverage constructor packages them. Their shared primitive mapper
retains validity for the action's stored target Atlas and the exact witness
returned by its coverage callback. Both languages check these guarantees;
rejection checks prevent substituting another target owner or coverage witness.
The categorical mapper retains an unchanged image or a certified image paired
with its actual target owner. Identity retains the caller's source owner;
composition keeps the intermediate owner when the second map is an identity
and otherwise retains the second map's target. A checked public eliminator
requires source owning validity and supplies target owning validity to its
rank-polymorphic callback. The raw covered-element mapper erases this same
result, so it shares the certified execution path. Lean proves the composite
equation and preserves the semantic interpretation for that path. Coalition's
checked mapping worker consumes this interface and retains target ownership
through canonicalization. Its raw-result wrapper shares the same worker.
Atlas maps likewise store their
owning Atlas, canonical origin, and accepted-datum coverage law together. Their
extent eliminator exposes that owner to its callback. Coverage of an arbitrary
accepted datum follows by transporting it to the stored origin and applying the
checked origin-rank preservation theorem. The shared coverage-transport lemma
and the Atlas-map result contract are checked in both languages. These interfaces
keep coverage constructors private. Derived constructions allocate and retain
their owners through exposed interfaces; their outstanding assembly contracts
are tracked separately from this ownership boundary.

Total Atlas maps store singleton certificates for accepted data at each valid
final-page occurrence of their retained Atlas map. The checked constructor and
public eliminator keep the owner, final-region predicate, and membership
restriction together. The singleton constructor retains its selected value;
uniqueness applies only to the certified carrier. Lean models the raw package
against its retained `AtlasAllocation`, including the scalar trace test, final
page test, and membership subtype. Its interpretation uses the allocation's
accepted-carrier equivalence and preserves the owner and selected raw datum.
Transporting a singleton certificate to the categorical carrier and back
recovers the complete certificate. Every semantic territory is then inhabited
and subsingleton, establishing the written totality predicate. The raw
constructor/eliminator equation is proved in Lean. Conversely, written totality
supplies singleton certificates on genuine occurrences, and reconstruction with
the retained Atlas map recovers the categorical package exactly. This reverse
interpretation is noncomputable; Haskell construction still requires explicit
singleton evidence. The module remains partial:
the public Haskell contracts retain the owning domain, but do not yet expose
that exact construction/observation equation. Public positive checks exercise accepted selection, restricted
uniqueness, and reconstruction through the eliminator. Rejection checks prevent
dummy uniqueness proofs, owner substitution, unchecked region lookup, rejected
selected values, and uniqueness claims about unaccepted candidates. The runtime
regression uses a singleton accepted subset of a larger datum type and excludes
padded occurrences from the genuine final regions.

The ranked-Dominion cell model retains its raw ranking, decoding, forward maps,
and partial inverses. The extent is equivalent to the original Dominion and
preserves its rank. A final region is the fiber of that rank embedding at the
selected natural position, so absent ranks give empty regions and occupied
ranks give singleton regions. Region decoding checks the forward rank of the
candidate, even when the original decoder returns a value outside its image.
Lean proves cell round trips, membership preservation, padding normalization,
and forward/inverse composition; inverse composition covers arbitrary raw
target data. The shared extent/region datum representation and retagging
operation reuse the chained cell model. The exposed Haskell
`RankedDominionAtlas.Data` component checks both cell Dominions, their restricted
round trips, and their exact rank and decoder functions. The runtime factory
uses these checked Dominions and the explicit tag-and-rank membership predicate
for both allocation and its stored action. Public contract checks exercise both
round trips and decoder equations; rejection checks rule out wrong tags, wrong
region ranks, rejected decoder results, and changes to either stored decoder.
`RankedDominionAtlas.Action` checks the classifier, normalization, admissible
cell endpoints, membership preservation in both directions, and the insertion's
left inverse. The runtime uses that checked insertion. Identity and composition
preserve the exact forward map and partial inverse, including inverse lookups
on arbitrary raw target data. The cell shape is shared with the chained
construction; region positions are natural ranks. Disjointness follows from
the rank associated with each accepted region datum. Public checks retain the
raw identity and composition laws and reject incompatible endpoints, unchecked
source data, rejected inverse results, and false action equations.
`RankedDominionAtlas.Presentation` checks that owning two-page arrows supply
compatible cell endpoints, preserving the exact forward and inverse callbacks.
Its identity, composition, normalization, and disjointness certificates assemble
the accepted data action into an Atlas presentation. Disjointness uses the
actual natural spine and its checked finite-position law through the public
`Chain` interface. `TwoPagePresentation` supplies shared occurrence normalization,
arrow normalization, and final-position agreement for both ranked and chained
presentations. `RankedDominionAtlas.Pagination` checks the fixed recipe's exact
folio, two-page length, and natural final chain. The runtime factory allocates
this checked presentation through `withAtlasPresentation`. Public checks retain
the supplied pagination, exact data action, and fixed final chain. Rejection
checks enforce owning trace validity, accepted source and target data, the
two-page condition, and the natural spine required by region selection.
`RankedDominionAtlas.Owner` retains the exact presentation and supplied Dominion
through generative allocation. Its checked selectors expose the two-page folio,
natural spine, membership predicate, cell Dominions, and stored insertion action.
Membership agrees on every raw occurrence; forward and inverse observations
agree with the cell action on valid arrows and accepted data. The public data
lookup retains the original cell's rank and complete decoder after normalization,
including failed lookups. A checked Atlas-extent observation expresses the origin
rank as the retained origin Dominion's rank of the transported datum. Construction
checks the concrete presentation before passing the retained owner to the
generative callback. Coverage, maps, and traversals use this public owner interface.
Public checks preserve presentation identity, the supplied Dominion, membership,
and both insertion directions. Rejection checks prevent uncertified retention,
Dominion substitution, and false presentation, membership, or inverse equations.
`RankedDominionAtlas.Coverage` checks the region selected by the datum's Dominion
rank, its accepted region datum, and equality of the source and region images at
the origin. Coverage transport proves that the resulting witness covers the
original accepted datum, including its owning occurrence. The Atlas-map factory
uses this checked coverage callback. `TwoPageCoverage` supplies final-region
self-coverage to both ranked and chained constructions; both Lean models reuse
the corresponding shared proof. The origin-rank observation identifies the
coverage witness's cache with the original Dominion rank.
`RankedDominionAtlas.Coalition` checks the constructor's validity, canonical
origin, and exact cached rank. Its raw inverse decodes that cache with the stored
Dominion before applying the supplied partial inverse, including on uncertified
records. Dominion coherence and the supplied insertion's left-inverse law prove
the coalition insertion's round trip; its public contract retains both callbacks.
Public-client rejection checks enforce the lookup's exact rank and decoder,
the coalition's owning origin and cached rank, both raw decoder outcomes, and
the insertion's left inverse.
The traversal's component inverse applies the supplied partial inverse to the
raw target datum's value, including uncovered data. Its checked left-inverse
certificate uses the transported datum's origin rank, the coalition's cached
rank, and Dominion coherence to recover the original source. The traversal
supplies that certificate at its retained target origin. The shared checked
component constructor is exposed through `DomanialInclusion.Component`.
Its contract retains the complete forward and inverse callbacks: the forward
map projects the constant source datum and transports its coalition image;
the inverse invokes the supplied decoder and restores the constant-cell wrapper.
The constant-cell projection exposes both stored functions, and its reconstruction
law proves the component round trip. Lean uses the same decoder composition and
proves both callback equations, including failed and off-image lookups.
Public-client checks reject replacing either callback or dropping every image.
Lean assembles the two-page presentation's identity, composition, normalization,
and disjointness laws, retains the original Dominion with its exact allocation,
and relates the resulting Atlas data functor to the accepted runtime action.
The normalized action preserves both raw insertion directions. The two-page
arrow-position argument is shared with the chained presentation. Coverage
selects the final region at the original datum's Dominion rank and proves that
its image at the origin equals the source datum's image. The resulting Atlas
map covers every accepted extent datum. Its certified coalition carrier is
equivalent to the original Dominion, retaining the exact cached origin rank.
The coalition insertion's raw inverse decodes that stored rank before invoking
the supplied partial inverse; it preserves that algorithm even on uncertified
records. On certified records it agrees with transport through the coalition
equivalence. The complete ranked traversal has a semantic interpretation through
the shared Dominion-inclusion hom map. LiquidHaskell verification of the generic
traversal assembler's owning domains and coherence laws remains unfinished; the public
ranked module is partially aligned.

The chained-Dominion Atlas distinguishes extent-tagged data from region-tagged
data in its membership predicate. A region accepts only the value at its selected
chain position, including on padded occurrences. Its exposed
`ChainedDominionAtlas.Data` component checks the restricted cell Dominions.
`ChainedDominionAtlas.Action` supplies the shared cell classifier, membership,
and insertion used by the runtime presentation. Compatible endpoints are either
the extent or occurrences of the same selected region. The action checks both
directions of identity and composition, source/target membership, and separation
of distinct region images. Inverse composition retains failed lookups as well
as successful ones. The classifier is unchanged by the two-page normalization,
including on malformed raw traces. Lean models these same operations and proves
their laws, with a certified insertion preserving the raw forward and inverse
functions. Its extent carrier is
equivalent to the original Dominion, and each accepted region carrier has an
explicit singleton certificate. `ChainedDominionAtlas.Presentation` derives
endpoint compatibility from owning-trace validity in a two-page folio: both
non-origin endpoints normalize to page one, where transport preserves position.
The public PageElements interface supplies that same-page theorem. The runtime
mapper uses the resulting checked insertion, retaining accepted source and target
carriers and its exact forward and inverse callbacks. Lean proves the same
normalization argument and callback equations. A checked selection theorem
connects each valid non-origin occurrence to the selected value at its actual
page position, requiring the supplied chain to equal the owning final chain.
The two-page presentation combines these theorems into checked identity,
composition, coherence, and pagewise-disjointness witnesses. Named law functions
retain their refinements through polymorphic assembly, and the public constructor
retains the supplied pagination, membership predicate, and exact data action.
Lean packages the same laws in `AtlasMembershipAction.Laws` and retains them in
its `AtlasPresentation`. The runtime folio builder uses the shared checked origin
extension and retains its two-page length and exact final chain. Public rejection
checks require both assembly premises and reject changed pagination or action.
The runtime generative allocator retains the supplied first value, chain, and
Dominion with the actual allocated Atlas. Its public handle exposes the exact
final chain, two-page length, stored action, membership predicate, cell Dominions,
and insertion callbacks. The raw handle constructor is private; retention requires
these certificates, and coverage and traversal consume public observations. Lean
retains the same four runtime fields with an owning-presentation certificate and
proves that allocation preserves the supplied inputs. The public field observers
keep the owning refinement explicit and eliminate the record directly. Public
allocation callbacks retain all three inputs while reading the final chain from
the actual Atlas. Public rejection checks prevent uncertified retention, changed
inputs or action, Dominion substitution, and owner-scope escape or coercion.
The public membership observation agrees with the checked extent/region
predicate after the allocated Atlas's own normalization. Lean recovers the
stored datum family and proves the same observation equation, including on
padded occurrences. The allocated transport also agrees with the checked cell
map at both original endpoints, including the padded tail.
`ChainedDominionAtlas.Canonical` checks both fixed-recipe
instances and retains the class's first value, chain, and Dominion through the
shared checked owner constructor. Its public result exposes the exact canonical
pagination and complete presentation, and the underlying Atlas's final chain
is the recipe's chain. The main interface reexports this constructor. Lean
models the fixed dictionary tuple, shared page and Atlas recipe allocators, and
retained owner. It proves the input and observation equations and equality of
the canonical and runtime allocations' stored presentations. Coverage selects
the actual final region at the datum's chain position and proves that both
accepted data have the same origin image. Its public constructor requires the
owning trace and accepted datum and returns coverage for that exact source and
datum. The Atlas-map wrapper uses this checked coverage callback. Lean retains
the actual allocation, recovers its tagged carrier, and proves the same
coverage construction through the shared accepted-carrier interpretation.
The public coalition constructor uses that coverage to retain a valid canonical
coalition at the actual origin. Its value observer recovers the supplied value;
Lean proves the same observation through the retained tagged carrier.
Public rejection checks enforce coverage's trace and datum premises and reject
changed coalition values, invalid coalitions, and a different origin.
Canonical coalition reconstruction recovers the entire cached carrier from its
extent value. The checked coalition insertion retains its exact forward map,
partial inverse, target validity, and origin. Its inverse reads the retained
value before invoking the supplied insertion's partial inverse. Lean identifies
both directions with transport through the value/coalition equivalence, including
failed inverse lookups. The traversal uses this checked insertion. Constant and
chained Dominion construction and primitive stable transversals share the public
coalition insertion constructors, which preserve membership and the exact
origin on their restricted carriers.
The remaining traversal assembly and identification with the written Atlas
construction still need their complete checked contracts. Charter and the
chained construction share `DomanialInsertion.Core.insertionOn` to retain source
and target predicates while packaging their callbacks.

Coverage validation checks the retained region's owning trace, datum membership,
final page, and both cache equalities. Matching the source's origin rank is only
accepted after that validation. Lean proves that the executable validator is
equivalent to a genuine territory representative, so checked covered-element
packaging derives that representative from its coverage evidence. The Haskell
payload keeps its dependent region and datum together; the abstract
`CoverageWitness` type exposes the three owner parameters directly in checked
contracts, and `AtlasCoverageWitness` is its object-indexed form. Public
elimination retains the final-region, membership, and cached-rank certificates;
rank observation keeps the constructor private. Coalition stores the shared
canonical `ChartedDatum` at its origin, together with the cached origin rank.
Its finite decoder canonicalizes successful codes, and coverage witnesses are
recovered through Charter's checked interface. `CoveredPageElement` and
`CoalitionData` expose the Atlas scope,
page scope, and datum family directly to checked contracts; their object-indexed
forms are aliases. All three parameters have nominal roles, and the constructors
remain private. The public coalition constructor/eliminator law retains the exact
stored source and datum for a rank-polymorphic callback. Lean proves the same law
for the certified constructor. A public read-only `CoalitionView` exposes those
dependent values through a first-order constructor law; it cannot construct a
coalition. The constant-value projection uses this view so its checked equation
does not depend on storing a polymorphic callback. Covered-element construction and decoding retain
`coveredPageElementValid` for the supplied Atlas. Its certified eliminator exposes
the exact source and witness together with owning-trace, datum-membership, and
coverage certificates. The coalition interface additionally retains its canonical
origin and the equality between a recovered witness's cached rank and the
coalition's rank observation. Coalition ranking reads the stored canonical code;
construction obtains it through the public witness-bounded search. The coalition
Dominion uses Charter's checked finite decoder and reconstructs the cached origin
rank from its returned canonical datum. Both languages prove that decoding the
stored code recovers the exact coalition record. The Haskell package retains its
rank and decoder functions and restricts its carrier to owning validity and the
exact canonical origin. Lean relates the stored code to the least coverage rank
and proves that projecting a decoded coalition yields the original Atlas decoder's
result, including failure. The Lean forward map acts on the full canonical
coalition record: it recovers the covered source, applies the transversal,
transports the image to the target origin, and retains its certified coverage
witness when building the canonical target cache. Its value
projection agrees with the covered-data map, and its semantic interpretation
agrees with the written extent map. Canonical-carrier extensionality proves
that rebuilding this value recovers the entire mapped record and that the
identity transversal returns the exact input record. Haskell's checked mapping
worker requires a valid canonical source and gives its callback a valid canonical
target with the retained owner. The owned-operation interfaces retain one target
Atlas together with a function mapping every accepted source to that Atlas's
valid covered or canonical coalition carrier. Identity carries the caller's
source domain through the callback package; composition retains the final
mapped owner and composes the stored functions. Pointwise observations use
this same operation. Coalition actions store their source owner, target owner,
and canonical function together; raw mapping and both owned observations
select that function. The public callbacks retain pointwise equality to the
raw coalition mapper, allowing its supplied inverse law to certify the owned
function without changing either executable direction. Lean models the
complete operation and proves that its application and composition agree
with the covered and coalition maps.
A primitive stable constructor requires the underlying transversal's actual
endpoint owners and compatible native intermediate owners, alongside origin
preservation and the explicit coalition inverse. Its result retains the exact
supplied transversal. The action keeps its public object indices and explicit
type equalities to the raw coalition scopes, preserving that projection through
the indexed constructor. The exposed stable interface includes the origin
predicate and Hom ownership and object-agreement observers. These observers
reuse the transversal proofs with actual source ownership and, for object
agreement, accepted normalized input. Lean proves the corresponding constructor
retention, Hom ownership, and mapped-object equations.
Public-client checks accept the complete construction and object-agreement
contracts and reject missing endpoint or intermediate ownership, omitted origin
preservation, a substituted transversal, contradictory Hom ownership, and
unaccepted source elements. The coalition inverse and canonical-domain rejection
checks also retain their obligations through the indexed action package.
Stable normalization preserves the source owner, target owner, and complete
join-compatibility certificate of its native inclusion. Structural owner summaries
agree with the actual inclusion through the transversal and ordered layers, and
the normalization packet retains those summaries through identity removal and
reassociation. The identity proofs consume the lower layer's checked public
certificates explicitly. The owning composition lemma joins the second arrow at
the first arrow's recovered native target witness, supplying the composed Hom
observers' ownership premises. Lean proves the matching three-stage inclusion
and owner-preservation equations. Public-client checks accept ownerless identities
and owned normalized compositions, and reject changed endpoints, incompatible
joins, missing constituent ownership, a substituted middle witness, and false Hom
object-agreement conclusions.
Lean's raw forward, partial-inverse, and path normalization theorem is checked.
The Haskell normalization packet also carries a pointwise native-action
certificate relating its result to the original tree. Identity-law
records retain the caller's endpoint indices, and reassociation uses the public
transversal and native execution laws. The public
`composeStableAtlasTransversalsRetains` observer exposes these three execution
obligations together. Complete module verification checks 1,179 constraints and
refreshes the public facade. Four stable public-client baselines and twenty-one
rejection cases cover native execution, native ownership, coalition ownership,
and coalition code composition. The raw execution check explicitly observes the
intermediate public map before applying the path-acceptance equation. The
underlying transversal execution checks also pass. Fourteen focused core runtime
tests pass, including both stable identity positions, reassociation, primitives
whose native inclusion is an identity-only tree, failed inverse lookups, and
rejected source paths. These execution laws do not discharge derived callers' compatibility and
accepted-input obligations for dependent data-image evaluation.
A primitive stable action stores its source
Atlas together with an insertion restricted to that Atlas's valid canonical
coalitions. The stored forward function is exactly the coalition mapper, and
every successful inverse result satisfies the same source-domain condition,
including on inputs outside the forward image. Primitive assembly also retains
the canonical mapper's actual target Atlas and a checked certificate that every
accepted source maps to a valid canonical coalition for that owner. The inverse
continues to accept all raw target records; its off-image behavior is unchanged.
Lean derives the matching target-validity certificate from the retained forward
equation. The declared extent target and the mapper's retained target remain
separate ownership obligations until their value-level correspondence is proved.
Complete-owner equality transfers both cached coalition validity and the canonical
origin through the public `coalitionOwnersAgree` interface. The checked
`stableActionNextSourceValid` lemma uses the first action's retained target
certificate and this owner equality to establish the second action's full source
domain. Its premise names the actual mapped target, independently of the declared
extent target. Lean proves the same transport of the canonical coalition carrier.
Rejection checks require complete-owner equality, valid cached source data, and
the canonical source origin, and reject replacing the actual mapped target with
the declared extent target.
Stable syntax exposes its actual source and mapped-target owners through the
public interface. Its composition normalizer preserves both endpoint owners and
an equivalent recursive compatibility certificate when removing identities and
reassociating composites. The certificate requires compatible constituent trees
and equality of the actual intermediate owners whenever both are present. Lean
proves the corresponding normalization theorem for the retained primitive syntax.
Public-client rejection checks prevent dropping either constituent certificate
or the actual join equation, contradicting compatibility, or replacing either
retained endpoint owner.
The public `withStableAtlasTransversalCoalitionInsertion` eliminator retains
canonical source and target domains through primitive, identity, and composition
cases. Its callback receives the actual source Atlas and its endpoint equation.
Identity preserves the supplied target owner. Composition recovers the second
action's source owner and uses it as the first action's target, with recursive
compatibility supplying the actual join equation. A concrete owner-and-insertion
record retains both domains across indexed constructor cases; its ownership
predicate is carried through the callback before opening the record.
The internal domain-transport helper retains the identical insertion. Scoped
identity and composition helpers retain equality with `identityInsertion` and
`composeInsertions`, respectively. These exact helper equations support the
observations through the complete interpreter.
The same record retains forward and inverse code functions and checked
pointwise equations relating them to the stored insertion. Primitive code
observations use the public canonical decoder and the actual stored callbacks;
identity observes `Just`, and composition uses the same partial-inverse
composition operation. Both equations survive owner transport and every
indexed constructor case. The public `stableCoalitionInsertionData` constructor
retains the supplied complete owners, both canonical domains, and the recursive
code observations. `stableCoalitionMap` projects its insertion directly, so
the public forward and inverse observation proofs refer to the executed map.
The canonical decoder round trip proves that equal codes recover equal complete
coalition records; optional codes also distinguish failed inverse lookups.
Canonical code equality therefore determines the complete dependent payload
and cache. Lean proves the matching
observations and injectivity on the canonical and optional canonical carriers.
Public-client checks establish both mapping and inverse recovery through the
exposed interface. Rejection checks require recursive compatibility, the actual
terminal owner, both parts of canonical source validity, and canonical inverse
inputs; they reject substituted source ownership and noncanonical inverse results.
The source refinement constrains every successful inverse result. The scoped
carriers therefore retain complete-owner agreements; a forward-only path
condition cannot replace that contract. Primitive inverses, failed lookups, and
off-image lookups keep their supplied behavior, and compositions use the checked
partial-inverse composition operation.
Lean's scoped interpreter restricts each retained primitive insertion to canonical
coalitions, composes those insertions, and proves equality with the existing
stable carrier interpretation in both executable directions.
`stableCoalitionMap` and `coalizingFunctorHom` use this scoped execution path
through the exposed interface. Their checked contracts take the actual source
and target Atlases, require recursive compatibility and matching endpoint
owners, and retain both canonical domains in the resulting insertion. For an
identity-only arrow, the supplied complete owners must agree. The object action
also retains its canonical coalition carrier. Witness-based assembly obtains
the target Atlas through the public witness eliminator. Lean transports the same
scoped insertion between equal complete owners and proves heterogeneous equality
of the entire insertion. Public-client checks verify forward and inverse domains
and reject missing compatibility, endpoint ownership, cached validity, or
canonical-origin evidence, as well as noncanonical successful inverse results.
The stable normalizer returns its syntax and checked pointwise forward and
inverse equations in one package. Identity removal and reassociation preserve
both complete endpoint owners, recursive compatibility, and both scalar code
observations. Composition projects that same normalization result; its public
code laws recover the package's certificates.
The Coalizing identity law preserves the complete canonical record and returns
that record from the inverse. Its owner-indexed identity map specializes the
public stable interpreter. The composition laws equate the normalized map with
successive execution and equate every inverse lookup with the two constituent
lookups in reverse order, including failure at either stage. Canonical code
extensionality turns the checked scalar observations into these record equations.
Lean proves the matching equations for the scoped insertion and connects it to
the stable carrier interpretation. Public-client checks recover these equations
through the exposed interfaces and reject reversed code composition, changed
forward or inverse results, missing canonical input, and missing middle-owner
evidence. The focused core regression exercises both identity simplifications,
reassociation, successful inverse recovery, and failure at either inverse stage.
Higher-level assembly and representation obligations remain separate from these
pointwise equations.
The exposed `DomanialInsertion.Core` interface checks the composed forward
equation and both partial-inverse cases: failure of the second inverse is
retained, and its successful intermediate is passed to the first inverse.
Lean proves these same equations for arbitrary target inputs. These generic
composition laws require the stable-domain bridge and its complete-owner
premise when the intermediate accepted carriers have different presentations.
The public inverse callback retains source ownership through the full stable
syntax. Its hidden function package stores the source Atlas and an inverse
whose every successful result is a valid canonical source, including for raw
targets outside the forward image. Identity retains the caller's target owner.
Composition retains the first inverse's owner and uses the same checked
partial-inverse composition helper as ordinary domanial insertions. The package
is built independently of a target lookup. The callback requires a valid
canonical target, supplies a valid canonical source, and preserves failed
lookups. Lean proves that this observation agrees with the existing carrier
insertion's partial inverse for every canonical target. The scoped insertion
also checks its forward-domain contract. The public Coalizing API retains both
owning domains and checks its identity and composition equations on those domains.
Lean accepts a stable
primitive's explicit inverse on canonical coalition records and transports it
through the covered-value equivalence. Returning to the record carrier recovers
the exact forward map and supplied inverse, including failed lookups. Identity,
composition, the left-inverse law, and interpretation into the written stable
coalition map hold on that record carrier. Certified
elimination also proves that rebuilding from the recovered datum and witness
returns the exact original coalition record. Canonical-code uniqueness proves
construction independent of the supplied coverage witness in both languages.
Equal dependent views reconstruct equal canonical carriers. The checked view
source law and constant-datum reconstruction transfer this equality to the
Dominion value projection without exposing private constructors to clients.
Negative checks reject elimination without owning
validity, substitution of the stored witness, changed coalition origin or rank,
and loss of the decoder's payload-validity certificate. Coalition Dominion guards
reject ranking without owning validity or the canonical origin, a decoding result
different from the stored record, invalid or non-origin decoder payloads, and
the claim that every candidate decodes successfully.

Coalition datum transport requires an owning target and the stored source's
page-order and trace-transport conditions. Its checked result belongs to the
target carrier and retains the coalition's cached origin rank. Coverage transport
uses the same certified witness: a shared checked equivalence relates coverage
before and after an Atlas data arrow. The Dominion-inclusion component requires
valid canonical coalitions with those transport conditions from its forward
callback, and its insertion retains target-carrier membership. Its separately
supplied component inverse still handles uncovered target data. Lean models the
same arrow conditions, certified inputs, and transported rank. Negative checks
reject missing target ownership or arrow evidence, a changed origin rank, loss
of coverage for the transported datum, and an inverse that drops every image
even when all forward-input conditions are supplied.
Coalition's checked covered-element conversion retains its source and witness
origin rank. The reverse conversion transports the covered datum to the owning
origin, retains that witness's rank, and computes the canonical cache through the
checked constructor. Equal cached origin ranks imply equal canonical coverage
codes; the checked finite decoder then identifies the complete records. This
extensionality law proves exact record recovery for a coalition converted to
covered data and back in both languages. `Coalition.Element` is the exposed interface; its checked
carrier implementation is separate from transversal assembly, allowing the
forward mapper to use both checked conversions. The transversal's checked image
eliminator supplies its actual target owner. `withMappedCoalitionElement` uses
that owner for canonicalization and retains target validity and the canonical
origin for its callback. `mapCoalitionElement` erases this callback boundary; it
takes only the source Atlas and transversal, since the target comes from the
certified image. This raw-result wrapper also checks owning validity and the
canonical source origin. Stable primitive construction retains that domain in
its insertion record instead of reflecting a weaker imported mapper signature.
Lean models the stored insertion from certified source records to raw target
records, including its inverse on arbitrary raw targets. Restricting the target
input to certified records recovers the existing categorical insertion with
the exact forward map and inverse. Lean uses the same callback path and proves
its equality to the record-level forward action.
Consumer-level rejection checks import only the exposed interface and reject
missing owning validity, changed origin or witness rank, equality without equal
ranks, and a round trip that changes the stored record.

Finite coverage decoding retains source-datum membership and coverage of that
exact returned datum. Its public interface can package the result as a covered
page element. Ordinal and coverage enumeration share one total Cantor pair and
finite-list codec, with both inverse laws and the decreasing bounds checked in
LiquidHaskell and Lean. Both languages check an inclusive bounded coverage search
and its least-match law. A covering witness supplies a checked successful
encoded candidate. The public rank operation searches only through that candidate;
LiquidHaskell checks termination and successful decoding, and Lean proves equality
with the least rank. The interval search and its least-result, trimming, and
uniqueness laws are shared predicate-based operations in `NaturalSearch`.
A canonical code is the successful rank selected by searching through that code;
two canonical codes for one datum are equal. The public rank operation retains
this certificate, and a public finite decoder recovers coverage evidence at an
already certified code. These laws are checked in both languages. Charter retains
the datum and its canonical code. Checked introduction, witness recovery, and
cache extensionality make equality independent of which final-region witness
establishes coverage. Local pullback
matches a requested datum exactly when their origin images agree. Consequently,
equal origin images have identical successful-code tests and identical canonical
codes. The public transport law derives this equality for every valid Atlas data
arrow using origin-rank preservation. The finite search's pointwise-congruence
law and the decoder argument are checked in both languages. Charter construction
stores this code, and its checked data-arrow helper preserves it. Transversal mapping
uses target coverage to compute the target Atlas's canonical code. The assembly
contracts connecting these operations remain to be checked.
Encoding first reconstructs the territory occurrence selected by the retained
region's position and transports the datum along its checked arrow before taking
the local rank. The public final-page index lookup and territory reconstruction
retain successful lookup, owning validity, and the requested coordinates. Lean
proves that this reconstruction preserves the mathematical code. Both checkers
prove that unranking the selected region datum and pulling it back through the
source insertion recovers the original source datum when their origin images
agree. The checked position codec recovers the exact selected index, and the
territory eliminator retains equality with the selected region. Together these
laws certify the finite bound in both languages. Charter uses the public finite
ranking and witness-recovery interfaces. Final-page selection retains the requested chain position
through the public page-element and territory interfaces. The singleton case
uses the general fact that a chain with a unique carrier value has position zero;
appended and singleton folios share the final-page lookup and trace-chain
construction.
Focused negative checks reject unproved carrier uniqueness, bounded ranks beyond
the supplied limit, minimality without a successful selected rank, and a changed
final-page position through either the implementation or its public interface.
The reconstruction checks also reject nonfinal input, absent territory lookup,
changed positions, mismatched source origin images, and a shifted region rank.
Witness bounds and finite ranking require evidence covering the requested datum;
validity of an unrelated region alone is insufficient.

The shared Atlas extent module is LiquidHaskell-checked. Its origin-rank
insertion requires explicit page-order and trace-transport conditions connecting
the source to this Atlas's origin. Lean derives these conditions for every valid
full-spine element. The Haskell module checks that each mapped source datum is
accepted by cell membership and that every successful inverse has the requested
rank. Public page lookup retains a typed folio prefix with the original origin
chain and value. LiquidHaskell checks its padding count, the generated trace's
length and origin suffix, and the origin arrow for the resulting page element.
A checked record retains the selected value at its actual position in the
prefix's final chain before the existential index hides its carrier types.
The trace is constructed while that carrier is known and stored with its exact
equality to the prefix's recursively generated padded trace. Its checked
invariants retain the requested page and position, exact trace length, starting
position, and origin suffix through the Atlas lookup callback. The Lean index
record models the stored trace and its equality to that computation. Lookup
walks the owning folio and retains an equation between the returned trace and
that folio's canonical trace lookup. Lean models this selection, proves that
the selected prefix belongs to the original folio, and proves agreement of the
returned trace with the canonical lookup, including unsuccessful lookups.
`PageElementOwnership.indexInFolio_payloadMatches` also proves that native
indexing retains the actual selected carrier, chain, value and genuine-page
index. `indexInFolio_elementAt` identifies the complete optional native result
with the owning lookup, including failure and the full stored cell;
`indexInFolio_roundtrip` reconstructs the exact owning source. The checked-lookup
round-trip correspondence names this native algorithm. Prefix selection keeps
the genuine-page index at `min page (depth - 1)`, including padded occurrences.
These proofs compile in the focused ownership module.
`owning_iff_trace_payload` characterizes arbitrary raw records: canonical trace
validity and complete payload agreement are both necessary and sufficient for
an owning occurrence. Normalization preserves that agreement. The checked
`traceValid_normalized_not_owning` counterexample changes only the cached cell's
genuine-page index, leaving both executable scalar tests true. Public raw
construction and elimination must retain owning evidence; successful scalar
tests alone cannot introduce it. `normalize_eq_origin_of_depth_one` proves
complete normalized uniqueness for every owning one-page folio, including
folios retained by an allocation rather than a chosen canonical presentation.
`PageElements.Ownership` exposes an abstract `OwnedPageElement` containing the
actual domain and original raw element. Its private fields are observed through
checked functions, preventing record-update bypasses. Native lookup retains
the successful `pageElementIndex` equation and the exact `pageElement` result
through its rank-two callback. Origin construction retains the actual origin;
normalization retains the domain and complete cell. There is no public raw
constructor. The `OwnedPageElement` Lean model proves the owning invariant for
each constructor using the native lookup and normalization proofs above.
The native index also retains whether its actual selected prefix is a single
page. `PageElements.Singleton` proves complete cell and normalization equality
before that prefix's carrier is hidden. `singletonPrefixPosition` transports the
scalar position through the original native trace, and `pageElement` retains
the complete origin equation. `OwnedPageElement` stores that equation as a
conditional refinement of its original source. `ownedPageElementSingleton`
exposes it for a one-page domain; normalization preserves it by idempotence.
The domain's origin is observed through `pageElementDomainOrigin`.

The current source closure typechecks. Full proof/interface exports pass for
`PageElements.Singleton` (13 constraints, 3.6 seconds), `PageElements.Internal`
(358 constraints, 14.8 seconds), `PageElements` (27 constraints, 5.3 seconds)
and `PageElements.Ownership` (53 constraints, 7.8 seconds). The native-index,
owned-element and dependent Atlas Lean targets build. The singleton helper's
public baseline and six rejection cases pass in two compiler calls; the owning
package's baseline and ten rejection cases pass in three. All four focused
page-element/Atlas runtime cases pass, including native one-page lookup at
pages 0, 1 and 100, exact chain/value observations, intermediate carriers,
padded normalization and failed lookup. The abstract package remains closed to
raw construction, record updates and scope/object coercions. Both ownership
and singleton helper modules are aligned.
`Atlas.Ownership` matches that package's complete domain with the Atlas's
actual pagination before exposing the original raw source. Its normalization
uses `atlasNormalizationAgrees` to identify the retained package's normalized
source with the exact Atlas operation. The Lean `inFolio` elimination retains
the original source while recovering its owning occurrence; the Atlas model
proves trace validity, normalization and complete cell retention. Both Lean
targets build in 2.7 and 2.6 seconds. The full six-constraint LiquidHaskell check
and interface export pass in 12.1 seconds, reusing all 40 dependencies. The
public baseline and all seven rejection cases pass in 9.9 and 8.2 seconds.
The scoped runtime case observes the actual intermediate chain/value, padded
final cell and singleton origin. This module is aligned. Propagate the evidence
through the transposal action and inverse-law interfaces; their raw scalar
predicates still do not certify an arbitrary dependent payload.
`AtlasTransposal.Element.Ownership` provides the normalized owning input for
that migration. Its hidden constructor retains the actual Atlas and original
native owning source. `ownedTransposalElementAt` requires complete domain
agreement and retains the exact normalization, owner and domain.
`withOwnedTransposalElement` exposes those same values with the normalization
fixed-point equation. `ownedTransposalElementSingleton` identifies the entire
source with the actual one-page origin using `atlasNormalizationAgrees` and
the native ownership law. The Lean interpretation retains the original raw
record in the semantic owning carrier and proves its payload agreement.
The focused Lean build passes in 2.9 seconds; the full 24-constraint Haskell
proof/interface export passes in 16.8 seconds with all 44 dependencies reused.
The public baseline and ten refinement rejections pass in three compiler calls;
four isolated type checks reject raw construction and coercion of the Atlas,
page or data carrier. The scoped runtime case checks intermediate and padded
chain/value retention and one-page origins at pages 0, 1 and 100. This package
is aligned; the existing action-law interfaces do not yet consume it.
Lean proves that every genuine-page entry of the native cached trace is the
prefix's interval transport and every padded entry retains the final position.
The Atlas lookup wrapper requires both a matching origin and the owning-folio
trace equation. Its callback and the merge/sequence resolvers retain
`cellTraceValid` for the selected owner. Native lookup retains its entire
optional trace result, including failure, so the owner certificate implies
both exact trace length and the requested starting position. Both checkers
use these scalar conditions to prove that a suffix arrow reads the target's
position at the target page. Atlas ordering and transposal ordering share the
same Natural-indexed trace lookup; cross-language fixtures include offsets
larger than a machine integer. Negative checks reject omitting either endpoint's
trace shape, using the shape proof without an owner certificate, or dropping a
successful native lookup. Normalization preserves the same owner certificate:
canonical lookup at the clamped page equals lookup at the original page with
its trace trimmed to the owning folio's length. Genuine-page traces stay fixed;
padded traces trim to the exact native final-page trace. The Atlas object and
arrow normalization proofs retain that certificate using the checked equality
between the pagination's cardinality and its stored folio length. These are
scalar trace certificates; derived arrow membership preservation and the full
dependent-carrier assembly still need checked contracts. The cached folio counts are constructor
invariants: an origin has length one and an append increments the previous
length. Negative checks reject malformed counts, missing padding, a trace
that discards the origin or current occurrence, a stored value at an unrelated
position, a forged cached transport trace, lookup that shifts the requested
page, and Atlas lookup without its owning-folio trace equation. A runtime
regression distinguishes folios with the same origin, page sizes, and selected
coordinates but different intermediate transports, including padded pages.
Lean proves the corresponding trace and count laws. The shared Atlas lookup
callback retains the source's origin-arrow condition. Merge and sequence
resolve component cells through this callback, and their membership modules
are LiquidHaskell-checked. Both resolvers consume accepted cells from their
native page chains and retain the component's exact trace, page, and encoded
position. Sequence selection first recovers the member at the native cell's
index, with its list bound and accepted trace, then unpacks that member's Atlas.
Its callback retains the exact owning-member equation. Lean proves that these
accepted-trace callbacks always succeed and agree with component resolution.
Negative checks reject unaccepted native cells, changing the selected member
or component page, discarding the transport trace, and out-of-range indices.
Their full Atlas assembly
still needs the stronger validity and membership-preservation conditions for
data arrows and inclusion callbacks; generative scope alone does not establish
these value-dependent conditions.

Consolidation and opposite transport retain both order predicates through
identity and composition. The opposite wrapper declares invariant predicates,
so subtyping cannot replace the nested map's orders. `Consolidation.Ordered`
retains the actual source and target chains and checks monotonicity against
their executable position comparisons. Its composition requires the exact
middle chain to match. Lean proves that these comparisons agree with the
semantic orders and models the same concrete-chain package. Negative checks
reject changing the opposite wrapper's orders, dropping an ordered-input
condition, composing mismatched chains, and using identity between unrelated
orders. Folio presentations store each prefix and its ordered transition in a
checked `FolioStep` before hiding the preceding carrier. The next page is the
transition's source chain; its target must equal the prefix's final chain.
Origin transport and interval composition retain these exact endpoints.
`withFolioMap` exposes the ordered certificate to its callback, including the
chosen preimage and checked right-inverse law. Native traces use the stored
forward map and preimage. Negative checks reject mismatched preceding chains
and appending a map without evidence for the actual page orders. Native adjacent
trace transport preserves order on both genuine and padded pages. Its checked
consolidation retains the canonical trace carriers, predecessor, and stored
choice of preimage. `restrictedConsolidation` preserves both carrier predicates
through construction. The trace transition requires the actual position
functions to be trace heads; the native chain constructor exposes this equality.
Lean models the same restricted construction and proves native predecessor
monotonicity. Negative checks reject unordered pairs, traces from outside the
owning page, and unrelated position functions. A runtime regression checks
non-default chosen preimages and order preservation across padding.
`Consolidation.Sum` combines ordered component maps while retaining their
forward maps and chosen preimages. Its source and target position functions
must be the corresponding ordinal sums. Both checkers prove the four
same-component and cross-component order cases, including reflection of order
under an ordinal offset. Negative checks reject unrelated endpoint positions,
missing source order, and exchanged summand tags. A runtime regression checks
components with different source and target order types and non-default
preimages. `Consolidation.Reindex` transports the checked source and target
orders through carrier equivalences, retaining both directions of the map.
Merge page transitions sum the native component transitions and reindex them
through the tagged-cell encoding. Checked position transport exposes their
canonical position functions, and endpoint transport retains the actual
preceding page as the transition's exact target. The folio builder appends these
ordered transitions behind a checked singleton origin, choosing the left
component's canonical origin trace for the first transition's preimage.
LiquidHaskell checks accepted carriers, prefix endpoints, positive depth,
length, and termination throughout assembly. Lean proves that the endpoint
chains, forward map, and chosen preimage agree with the mathematical merge
transition. Sequence transitions recursively sum the checked member maps and
retag the cells, preserving both the forward map and chosen preimage. Endpoint
transport attaches the resulting map to the actual preceding page chain.
The folio step's source accessor has a checked endpoint contract and an opaque
logical symbol, so reflected lookup does not unfold an existential carrier's
transition selector. The correspondence inventory records opaque reflection;
negative checks reject false endpoint equations through this accessor.

Atlas data stores its four law witnesses with their refinements intact. The
owning Atlas checks that the stored normalization bounds match its pagination,
and its identity, composition, coherence, and disjointness accessors recover
the corresponding equations for the public data action. Pagination stores one
page-element category and recovers its folio from that category. The shared
extent module uses the retained composition law to prove that transport
preserves origin ranks and accepted cell membership. It also checks that every
accepted cell rank belongs to the extent, and that distinct cells on one
genuine page cannot accept a common rank. The latter proof recovers source data
from the checked inverses, then combines origin-rank injectivity with the
stored disjointness law. Lean's merge and sequence transport proofs reuse these
shared membership lemmas. Merge's executable membership consumes an
explicit resolved-source value: origin, left cell, or right cell. Its checked
source predicate retains the component's origin and owning trace. The component
transport relation allows movement within that component or into the fresh
origin; LiquidHaskell proves that it preserves accepted ranks, including the
phantom datum retag. Lean identifies this relation with its component-arrow
relation and proves the matching preservation theorem. Raw merge lookup returns
the same resolved values and retains their requested page and encoded position.
The shared Atlas lookup exposes its complete optional cell and trace result,
with the callback consuming that same lookup. Its owning-trace certificate also
proves membership in the component's native trace chain. Both checkers derive
native component transport from a suffix arrow between constructed merge
prefixes: equal-page suffixes identify the same native cell by chain-position
injectivity, and earlier-page suffixes follow the stored predecessor recursively.
The owning-folio lookup equation identifies each non-origin raw trace with its
constructed prefix, including prefixes beyond the stored folio's length.
Padded lookup adds the final position to the preceding trace. Both components
are padded beyond the merge's maximum depth, so their predecessor retains the
encoded merge position and the page order type. Successful resolutions of any
raw merge arrow therefore satisfy the component transport relation, including
padded arrows and arrows into the fresh origin. Valid raw occurrences always
resolve: genuine lookup yields an accepted native cell at the requested position,
and padded lookup descends one page before lifting the cell through the native
preimage. The decoder's checked success equation connects this witness to its
existing lookup. Both checkers prove raw-arrow membership preservation, and
the merge data insertion consumes that proof through a checked action module.
The complete raw data-action package retains the actual merge folio, membership
predicate, Dominion callback, and arrow callback. A generic predicate-action
constructor checks the rank-polymorphic packaging before the concrete phantom
data family is supplied. Both checkers establish its identity, composition,
normalization coherence, and disjointness. The shared Atlas disjointness witness
normalizes arbitrary full-spine occurrences before using the stored genuine-page
law. Component origin-rank disjointness therefore applies to padded pages inside
a deeper merge. The checked merge constructor consumes all four callbacks through
the public predicate-based Atlas constructor. Its pagination continuation retains
the accepted final native-cell type. Lean assembles the corresponding raw action
and laws into a canonical Atlas. Raw cell lookup agrees with component resolution,
including padded occurrences. The canonical accepted carrier and indexed merge
carrier are equivalent without changing stored data; this equivalence preserves
ranking, optional unranking, forward maps, and partial inverses. Their data
functors are naturally isomorphic, and the raw construction has a rank-preserving
isomorphism to the written bouquet Atlas. The Haskell inclusion certificates
still need verification.
Negative checks reject missing padding bounds, unaccepted native cells, missing suffix transport,
missing owning-lookup or target-owner evidence, a data insertion without both
owning traces, an unaccepted source datum, unrelated encoded positions or resolver
coordinates, disjointness applied to the
same cell and extent membership without an accepted source rank. The correspondence
inventory includes the logical predicate and refinement-type aliases used to
state these contracts. Atlas actions retain their native folio domain and a
first-order membership package. Lookup requires a valid occurrence in that
domain; transport requires valid source and target occurrences. The stored
Atlas action's domain must equal its owning pagination, including its
normalization bounds. Object Dominions and both directions of data insertions carry the appropriate
cell predicate. Atlas laws quantify over accepted data. Merge and sequence
store their membership predicates through the restricted-action constructor.
Extent and territory packages retain a `MembershipDominion`, so existential
elimination does not widen its carrier to the ambient Haskell type. Coherence
uses the identity insertion on this accepted carrier, with a checked equality
to the stored normalization action. Lean interprets the raw membership package
as a canonical indexed Atlas. Native lookup agrees with the canonical full-spine
trace, so every canonical occurrence satisfies the stored domain predicate.
Normalization preserves that predicate. The interpretation requires the same
folio ownership equality as Haskell's Atlas constructor, and supplies the
lookup and transport certificates from those proofs. Valid occurrences with the same genuine cell
have equal normalizations, so the accepted family follows from folio validity
without an extra assumption about the supplied predicate. The bridge transfers
all four Atlas laws and preserves ranking, decoding, forward transport, and
partial inverses. A natural isomorphism connects its data functor to the runtime
accepted-carrier functor. Merge and sequence reuse the shared carrier
equivalence operations for their indexed Dominions and insertions.
The merge page-chain constructor restricts each component carrier to the exact
trace returned by that component's native folio lookup. Native lookup succeeds
exactly below the selected page's ordinal and retains its starting position.
The trace chains are summed and retagged through a checked carrier equivalence
that explicitly retains target membership. Lean proves equality of this native
construction with the merge page model, including the executable decoder, and
identifies each native trace chain with its original dependent page. Negative
checks reject a false carrier equivalence and either trace-chain carrier being
widened to arbitrary raw traces. The checked predecessor drops one transport
step and preserves membership in the preceding page of the same component,
including across genuine and padded pages. Its checked preimage follows the
stored choice of preimage in each genuine transition and duplicates the final
position on padded pages. The result belongs to the next page and its
predecessor is exactly the original trace. Lean identifies both operations with
the dependent page transport and its chosen preimage. Haskell merge folio
assembly retains these checked transitions. Its transition interface also exposes
exact stored forward and chosen-preimage functions: the forward map is the
component-tagged trace predecessor, and the inverse follows the same component's
stored choice. The native trace consolidation, sum, and reindex interfaces retain
these equations through endpoint transport. A shared checked function-replacement
operation proves pointwise equality with both stored functions and preserves the
exact page chains. Lean proves that this replacement is equal to the original
consolidation, including its chosen inverse. The scalar consolidation accessors
have checked equations to their stored fields and opaque logical symbols, keeping
polymorphic selectors out of clients' proof unfolding. Full merge Atlas assembly
still requires checked data-transport and inclusion certificates. Sequence page chains
use a checked recursive sum of the members' native trace chains. Each cons step
preserves the first member's trace carrier and increments the tail's member
tags through a checked equivalence. The empty tail has an empty accepted
carrier. Canonical position transport retains the recursive ordinal-sum
formula. Lean proves equality with the finite sequence page chain after carrier
translation, including the decoder and rejection of out-of-range positions.
The exposed member interface retains the owning folio's trace membership,
page order, origin, predecessor, and chosen preimage, including padded pages.
Sequence origin selection uses its first member's canonical origin trace.
Negative checks reject arbitrary raw cells, changing a preimage's owning member,
unrelated transition positions, and encodings that discard accepted carriers.
The complete sequence folio is LiquidHaskell-checked: the maximum member length
is positive, the first chosen cell belongs to its page, and every append retains
the correct accepted carrier, prefix length, and exact preceding endpoint.
The recursion terminates at the prescribed depth. Merge and sequence share
checked origin-collapse, page-append, and tail-recursive prefix-extension
operations. The extension interface retains each page's accepted carrier,
canonical position function, actual preceding endpoint, and exact resulting
length. Appending preserves lookups at every earlier genuine page; lookup on the
new page returns the trace obtained from its stored transition. The shared
extension proves that every lookup within its supplied prefix remains unchanged,
including a prefix obtained by stopping the same extension at an intermediate
depth. Both Atlas constructors expose their actual finite prefixes and reduce
genuine-page lookups in the completed folio to the corresponding prefix.
Accepted native cells on appended pages resolve to that prefix's exact transport
trace; the singleton origin has its separate checked lookup law. The initial
merge and sequence pages use a shared origin-extension certificate retaining
their accepted carrier, length, canonical position, and exact two-entry trace:
the native cell position followed by the fresh origin's zero position. The
singleton chain exposes a checked position law, and the folio certificate derives
its initial trace from the existing trace-length and origin-suffix laws. Both
constructors expose this base case for their actual finite prefixes. The shared
extension identifies its final trace with
the last stored transition into the preceding constructed prefix. Merge and
sequence specialize this to the canonical cell position followed by the preceding
prefix's trace of `previousMergeCell` and `previousSequenceCell`, respectively.
Sequence member transitions, recursive sums, carrier reindexing, and endpoint
wrappers retain the exact predecessor and chosen-preimage functions. A shared
head/tail mapping operation handles both directions of the indexed-cell encoding;
its function replacements have checked pointwise equality with the original maps.
Lean models the same tail-recursive extension and proves equality with the
structural finite-prefix builder, including transition maps and chosen preimages.
Extending by one more page is exactly the corresponding append, yielding the
same trace equation. The component assemblies
specialize this shared operation. Lean proves equality of the
native sequence transitions, chosen preimages, and assembled finite folio with
the sequence model, including agreement of the recursive maximum with the
specified depth. Negative checks reject malformed prefixes, page-zero
transitions, unaccepted native cells, padded pages used as genuine pages,
intermediate prefixes beyond the final depth, substituted cell traces,
incorrect initial or recursive prefix-trace heads, and identity substitutions
for sequence transitions.
The nonempty-member-list adapter has a checked positive-length
contract and an opaque logical symbol; its constructor decomposition is checked
without exposing foreign datatype selectors to downstream reflection.

The shared Atlas native-trace lookup retains the exact trace, page, position,
and origin evidence in its callback and guarantees success for accepted traces.
Merge resolution decodes the native page chain used by its folio assembler,
then consumes the tagged component trace through this lookup. Its callbacks
retain the component tag and the component-page and merged-position equations.
Lean proves that this native lookup succeeds and returns the same component
cell as the component-resolution model. Rejection checks prohibit unaccepted
traces or cells, substituted traces, and shifted component pages.

Consumers must import exposed interfaces rather than another component's
`Internal` or `LiquidInternal` module. The primitive interfaces are `DatraOrdinal.Laws`,
`Chain.Sum`, `Chain.Position`, `Chain.Singleton`, `Consolidation.Core`, `Consolidation.Ordered`,
`Consolidation.Sum`, `Consolidation.Reindex`, `Consolidation.Endpoints`,
`DomanialInsertion.Core`, `Folio.Presentation`, `Folio.Assembly`, `PageElements.Structure`,
`PageElements.TraceChain`, `Atlas.Morphism`, `AtlasMerge.Assembly`, `AtlasMerge.Data`, and
`AtlasSequence.Data`, `AtlasSequence.Member`, `AtlasSequence.Page`, and `AtlasSequence.Assembly`.
Their definitions and refinement contracts are checked in
the exposed modules, including the logical record selectors used by clients.
The alignment checker enforces the `LiquidInternal` boundary in the library,
tests, and application. Cross-component `Internal` imports are also prohibited; all library, test, and
application consumers use exposed interfaces. The
merge modules use public component interfaces, including checked pagination and
Atlas constructors and a prefix-lookup wrapper that retains the success and
position contracts. Private implementation imports belong within their owning component.
The public `Pagination.paginationFromPageElements` constructor retains the
existing occurrence category and its scope. Generative pagination delegates to
the public page-elements allocator. Fixed folios use `PageElements.Construction`:
a pure class instance chooses the entire folio, and a nominal scope records the
recipe and both carrier types. Its checked constructor preserves the exact
recipe folio. Dominion inclusion and ranked Dominion paginations
use this interface. Runtime chains allocate pagination and Atlas owners once
through the public generative constructors. Chained Dominion handles retain the
chain, Dominion, and Atlas together; coverage, maps, and traversals reuse them.
Generic indexed maps expose the retained handle through an existential callback.
Range values retain their construction alongside their bounds, and their nominal
scope records both owners and the element membership tag. Canonical super-ellipsis
rank witnesses supply a fixed chain-and-Dominion recipe. No derived construction
uses the deleted scoped pagination allocator.
Lean models the fixed recipe and proves that pagination wrapping preserves its
folio and valid elements. Rejection checks enforce scope and recipe separation.
External-client guards reject escaped chained or indexed owners, mixed Atlas or
pagination scopes, and coercion of elements between different owning ranges.
The alignment checker rejects cross-component private imports on every run.
Dominion inclusion retains a generatively allocated Atlas in an abstract nominal
owner. Its coalition maps, hom equivalence, and traversals reuse that owner.
Dot uses a fixed `CanonicalDominion` instance through `Atlas.Construction`: the
complete presentation has no runtime configuration, and its nominal scope
records the recipe and every presentation index. Lean models allocation of this
fixed presentation. The inclusion's fixed recipe, one-page presentation, and
coverage helper are checked. Its retained owner stores the one-page certificate,
constant membership, and identity insertion action. Generative and canonical
allocation preserve the exact raw presentation through the exposed presentation
and fixed-recipe interfaces. Lean retains this raw allocation before interpreting
its accepted carriers; the Dominion owner certifies both directions of the
constant insertion. Its carrier equivalence recovers the original constant value
and commutes with normalized forward maps and partial inverses. Fixed Atlas scopes retain the recipe and every presentation
index, and their allocator exposes its defining equation and exact presentation
and pagination preservation. The public folio observation retains its equality with
the owning pagination's folio. The inclusion's Atlas-map constructor supplies its
one-page coverage through the checked public `AtlasMap` constructor, which retains
the origin, owning-trace, and accepted-datum conditions on its callback. Lean models
both allocation paths and proves coverage for the resulting Atlas map. A public
Atlas lemma relates datum membership to the retained presentation's normalized
action. The Dominion helper uses it to prove that every constant datum is
accepted. Coalition-element construction is checked through the public coalition
constructor with that membership fact, the canonical origin's owning trace,
and one-page coverage. Lean packages the same origin datum with its canonical
coverage code as a certified coalition element. The constructor retains the equation that
reading the constant datum recovers the original value. This checks the
value-to-coalition insertion, including its exact forward function, inverse,
and left-inverse law, in both languages. The isomorphism uses this checked
insertion. Coalition's public `Eq` compares cached origin ranks. Canonical-code
uniqueness and the fixed origin make equality of certified coalition values
imply equality of their stored records. Lean proves this extensionality law and
the allocated owner's reconstruction law, then packages the constructor and
value projection as an equivalence on the canonical carrier. The reverse
insertion reconstructs the exact canonical carrier in both languages.
Haskell checks both insertions and the public isomorphism package, including its
left- and right-inverse eliminators. Their contracts retain owning validity and
the exact canonical origin. The construction helpers preserve these two carrier
conditions separately when instantiating the insertion datatype. The larger
hom-correspondence assembly still needs checked contracts.
Ranked Dominion construction allocates an Atlas through the public generative
constructor. A retained handle ties the supplied Dominion to that exact Atlas;
coverage, maps, and insertion traversals reuse it. Its region decoder uses the
checked `Dominion.lookupRank`, which accepts a candidate only at its forward rank
and preserves decoding at every inhabited rank. Both cell Dominions have checked
Haskell contracts through `RankedDominionAtlas.Data`. Lean proves the complete
normalized action and its Atlas interpretation, coverage, coalition equivalence,
and insertion traversal. Haskell checks the cell action and its connection to
owning page arrows, including all four presentation laws. The retained owner
preserves the exact presentation and both normalized insertion directions.
Coverage selects the region at the original Dominion rank and certifies the
source datum through the common origin. Coalition and traversal contracts are
still partial.
The public Dominion constructor and insertion core retain both supplied
executable functions in their checked result contracts. `DomanialInclusion.Data`
checks the constant carrier's rank, raw decoder, round trip, and identity
insertion, including its inverse. The raw decoder preserves off-image results
exactly as supplied by the original Dominion. The coalition-dependent assembly
uses this exposed carrier interface. Public page allocation likewise carries
the input-folio equality through its callback; pagination preserves that owner.
Rejection checks prohibit changed ranks, discarded successful decoder results,
changed identity data, discarded identity inverses, and substituted allocation
folios. `DomanialInclusion.Presentation` checks the complete constant action's
normalized identity, composition, coherence, and disjointness laws, retaining
the supplied pagination and action in its result. Disjointness requires a
one-page folio and uses the checked fact that valid transport within one page
preserves position. Lean uses the same argument in the inclusion's actual data
assembly. Its fixed recipe has a checked class-method contract guaranteeing one
page, and the actual presentation caller checks that premise. Lean models the
predicate-action package, its accepted carriers, and both executable directions;
erasing the always-true membership proofs gives a natural isomorphism to the
constant functor used by the inclusion interpretation. Ranking and decoding,
including off-image decoder results, agree through this carrier equivalence.
The checked coverage helper uses the normalized source as its final region and
transports the witness back along coherence. Lean's inclusion coverage theorem
uses the same cached-witness construction. Rejection checks require a one-page
owner, a valid owning trace, and accepted data. The coalition equivalence and
hom-map assemblies still need their full contracts checked. The inventory records refined instances, and the trust gate
rejects assumptions nested inside their method signatures.
Merge, sequence, the empty Atlas, and Dominion inclusion share the checked
singleton-chain constructor. Lean uses the same singleton chain and the common
carrier-reindexing operation in its derived folios.

Merge and sequence components use a shared origin-rank insertion. Its inverse
checks the candidate's forward rank, because Dominion unranking and insertion
preimages may return arbitrary candidates outside their images. LiquidHaskell
checks the rank insertion's round trip and inverse soundness. Lean identifies
its accepted ranks with the semantic image Dominion and proves rank preservation;
Atlas cell and extent membership use this operation. Identity, composition,
and induced source rankings are checked in the insertion implementation module;
the public Category instances delegate to those operations. Lean also models
the opposite insertion wrapper and its reversed composition. The merge's tagged
data, parity decoding, and membership invariant have an executable model for
each successful cell-resolution branch. Its Dominion is equivalent to the
semantic root-map image, preserving ranks. Data arrows commute with that
interpretation, preserve identity and composition including their stored partial
inverses, and both inclusion components satisfy naturality. The finite merge
folio stores tagged full traces, builds the component pages by a checked chain
sum, and appends them behind a fresh singleton origin. Its page order agrees
with the written bouquet pages; adjacent transports and their chosen preimages
agree with the component consolidations. Its stored and semantic lengths agree
with the bouquet length. The cell resolver gives an equivalence between actual full-spine
merge occurrences and the fresh origin plus left/right component occurrences.
Both inclusions resolve back to the exact source occurrence, including padding,
and satisfy their page-number and ordinal-position equations. Stored-page
resolution preserves every actual page-element arrow, is invariant under
normalization, and agrees with full-spine resolution on normalized occurrences.
Checked position lookup recovers valid occurrences without choice. The merge
Atlas has a computable genuine-cell data family and checked identity,
composition, coherence, and pagewise-disjointness laws. Its normalized data
action commutes with the semantic root-image interpretation and preserves ranks.
The finite page equivalences intertwine every interval map and induce mutually
inverse functors between the finite element categories. Runtime membership
accepts exactly the ranks in the corresponding written bouquet data fibre;
the resulting rank-preserving data equivalences are natural. Together these
give an isomorphism from the complete executable merge Atlas to the written
bouquet Atlas, including both inverse laws. The canonical inclusion object
maps use checked full-spine page lookup, with proved normalized object
insertions. Their optional inverse decoders have round-trip and inverse-soundness
laws and reject the opposite component. Prefix ordinal subtraction has an
exact coefficient model and a checked relation to sum-interval subtraction.
Both inclusion object maps agree with the written finite inclusions and have
normalized arrow certificates. Their dependent data insertions accept exactly
the source cell ranks, including padding pages inside a deeper merge, and
satisfy normalized naturality. The resulting executable morphisms and checked
object inverses assemble into complete transposals. A common-page transport
argument proves strict-order preservation for both inclusions, giving executable
ordered transposals. The written bouquet has canonical inclusion morphisms
whose data components are the tagged origin images. Both complete executable
inclusion morphisms, including the ordered wrappers, commute with the merge
interpretation isomorphism and these written inclusions. Haskell assembly
certificates remain to be checked. The merge's
shared datum module is LiquidHaskell-checked: parity decoding and retagging
preserve ranks, retagging round trips, and membership-filtered unranking is
sound and round-trips accepted data. The checked module packages a Dominion
on that restricted carrier and an insertion between accepted-data carriers,
requiring explicit preservation of the target membership predicate. The merge
assembly uses these constructors. The datum's nominal cell role prevents
coercion between distinct cell identities. The Atlas assembly still needs to
establish and retain those membership preconditions for its dependent data
family, including the membership-preservation witness for each data arrow.

Sequence has a checked finite-member datum model. Its radix encoding is
`memberCount * originRank + memberIndex`; decoding requires a positive member
count, and its round-trip theorem requires a member index below that count.
LiquidHaskell checks these conditions, membership-filtered decoding, and the
restricted Dominion constructor. The runtime sequence uses this constructor
and a checked membership-preserving data insertion, with a nominal datum cell
role. Lean models the corresponding finite family of source cells, proves
that membership implies a bounded member index, and supplies data-action
identity, composition, and member-component naturality laws. Its accepted-data
carriers have rank-preserving equivalences with images in the finite tagged
sum of member extents, and the data action commutes with these equivalences.
The sequence folio has a computable finite ordinal-sum page chain, tagged
transport traces, adjacent consolidations with checked preimages, and the
maximum-depth finite spine. The prefix accumulator and optional-subtraction
member scan have exact roundtrip, soundness, bounds, and ordering laws.
Padded-page lookup preserves the requested full-spine page number. Resolving
a sequence occurrence and rebuilding it from its member occurrence are inverse
operations; canonical member objects satisfy their page and prefix-position
equations. Binary merge and sequence share the finite-prefix folio constructor,
structural page indices, interval-resolution and pagewise-separation proofs,
and padding/cast lemmas. Every sequence arrow resolves to a checked member
transport or to the fresh origin. The stored resolver is invariant under
normalization and agrees with full-spine resolution on normalized occurrences.
The sequence Atlas has a computable genuine-cell data family and checked
identity, composition, coherence, and pagewise-disjointness laws. Its data
action commutes with the tagged root-image interpretation and preserves radix
ranks. Canonical member inclusions have checked object lookups, optional inverse
round trips and inverse soundness, and reject objects from other members. Their
normalized arrow maps preserve the actual sequence intervals. Their dependent
data insertions accept exactly the source ranks, including padding inside a
deeper sequence, and satisfy normalized naturality. These assemble into complete
executable ordered transposals. Merge and sequence share the clamping and
constant-page-shift order proofs. The semantic finite-family
folio uses lexicographically ordered tagged member cells, componentwise
consolidations, and one fresh singleton origin. Its finite sums retain the
ordinal chain bound. Executable page equivalences preserve order, identify the
maximum depth, and commute with every finite interval. The resulting element
functors are mutually inverse. Merge and sequence share the general finite-folio
comparison construction. The semantic sequence data functor uses images in the
finite tagged union of member extents. Its identity, composition, and pagewise
disjointness laws are checked. Bounded executable data membership agrees exactly
with the ranks in each semantic cell; quotient/remainder decoding gives a
rank-preserving data equivalence. Together with the folio comparison this proves
a complete Atlas isomorphism. The canonical member morphisms, including their
ordered-transposal presentations, commute with this isomorphism. Merge and
sequence share the rank-preserving Atlas comparison and origin-membership proofs.
The runtime Atlas assembly
must also establish the membership conditions and arrow-preservation evidence
required by its checked helpers.

Charter's higher-level map and adjunction assembly carries checked LiquidHaskell
contracts, including propagation of coverage and inverse certificates across
the public entry points. Its final current-source proof refresh remains open.
Cached construction, witness recovery, canonical equality,
and both directions of data insertion have checked helpers. Data preimages check
the actual forward image before retaining a target's cache; successful preimages
are certified to map back to the requested charted datum. Assembly uses those
checked constructors and insertions through `Charter.Data`; the raw datum/code
constructor remains hidden by that exposed interface. Identity, composition, coherence, and disjointness
have pointwise laws for whole cached values. Their proofs use the public Atlas
law observers and canonical-cache extensionality. The public normalization arrow
retains its owning trace and exact endpoints. Checked normalization equalities connect
Atlas operations to their owning PageElements operations; the exposed interface
retains the final-page bound and unchanged cell position. Normalization preserves the whole
Atlas data insertion, both coverage-code predicates, Charter membership, and
the complete transported cache. The origin-rank normalization correspondence
links the checked rank-preservation proof. The action package retains the
canonical membership predicate and the exact Dominion and insertion callbacks.
Assembly delegates all four constructor laws to normalized-insertion helpers
whose inputs require membership at the normalized source. Lean packages the
cached action on genuine-cell indices and proves that this change of index
preserves ranking, decoding, forward mapping, and partial inverses. Its complete
cached Atlas has a natural data-functor isomorphism to the covered-value model
and a whole-Atlas isomorphism to the written covered-subtype definition. The
Haskell presentation assembly is checked through the public `AtlasPresentation`
constructor, retaining the owning pagination and the exact certified action. Its
normalized laws use the explicit normalization equalities. Stable object
allocation uses the exposed `Atlas.Construction` interface. A pure construction
instance fixes the data-family recipe, and the recipe together with the original
owner determines the nominal output scope. The generic allocator retains the
exact presentation supplied by that recipe. Charter's checked allocator retains
its pagination and canonical cached action, and its public membership observer
equates acceptance with the original owner's cached-data predicate. Lean proves
the matching characterization of the allocated carrier. The cached Dominion
retains its exact rank and finite decoder; public allocation observers identify
the cell rank with the retained coverage code and the normalized Atlas insertion
with the complete cached-data map. These equations are proved in both languages.
The origin encoding of a cached datum is its retained code. Coverage assembly
decodes the original witness, wraps its final-region datum with a canonical
code, and proves that the source and region codes agree. It constructs coverage
for the actual allocated cached Atlas, then uses that guarantee to construct its
Atlas-map object while retaining the allocated owner. `Charter.Allocation`
exposes the checked allocator and carrier observations; the owning coverage
implementation consumes that interface. Lean's corresponding construction uses
the cached Atlas and finite witness decoder directly.
The counit morphism consumes the actual allocated membership predicate,
including normalization of raw occurrences. Its projection retains the original
accepted datum, and its component retains the supplied checked inverse. Composing
with the certified identity component preserves the defunctionalized target
index. `Charter.Counit` checks the page law and normalized naturality and retains
the exact source owner, target owner, object callback, and complete component
family. Lean proves that this assembled cached morphism interprets to the written
counit through the cached-carrier isomorphism. Its object action retains the
complete normalized occurrence. The checked object preimage accepts exactly
genuine original elements, returns genuine allocated elements with the same
occurrence, and recovers each source element after the forward action. Lean
checks the corresponding raw inverse and its agreement with the cached
morphism. A shared occurrence lemma supports both the object inverse and the
order proof. The order proof retains the exact Boolean comparison for every
pair of genuine allocated elements. `Atlas.Morphism.Index` retains the owners
and the complete action through explicit object-index evidence. Its private
existential identity package stores the actual action, including both component
functions; equality of packages identifies the entire action when its carrier
types agree. Component operations use the owner-aware insertion interface, so
index transport does not expose an inverse on arbitrary raw data.
`OrderedAtlasTransposal.Action` keeps the morphism, object inverse, and order
certificate in one checked packet, transports it through that evidence, and
builds the native ordered arrow with its exact included morphism, map,
preimage, and domains. The runtime counit delegates its entire ordered-arrow
construction to `Charter.Counit`; its contract identifies that exact native
construction and both allocated owners. Lean relates the packet's ordered
interpretation to the cached counit. `Charter.Counit.Coverage` proves coverage
of the actual normalized image with the retained cached witness, and
`Charter.Counit.Transversal` assembles the checked transversal.
`Charter.Lower` composes through that counit, retaining the complete arrow and
the native and coverage owners. Its Lean interpretation uses the actual cached
allocation and the transported inverse hom equivalence.
Charter uses the construction interface for its object and morphism scopes.
Lean models the fixed object recipe and its retained
pagination, and relates presentation allocation to that object action. Focused
rejection checks protect the normalized laws, retained pagination and action,
instance method contracts, and scope identity.
Lean proves that cached ranking, finite unranking, and both directions of data
insertion agree with the covered-carrier model.
The unit's image, covered-input callback and complete transversal constructor
have checked contracts in `Charter.Unit.Image`, `Charter.Unit.Coverage` and
`Charter.Unit.Construction`. They retain the full normalized dependent image,
its actual coverage witness, the native ordered action and both owning Atlases.
`AtlasMap.Index` preserves the entire map when eliminating genuine object
indices. Its `atlasMapIdentity` observation retains the stored extent and original
coverage callback as well as the owner, and its injectivity proof recovers whole
map equality at matching indices. Lean models these same operations through the cached unit and proves
its interpretation as the written unit. The public `chartUnit` contract also
identifies both targets with `chartWitnessOwner (atlasMapAtlas value)`;
`chartUnitWitnessConstructionAt` identifies the whole raw unit when its owner
is reopened. `chartUnitAt` transports that already constructed arrow through
the genuine object equality, and the public wrapper retains it through
`atlasTransversalIdentity`. The dedicated `CharterUnitWitness` Lean model
retains this construction and proves its written-unit interpretation.
The named `cachedUnitWitness_owners` theorem checks the same retained coverage
and materialized endpoints. The current source closure typechecks in 2.3 seconds;
the dedicated witness model builds in 2.6 seconds and its dependent
CharterTransversal and CharterLift models build. The public fixtures separate
raw assembly from nominal witness handling. The raw fixture has nine observations;
the witness fixture combines nine wrapper observations and three construction
observations over the same dependency closure. These 21 cases plan four compiler
calls at batch size sixteen, including a separate positive baseline for each
fixture. The six unit Hom/data observer cases add two calls.
The raw constructor passes its full 18-constraint proof and export in 71.3
seconds; witness construction passes 37 constraints and exports in 70.2 seconds;
the nominal wrapper passes 21 constraints and exports in 84.9 seconds. Each
uses a 48 GiB heap cap, compacting collection and a 1 GiB stack.
`chartUnitForHom` and `chartUnitForData` pass their full 15-constraint proof
and export in 88 seconds, reusing all 87 dependencies; their direct Lean target
builds in 2.6 seconds. All 27 public observation, assembly and witness rejection
cases and their positive baselines pass. The combined witness fixture also
passes its source-closure typecheck in 1.9 seconds. All 26 scoped Atlas/Charter
runtime cases pass, including complete unit output, lazy owner inspection and
successful/rejected off-domain inverse behavior. Declaration and interpretation
review closes `Charter.Unit.Construction`, `Charter.Unit.WitnessConstruction`
and `Charter.Unit.Observation`; this does not close the outer Charter laws.
The supporting unit-coverage
module completes its 67-constraint proof and interface export in 96.3 seconds
at 40 GiB with in-place collection, reusing all 77 dependencies.
The outer map, lift and remaining
hom-equivalence assemblies still need their own checked contracts; the
surrounding Charter modules remain partially aligned. `Charter.Map.Insertion`
contains the mapping-specific insertion and inverse operations. Its public
contract retains the complete forward callback and the original decoder
followed by the supplied source-cache decoder, including failure at either
stage. Lean proves equality of the complete insertion after changing to the
covered carrier. `Charter.Map.Component` lifts that insertion to the actual
primitive action's dependent object index and proves naturality of the entire
canonical cache, including its code. Its forward, inverse and left-inverse
premises refer to the actual owning occurrences. `Charter.Insertion` transfers
the canonical insertion to the allocated Atlas membership predicates, retaining
the exact forward value, every inverse outcome and both constructor callbacks.
Lean models these transfers through the canonical-to-allocated carrier
equivalence. `Charter.Map.Action` assembles the complete allocated primitive
action, retaining both owners, the object-map witness, object callback and
entire component callback. Its page and naturality certificates transfer the
original action's laws through allocation. The runtime map uses this checked
assembler; its transversal-image and coverage agreement remain separate gates.
The runtime Atlas membership checks
accepted data and canonical codes. Counit and mapping insertion contracts restrict
both their carriers and inverse callbacks to that membership; projecting arbitrary
datum/code pairs would not be injective. The Dominion constructor uses that same
membership contract. Its finite decoder
canonicalizes successful codes, and its round-trip proof identifies the decoded
datum through the public exact-decoder law and then applies canonical-code
uniqueness.
The charted carrier retains its datum and canonical coverage code. Construction
obtains that code from checked coverage;
finite decoding canonicalizes any successful input code. Intra-Atlas data
arrows preserve the code by the checked transport law. Transversal mapping between
Atlases must obtain target coverage from the transversal and compute the target's
canonical code. Witness recovery uses the stored code directly. Equality and
inverse laws must include the canonical-code uniqueness argument, so different
initial region witnesses do not distinguish charted values.

### Haskell and LiquidHaskell

The current `DatraCore` representation is executable and intensional:

- `Dominion` has `rank`, executable `unrank`, and a checked round-trip law.
- `Ordinal` is a canonical Cantor-normal-form value below `omega^omega`.
- `Chain` has an explicit order type, position function, lookup function, bounds,
  injectivity, and surjectivity witnesses.
- `FolioData` is a nonempty, type-aligned GADT built from an origin and `SnocPage`
  steps, each carrying an adjacent coconsolidation.
- `PageElement` stores a page number, ordinal position, full transport trace,
  and existential cell. Arrows are characterized by reverse page order plus the
  trace-suffix transport relation.
- Pages beyond the finite presentation are real full-spine occurrences. They
  normalize to their last genuine representatives by clamping the page and
  trimming repeated trace entries.
- `Pagination` gives a folio a generative phantom scope and retains its owning
  page-element category in a named private field. A public measure exposes that
  exact category to checked contracts. Its morphisms are object maps plus an
  arrow-preservation witness.
- `Atlas` has a second generative identity and a dependent `cellData` family.
  `AtlasData` stores the object/action operations plus identity, composition,
  full-spine coherence, and pagewise-disjointness witnesses.
- Primitive Atlas morphisms normalize at source and target and carry page-arrow
  preservation and data-naturality witnesses.
- Primitive Atlas transversals certify coverage of the actual mapped source datum.
  Their callback receives only the covered source; the shared image operation
  supplies the dependent target datum used by the coverage predicate.
- Primitive stable Atlas transversals carry an explicit coalition inverse and
  its left-inverse certificate for the actual forward coalition action.
  Identity and composition derive the insertion and its certificate
  structurally; coverage preservation alone does not supply an executable inverse.
- The executable coalition-to-inclusion construction additionally takes a component
  inverse on target cell data, with a checked left-inverse certificate for the
  transported coalition action. Uncovered target data need no coverage search.
- Charter counits and the lowering hom map take an explicit inverse on original
  cell data, with a checked left-inverse certificate. `chartCellData` constructs
  a charted datum from checked coverage evidence.
- Charter data arrows verify inverse candidates against the target Dominion's
  rank before retaining them. Their origin-image equation then reflects target
  coverage back to the source cell.
- `chartMap` and `charterFunctorHom` take the source's covered-inclusion inverse
  and left-inverse certificate. Complete components use this inverse to retain
  source coverage. `chartLift` derives it from its source Atlas-map evidence.
- `AtlasMorphism` and `AtlasHom` explicitly represent identity and composition.
  A materialized identity is the Atlas normalization/coherence idempotent, and
  composite evaluation inserts the middle Atlas coherence.
- Presheaves take an indexed value family of kind `Type -> Type`.
  `DataTransformationValue values atlas` is ordinary family application, and
  `YonedaPresheaf represented` is the family `Yoneda represented`. Named action
  and component wrappers retain the rank-polymorphic operations and their laws.

### Trust boundary

`DatraCore` contains no LiquidHaskell `assume` or `ignore` directives. The
alignment gate rejects these directives even while other representation bridges
remain unfinished. `DataTransformation.Core` checks generic presheaf and natural
transformation packages, the pointwise Yoneda laws, the representable package,
and its action equation. Its public constructors retain their law obligations.
The small `DataTransformation.LiquidInternal` assembly uses those exposed
contracts to check the representable natural transformation.

## Architectural decision: two Lean layers

The rewrite should not discard the existing abstract development. It should
separate it into two connected layers.

### 1. Executable layer

Create a `Datra.Executable` namespace whose definitions mirror the Haskell data
constructors, eliminators, and recursive functions closely enough that every
LiquidHaskell theorem has a Lean counterpart over the same cases.

Suggested modules:

```text
datra-lean/Executable/Ordinal.lean
datra-lean/Executable/Dominion.lean
datra-lean/Executable/Chain.lean
datra-lean/Executable/Consolidation.lean
datra-lean/Executable/Folio.lean
datra-lean/Executable/PageElements.lean
datra-lean/Executable/Pagination.lean
datra-lean/Executable/Atlas/Data.lean
datra-lean/Executable/Atlas/Morphism.lean
datra-lean/Executable/DataTransformation.lean
```

`datra.lean` is the import entry point. The literate preprint material remains
beside the corresponding semantic definitions in `datra-lean/Semantics.lean`.
The full preprint must include only Lean code relevant to the preprint's
definitions, constructions, and results. Each section's code must correspond
to its written definitions; those written definitions remain unchanged. The
source appendix must not automatically include the entire `Executable`
alignment layer merely because it is reachable through local imports.
`PREPRINT_SOURCES` in `datra-docs/Makefile` selects `datra-lean/Semantics.lean`.
The extractor's `--exact-sources` mode includes only that explicit selection,
without expanding local imports. This selection is separate from the complete Lean
build: all executable models and interpretation proofs remain in the project
and continue to compile, while only code needed for the preprint's exposition
is included in `make preprint-full`. Check this target once at final completion,
including its source selection and the rendered document.

### 2. Semantic layer

Move or retain the existing Mathlib definitions under `Datra.Semantics`. This
layer contains the ordinary categories, functors, presheaves, adjunctions, and
monoidal results.

The bridge from the executable layer should provide:

- an interpretation of executable ordinals and chains into the Mathlib order
  model;
- an interpretation of a GADT-style folio as the current finite diagram;
- an equivalence between trace-based page elements and the appropriate category
  of elements;
- an interpretation of normalized executable Atlases into stored finite
  semantic Atlases;
- preservation of identity and composition; and
- compatibility of the derived constructions that the Haskell implementation
  exposes.

The target is not necessarily definitional equality. Named equivalences and
commuting theorems are preferable to pervasive casts.

## The Atlas alignment in detail

Atlas is the critical boundary because its dependent data action and ownership
contracts underpin the derived constructions. The structural Atlas and presheaf
laws are checked without assumptions; the remaining work connects executable
representations and their complete assembly contracts to those laws.

### A. Reproduce the executable foundations

1. Define an executable dominion with `rank`, `unrank`, and
   `unrank (rank x) = some x`. Prove that `rank` is injective and provide a
   forgetful map to the current `Dominion`.
2. Define the executable ordinal representation used by Haskell, including
   canonical coefficients and comparison. Prove its interpretation is below
   `omega0 ^ omega0`, and prove correctness of comparison and the operations
   needed by chains and sums.
3. Define an executable chain using `orderType`, `position`, and `lookup` plus
   the three Haskell laws. Derive `LinearOrder`, `WellFoundedLT`, and the current
   semantic `Chain`. Conversely, identify exactly which semantic chains admit
   an executable lookup; do not claim an equivalence for noncomputable chains.
4. Mirror `Consolidation` as a monotone map with chosen executable preimages and
   the corresponding right-inverse proof. Prove identity and composition both
   extensionally and at the stored representation level.

### B. Make the finite folio representation explicit

Introduce a dependent nonempty sequence corresponding to Haskell's
`OriginFolio`/`SnocPage`:

- the origin page includes a selected value and uniqueness proof;
- each snoc step includes the next chain and the adjacent coconsolidation;
- `length`, `origin`, `last`, interval transport, and padded lookup are recursive
  functions with the same equations as Haskell; and
- interval identity/composition theorems are proved independently of the
  Mathlib functor laws.

Then construct the current finite `Folio.core` functor and prove that its map on
an interval is the composite generated by the GADT. If useful in the opposite
direction, add a noncomputable conversion from a finite semantic folio to an
executable folio, clearly marking its use of choice.

### C. Formalize traced page elements

Mirror the implementation-level objects:

- a dependent/existential cell carrying its chain and value;
- `PageElement` with page, position, trace, and cell;
- existential `SomePageElement` for dynamic lookup;
- `pageElementPrecedes` and the trace-suffix relation;
- `PageElementArrow` as evidence of both predicates;
- identity and composition of arrows;
- `trimTrace`, page clamping, and element/arrow normalization; and
- reachability, preservation of arrows, and idempotence of normalization.

The Haskell phantom `scope` should correspond in Lean to ownership by a
particular folio/pagination value, preferably through dependent indices. Lean
does not need to simulate `runST`-style generativity; it needs a type-level
invariant strong enough to prove that elements from different paginations
cannot be mixed.

Prove a representation theorem:

> Valid traced page elements and arrows are equivalent to objects and arrows in
> the category of elements of the padded folio diagram.

This theorem is the bridge between executable predicates and the existing
categorical formulation.

### D. Define the executable Atlas data action

The new Lean Atlas should expose the same obligations as the Haskell smart
constructor:

- dependent data carrier at each page element;
- a `Dominion` for each carrier;
- a `DomanialInsertion` for each page-element arrow;
- identity action;
- composition action;
- normalization/coherence action is the identity insertion pointwise; and
- pagewise disjointness after transport to the common origin.

The existing semantic `Atl` stores only a functor and disjointness because its
finite presentation makes stability implicit. The executable Atlas must store
or derive the explicit coherence law because Haskell exposes the full padded
spine. Prove that the identity and composition witnesses construct a semantic
functor, and that executable disjointness implies `IsPagewiseDisjoint`.

### E. Model the correct category of Atlas morphisms

The finite semantic category and the Haskell runtime category must not be
silently identified:

- In the finite `Atl` category, identity is an ordinary functor identity.
- On the padded spine, Haskell's identity is normalization/coherence, which is
  idempotent but is not generally the raw identity.
- Haskell primitive maps are normalized at both boundaries, and composite
  evaluation inserts the middle coherence.

Formalize this as a category of split idempotents (or an equivalent explicit
`NormalizedAtlas`/Karoubi construction):

- an object carries its tall Atlas and normalization idempotent `e`;
- a morphism `f : X -> Y` satisfies `f = e_X ≫ f ≫ e_Y` in Lean's
  source-to-target `≫` convention (equivalently `e_Y . f . e_X` in Haskell's
  right-to-left `(.)` notation);
- object identity is `e`; and
- composition is coherence-sandwiched and associative.

Then mirror Haskell's two syntactic types:

- `AtlasMorphism`: primitive, identity, or composite materialized operations;
- `AtlasHom`: typed symbolic primitive, identity, or composite nodes with the
  same identity simplifications as `composeAtlasHoms`/`presheafCompose`.

Prove:

1. page-object mapping preserves both arrow predicates;
2. dependent data components satisfy the normalized naturality equation;
3. materialization respects symbolic composition;
4. symbolic identity materializes to the object's coherence;
5. `presheafCompose` has right identity and is associative by structural
   induction; and
6. the normalized full-spine category is equivalent to the finite stored Atlas
   category, or at minimum connected by full/faithful functors with an explicit
   essential-image theorem.

The existing `Folio.collapse_include`, `Folio.include_collapse_ne_id`,
`Atl.coherence_idempotent`, and `AtlHom.coherence_left/right` results are the
starting lemmas for this step.

## Phased implementation plan

### Phase 0: freeze the correspondence surface

- Record the Haskell constructors, reflected functions, and refinement theorems
  in a checked manifest, grouped by module.
- Give every cross-language theorem a stable identifier, for example
  `PE-NORMALIZE-IDEMPOTENT` or `ATLASHOM-ASSOC`.
- Add a short comment containing that identifier at both the Lean theorem and
  LiquidHaskell proof function.
- Track the explicit trust inventory in CI so new assumptions cannot
  be introduced unnoticed.

Exit criterion: every core Haskell representation and every trusted assumption
has an assigned Lean target.

### Phase 1: executable ordinal, dominion, chain, and consolidation

- Implement the representations and interpretation functions.
- Port the Haskell property names and recursive equations.
- Prove identity, composition, bounds, lookup/position round trips, and chain
  sum behavior.
- Add small cross-language golden vectors for ordinal encoding, comparison,
  addition, chain lookup, and chain sum. These test computation; the Lean proofs
  establish the general facts.

Exit criterion: no Atlas-level proof depends on an unmodeled primitive or on an
unexplained semantic/executable mismatch.

### Phase 2: folios, page elements, and pagination

- Implement the GADT-equivalent folio and padded page lookup.
- Implement traces and trace-derived arrows.
- Retain genuine-page identity in the phantom cell index: equal chain/value
  payloads on different genuine pages may have different covered sub-dominions.
  Padding normalization must preserve this identity.
- Prove page-element category laws and all normalization lemmas.
- Build the equivalence with the semantic category of elements.
- Model pagination ownership and morphisms as object maps with an arrow witness.

Exit criterion: Lean can state and prove the same contracts as
`Folio.Presentation`, `PageElements.Structure`, and
`Pagination.LiquidInternal` without appealing to the old `Pag` morphism type.

### Phase 3: Atlas objects and morphisms

- Implement `AtlasDataAction`, its four laws, and the executable Atlas smart
  constructor.
- Implement primitive normalized Atlas morphisms and data naturality.
- Formalize the normalized/Karoubi category.
- Implement symbolic `AtlasHom`, `presheafIdentity`, and `presheafCompose` with
  the Haskell equations.
- Prove interpretation into the existing finite `Atl` category.

Exit criterion: `presheafRightIdentity` and `presheafAssociativity` are theorems
over a faithful model of the actual Haskell syntax and evaluation, not merely
consequences of Mathlib's unrelated category instance.

### Phase 4: remove the structural LiquidHaskell assumptions

Port the Lean proofs for the two structural facts back to Haskell:

1. Make `presheafRightIdentity` a reflected/PLE proof by the exact constructor
   cases used in Lean.
2. Make `presheafAssociativity` recurse on the same `AtlasHom` argument as the
   definition of `presheafCompose`.
3. If LiquidHaskell cannot reason directly through the GADT equality witnesses,
   factor out a first-order spine for the symbolic composition shape and prove:
   - erasure commutes with `presheafCompose`;
   - the first-order spine has identity and associativity; and
   - reconstruction/materialization preserves the erased shape.

Do not replace these assumptions with a differently named assumed lemma or an
unchecked `unsafeCoerce` boundary.

Exit criterion: both structural laws are checked without trust directives and
`make verify-liquid` passes.

### Phase 5: align presheaves and Yoneda packaging

Define in Lean the same indexed-family interface used in Haskell:

- a family `values : Type -> Type` and its application to an Atlas;
- a rank-polymorphic contravariant action;
- stored identity and composition eliminators;
- natural-transformation components and naturality eliminators;
- `YonedaPresheaf`, `Yoneda`, `mapYoneda`, and `mapYonedaNatural`.

Prove the representable laws from the symbolic Atlas composition theorems. Keep
these separate:

- pointwise Yoneda identity/composition/naturality; and
- safe storage of those pointwise results in the rank-N packages.

The first group is mathematics; the second is an encoding theorem specific to
GHC and LiquidHaskell.

Exit criterion: Lean models both the mathematical law and the exact indexed,
rank-polymorphic packaging boundary checked by LiquidHaskell.

### Phase 6: checked Yoneda packaging

`DataTransformation.Core` stores actions and components in named wrappers and
checks their identity, composition, and naturality dictionaries. The value
family is a higher-kinded parameter, so specialization does not cross an open
type-family coercion. `mapYoneda`, `yonedaIdentity`, and `yonedaComposition`
quantify the represented Atlas before the varying Atlas arguments. This preserves
the checked pointwise contracts when those functions are stored in the rank-N
representable package.

`yonedaActionAgrees` exposes the package's exact action, and
`yonedaComponentAgrees` certifies postcomposition in the stored component. The natural-transformation
assembly invokes that equation at the source and target, then invokes the checked
`yonedaNaturality` theorem. The assembly module uses `--fast` to disable inference
at polymorphic type applications; the explicit constructor and helper contracts
remain checked. Negative checks reject arbitrary action and component packages
with dummy law callbacks, and reject substituted action/component equations.

Lean models the named wrappers, law-bearing packages, their constructors and
eliminators, and both Yoneda packages over the same indexed value families.

Exit criterion: no `assume` or `ignore` remains, the packages verify, and the
public callers and focused presheaf/navigation tests pass.

### Phase 7: migrate derived constructions in dependency order

Once core Atlas and presheaf parity is established, align the remaining Lean
and Haskell modules in this order:

1. Atlas extent, territory, and covered page elements.
2. Atlas transposals, ordered transposals, transversals, and stable transversals.
3. Dominion inclusion, charter, coalition, and cartography. Charter must restrict
   the complete transversal action; arbitrary intermediate Atlas morphisms need
   not preserve coverage. Its inverse candidates must retain source coverage.
4. Empty Atlas, merge, sequence, confederation, federation, and horizontal sum.
5. Data transversals, stable data transversals, navigation, expedition, and
   Data Transformation Maps.
6. Stable confederal data, Day convolution, monoidal structure, and Kleisli
   structure.

At each step, prove that the executable operation interprets to the existing
semantic operation before changing downstream definitions.

Exit criterion: the public Haskell `DatraCore` API has a named Lean model and
the major categorical results are recovered through the bridge.

## Proof-transfer workflow

For every assumption or difficult LiquidHaskell theorem:

1. **Normalize the statement.** Write a first-order equation or predicate over
   named executable functions. Avoid relying on an implicit Mathlib instance.
2. **Prove it in Lean over the executable datatype.** The induction variable
   and recursive calls should match the Haskell function's recursion.
3. **Record a proof recipe.** In a comment beside the Lean theorem, list the
   constructor cases, rewrite lemmas, and induction hypothesis used.
4. **Port the recipe.** Implement a total Haskell function returning `()` with
   the corresponding refinement, using `seq` only to expose recursive proof
   calls when required by PLE.
5. **Check the leaf theorem and the package theorem separately.** This prevents
   a rank-N packaging failure from being mistaken for a mathematical hole.
6. **Run both checkers.** A theorem is closed only when Lean builds and the
   LiquidHaskell-enabled Haskell library builds.
7. **Delete the assumption and ignore directives in the same change.** The CI
   gate should reject reintroduction.

Lean should not be used as an external oracle that emits `True` certificates;
that would leave the executable/refinement connection trusted. The Haskell
proof must still be checked against the Haskell definition.

## Validation and CI

The final workflow should provide one top-level target, for example
`make verify-formal`, that performs:

```sh
lake build
make -C datra-haskell verify-liquid
make -C datra-haskell check-alignment
```

For this alignment goal, runtime validation is limited to the core-library
suite. Do not run parsing, interpreting, or CLI tests, or the mixed
`datra-types-test` suite's evaluation tests. The general `make check` target
remains available for other development work. Report these exclusions in the
final validation results; do not repair `ModuleRequiresBlock` for this goal.

Add an assumption gate equivalent to:

```sh
if rg -n '(^|[[:space:]])assume[[:space:]]|\{-@[[:space:]]+ignore' \
  datra-haskell/src/DatraCore; then
  echo "Unexpected LiquidHaskell trust escape in DatraCore" >&2
  exit 1
fi
```

Maintain three kinds of tests:

- **Lean theorem tests:** compilation of every executable and bridge theorem.
- **LiquidHaskell verification:** refinements for the implementation itself.
- **Cross-language computation fixtures:** shared inputs and expected outputs
  for ordinal, chain, trace, normalization, and composition functions. These
  catch definition drift but do not replace proofs.

Rejection checks must locate every reported type error in the injected negative
case. An error in its supporting implementation or positive examples invalidates
the check instead of counting as a successful rejection.
The final correspondence audit must resolve the manifest's fully qualified Lean
declaration names against the compiled project; marker and name-presence checks
alone do not validate namespaces or the meaning of a bridge theorem.

Pin Lean/Mathlib, GHC, LiquidHaskell, and Z3 versions in CI. Yoneda packaging is
compiler/elaborator-sensitive, so version changes must rerun the assumption-free
verification rather than relying on cached results.

## Deliverables

1. A componentized executable Lean layer mirroring `DatraCore` foundations.
2. A preserved semantic layer containing the abstract category theory.
3. Interpretation/equivalence theorems connecting both layers.
4. A formal normalized/Karoubi Atlas category matching Haskell identity and
   composition.
5. Lean proofs of symbolic Atlas identity and associativity.
6. LiquidHaskell implementations of those proofs with no `assume`.
7. A refactored Yoneda packaging boundary with no `assume` or `ignore`.
8. An assumption gate and a combined formal-verification target.
9. A theorem correspondence manifest and cross-language fixtures.
10. A working `make preprint-full` with an explicitly selected Lean source
    appendix relevant to the preprint, excluding the wholesale `Executable`
    alignment layer.

## Definition of done

The alignment is complete only when all of the following hold. Removing
assumptions and checking Yoneda do not replace the remaining obligations.

- Lean definitions cover the actual executable representations, including
  traces, normalization, generative ownership, and symbolic Atlas arrows.
- The executable Atlas category's identity and composition agree with Haskell's
  coherence-sandwiched behavior.
- The executable model is related by proved interpretation theorems to the
  existing finite semantic Atlas model.
- `presheafRightIdentity`, `presheafAssociativity`, `yoneda`, and
  `yonedaNatural` are checked rather than assumed.
- No `assume`, relevant `ignore`, `unsafeCoerce`, or equivalent trust escape is
  present in `DatraCore`.
- `lake build`, `make verify-liquid`, and `make check-alignment` pass in the pinned toolchain.
- Derived constructions use the aligned core or have explicit, documented
  bridge theorems showing why the old semantic definition is equivalent.
- Every remaining audit obligation is discharged, including checked higher-level
  assembly, the owning-payload bridge, the five representation/API repair areas,
  and the fourteen missing dedicated executable models. The correspondence
  manifest records verified coverage and resolves its fully qualified theorem
  names against the compiled project; its statuses are not promoted from marker
  counts alone.
- Primitive executable stable transversals require explicit checked coalition
  inverse evidence. Derived constructors supply that evidence for their actual
  forward action; coverage preservation is not treated as providing an inverse
  and is not implemented by an unbounded search outside the image.
- Haskell consumers use exposed interfaces. No component imports another
  component's `Internal` or `LiquidInternal` implementation. Access to private
  modules stays within the owning component; `LiquidInternal` is consumed only
  by its owning public root or its own `Internal` assembly. Check the complete
  import inventory at final validation, including derived callers and fixtures.
- Lean remains split into cohesive files following the design's component
  boundaries. `datra.lean` is the entry point, the module directory is
  `datra-lean`, and `lean-correspondence.json` lives there. Build scripts, imports
  and documentation use those locations.
- Once the aligned replacements are established, remove stale Lean definitions,
  duplicate implementations, obsolete aliases and abandoned scaffolding.
  Preserve the semantic definitions and bridges still required by the preprint;
  an abstract specification is not stale merely because an executable model
  exists alongside it.
- State the symmetric monoidal structure on `StaConfDaMon` directly using its
  descriptive declarations and checked `SymmetricCategory` instance, preserving
  the underlying mathematical assertion and required coherence proofs.
- Remove temporary proof/debug sources, scratch outputs and temporary rejection
  fixtures, including those produced by failed checks. Retain only intentional
  project artifacts and the ignored incremental build caches used by the focused
  workflow; caches are not scratch source files.
- `make preprint-full` succeeds with the split Lean modules, includes only
  preprint-relevant Lean code, and places code corresponding to the unchanged
  written definitions in each section. Its appendix does not include the entire
  `Executable` alignment layer. Audit each section's code against what its
  nearby definition actually says; fix the code rather than rewriting the
  written definitions to accommodate it. The complete Lean project still builds.
- Perform the full preprint build and inspect its selected sources and rendered
  output once the implementation and cleanup are finished. Do not rebuild the
  preprint after intermediate proof or source changes.
- Final runtime validation remains limited to relevant core-library behavior.
  Do not run parsing/interpreting, CLI or mixed evaluation tests and do not
  investigate or repair `ModuleRequiresBlock` for this goal. Report the excluded
  checks explicitly; this restriction does not apply to unrelated work.

## Working requirements for this goal

- Continue implementation on `lean-improvements`. The separately published
  Haskell-only branch is outside this work; its committed-only extraction rule
  does not authorize transferring current uncommitted work into it.
- Give regular status updates during active work, stating the concrete boundary
  being solved, what has been established and what remains. Distinguish proof
  closure, checked assembly, missing models and representation repair instead
  of presenting every partial module as equivalent work.
- Prefer closing coherent construction boundaries using the checked interfaces
  already available. Revisit lower-level proofs only when a specific caller
  obligation requires it; do not restart completed ownership or inverse work
  merely because its encompassing module remains partial.
- Use dependency-aware incremental verification and focused binder diagnostics
  during proof development. Check the completed public boundary and relevant
  rejection cases once its proof works, and run core runtime tests when behavior
  changes or a construction is completed. Avoid rebuilding the whole library on
  each edit, keep one compiler job active, and use separate runtime/proof caches.
  The commands and cache rules below govern this workflow.
- Schedule verification so waiting for tests does not become a bottleneck in
  implementation speed. Run the smallest check that answers the current proof
  or behavior question, and continue independent implementation, Lean proof
  preparation, public-client fixtures, or documentation while it runs. Wait only
  when the result determines the next dependent change. Batch related checks at
  a completed boundary, reuse valid caches, and avoid repeatedly polling or
  rerunning unchanged checks. Keep one compiler job active and complete the
  required validation before claiming a boundary is checked.
- Reserve complete-project formal checks and the preprint check for final
  validation. A failed or omitted check remains visible in the final report;
  an excluded parser/interpreter test is not retried as alignment work.
- Audit and documentation updates do not resume a paused implementation goal.
  Resume implementation only when the user requests it.

## Main risks and mitigations

- **Mistaking semantic category laws for implementation proofs.** Prove the
  laws over the reified Haskell syntax first, then interpret them.
- **Dependent casts overwhelming the Lean development.** Isolate sigma/GADT
  transport in constructors and extensionality lemmas; expose typed eliminators
  analogous to the Haskell rank-N callbacks.
- **Treating normalization as raw identity.** Use the explicit split-idempotent
  category and keep `include_collapse_ne_id` as a regression theorem.
- **LiquidHaskell rank-N/type-family limitations.** Separate pointwise proofs
  from storage, prefer named reflected accessors, and introduce specialized
  smart constructors before changing the public representation.
- **Claiming computability for every semantic chain.** The executable-to-semantic
  direction is canonical; any reverse construction using choice must be marked
  noncomputable and must not be used to justify runtime behavior.
- **A long-lived duplicate formalization.** Require every executable definition
  to gain its semantic bridge before downstream migration, and retire obsolete
  compatibility aliases after their callers move.

## Current implementation priorities

1. Carry the checked native and ordered execution-agreement contracts through
   downstream construction callers. Symbolic and materialized object composition,
   identity index transport, complete-owner witness independence, and both
   primitive construction paths are checked. Native and ordered agreement apply
   to normalized, accepted transposal elements and require the actual source
   owner and compatible intermediate owners. `TransversalAction` retains these
   owner requirements alongside its coverage callback, and its constructor
   retains the exact supplied ordered map. Normalized transversal composition
   preserves native owner observations and compatibility, and its owning
   composition lemma supplies the Hom observers' premises. Ordered and transversal
   action-composition observers preserve forward execution, partial inverse lookup,
   and exact path acceptance through normalization. Carry these constructor and
   composition contracts through stable-transversal and derived construction
   callers. Stable primitive construction retains the exact supplied transversal
   and checks its endpoint ownership alongside its origin and coalition-inverse
   laws; the stable Hom observers reuse the underlying execution proofs. Stable
   normalization preserves native endpoints and compatibility, and its owning
   composition lemma supplies the Hom observers' premises using the recovered
   intermediate witness. Haskell and Lean also check stable native
   execution-normalization for forward execution, partial inverses, and path
   acceptance. The dependent data-image evaluator retains its accepted carriers
   and actual owners. Primitive evaluation also identifies the complete
   normalized insertion packet, and image elimination retains the whole image.
   Carry its compatibility, source-owner, and accepted-input
   premises through derived callers, retaining their payload invariants and
   actual intermediate owners.
   Covered-data assembly retains both complete owners and maps only data
   certified for its stored source. Composition transfers coverage validity
   across equal intermediate owners. Primitive payload evaluation uses the
   certified covered-element eliminator and the public accepted-insertion
   application; explicit type transports preserve ownership and membership
   when nominal object indices reduce to their scope and data-family indices.
   The covered-action and covered-image eliminators expose the actual target
   owner, using the caller's allocation for structural identity. The complete
   transversal implementation verifies 462 constraints, and its public facade
   passes. Public clients exercise accepted insertion application, equal-owner
   coverage domains, constructor ownership, exact target-owner retention, and
   structural identity's use of the caller allocation. Normalized composition
   preserves the independent coverage endpoints and the complete compatibility
   condition, including rejection of incompatible joins. Its public composition
   lemma requires the actual intermediate owner. A public baseline and six
   rejection cases pass. Lean proves these laws over arbitrary raw syntax and
   instantiates them for indexed coverage actions; indexed actions also recover
   their source and target Atlas owners, including structural identity.
   Coalition actions require an owning coverage action and retain its actual
   target owner through canonicalization. The full action module verifies 52
   constraints, and its public facade passes. Its updated public-client baseline
   and two owner-rejection cases pass. The coverage-to-Coalition baseline and
   both integration rejection cases pass: source coverage must be certified,
   and the actual target owner cannot be substituted. Stable
   construction now requires both native and coverage ownership and equates
   its stored mapped target with the supplied target. Its raw coverage wrappers
   require compatible underlying coverage owners and accepted source coverage.
   Structural projection and coalition-owner observers use checked measure
   equations, retaining their observations through GADT construction. Native
   reassociation compares the actual original and result by their projections
   and carries inverse evidence at each recovered intermediate. The complete
   Stable implementation verifies 1,199 constraints, and its public facade
   passes. Its public baseline and all 18 ownership, coverage, and object-action
   rejection cases pass, together with the selected pagination-retention and
   nominal-scope guards. The matching Lean constructor ownership
   theorem compiles. The Atlas-map Hom wrapper retains its exact underlying
   arrow, and its data-image operation requires the owning source and preserves
   the source occurrence and actual endpoint owners. The constructor and extent
   eliminator also retain the actual Atlas owner; identity and composition
   retain their underlying Hom. An explicit owner projection and checked index
   transport preserve the complete owner when the extent's existential indices
   are exposed. The full implementation and facade verify 63 and 5 constraints.
   Both public baselines and all ten rejection cases pass, including identity's
   unchanged owner. The matching Lean owner and underlying-arrow laws compile.
   The extent callback additionally retains coverage validity for its supplied
   owner and the exact extent occurrence. The matching Lean callback exposes
   the origin proof and a certified covered element at that extent; it compiles.
   The public extent baseline and both rejection cases pass.
   The Atlas-transversal-map wrapper retains its exact
   arrow through construction and normalized composition, and its data-image
   contract retains the source occurrence and actual endpoint owners. Its
   coverage wrappers carry the same compatibility and accepted-input premises.
   The Lean wrapper and accepted-image definitions compile, and the Haskell
   implementation and facade pass their full checks against the current
   Atlas-map interfaces. Its public baseline and all eight rejection cases pass.
   Carry these contracts through the remaining Stable and Charter callers. Native
   owner compatibility alone is insufficient: a primitive coverage action can
   retain concrete owners even when its included native arrow is an identity.
2. Complete the Charter and Dominion-inclusion assembly contracts using these
   execution guarantees and the checked Coalizing identity/composition laws,
   while preserving their existing Lean interpretation and inverse laws.
   Charter's allocation, membership, rank, normalized data-map, coverage-witness,
   and Atlas-map object contracts are checked. Its data module verifies 459
   constraints, the allocation module verifies 125, and coverage assembly
   verifies 101; the public facade passes and the matching Lean module builds.
   The public execution baseline and all six rejection
   cases pass, checking the exact decoder, rank, complete mapped datum, and
   canonical-input requirements. Public mapping observations use the existing
   owner-aware insertion API to retain both accepted carrier refinements.
   The allocation baseline and its five rejection cases pass. The coverage
   baseline and all five rejection cases also pass, protecting the allocated
   owner, origin code, exact covered datum, and canonical-input requirements.
   All six Charter core-runtime cases pass using the separate runtime cache
   and the `charter` test pattern.
   The counit's allocated morphism action, object inverse, order proof, and
   native ordered construction are checked together. Lean identifies the written
   counit, proves that the raw object inverse agrees with that morphism, and
   identifies the checked ordered-action packet's semantic interpretation.
   Public counit checks cover normalized
   membership, projection, complete inverse retention, endpoint owners, object
   and component callbacks, required inverse evidence, exact object-action
   normalization, genuine preimage membership, and the complete object round
   trip. The order checks additionally require both complete occurrences and
   both allocated domains, and preserve the exact comparison. The runtime
   counit delegates its ordered construction to the checked packet builder,
   retaining the primitive morphism, complete object map and preimage, domains,
   and endpoint owners. The index bridge preserves the complete action through
   an existential identity package. Public rejection cases protect the retained
   identity, its injectivity on matching carriers, both callbacks, accepted data,
   and the inverse law. The corresponding Lean identity and transport laws build.
   The Charter runtime case checks that assembled inverse on a genuine image
   and rejects an invalid target, including equality of the recovered page,
   position, trace, and cell identity. A two-region regression checks strict,
   reversed, and equal comparisons through the assembled counit.
   The shared primitive data-image evaluator identifies the entire normalized
   insertion packet, and its public eliminator retains that exact image.
   Symbolic, native, and ordered data evaluation retain that complete image.
   The checked ordered-action agreement identifies it with the included
   primitive's normalized insertion; public rejection tests require that
   primitive identity and the source owner. Lean proves the corresponding
   evaluation equations. Certified covered-source elimination and native
   transversal image construction expose the actual source datum and its
   application through that insertion. The exposed `AtlasTransversal.Image`
   interface retains the complete covered payload through `transportCoverageInput`
   and relates `transversalImageFor` to the native image. Its existential packages
   store the actual values and recover equality at matching carrier types.
   The source witness retains the object index, so the original ordered arrow
   passes directly into native evaluation. Public rejection checks protect the
   complete values, identity premises, and required ownership and coverage.
   The public coverage interface preserves the same coverage witness under
   occurrence normalization. The counit's cached-witness helper retains the
   decoded witness and proves coverage of the projected datum at both the source
   and its normalization. The core identity component has a public observation
   law for the complete dependent occurrence/datum pair. Its proof transports
   the whole owning insertion packet, and the full core morphism module verifies
   471 constraints. The counit component-image contract identifies the projected
   pair and retains its exact evaluation through the owning insertion. The
   normalized image contract identifies both the projected pair and the actual
   primitive evaluator, and its coverage contract attaches the same cached
   witness to that exact result. The ordered evaluator agrees with its indexed
   primitive action, including any witness with the complete allocated owner;
   the full counit module verifies 336 constraints. Public
   rejection checks protect
   both image equations, the cached witness, source and normalized coverage,
   ownership, accepted-data requirements, and inverse evidence. The matching
   Lean module builds and proves the normalized counit's complete data output,
   coverage by the same cached witness, and the ordered evaluator equation.
   A checked covered-application package retains the action and a covered input
   valid for that action's source. Its index transport preserves the complete
   package, both fields, and the evaluated image. The runtime image module and
   separate application module verify 40 and 56 constraints. The certified
   covered-input eliminator retains the callback's
   result refinement. Its public observation law evaluates at the original
   dependent carrier, and the ordered-application law lifts pointwise evaluator
   agreement to equality of the complete dependent image. Twenty focused public
   rejection checks protect these laws, the supplied callback proof, coverage,
   complete payload retention, and constructor ownership. The corresponding Lean
   modules build. The counit now instantiates these laws for its indexed action
   and transported covered input, retaining the complete source owner and the
   dependent image. Its coverage callback recovers the original cached witness
   and proves that it covers that exact image. The complete coverage module
   verifies 98 constraints; the separate constructor verifies 27 and retains the
   exact ordered arrow, native and coverage endpoint owners, and both compatibility
   guarantees. The runtime counit delegates to this checked constructor. Lean constructs the
   same cached counit and proves its interpretation as the written counit after
   the allocation identification. The public counit baseline and 13 assembly
   rejection cases pass in three compiler calls; the application and owning-witness
   checks also pass. All six Charter core-runtime cases pass, including the new
   complete covered-output check for the assembled counit. The declaration
   review closes `Charter.Counit.Coverage` and `Charter.Counit.Transversal` as
   aligned; the surrounding Charter construction remains partial.
   `Charter.Lower` now contains the lowering and inverse hom-map contracts,
   requiring both native and coverage paths to meet the actual allocated
   Charted owner. They retain the complete composite and both sets of endpoint
   owners, including structural identity's source-owner fallback. The matching
   cached Lean construction, interpretation and transported hom-equivalence
   theorem compile. All six Charter runtime cases pass with new identity and
   composed-lowering coverage checks. The full 39-constraint LiquidHaskell check
   exports successfully under a 32 GiB heap cap. The public baseline and all 16
   rejection cases pass in three compiler calls. A declaration review closes both
   exported functions against `cachedLower` and `cachedCartographyHomEquiv_from`;
   `Charter.Lower` is aligned.
   Atlas-map predicates use the checked index transport shared with extent
   elimination. Its public owner-agreement helpers preserve raw trace validity,
   datum membership and pointwise coverage despite independently hidden origin
   and final carriers. The implementation and public facade verify 76 and five
   constraints. Lean retains the raw membership owner alongside the Atlas map
   on its accepted carrier and proves the corresponding agreements.
   `Charter.Unit.Component` constructs canonical cached data from the retained
   Atlas-map coverage, projects accepted cached data, assembles the insertion,
   and proves the complete reverse cache round trip. The runtime unit and lift
   use these shared helpers. Its full LiquidHaskell check verifies 46 constraints.
   The public baseline and all 11 unit rejection cases pass, alongside four
   owner-agreement cases. One hundred focused image, index, owner and unit
   rejection cases pass with their positive baselines. All 28 selected Atlas,
   transposal and Charter core-runtime cases pass. A declaration review closes
   the four exported component operations against their cached Lean definitions;
   `Charter.Unit.Component` is aligned. Lean proves both
   insertion directions agree with the covered-carrier unit after reindexing.
   It also constructs the complete cached unit, including naturality, the object
   insertion, the ordered wrapper and the coverage callback. The compiled
   `cachedUnit_interpretation` identifies this allocated construction with the
   written unit. `Charter.Unit.Action` isolates the indexed component, complete
   cache normalization, transport naturality and primitive morphism assembly.
   The runtime unit uses this action. Its full LiquidHaskell check verifies 161
   constraints and exports in 56 seconds, reusing verified dependencies. Its
   public baseline and all 15 rejection cases pass. The wider refresh passes
   all 66 selected rejection cases in 15 compiler calls, and all six Charter
   core-runtime cases pass against the updated library. A declaration review
   closes the four exports against the cached Lean definitions and the complete
   insertion-composition law; `Charter.Unit.Action` is aligned.
   `AtlasTransposal.Element.Reindex` preserves the exact normalized raw occurrence
   between owners with the same pagination, transfers validity on owning inputs,
   and proves the complete round trip. Its full eight-constraint check exports
   in 17 seconds. `Charter.Unit.Ordered` uses this shared operation for the raw
   inverse, proves the complete object map and order relation, and assembles the
   native ordered action with its actual owners and exact data evaluation.
   Its full 59-constraint check exports in 50 seconds, reusing 64 dependencies.
   Lean models the raw preimage on every input, relates it to the certified
   insertion, and retains the native owners, forward action and raw inverse.
   The targeted Lean build, two public baselines, all 33 new rejection cases
   in five compiler calls, and all six Charter core-runtime cases pass. The
   runtime regression checks complete valid-occurrence recovery and preserves
   the raw inverse result on off-domain targets. Declaration review closes
   both new modules as aligned. The runtime unit delegates its ordered assembly
   to the checked helper; the Charter morphism map uses the shared relabel
   operation. The image and coverage proofs retain the exact cached datum and
   normalized target, identify the primitive and native ordered images, and
   certify the selected witness against that complete image. The final unit
   constructor retains its exact ordered action, coverage callback, native and
   coverage owners, and both compatibility guarantees. Its full check verifies
   32 constraints and exports in 88 seconds. `AtlasMap.Index` checks complete
   map retention and owner agreement through genuine index elimination,
   including the original stored extent and coverage callback.
   The shared accepted-carrier insertion and raw identity-payload helpers serve
   both unit and counit proofs; the counit refresh verifies 437 constraints and
   exports in 127 seconds. The targeted Lean build and all 32 tooling tests pass.
   All 59 selected public rejection cases pass in 15 compiler calls, including
   the seven independent positive baselines. All six Charter core-runtime cases
   pass, with the assembled unit regression checking the normalized page,
   position, trace, dependent cell, cached datum and its actual coverage witness.
   The declaration review closes `Charter.Coverage` (101 constraints),
   `DomanialInsertion.Accepted` (16), `AtlasMap.Index` (four),
   `Charter.Unit.Image` (91), `Charter.Unit.Coverage` (67) and
   `Charter.Unit.Transversal` (32). The private covered-input eliminators and
   owner-elimination helper are included in that review. These modules are
   aligned; the outer Charter morphism map and hom-equivalence remain partial.
   The complete cached-map insertion reindexing theorem also compiles: both the
   forward function and every partial-inverse lookup agree after changing to
   the covered carrier, including failures and values outside the image.
   `Charter.Map.Insertion` is aligned after a complete 50-constraint check,
   successful interface export, the targeted Lean build, one public baseline
   and 14 rejection cases in two compiler calls. The constructor's forward and
   inverse observations, the explicit preimage operation and the private
   left-inverse proof are included in its declaration review. All six Charter
   runtime cases pass with original-decoder failure, successful source recovery
   and source-cache-decoder failure regressions. All 33 tooling tests pass,
   including the mapping insertion's dependency separation.
   `Charter.Map.Component` and `Charter.Insertion` are aligned after complete
   71- and 56-constraint checks with successful interface export, the targeted
   Lean build, two public baselines and 28 rejection cases in four compiler
   calls. The declaration review covers the component and full-cache naturality
   exports, all three callback aliases, and all three allocated-carrier
   operations. Lean retains the forward and inverse callbacks and proves
   that changing carrier evidence preserves the complete stored values and
   every inverse result. All six Charter core-runtime cases and all 33 tooling
   tests pass. The dependency regressions keep the canonical mapping proof
   separate from allocation and both helpers separate from runtime transversal
   assembly.
   `Charter.Map.Action` is aligned after its full 171-constraint check and
   successful interface export in 214 seconds, reusing 50 of 51 dependencies
   and targets. Its declaration review covers both public constructors and the
   private application, page-law and naturality proofs. The targeted Lean build
   retains the object callback and complete component, including every inverse
   result. A public baseline and all 20 rejection cases pass in three compiler
   calls, including naturality through the assembled action's public observer.
   All six Charter core-runtime cases and all 33 tooling tests pass. The runtime
   delegates its whole primitive action to the checked assembler.
   `Atlas.Morphism.ActionData`, `Atlas.Morphism.Complete`,
   `Atlas.Morphism.Data` and `Atlas.Morphism.NormalizedData` are aligned after
   complete 14-, 71-, 126- and eight-constraint checks and declaration review.
   The retained complete-action package is shared by data evaluation and
   elimination, which supplies equality of the entire dependent target and
   insertion. Lean's complete-image interpretation preserves the original
   morphism's full accepted image, including inverse lookups; the normalized
   action has that same image. The canonical packet and structural interpreter
   live with the syntax in `Atlas.Morphism.Internal`; object elimination and data
   evaluation consume that same interpreter. `composeCompleteAtlasMorphismActions`
   retains the complete composed action. `completeCompositeMorphismActions`
   identifies the packet of composite syntax with the composition of its factor
   packets. `withCompleteCompositeActions` and `withCompositeAtlasMorphismDataActions`
   expose the exact images of both factors and their composite, preserving
   arbitrary callback-result refinements and requiring the actual middle owners
   to agree. Their typed image helper discharges the equality for the complete
   insertion packet. Lean's `composeCompleteActions`, `completeCompositeActions`
   and both composite eliminators model these operations; the private identity,
   primitive-object and composition-object helpers follow the corresponding
   action equations.
   The public Atlas refresh verifies 184 constraints. Four public baselines
   and 50 rejection cases pass in ten compiler calls; all 26 selected Atlas
   and Charter runtime cases and all 34 tooling tests pass. The runtime
   regression checks a nontrivial composite's forward result, successful
   inverse and failure in either inverse stage through both evaluation paths.
   The targeted Lean build passes. These shared-core changes require refreshing
   downstream proof interfaces when their next construction boundary is checked.
   `AtlasTransversal.Image.Payload` owns the dependent image pair, normalization,
   whole-image identity and coverage observation. `coverTransversalImage` retains
   the exact occurrence/datum pair and supplied witness; `coveredTransversalImageWitness`
   exposes coverage for both the original image and its normalized occurrence.
   The primitive `mapTransversalAction` delegates to this constructor and its
   result contract identifies the full image computed by `transversalImageFor`.
   The payload module's dependency closure excludes native/ordered transposal
   evaluation and the runtime transversal implementation. It remains partial
   pending the complete raw-to-certified payload interpretation review. The
   outer covered interpreter retains the native Hom, and its owned eliminators
   expose the complete normalized image equation. Structural identity preserves
   the raw covered occurrence, so the agreement accounts for normalization while retaining
   the exact dependent datum and witness. Lean's `Transversal.mapCovered_nativeImage`
   proves the normalized covered-output/native-image equation for every primitive,
   structural identity and composite, including padded input occurrences. Its
   proof uses the retained action's complete dependent image law and exact Hom
   agreement; no equality of scalar coordinates is substituted for payload
   equality.
   The payload and primitive image checks retain the full pair and witness. Three
   public baselines and 26 selected rejection cases pass in ten compiler calls;
   all 36 tooling tests and eight selected transversal/Charter runtime cases pass.
   The runtime regression retains a padded page-8 image, normalizes it to page 2,
   and checks the unchanged datum and shared coverage witness at both occurrences.
   `compositeAtlasMorphismObserve` identifies the complete occurrence/datum
   observation across the nominal composite index and the nested component
   index. Its refined proof packet is constructed before transport along the
   genuine type equality. `composeAtlasMorphismComponentsApply` supplies the
   sequential datum equation at the primitive boundary, retaining its checked
   intermediate accepted carrier and complete insertion. The full primitive
   module checks 512 constraints and
   its public facade checks four, both with successful interface export.
   `AtlasTransversal.Image.Action` owns the identity and sequential-composition
   payload laws without importing native transposal evaluation. Charter's
   identity callers import this leaf directly. `AtlasTransversal.Image.Normalization`
   proves the whole-payload laws for normalized actions and their composition.
   The action and normalization leaves verify 47 and 59 constraints and export
   in about 26 seconds. Four public baselines and 28 selected rejection
   cases pass in eight compiler calls, covering ownership, source validity,
   accepted data, the complete image and intermediate normalization. Their
   complete interpretation review remains open. The targeted Lean build, all
   36 tooling tests and all eight selected transversal/Charter runtime cases pass.
   `AtlasTransversal.Image.Evaluation` owns `acceptedTransversalImage` and
   `actionTransversalImage`; covered applications use the same evaluator.
   `actionTransversalImageAgrees` identifies its complete normalized payload.
   `actionTransversalImageNormalizedInput` and `compositeActionTransversalImage`
   retain the actual image under source normalization and sequential application.
   Their Lean counterparts explicitly convert between the accepted raw carrier
   and its semantic dependent carrier. The targeted Lean build, one public
   baseline and 11 rejection cases pass in three compiler calls; all 37 tooling
   tests pass. The evaluation module exports its nine-constraint check.
   `Image.Materialized` carries source normalization, normalized-output and
   sequential composition equations through the retained complete morphism
   action. `transversalImageValid` checks both the owning trace and the accepted
   datum of one dependent pair. `materializedTransversalImageValid` proves those
   properties for the actual accepted image; `mapMaterializedTransversalImage`
   retains them at the next stage. `materializedCompositeTransversalImage`
   identifies evaluation of the materialized composite with sequential
   evaluation of both factors, including the complete intermediate and final
   occurrence/datum pairs and all three actual owners. Its proof consumes the
   complete-action eliminator and the normalized primitive composition law.
   The full module verifies 287 constraints and exports in 46 seconds, reusing
   its checked dependency interfaces. The raw Lean validity predicate observes
   trace validity and raw datum acceptance; the certified evaluator retains the
   accepted-carrier equivalences and agrees with the existing dependent data
   map. The targeted `Executable.Atlas.Transversal` build, two public baselines
   and all 33 image-validity/materialized-image rejection cases pass. The guards
   use seven compiler calls and reject weakened source, middle or target owner
   conditions, missing trace or datum validity, and a changed sequential image.
   All 26 selected Atlas/Charter core-runtime cases and 37 tooling tests pass.
   The padded nontrivial composite regression checks validity of the intermediate
   and final pairs, equal occurrence observations and the expected datum after
   both sequential and composite evaluation. The complete selected closure
   reuses 52 of 52 interfaces. This does not discharge the reverse owning-payload
   interpretation.
   `atlasHomSize` and `withAtlasHomSyntax` expose checked structural descent,
   the actual primitive morphism and the exact identity/composite node equations
   through `Atlas.Materialization`. Derived image proofs can therefore induct
   on the retained syntax without importing private constructors. The core's
   full 400-constraint check exports successfully. `withIdentityAtlasMorphismDataAction`
   exposes an identity node's actual owner and complete identity-action image,
   preserving the callback's result refinement. Its typed image helper checks
   the full insertion equality; `Atlas.Morphism.Data` exports 126 constraints.
   The corresponding syntax and complete-action Lean models build directly.
   `Atlas.Materialization.Composition` exposes the exact raw composite fold as
   `materializedHomComposition`, the actual normalizer cases through
   `withAtlasHomComposition`, and identity/target-witness laws. The eliminator
   retains strict child sizes, exact raw syntax equations and its callback's
   result refinement. Its identity branch order matches the normalizer. This
   separate proof module also proves exact `composeAtlasHoms` associativity and
   both canonical identity laws. The right-identity law accepts every second
   arrow, including another identity. Its full 188-constraint check exports in
   16 seconds. `composeOrderedAtlasTransposals` now preserves the exact included
   Hom through identity removal and reassociation, as well as native owners,
   forward execution and partial inverse. Its full 245-constraint check and
   19-constraint public facade export in 68 and 37 seconds. The corresponding
   executable Lean theorem `OrderedTransposal.comp_hom` builds.
   Four public baselines and all 21 selected Hom-law, composition-case and
   ordered/transversal normalization rejection cases pass in nine compiler
   calls. The Hom-law fixture checks canonical left/right units and arbitrary
   genuine-equality right units, including an identity second arrow.
   Its public clients establish the primitive/composite equations and reconstruct
   the entire materialized morphism through the syntax eliminator. Its closure
   excludes the public data evaluator, the Atlas facade and coverage; the
   dependency regression checks that separation. The combined selected closure
   reuses all 53 checked interfaces. The syntax, complete-action and transversal
   Lean targets build, and two public baselines plus all 20 syntax/identity-image
   rejection cases pass in five compiler calls.
   `materializedIdentityTransversalImage` proves that evaluating an identity
   yields the normalized occurrence with its complete datum unchanged, even
   when the input uses a padded page. The proof recovers the actual stored owner,
   transfers its membership and normalization equations, then applies the
   normalized identity-action law. The full materialized-image module exports
   287 constraints in 46 seconds with its checked dependencies reused.
   All 26 selected Atlas/Charter core-runtime cases and 37 tooling tests pass.
   The identity fixture compares the normalized complete occurrence and datum
   on a padded input, checks target validity, and exercises the exposed identity
   action's forward value and inverse. Parsing and interpreting tests remain
   excluded from alignment validation.
   `AtlasTransversal.Image.Symbolic.symbolicCompositeTransversalImage` proves
   that symbolic composition evaluates to the same complete dependent image as
   sequential evaluation. The structural proof handles identity removal and
   reassociation, using strict syntax descent and the materialized image laws.
   Identity cases transport the checked dependent law before opening its
   arguments; normalization retains the datum. `materializedTransversalImageOwners`
   transfers the image equation between witnesses of the same complete owners.
   The full symbolic module exports 270 constraints in 40 seconds, reusing its
   checked dependencies. Its named Lean theorem and syntax model build. Three public
   baselines and all 24 composition-case, owner-transport and symbolic-image
   rejection cases pass in seven compiler calls. They retain the exact branch
   equations, strict descent, callback result, actual owners and complete image.
   All 26 selected Atlas/Charter runtime cases and 37 tooling tests pass. The
   padded-input regression exercises both identity simplifications, two
   identities and reassociation with doubling/shifting maps; it compares the
   complete occurrence and datum and checks the production data action's inverse.
   The complete selected closure reuses all 54 interfaces. The dependency
   regression keeps the symbolic proof outside native evaluation and Charter.
   The reverse owning-payload interpretation remains open, so the symbolic image
   module remains partial. `Image.Materialized` exposes the boxed input/output
   normalization laws for reuse by both symbolic and covered composition;
   `materializedTransversalImageOwners` also transfers the source normalization
   equation. `CoveredActionData` and `composeCoveredActionData` carry the exact
   normalized-image relation, both owners, the original source witness and the
   composed Hom. Their full module check exports 53 constraints in 42 seconds.
   `Image.Native` identifies ordered evaluation and its reindexed primitive
   form with the complete materialized image and proves normalized output;
   its full check exports 96 constraints in 61 seconds. These are shared proof
   boundaries. `AtlasTransversal.Internal` integrates the primitive constructor
   and composition. `transversalCoveredAction` retains exactly
   `atlasTransversalHom`: `composeTransversalCoveredActions` preserves Hom
   composition, and ordered normalization preserves that same Hom through
   identity removal and reassociation. Both public owned eliminators expose
   equality of the complete normalized covered image with that Hom's materialized
   image and retain the callback's arbitrary result predicate. The full
   518-constraint module check exports in 268 seconds and the public facade in
   61 seconds. Use this equation in `chartMapValue`
   before reusing the selected coverage witness. Object-map agreement is
   insufficient.
   `AtlasTransversal.CoveredAction.Consumer` owns the retained materialized
   morphism and callback law, together with the caller's result predicate.
   Whole-package transports preserve these through genuine object equalities;
   elimination opens the complete record before applying its polymorphic callback.
   Its constructor remains private behind `coveredActionConsumer`, whose
   contract preserves the callback's result refinement in the package's result
   type. This module enables refinement inference: `--fast` would discard the
   constructor instantiation needed to retain that refinement. The full module
   check exports 60 constraints in 41 seconds. Both public eliminators pass their
   focused 56-constraint check and the complete native-module export check.
   `Atlas.Materialization.Index.materializeAtlasObjectHom` specializes the existing materializer by
   transporting its complete result, keeping the public callbacks at concrete
   `AtlasObject` indices. A private existential observation retains exact
   morphism identity across carrier indices; same-carrier equality follows from
   the constructor. The mapped case equates source witnesses by their complete
   owners and transfers image agreement between those owners. Structural
   identity uses the materialized identity law and explicit ownerless-Hom facts;
   a mapped identity still retains its stored owners. The consumer's 57-module
   dependency closure excludes native evaluation and Charter.
   The Lean covered-action model explicitly retains the source
   witness; its composition retains that witness, the composed Hom and the
   sequential forward map. The indexed native-image theorem uses
   `transversalImageFor` with genuine source/target equality transports. The
   consumer model retains the materialized morphism and whole callback law through those transports and
   identifies both identity and mapped application. `mapCovered_nativeImage`
   now follows directly from the retained image law and exact native-Hom
   agreement. `withCoveredAction_nativeImage` and `withCoveredImage_nativeImage`
   expose that equation through the Lean eliminator definitions;
   `withCoveredAction_result` and `withCoveredImage_result` retain the callback's
   certified result. The targeted CharterMap Lean build passes, including these
   Transversal definitions. Three public baselines and all 13 selected rejection
   cases pass in six compiler calls: three consumer identity/ownership cases,
   four complete-image/result cases, and six Charter value-construction cases.
   The public baseline also checks the ordinary identity-call API. All 26
   selected Atlas/Charter core-runtime cases pass, including padded inputs.
   The full native/facade export reuses 69 of 71 interfaces; the value leaf reuses
   its 72 dependencies. The final preview reuses all 73 value-closure interfaces.
   The 48 tooling tests pass, and the static
   manifest inventories 1,404 correspondences with no inventoried trust
   directives. Parsing and interpreting tests remain excluded.
   The unit and counit normalized-image helpers reuse
   the shared action laws and export full checks of 76 and 417 constraints.
   `Image` and `Image.Application` export 37 and 67 constraints; their shared
   dependency refresh checks 24 modules and reuses 51 interfaces. All eight
   selected transversal/Charter core-runtime cases pass. The padded-input
   regression compares page, position, full trace, cached-cell position and
   datum between native and normalized covered outputs, and checks the actual
   output witness against the native image. These runtime observations do not
   replace the complete dependent-image proofs or the owning-payload bridge.
   The complete-action eliminators preserve an arbitrary refinement on the
   callback's result. This is needed to return a proof about the caller's image
   through `withAtlasMorphismDataAction`; owner and image premises alone do not
   retain that conclusion. The canonical interpreter's full check verifies
   400 constraints; `Complete` and `Data` verify 71 and 126. The complete-image
   public baseline and all 38 rejection cases pass in six compiler calls,
   including composite packet identity, both factor images, the complete
   composite insertion, required source/owner premises and callback-result
   preservation. `Executable.Atlas.CompleteAction` builds directly. All 26
   selected Atlas/Charter core-runtime cases and 37 tooling tests pass. The
   composite runtime regression exercises the public composite eliminator's
   forward value, successful inverse and failure in either inverse stage.
   The selected data closure reuses all 37 cached interfaces
   after the full checks. This shared contract strengthens the dependency
   boundary; refresh the affected Charter/native callers with the next native
   composition changes before closing that construction boundary.
   The pending focused caller selection contains 38 rejection cases for unit
   images, counit component/normalized images, and application observation and
   ordered evaluation. Run it against those refreshed interfaces.
   The targeted Lean build and two public baselines pass, together with all 16
   materialized-image and callback-result rejection cases in five compiler calls.
   Lean also proves that the covered mapper's chosen witness covers the exact
   native image after normalization, including padded structural identities.
   The private constructor/caller rejection fixtures
   use the actual source-domain premises and current owner-bearing constructor,
   so they reject the intended false law rather than an unrelated type error.
   `CoveredActionData` retains the source and target owners, the source witness,
   the owned symbolic arrow, and equality of the complete normalized covered
   image with that arrow's materialized image. Its composition law retains the
   first witness and the composed arrow. `nativeTransversalAction` reindexes the
   whole primitive record before its fields are opened;
   `primitiveCoveredAction` uses the native/materialized image agreement to
   construct the retained operation. `nativeCoveredConsumer` transports the
   complete callback package before exposing its dependent map, preserving
   source-owner refinements while keeping the public eliminators at concrete
   `AtlasObject` indices. `composeOrderedAtlasTransposals` preserves the exact
   included Hom through identity removal and reassociation, and the checked
   `transversalCoveredAction` contract identifies its retained Hom with
   `atlasTransversalHom`. The public consumer carries the complete normalized
   image equation and the chosen witness. The remaining Charter boundary uses
   the full morphism-data equation and `actionTransversalImageAgrees` to identify
   the normalized component image with that materialized image; the normalized-image
   witness law certifies its exact occurrence and datum. `Charter.Map.Value`
   isolates this construction from unit, counit, lift and stable-transversal
   assembly. Its explicitly typed image callback retains the target owner and
   the complete image equation. The public covered eliminators preserve the
   callback's arbitrary result predicate so the resulting `ChartedDatum` keeps
   its validity and exact-value refinements. Its Lean `cachedMapValue` construction
   uses the cached input witness and the selected mapped witness, and proves the
   exact normalized component value. The full Haskell leaf checks 65 constraints
   and exports in 90 seconds at a 32 GiB cap, reusing all 72 dependencies. Its
   updated Lean target and all 26 selected Atlas/Charter runtime cases pass.
   All 48 tooling tests pass. The public value baseline and all six rejection cases
   pass, covering the exact datum, normalized target validity, complete data-image
   agreement, actual owners, insufficiency of object-only agreement, and certified
   cached input. Three consumer identity/ownership rejection cases and four
   owned-eliminator complete-image/result rejection cases also pass. The
   operation rejects uncertified callback results, and the point eliminator
   preserves the callback's returned property through a checked public observer.
   Preserve complete insertion/inverse agreements separately from this forward
   image equation.
   `Charter.Map.Morphism` derives materialization from the actual transversal
   and retains its full-data callback. `ChartedMorphism` keeps the normalized
   action, original inverse, transferred callbacks and their laws with the exact
   returned morphism. `chartMorphismObjects` exposes the native object equation;
   `withChartMorphismImage` exposes the complete evaluated insertion and keeps
   every inverse lookup tied to the original supplied callback. The callback's
   result refinement survives elimination. The full 412-constraint check and
   interface export pass in 95 seconds, reusing all 83 dependencies. Its public
   baseline and all fourteen construction/object/image rejection checks pass;
   the complete fixture plans three compiler calls. All 26 scoped Atlas/Charter
   runtime cases pass. The corresponding Lean construction, exact-image and original-inverse
   proofs and eliminator build. `cachedMorphism_interpretation` identifies this
   actual returned value with the written Charter arrow after the source and
   target cached-carrier conversions.
   `Charter.Map.Hom` retains that same morphism in the exact indexed primitive
   wrapper. Its materialization, object and whole-insertion laws pass the full
   105-constraint check and export in 87 seconds, with all 84 imports reused.
   The Lean construction and `cachedHom_interpretation`, public baseline, nine
   rejection checks and all 26 scoped runtime cases pass. The shared
   `Atlas.Materialization.Index` adapter passes its full 28-constraint check and
   five public rejection cases; its genuine carrier transports preserve the
   whole morphism and leave primitive construction lazy.
   `Charter.Owner` checks inverse transfer and its left-inverse law across equal
   complete owners, with a 32-constraint check exporting in 30 seconds. Its
   public baseline and eight owner/cache/inverse rejection checks pass.
   `Charter.Map.Image.chartMapActionImage` retains both owners, the raw source,
   normalized target and entire evaluated insertion. `chartMapActionImageApply`
   preserves the complete cached result and its native datum;
   `chartMapActionImagePreimage` preserves every `Maybe` result, including failure,
   using the backward callback at the actual normalized source. Its full
   181-constraint check exports in 107 seconds at 24 GiB and reuses 53 dependencies.
   Lean proves the same image, application and inverse observations. Its public
   baseline and all twelve rejection checks pass in three compiler calls.
   All 45 verification-tooling tests pass; parsing and interpreting tests are
   excluded from this goal.
   Complete proof/export and public-client verification of the map and lift
   construction and witness contracts, then connect the hom-equivalence laws
   to those returned arrows. `Charter.Map.Observation` identifies the actual
   returned Hom and its complete materialization. The lift connection also
   needs the exact included-Hom equation for `composeAtlasTransversals`:
   inclusion of the normalized composite must equal `composeAtlasHoms` of the
   two included arrows. `atlasTransversalHomComposition` proves this separately
   from the normalizer, reusing checked ordered composition and symbolic Hom
   identity/associativity. The constructor keeps its native/coverage contracts.
   `mapAtlasTransversalData` also exposes the complete ordered image. The full native module proof checks 565 constraints and exports in 268.2
   seconds; its facade exports in 40.8 seconds. The four public native
   composition/image rejection cases and their positive baseline pass, as do
   all 26 scoped Atlas/Charter runtime cases. The unit/lift observer checks and
   dependent interface refresh remain pending. Carry these equations through
   the witnessed constructions and
   replace `Charter.Internal`'s pointwise law aliases with public contracts tied
   to the returned constructions. Categorical equality concerns their owning
   actions after normalization; retain arbitrary raw partial-inverse lookups
   separately. The remaining pointwise law aliases do not yet establish those
   construction-level contracts. Tie the
   materialized morphism to the transversal's actual owners and complete
   dependent image before reusing its coverage witness. The checked
   `Charter.Map.Component` reuses `Charter.Map.Insertion` for the complete
   forward and partial-inverse callbacks, and `Charter.Insertion` transfers
   them to the actual allocated carriers. `Charter.Map.Action` assembles the
   allocated action from those helpers. The cached-data module owns only its
   carrier operations. Carry the checked actual-owner and complete-image
   premises through `chartMap` and `chartLift`, reusing `Charter.Map.Hom`'s checked
   symbolic wrapper and exact materialization. Preserve the insertion's inverse
   as well as its forward value at every boundary.
3. Follow the [post-Charter milestones](#mathematical-priorities-and-work-after-charter):
   complete Dominion inclusion and coalition, then the core representation
   bridge, confederation foundation, checked presheaves and Kan/Day constructions,
   and their dependent higher-level interfaces. Respect Phase 7's construction
   dependencies and keep manifest statuses unchanged until the complete
   obligations are checked.
4. Remove superseded code and perform the final validation and preprint audit
   required by the definition of done.

The module-loading failure (`ModuleRequiresBlock`) is outside this alignment
task; its repair belongs to the bootstrap work in `DATRA_HOOK_MODULE.md`.
For this alignment goal, exclude parsing and interpreting tests, including from
final validation. Use focused core-library runtime tests that do not invoke
those paths, alongside Lean builds and LiquidHaskell proof checks. Report the
excluded validation without retrying it or attempting the module-loading repair.
This restriction does not apply to unrelated work.

Use focused positive and rejection checks while completing each construction.
During proof development, diagnose only the definitions being changed. Check the
complete public module and its rejection checks once that proof works, rather
than after every intermediate edit. Preview the dependency cache before an
expensive check:

```sh
make -C datra-haskell verify-liquid-plan MODULES=AtlasTransversal.Internal
make -C datra-haskell verify-liquid-focused MODULES=AtlasTransversal.Internal BINDERS='composeTransversalCoveredActions withAtlasTransversalCoveredAction'
```

At a completed construction, run the selected public module through the
dependency-aware verifier, then select its public rejection checks and relevant
runtime tests:

```sh
make -C datra-haskell verify-liquid-focused MODULES=StableAtlasTransversal
make verify-proof-guards GUARD_FILTER='stable transversal' GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell check-alignment CORE_TEST_PATTERN='/transposal/ || /transversal/ || /coalition/'
```

For dependent-image and index-conversion proofs, target the exposed image
interface before checking its higher-level clients:

```sh
make -C datra-haskell verify-liquid-focused MODULES=AtlasTransversal.Image
make -C datra-haskell verify-liquid-focused MODULES=AtlasTransversal.Image.Application
make verify-proof-guards GUARD_FILTER='^transversal image (index|identity)' GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid" GUARD_BATCH_SIZE=8
```

### Verification waiting-time audit

Use `--max-checks N` for a large dependency refresh, or `MAX_CHECKS=N` on the
focused Haskell Make target. The driver completes at most N uncached modules,
including each successful interface export and certificate, then releases its
compiler lock before the next uncached module. A partial batch explicitly
reports the next module and exits with code 2; it does not report the selected
boundary complete. Run pending short Lean or runtime checks between batches,
then repeat the same selection to reuse completed proofs. Source and toolchain
changes still invalidate certificates normally. Cached modules consume no batch
slots, and a selection that finishes within its limit succeeds normally. The
option also previews bounded plans; it is rejected for binder diagnostics and
GHC-only typechecking. All 73 tooling regression tests pass, including complete
exports before yielding, lock release, resumption, changed-dependency
invalidation and planning without certificates. The live one-module preview
also reports the remaining selection with exit code 2.

The static correspondence audit indexes Lean declaration names and ALIGN
markers once and reuses each Haskell source read throughout the check. Its
1,430-correspondence audit passes in 0.68 seconds with about 50 MiB maximum RSS.
Four regression checks compare indexed lookup against the per-name regular
expression, covering absent declarations, similar names, qualified names,
Unicode, primes, whitespace and the existing comment policy. This optimization
changes neither the empty trust boundary nor the module-completion gate.

The local cache audit found that broad dependency invalidation dominates the
wait: previous successful checks took approximately 607 seconds for
`StableAtlasTransversal.Internal`, 178 seconds for `Charter.Coverage`,
155 seconds for `Charter.Data`, 135 seconds for
`AtlasCoveredPageElement.Internal`, and 92 seconds for `Charter.Counit`.
These are local cache measurements, not promised runtimes. Do not put those
modules on the edit/check loop for an independent leaf proof.

`Charter.Coverage` requires refinement inference to instantiate the result of
`withAtlasCoverageWitness`; disabling inference loses the coverage result
contract. Its region construction now has the explicit private
`chartCoverageRegion` contract, leaving a small existential-elimination call
in `chartCoverageWitness`. The source closure typechecks in 1.3 seconds. Its full 113-constraint proof
and interface export pass in 178.0 seconds at 32 GiB, with all 51 dependencies
reused. The public baseline and all five rejection cases pass in two compiler
calls, and all 26 scoped Atlas/Charter runtime cases pass. The original source,
region, canonical cache and coverage-witness operations are preserved.
`Charter.Coverage.Image` and `Charter.Coverage.Ordered` also complete their full
checks and interface exports in 34.0 and 72.9 seconds at 32 GiB.

`AtlasTransversal.Image.Payload` separates the dependent image representation,
normalization and witnessed packaging from native image evaluation. Its proof
closure excludes native/ordered transposals and the runtime transversal. The
local dependency preview for this work requires six checks with 41 interfaces
reused, compared with 17 checks through the evaluation module; the previous
check times total 251 versus 556 seconds, excluding the new module. Once its
required dependencies are fresh, its full 23-constraint proof exports in 31
seconds with all 46 dependencies reused. Native callers still refresh at their
construction boundary; this split does not waive those checks.
`AtlasTransversal.Image.Action` and `AtlasTransversal.Image.Normalization` keep
identity, composition and normalized-payload proofs outside native evaluation.
Their complete checks each export in about 26 seconds once dependencies are
fresh. `Image.Evaluation` supplies the shared accepted insertion evaluator;
native evaluation imports that leaf without depending on the action proofs.
Charter's counit and unit-image modules reuse the action and normalization laws,
so application-observation proof edits do not invalidate those callers.
`Charter.Unit.Image` excludes native transposal evaluation entirely. Dependency
regressions protect these leaves and caller boundaries. Refresh
the shared primitive boundary only after its required public laws are identified;
keep further payload proof edits in the leaves so they reuse that checked core.
Isolated rejection checks flush their result and elapsed time immediately,
so their progress remains visible while later cases run. Keep focused private
binder checks tied to the fully checked production boundary and require actual
refinement mismatches; a GHC type error or solver failure is not a rejection.

The implementation separates `AtlasTransversal.Image.Application` from the
runtime `AtlasTransversal.Image` operations. Application observation and index
proof edits consequently do not invalidate `AtlasTransversal.Internal`.
`Charter.Counit.Coverage` checks the counit's image and witness without importing
the transversal implementation; `Charter.Counit.Transversal` performs the final
constructor assembly after that boundary closes. `Charter.Unit.Action` checks
the unit's component and naturality without importing the outer Charter or
transversal assembly. `Charter.Unit.Ordered` adds the inverse and native ordered
constructor within that same dependency boundary. The shared
`AtlasTransposal.Element.Reindex` helper depends only on element operations,
so its verification does not import the native transposal implementation.
The accepted-carrier insertion helpers live in `DomanialInsertion.Accepted`,
so image observation proofs can reuse them without importing Charter. The
shared identity-payload law stays in `AtlasTransversal.Image.Action`,
which is outside the runtime transversal dependency closure. Unit image and
coverage proofs reuse `Charter.Coverage` through its public interface;
`Charter.Unit.Construction` adds the raw transversal constructor.
`Charter.Unit.WitnessConstruction` opens the original map owner and retains
the complete raw unit; `Charter.Unit.Transversal` performs only the genuine
nominal-index transport. Raw lift and unit/lift observation modules import
`Charter.Unit.Construction`, excluding the witness wrapper and its projection
helpers from their dependency closures. A regression check enforces this separation.
The raw construction and unit observation closures contain 87 and 88 modules;
the nominal unit wrapper contains 94. Raw lift contains 116 modules and its
Hom observer 119. Changes to nominal unit packaging therefore do not invalidate
those raw construction and observation certificates.
`Charter.Map.Insertion` depends on the cached-data carrier without importing
allocation, coverage or the runtime transversal implementation. Mapping
insertion edits therefore do not invalidate `Charter.Data` or the unit and
counit proof closures. Its complete 50-constraint check exports in 25 seconds;
the initial shared-data refresh verifies 413 constraints in 155 seconds, with
44 other dependencies reused. Source extraction invalidates downstream proof
interfaces conservatively; refresh those interfaces when checking their next
construction boundary instead of rebuilding every client during leaf work.
`Charter.Map.Component` adds the canonical component and cached naturality
contracts without importing allocation, coverage or the runtime transversal.
Its full 71-constraint check exports in 238 seconds and reuses 46 of 47
dependencies and targets. `Charter.Insertion` separately changes canonical
insertion carriers to the allocated owners; its closure adds allocation but
does not depend on mapping or transversal assembly. This keeps revisions to
the canonical mapping proof independent of allocated-carrier adaptation.
The combined runtime wiring passes the source-closure typecheck in 1.7 seconds.
`Charter.Map.Action` depends on both leaves but still excludes coverage and
runtime transversal assembly. Its full 171-constraint check exports in 214
seconds with 50 dependencies reused; public observations of the assembled action
batch 20 rejection cases into three compiler calls with a separate baseline.
`Charter.Map.Image` observes the evaluated insertion through these public
interfaces. Its 54-module closure excludes `Map.Morphism`, `Map.Value`, the
native transversal and all outer Charter assembly; a dependency regression
protects that boundary. The full 181-constraint check exports in 107 seconds at
24 GiB, reusing 53 interfaces. This allows image and inverse proofs to develop
without repeating the more expensive native construction check.
`Charter.Map.Morphism` adds the actual transversal, full-image agreement and
owner-transfer assembly over `Map.Action`, `Map.Value` and `Map.Image`. Its
84-module closure excludes `Charter.Internal`, lowering, unit/counit transversal construction and
stable-transversal assembly. A dependency regression protects that separation;
with dependencies fresh, its checks reuse all 83 imported interfaces.
Its full 412-constraint check exports in 95 seconds at a 40 GiB cap.
The resource cache retains this successful cap only for this module.
`Atlas.Materialization.Index` owns the shared carrier-index transport and
primitive Hom wrapper. Its 34-module closure excludes data evaluation, native
transversals and Charter, and its full 28-constraint check exports in 14 seconds
at 24 GiB. Its public baseline and five rejection cases pass in two compiler
calls. The consumer and Charter callers import this one adapter directly.
`Charter.Map.Hom` adds the symbolic wrapper and exact materialization, object and
dependent-insertion equations in an 85-module closure. Dependency regressions
keep both leaves separate from outer Charter, unit, counit, lowering and stable
transversal assembly. Refresh stale imports once, then reuse them for local Hom
proofs and public observations. The full Hom check exports 105 constraints in
87 seconds at a 40 GiB cap, reusing all 84 dependencies. Its nine public
rejection cases pass in three compiler calls. Refresh stale imported interfaces
once when the next native assembly boundary is selected.
`Charter.Map.Preimage` isolates the relabeled object inverse and left-inverse
law. Its 63-module closure imports the public transposal and Charter allocation
without the native transversal interpreter, `Map.Hom`, `Map.Morphism`,
`Map.Value` or outer unit/counit/lift assembly; a dependency regression preserves
that separation. Its full 57-constraint check exports in 48 seconds at 24 GiB.
The shared native inverse-membership proof
belongs to `AtlasTransposal.Syntax.Internal`: the private identity record retains
inverse membership, and compatible composites propagate it backwards through
the actual intermediate owner. Its full 365-constraint check exports in 39
seconds, and the public 94-constraint facade exports in 26 seconds. The public
observer returns the exact existing raw lookup, so no second inverse evaluator
or input filter is introduced. Its positive baseline and eight rejection cases
pass in two compiler calls. The Charter leaf's ten rejection cases also pass in
two calls, using a focused batch size of ten; both fixtures stay at a 24 GiB cap. A change to this shared record invalidates
dependent native interfaces; refresh those at the next selected assembly.
`AtlasTransposal.Element.Index` isolates genuine carrier-index transport in a
42-module closure. It retains the full element and the witness domain, including
rejection outside that domain, without importing native syntax. The
`AtlasTransposal.Objects.Index` adapter adds the existing native evaluator in a
50-module closure and excludes all transversal and Charter assembly. The
`Charter.Map.Objects` leaf alone joins these observations to `chartHom`; its
89-module closure excludes the outer Charter, unit, counit and stable assembly.
The dependency regression protects these lower boundaries. The full Charter
leaf exports its 74-constraint check in 91 seconds at 40 GiB.
`Charter.Map.Ordered` keeps its inverse callback at the native construction
boundary and obtains the shared Hom/object equality through `Charter.Map.Order`.
Refresh that order interface once for its re-exports, then check the complete
constructor. The checked object and raw-inverse dependencies remain reusable.
Native/Hom refreshes run in one pipeline while independent Lean, public-guard
and inventory work proceeds. The lower index leaves retain their 24 GiB caps.
`AtlasTransposal.Objects.Construction` assembles the existing native Hom and
inverse in a 51-module closure; `OrderedAtlasTransposal.Index` adds the order
certificate in a 56-module closure. Both exclude Charter, transversal assembly
and the native inverse-observation leaf. Their full checks and interface exports
pass at 24 GiB in 68 and 49 seconds respectively. Native-index `Nothing` and
`Just` wrappers preserve conditional candidate refinements through GHC's carrier
indices. Twenty-five public rejection cases pass with two positive baselines in
four compiler calls using batch size 32. The targeted Lean build passes, and the
shared order interpretation theorem also supplies `OrderedMorphismAction`.
The inverse owner-transfer helpers live in `Charter.Owner`, whose 50-module
closure excludes transversal assembly. That module enables refinement inference
for the returned `Maybe` carrier and exports its full 32-constraint check in
30 seconds. The mapping assembly uses explicit contracts and fast mode. Keep
binder diagnostics separate from the required full module check and interface
export; a heap overflow does not certify any proof.
Raw symbolic composition unfolds through `Atlas.Materialization.Composition`.
This proof leaf depends on the syntax and owner witnesses without importing the
shared materialization facade, data evaluation or coverage. Its full check
exports in 12 seconds, and the dependency regression prevents those heavier
imports. Adding the raw-fold equation therefore preserves all 52 existing
materialized-image interfaces; the combined closure has 53 reusable interfaces.
`AtlasTransversal.CoveredAction` composes the retained whole-image laws without
importing native transposal evaluation or Charter; its dependency regression
checks that boundary. `AtlasTransversal.Image.Native` adds ordered evaluation
and primitive carrier reindexing. The outer interpreter imports both. Shared
boxed normalization laws stay in `Image.Materialized`, so native and covered
proofs reuse one implementation without depending on the outer interpreter.
Primitive image evaluation lives in `Atlas.Morphism.ActionData`, and the
packet and structural action interpreter live in `Atlas.Morphism.Internal`.
`Atlas.Morphism.Complete` adds image evaluation and composite elimination over
that packet and the primitive leaf, without importing the public data evaluator
or Atlas facade. The data facade uses the same packet for evaluation and
elimination. The three image modules' full checks export in about 14, 18 and
18 seconds, reusing unchanged dependency interfaces; refreshing the public
Atlas facade takes another 18 seconds. Normalization observation stays in
`Atlas.Morphism.NormalizedData`, outside those evaluation closures, and its
eight-constraint check exports in 18 seconds with 39 dependencies reused.
Public complete-image rejection fixtures use exported contracts directly;
unnecessary proof unfolding at existential type boundaries can cause solver
elaboration errors, which must never count as rejected false contracts.
Dependency-boundary regression tests protect these separations. Follow the same dependency direction when
adding later construction proofs, rather than putting unused proof helpers in a
widely imported runtime module.

Use this sequence when introducing or changing a dependent construction:

```sh
make -C datra-haskell check-types-focused MODULES=Charter.Counit.Coverage
make -C datra-haskell verify-liquid-plan MODULES=Charter.Counit.Coverage
make -C datra-haskell verify-liquid-focused MODULES=Charter.Counit.Coverage BINDERS=chartCounitCoveredImageAgrees
# Once the leaf proof is ready, check its full public boundary and assembly.
make -C datra-haskell verify-liquid-focused MODULES=Charter.Counit.Transversal
make verify-proof-guards-plan GUARD_FILTER='^counit assembly'
make verify-proof-guards GUARD_FILTER='^counit assembly' GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
```

The fast typecheck compiles the current selected source closure with GHC in a
temporary directory, with LiquidHaskell disabled. It catches imports, GADTs and
type errors without first running dependent proofs; it cannot certify any
refinement and never writes proof certificates or interfaces to the proof cache.
The counit constructor's source-closure precheck completed in 1.7 seconds in the
local audit. Binder checks likewise remain
diagnostic only. Binder diagnostics and public guards keep the LiquidHaskell
plugin enabled but skip GHC object-code generation (`-fno-code`); their temporary
outputs have no consumers. Full checks keep transitive source/refinement fingerprints and
the compiler/solver cache key. Do not substitute an export hash or stale proof
interface to avoid a necessary recheck.

Use `--ghc-timings` with the focused checker when a process spends substantial
time after reporting a proof result. It reports compiler phases, heap residency
and garbage-collection costs without changing the proof cache key.
Also inspect direct imports when memory is exhausted before constraint solving.
LiquidHaskell reads each direct dependency's bundled specifications, including
its transitive specifications. A cached dependency avoids recompilation but does
not remove that loading cost. Avoid redundant imports of large proof interfaces
when the required contracts already arrive through another imported interface;
retain imports needed for Haskell names and verify the resulting public boundary.
Reflected operations still need Haskell scope. Re-export an existing operation
alongside its law when that forms a coherent public interface, so clients can
import both from that boundary without adding an evaluator or proof assumption.
`Charter.Map.Objects` exports its complete 74-constraint proof in 91 seconds
at 40 GiB with the callback aliases supplied through `Charter.Map.Hom`.
The indexed forward-validity lemma belongs in `AtlasTransposal.Objects.Index`,
beside the map it certifies. `Charter.Map.Order` imports that boundary directly,
and its dependency test excludes both native and charted inverse modules. Its
full 160-constraint check exports in 90 seconds at 40 GiB, with 18.1 GB measured
maximum residency and 37,388 MiB total compiler memory in use. Keep forward
validity separate from inverse assembly as later constructor proofs are added.
A `LIQUID: SAFE` line is not a completed module check: the
process must also export its interface and exit successfully before the driver
writes a certificate. In particular, a failure while exporting LiquidHaskell's
annotation must not be treated as an ordinary GHC optimization problem.
`Charter.Map.Ordered` keeps its inverse callback at the consuming constructor
and imports the shared Hom proof through the order leaf. Its complete 232-constraint
proof and interface export pass with the strict-serialization toolchain in
87.1 seconds at 48 GiB, reusing all 96 dependencies. The completed run retains
21.05 GB of live data, reaches 43,740 MiB of total compiler memory and spends
64.4 seconds in garbage collection. Preserve this certificate and the successful
dependency exports when checking the public clients and covered-map assembly.
The independent coverage branch retains its smaller per-module caps.

The isolated serializer comparison uses the pinned `liquidhaskell-boot`
0.9.14.1.1 implementation and a strict name-collection accumulator/traversal.
Both variants decode the same cached interface and emit identical annotation
bytes. Measurements include decoding, collection and encoding, with a 12 GiB
cap and one runtime capability:

| Cached interface | Current traversal: peak live / elapsed | Strict traversal: peak live / elapsed |
| --- | --- | --- |
| `Atlas.Materialization.Index` | 775 MB / 4.65 s | 195 MB / 2.35 s |
| `Charter.Map.Order` | 3,778 MB / 21.36 s | 783 MB / 10.08 s |

The byte-equality checks cover 5,810,860 and 25,966,983 bytes respectively.
The complete patched plugin builds in isolation from the pinned source archive
and exact Cabal revision. A producer and importing client both pass their full
proof checks and export interfaces; the false imported law is rejected.
The reproducible proof toolchain is prepared by
`python3 scripts/prepare_liquid_toolchain.py`. Its checked-in recipe pins the
boot/wrapper source archives, exact Cabal revision and dependency versions,
verifies archive hashes before extraction, and applies the strict serialization
and imported-signature filtering patches. Repeated preparation verifies source
hashes and leaves unchanged sources intact. A changed recipe re-extracts the
pinned sources only after verifying the existing generated tree; modified
sources block both reuse and replacement. Compiler memory limits belong on the boot/wrapper
compiler invocations; the custom Setup executable does not support a global
`GHCRTS=-M12G`.

The stable project lives at `.tools/liquid-toolchain/cabal.project`, with its
own build directory and proof interfaces. The plugin builds successfully at
that path. Old-package annotations cannot supply imported refinements to this
local plugin, as a producer/client compatibility check demonstrates; refresh
the selected dependency closure instead of reusing those annotations as proof
evidence. Both focused drivers accept `--build-dir` to select the matching plan,
package database and cache. Their compiler lock remains shared across build
directories. Focused proof fingerprints include hashes of local dependency
interfaces and compiled libraries because local `inplace` package IDs alone do
not change after plugin edits. All 54 tooling tests pass, including isolated
cache selection, invalidation after local plugin/interface changes, and verified
recipe upgrades that preserve unexpected source edits.

The selected map/lift construction closure contains 122 modules. Reuse every
unchanged exported interface while checking the remaining map, unit and lift
assembly, including `Charter.Map.Construction`, `Charter.Map.Witness` and
`Charter.Lift.Witness`.
The full `AtlasTransversal.Internal` check exports in 159.8 seconds at 24 GiB,
with 15.75 GB maximum residency. The public `AtlasTransversal` facade requires
a 32 GiB export cap and passes in 54.6 seconds, reusing all 71 dependencies.
Its remembered 32 GiB cap does not raise the limits of unrelated leaves.
`Charter.Map.Image` exports in 96.1 seconds at 24 GiB. `Charter.Map.Value`
passes its full proof and interface export in 69.0 seconds at 32 GiB, reusing
all 73 dependencies. The current `Charter.Map.Morphism` passes all 412
constraints and exports in 85.3 seconds at 40 GiB. `Charter.Map.Hom`,
`Charter.Map.Objects` and `Charter.Map.Order` export in 81.3, 82.9 and
84.4 seconds at 40 GiB. Both native and charted preimage dependencies also
export successfully. The current `Charter.Map.Ordered` proves all 232
constraints and completes interface export in 87.1 seconds at 48 GiB, with
21.05 GB maximum residency. Both public baselines and all 22 ordered-construction
and Hom inverse/order rejection cases pass in four compiler calls.
The unit coverage branch uses its successful 40 GiB export cap with in-place
collection; the map and lift construction checks use their per-module resource
hints. Pending checks require proof, interface export and
process completion; unchanged dependency certificates remain reusable.
An import-only diagnostic confirms that overlapping proof-interface imports can
exceed the 48 GiB cap before the solver starts, even without a construction
body. Changing the collector does not resolve that import set. Keep the
constructor's dependencies focused instead of repeating unchanged checks.
`chartMapFor` returns the raw covered transversal; `chartMap` packages it once
as an `AtlasTransversalMap`, and `chartLiftFor` composes the raw result directly
with the unit. This keeps `AtlasTransversalMap` and its implementation outside
the raw constructor's 104-module closure, with all 103 dependencies reusable.
Native owner observations come through the existing `Charter.Map.Ordered`
interface. The covered constructor re-exports its construction operations and
owner observations, so clients can state the complete contract through that
boundary without separately loading the same upper proof interfaces.
A dependency regression protects this separation. The full map/witness plan
reuses 109 of 111 modules. The constructor's public baseline and all twelve
rejection cases pass in two calls at 48 GiB with in-place collection (115.0 and
130.1 seconds). They retain the whole construction, ordered arrow, independent
native/coverage owners and both inverse premises. The ten lift-construction
rejection cases retain the same complete obligations for raw map composition.
The raw constructor's full 33-constraint proof and interface export pass in
119.0 seconds at 48 GiB with in-place oldest-generation collection. It retains
22.25 GB maximum live data and uses 44,498 MiB total memory. Checker changes invalidate proof certificates; refresh only the selected
construction's required closure. The production source check and all 26 scoped
runtime cases pass for the raw constructor.

Imported signature resolution uses a conservative name filter before loading
GHC identifiers and their interfaces. It skips only ordinary top-level variables
that the existing final filter will discard as unused and out of scope. Local
assumptions, constructors, generated names and uncertain cases retain the full
resolution path; the original final filter remains in place. Exact comparison
against the original imported-signature selection passes on
`Charter.Map.WitnessDomain`, together with its complete 29-constraint proof and
interface export. Two public baselines and all thirteen witness-domain and
projection rejection checks pass with the comparison enabled.

The public map wrapper packages `chartMapWitnessConstruction`, whose checked
witness-projection equations retain the complete `chartMapFor` result. The raw builder
opens both actual owners and transports the original arrow and inverse
callbacks before construction. `chartMapAt` only exposes genuine charted indices
and applies the Atlas-map wrapper. Both public map functions retain this whole
raw result through `atlasTransversalIdentity`, as well as both native and
coverage endpoint pairs and both compatibility predicates. The selected native
ownership proof stays inside the arrow argument, preserving lazy owner
inspection. `chartMapWitnessConstructionAt` composes the two projection laws
with explicit checked defining equations, without expanding the constructor
through PLE. The full module passes all 264 constraints and exports in 97.7
seconds at a 40 GiB heap cap and 1 GiB stack cap. The source closure typechecks
in 2.2 seconds, the construction model builds in 2.8 seconds, and all 26 scoped
runtime cases pass with the complete map and lift witness constructions.

`AtlasTransversal.Index` is aligned: its full nine-constraint proof and export
pass in 46.4 seconds at 24 GiB, and its positive baseline and all eight rejection
cases pass in two calls. The extended indexed witness projection proves seven
constraints and exports in 6.9 seconds at 24 GiB. Its four public rejection
cases, six raw witnessed-construction cases and eleven public map cases all pass
in six compiler calls with batch size sixteen. The public map wrapper passes
its full 50-constraint proof and interface export in 97 seconds. The three
whole-map index rejection cases and their positive baseline also pass; together
these checks verify 24 cases in eight calls. The raw constructor check reuses
all 109 dependencies in its 110-module closure. The 104-module
`Charter.Map.Construction` closure remains fresh.

Treat interface export as part of the resource budget: `SAFE` alone does not
certify a module. The public witness export can approach a 24 GiB cap after
constraint solving has finished. Use 40 GiB for this selected complete
construction and wrapper check, with one compiler and in-place collection.
The witnessed raw construction needs a 1 GiB stack for interface export.
`--stack-limit 1G` (Make `STACK_LIMIT=1G`) records that setting only after a
successful full export and reuses it for that module on subsequent checks.
The resource hint never certifies a module; diagnostics, source-only checks and
failed exports cannot replace it. Stack settings do not invalidate successful
proofs, and unrelated modules retain the compiler's default. All 73 tooling
tests pass, including this resource reuse and certificate separation.
Do not retain a success certificate for an interrupted export. Keep the full
construction agreement at the public boundary when connecting the returned
arrow laws; carry the corresponding guarantee through `chartLift` as well.


`Charter.Map.Ownership` owns the witness and materialized-owner predicates. Its
endpoint proof imports the public native/coverage and materialization interfaces
without importing charted allocation, cached data or `Charter.Map.Morphism`.
The dependency plan contains 73 modules and reuses all 72 dependencies. Its
full eight-constraint check and interface export pass in 47.1 seconds at 24 GiB.
A dependency regression protects this separation. The executable Lean owner
theorem builds in 2.7 seconds; the combined helper GHC closure typechecks in
1.6 seconds. Its public positive baseline and all seven independent native,
coverage and materialized-owner rejection cases pass in two compiler calls.
`Atlas.Witness.Projection` and `Charter.Owner.Witness` expose the complete
stored owner and its exact charted owner. The projection's full seven-constraint
proof and export pass in 6.9 seconds; its public baseline and all four rejection
cases pass in 13.7 and 9.8 seconds. The charted-owner helper's full three-constraint
proof/export and public owner checks pass.

`Charter.Lift.WitnessConstruction` uses those checked projections to retain the
entire `chartLiftFor` result, including the original source map and its coverage
callback. `AtlasMap.Index` proves whole-map transport and injectivity through
`atlasMapIdentity`: its full four-constraint proof and export pass in 21.7 seconds,
reusing all 48 dependencies, and its direct Lean model builds in 2.8 seconds.
Its public baseline and all three whole-map/owner rejection cases pass in 18.4
and 17.8 seconds. The lift wrapper exposes the whole construction in its public contract, with
nine public rejection cases; the raw witnessed lift has five cases. The public
wrapper baseline and all nine rejection cases pass in 106.1 and 105 seconds.
The raw witnessed-lift baseline and all five rejection cases pass in 83.2 and
96.1 seconds, completing their two compiler calls with batch size sixteen. The changed
lift source typechecks in 2.2 seconds. The selected Lean build checks Charter,
CharterMap, CharterTransversal and CharterLift in 7.4, 3.9, 2.8 and 3.0 seconds.
All 26 scoped Atlas/Charter runtime cases pass, including native inverses on
accepted and off-domain inputs.
All eight required unit/action dependency exports pass in four two-module
batches, reusing their measured heap limits and a 1 GiB stack. The 123-module
lift construction and witness checks pass across their 123-module closure.
Refresh affected dependencies when checking the added observation laws. The raw
`chartLiftFor` signature spells out the allocated target carrier so generated
composition casts use the same logical type as its components. Its full
27-constraint proof and interface export pass in 106.8 seconds at 40 GiB,
reusing all 119 dependencies.
`chartLiftLeftInverse` states its source and datum arguments explicitly, matching
the Haskell cell quantifier while preserving the complete unit round-trip law.
Both inverse helpers live in `Charter.Lift.Inverse`, whose 53-module closure
excludes native transversal and lift assembly. Normal refinement inference
preserves validity inside `Just`; the larger assembly keeps fast mode. The
inverse leaf's full eleven-constraint proof and export pass in 29.4 seconds at
24 GiB, reusing all 52 dependencies. Its direct Lean target builds in 2.6 seconds,
the dependent lift model builds in 3 seconds, and the current source closure
typechecks in 2.3 seconds. The public inverse baseline and all seven rejection cases pass in 30.2 and 27.7 seconds.
The witnessed lift construction also spells out its raw target carrier at the
newtype projection. Its full 172-constraint proof and interface export pass in
111.6 seconds at 40 GiB, reusing all 121 dependencies. The public wrapper
passes its full 41-constraint proof and interface export in 112.1 seconds,
reusing all 122 dependencies. All selected construction/witness clients pass: the completed object, map
observation, raw lift, inverse and two witness fixtures check 39 rejection cases
and six separate positive baselines in twelve compiler calls. `Charter.Map.Observation` also passes its full 101-constraint proof and
interface export in 98.9 seconds, reusing all 104 dependencies. Its public baseline and all six rejection cases pass in 74.3 and 71.2 seconds.

`Charter.Unit.Observation` and `Charter.Lift.Observation` isolate the next
returned-arrow proof boundary from witness wrappers, counit and lowering. The
unit observation retains the entire dependent image of the actual unit; the
lift observation identifies the entire composed Hom. Their six and four
rejection cases, together with four shared composition/data-projection cases,
plan six compiler calls. Keep this batch separate from the completed
construction clients. The shared proof belongs with the native transversal
normalizer and reuses checked symbolic identity/associativity; the composition
algorithm and its raw inverse behavior stay unchanged. The data projection
must expose equality with the full ordered image so callers retain its
insertion and inverse, as well as its endpoint observations.

The shared transversal observation changes pass a focused 68-constraint check.
Identity proofs carry both native and Hom laws in the existing index-preserving
law bundles, so the original arrows retain their refinements across genuine
GADT equalities. The composition algorithm is unchanged. The direct
`TransversalHom` Lean model builds in 3.2 seconds; the unit-observation and
updated lift models build in 2.6 and 3 seconds. The whole changed Haskell closure
typechecks in 2.4 seconds and the final native proof adjustment in 1.6 seconds.
Full native-module certification and four public cases remain pending. The
lift-observation cache preview selects 17 affected modules and reuses 106;
refresh them in bounded batches after the shared boundary is certified, using
remembered per-module heap limits.

The public `chartMap` and `charterFunctorHom` now delegate to
`Charter.Map.Witness`. Its callbacks cross the owner boundary through
`Charter.Map.WitnessDomain`, whose 49-module closure reuses 48 dependencies;
its full 29-constraint check and export pass in 25.9 seconds at 24 GiB.
`Charter.Object` supplies the shared object index without importing unit
construction. Its explicit `ChartedAtlasObjectAt` alias lets raw contracts state
the same allocated carrier without nested object-index type families; the
type-only module exports in 22.3 seconds. The dependent Lean callback model
builds in 2.7 seconds, the production GHC source closure typechecks in
2.3 seconds, and all 26 scoped runtime cases pass. The runtime check includes
owner inspection with an unevaluated arrow and inverse callbacks. Eleven
callback-domain rejection cases and eleven public map-wrapper cases plan four
compiler calls with batch size sixteen. The callback positive baseline and all
11 rejection cases pass in two compiler calls. The public map-wrapper baseline
and all eleven rejection cases also pass in 99.7 and 77.4 seconds. The standalone strict-plugin
ordered-constructor export passes at 48 GiB, reusing every successful
dependency certificate. Its ordered-construction and Hom inverse/order public
baselines and all 22 rejection cases pass in four compiler calls.

Short independent Lean, GHC and scoped runtime checks can run between these
batches without restarting any successful dependency check. The strict-serialization
project is the default for proof Make targets, with one shared configuration in
`scripts/liquid.mk`. Its constructor export and public clients are both checked.
Prepare the pinned sources, build only the proof toolchain dependencies and
configure the library before using focused checks on a fresh checkout:

```sh
make prepare-liquid-toolchain
make -C datra-haskell verify-liquid-plan MODULES=Charter.Map.Construction
```

Planning never prepares or builds dependencies. Full `verify-liquid` prepares
the default toolchain automatically. Preparation uses the pinned local GHC when
available and otherwise verifies GHC 9.14.1 from `PATH`, including in CI.
`LIQUID_PROJECT` and `LIQUID_BUILD_DIR` remain explicit overrides; selecting a
custom project does not silently reuse the default build directory. Runtime
validation continues to use `CABAL_PROJECT` and `RUNTIME_BUILD_DIR`.
For public guards against focused interfaces, select `GUARD_INTERFACES`
explicitly after checking that boundary. Full-library guards use the Cabal
build's interfaces, avoiding a stale focused-cache override.

```sh
make -C datra-haskell verify-liquid-plan MODULES=Charter.Lift
make verify-proof-guards-plan GUARD_FILTER='^charter lift (construction|inverse)' \
  GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
```

Keep each selected source closure stable until its running check finishes;
independent lift-model, caller and documentation work can proceed meanwhile.


The combined `Charter.Lower` closure exports successfully with
`make -C datra-haskell verify-liquid-focused MODULES=Charter.Lower HEAP_LIMIT=32G`.
The Make targets accept the same cap as `HEAP_LIMIT=32G`.
Its measured full check took 77 seconds, with about 62 seconds in garbage
collection and 30 GiB total compiler memory in use. `Charter.Unit.Coverage` also
requires a 32 GiB cap for interface export: its complete 67-constraint check
exports in 75 seconds, with 52 seconds in garbage collection and about 30 GiB
total compiler memory in use. These measurements distinguish completed proofs
from failed exports.
`AtlasTransversal.Internal` also needs the 32 GiB export cap for the retained
covered-action boundary. The driver remembers that successful per-module cap;
its 518-constraint check and public-facade export reuse the 69 unchanged
dependency interfaces. Keep binder diagnostics separate from this full export
and check concrete public callers, including the ordinary identity call, before
closing a generalized-index API boundary.
`Charter.Map.Value` uses a remembered 40 GiB export cap with the native inverse
ownership interface. Its full 65-constraint check and interface export complete
in 92 seconds, reusing 73 dependency interfaces. A 32 GiB cap is insufficient
for this interface export even when all proof constraints pass. Its 74-module
closure excludes unit, counit, lift and stable-transversal assembly; subsequent
edits to the value leaf reuse the remaining interfaces.

`AtlasTransversal.Image.Validity` reuses the checked `orderedMaterializedImage`
theorem and isolates owner adaptation and genuine carrier transport.
`Charter.Coverage.Ordered` combines that validity with cached coverage without
importing `Charter.Map.Ordered` or `Charter.Map.Hom`. It has a remembered successful
32 GiB cap, with a full-check/export measurement of 71 seconds. The 24 GiB cap
is insufficient for its export and spends about 121 seconds in garbage collection
before failing. Both current interfaces export: validity checks 26 constraints
in 56 seconds at 24 GiB, and ordered coverage checks 11 in 71 seconds at
32 GiB. Their Lean target builds. Keep the public fixtures separate from the
constructor's heavier closure. The ordered-coverage public baseline and all
five rejection cases pass at 32 GiB in 67 and 83 seconds. The native-validity
baseline and all eight rejection cases pass at the same cap in 48 and
56 seconds. A 24 GiB cap is insufficient for the ordered-coverage client.

The driver records the heap cap of each successful full check in separate,
atomic resource metadata. Its automatic choice is 24 GiB, or a remembered
successful 32, 40, 48 or 64 GiB cap for that module; an explicit `--heap-limit` or
`HEAP_LIMIT` overrides it. Other or malformed remembered values use 24 GiB.
The resource regression checks that a larger cap remains local to its required
module. Resource hints survive a failed recheck, so invalidating a certificate does not
repeat a known heap-cap failure. They never certify a module, alter a proof
fingerprint, or skip a required check. Diagnostics and typechecks do not record
export settings; plans remain read-only and report the selected cap.
When extracting a checked construction into a new module, use its known
successful heap and stack settings for the first export. Resource hints are
keyed by module name, so a new name has no inherited setting. Narrow any explicit
override to that extracted module; let unrelated checks keep their own limits.
`COMPACT_GC=1` (driver `--compact`) selects in-place oldest-generation
collection. A successful full export remembers this Boolean setting only for
that module, independently of its proof fingerprint. Failed checks, binder
diagnostics and source-only checks do not establish new resource hints. Plans
report compaction when selected, and unrelated modules keep their ordinary
collector. All 54 tooling tests pass, including cache reuse, per-module
compaction retention, failure handling and the source-check RTS boundary.
Check host headroom before selecting a larger cap. Bound diagnostic runs, inspect their
terminal result, and stop repeated runs with unchanged inputs. An import-only diagnostic
can distinguish dependency/interface costs from the target theorem before
changing proof structure or compiler optimization flags.

Verification plans are read-only and can run while a check holds the cache lock.
They report previous per-module timings, their sum and missing measurements;
these estimates exclude configuration and binder-diagnostic time. Successful
checks print their measured duration. The planner treats missing or partially
written certificates as cache misses, and new certificates are replaced
atomically.

Public rejection cases now batch eight independent functions by default.
Mixed fixtures batch their independent runs while keeping extra declarations,
production mutations and type failures isolated. Every batch requires a checked
positive fixture and a refinement mismatch in each negative function. The
current 2,046-case inventory plans 857 compiler calls instead of 2,046; the thirteen
counit assembly cases plan three instead of thirteen. This measures startup count,
not a wall-clock speedup. Use `GUARD_BATCH_SIZE=1` for isolated diagnostics.
`verify-proof-guards-plan` reports selections and compiler calls without running
them. Do not repeatedly run all guards while developing a local proof.
Observation fixtures select complete declaration names and rename only complete
identifiers. A regression checks that a shared name prefix cannot select a
different observer or prevent batching. The fourteen Charter morphism cases
plan three compiler calls, including their positive baseline. The ten actual
Hom inverse/order cases share one public fixture; batch size sixteen checks
them in two calls, retaining a positive baseline and one mismatch per false law.
Anchor focused filters to the intended law families and inspect their dry-run
selection. A broad match can pull in stable-transversal fixtures whose downstream
interfaces need a separate refresh. Check those fixtures when their construction
boundary is selected. Keep first-order Hom laws that require PLE unfolding in a
separate public fixture from the rank-polymorphic composition callbacks, so the
callback checks retain their required proof settings while both groups batch.

Keep runtime and proof caches separate, one compiler active at a time, and work
on independent source, Lean proofs, fixtures or documentation while a necessary
check runs. Complete the relevant public checks and core runtime regression
after a construction closes; reserve full-library checks and the preprint audit
for final validation. Splitting a module has a one-time verification cost, so
prefer stable boundaries that remove repeated downstream work.

The focused verifier retains successful interfaces in the ignored
`datra-haskell/dist-newstyle/alignment-liquid` build cache. It follows only the
requested modules' local dependencies and fingerprints source text transitively,
so refinement-only changes also rebuild dependent public interfaces even when
GHC export hashes stay unchanged. It checks the pinned solver and includes solver
and compiler configuration in the cache key. Failed checks invalidate their cache entries.
Select public facades as targets so their refinements are refreshed before client
checks. Temporary rejection-test sources are removed after use.

Public fixtures with independent rejection functions use batches of eight by
default to share compiler startup and interface loading. `GUARD_BATCH_SIZE`
overrides that size. Batch mode
first verifies the positive fixture, then requires a refinement mismatch in
every separately named rejection function. Missing rejections, errors in the
positive fixture, and compiler/backend failures fail the check. Tests with extra
declarations and mutations of production modules remain isolated. For example:

```sh
make verify-proof-guards GUARD_FILTER='^Atlas map Hom (wrapper|data retains)' GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid" GUARD_BATCH_SIZE=4
```

For proof debugging within a large module, select explicitly typed top-level
binders without certifying the whole module:

```sh
make -C datra-haskell verify-liquid-focused MODULES=StableAtlasTransversal.Internal BINDERS="nativeIdentityLeft nativeIdentityRight"
```

This diagnostic mode verifies or reuses dependencies normally, but compiles the
target in a temporary directory and never updates its cached interfaces or
success stamp. The temporary directory is removed on success or failure. A
successful diagnostic is not a full-module verification result: run the selected
public facade's full check before its public-client checks.

Keep LiquidHaskell's built-in `--diffcheck` mode diagnostic-only as well. In
the pinned version, it compares the target file with a saved source snapshot
and prunes binders with unchanged signatures; it does not establish that
imported refinements or reflected dependencies are unchanged. The alignment
verifier's transitive dependency fingerprints and complete-module success
stamps remain the authority for reusing public proof interfaces.

Runtime checks use the separate ignored `datra-haskell/dist-runtime` build cache;
switching between them and LiquidHaskell checks must not reconfigure the same
artifacts. Keep these build caches across iterations. Use targeted Lean builds
for the changed executable modules, for example
`LEAN_NUM_THREADS=1 ELAN_HOME="$PWD/.elan" .elan/bin/lake build Executable.Atlas.Coverage`
from the repository root. A runtime test-name filter limits executed tests; it
does not narrow Cabal's library dependency graph. Run runtime checks after
executable changes or a completed construction, rather than after edits confined
to LiquidHaskell annotations. Binder diagnostics still need GHC to compile the
target module, but avoid verifying every unrelated definition in it. Keep one
compiler job active at a time. Reserve complete-library proof builds and
the preprint build for final validation, rather than repeating them after each
change. Final LiquidHaskell verification
must use fresh `datra-haskell` library artifacts to check the complete dependency
graph against the final contracts.
The absence of trust directives is an invariant throughout this work, not a
substitute for the remaining representation and assembly proofs.

## Remaining-module audit

This inventory covers every `partial` and `pending` entry in
[`lean-correspondence.json`](../../datra-lean/lean-correspondence.json), with the
relevant Haskell boundaries, Lean definitions and next completion gates. The
classification describes the remaining work separately from the manifest's
conservative completion status. Each unfinished module appears exactly once in
the partial or pending table.

### Reviewed correspondence boundaries

The current-state and implementation-priority sections record validation results.
These declaration mappings retain the specific closure evidence for the checked
boundaries; they do not certify the remaining outer callers or replace a refresh
when a dependency changes.

| Checked boundary | Executable interpretation and retained behavior |
| --- | --- |
| [AtlasTransposal.Element.Ownership](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Ownership.hs) | The declaration review covers the private normalized owning package, all three complete-value observers, actual-domain construction, rank-two elimination and whole-source one-page uniqueness. Lean retains the original record in the semantic owning carrier. The full 24-constraint proof/interface export, positive public baseline, ten refinement rejections, four constructor/coercion barriers and focused runtime case pass. The package is aligned; forward/inverse action preservation and the native consuming APIs remain open. |
| [DomanialInclusion.Preimage](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Preimage.hs) | sameObjectPosition and constantObjectPreimage retain the exact coordinate test and every raw lookup. constantObjectPreimageOwnedLeftInverse recovers the whole constructor-controlled source from one-page ownership and its actual origin. The complete eight-constraint proof/interface export, both Lean targets, public baseline and all nine rejection cases pass. The inverse algorithm is unchanged; the outer construction must migrate its accepted-source contract before consuming the new law. |
| [PageElements.Singleton](../src/DatraCore/Atlases/Core/PageElements/Singleton.hs) | The native singleton-cell and full-record normalization laws retain the actual chain/value, position and origin trace suffix. They are applied after the native origin branch reveals equal endpoint carriers. The Lean folio laws and native-index specialization build in 2.7 seconds. The full 13-constraint proof/interface export passes in 3.6 seconds with all 14 dependencies reused; the public baseline and six rejection cases pass in 3.0 and 2.8 seconds. The helper is aligned; its native-lookup and owning-package callers require their own checked evidence propagation. |
| [PageElements.Ownership](../src/DatraCore/Atlases/Core/PageElements/Ownership.hs) | The private package retains the actual domain, original native source and complete one-page normalization to that domain's origin. ownedPageElementSingleton exposes the source equality, and normalization preserves the invariant by idempotence. The native index establishes it before carrier erasure. Current full proofs/export pass for PageElements.Internal (358 constraints, 14.8 seconds), PageElements (27 constraints, 5.3 seconds) and this module (53 constraints, 7.8 seconds). The Lean proof, positive public baseline, ten refinement rejections and all four focused runtime cases pass. Private fields and nominal roles retain the construction, update and coercion barriers. This module is aligned; transposal accepted-source and inverse-law interfaces must consume the evidence. |
| [Atlas.Ownership](../src/DatraCore/Atlases/Core/Atlas/Ownership.hs) | The declaration review covers both public functions. atlasOwnedElement retains the entire source at its actual owning domain. normalizeAtlasOwnedElement uses atlasNormalizationAgrees and retains the actual domain and exact Atlas normalization of the original raw record. The owning Lean interpretation and retained-cell equations build; the full six-constraint proof/interface export passes in 12.1 seconds. The public baseline and seven rejection cases pass in two compiler calls, and the scoped runtime case checks intermediate, padded and origin carriers. This module is aligned; the transposal accepted-source and inverse-law interfaces still need the owning evidence. |
| [Charter.Data](../src/DatraCore/Atlases/Derived/Cartography/Charter/Data.hs) | The declaration review covers ChartedDatum, raw membership, canonical construction and coverage, rank/decoder round trips, both insertion directions, cache-preserving maps and all normalized Atlas action laws. rawCachedDatumValid retains trace validity, raw datum admission, candidate-code and canonical-code tests; rawCachedDatumValid_checks exposes all four. The owning-carrier cachedDominion, cachedDataMap, cachedDataPreimage and cachedAction models preserve the stored code, original data action and target-rank rejection of inverse candidates. The raw image and owning-carrier models build. The grouped cleanup passes the public source check in 3.1 seconds. All 26 scoped runtime cases pass. The reverse owning-payload bridge remains separate. The fresh full check proves 401 constraints and exports the interface in 133.8 seconds at 24 GiB with a 1 GiB stack. This module is aligned. |
| [Charter.Allocation](../src/DatraCore/Atlases/Derived/Cartography/Charter/Allocation.hs) | The declaration review covers chartedPresentation, its refined AtlasDataConstruction instance, retainChartedAtlas and all five allocation observations. The presentation retains the original pagination and exact chartedAction; cachedAtlas and dataConstruction model the owning construction and cachedInterpretationIso identifies its written meaning. rawCachedAllocation_normalizedMembership observes the actual generic allocation at arbitrary raw occurrences using the checked predicate-action membership contract; it neither requires an owning occurrence nor infers an owning payload from acceptance. The rank, data-map and origin-rank observations retain the complete cached carrier. The new raw equation and dependent Lean targets compile, and all 26 scoped runtime cases pass. The fresh full check proves 125 constraints and exports the interface in 49.1 seconds at 24 GiB with a 1 GiB stack. This module is aligned. |
| [Charter.Counit](../src/DatraCore/Atlases/Derived/Cartography/Charter/Counit.hs) | The declaration review covers the raw value projection, complete component and original inverse callback, identity-indexed insertion, normalized complete image and cached witness, page and naturality laws, object inverse and its rejection branch, order, ordered assembly and both data observers. rawCachedCounitValue proves original raw admission from the normalized cached predicate; the allocation equation supplies exactly that premise. cachedCounitComponent and cachedCounitComponents retain the supplied inverse, and cachedCounitPreimage_retains models both valid and invalid object lookups. cachedCounitOrdered_data_owner transports the complete evaluator through equality of the retained owner; cachedCounitMorphism_interpretation connects the owning action to the written counit. Existing public assembly and returned-output observation checks pass. The new raw projection and dependent Lean targets compile, and all 26 scoped runtime cases pass. The fresh full check proves 417 constraints and exports the interface in 135.7 seconds at 48 GiB with a 1 GiB stack. This module is aligned. |
| [Charter.Hom.WitnessNaturalityRight](../src/DatraCore/Atlases/Derived/Cartography/Charter/Hom/WitnessNaturalityRight.hs) | chartHomEquivNaturalityRight compares the actual public composite lift with charterFunctorHom composed after the actual first lift. The typed three-result helper retains both lift equations and the complete returned map, uses chartLiftWitnessAt and chartMapWitnessAt at genuine indices, transports the whole composition, and reuses chartLiftNaturalityRightForImage. chartWitnessBackward and chartWitnessLeftInverse retain the original supplied partial inverse and law. cachedLiftForWitness_naturality_right_data models the two actual witnessed lifts and the actual witnessed target map; the dedicated Lean model builds in 3.0 seconds. The combined naturality/assembly source closure typechecks in 3.2 seconds and the current dedicated Lean model builds in 3.1 seconds. The public positive baseline and all nine complete-output/owner/input/original-inverse rejection cases pass in 187.5 and 192.7 seconds. All 188 constraints and full interface export pass in 207.5 seconds at 64 GiB. The declaration review covers the public proof and typed three-result helper. Both actual lifts and the actual charterFunctorHom result survive whole-arrow transport; the original backward lookup and inverse law are transported through the checked witness-domain adapters. cachedLiftForWitness_naturality_right_data compares those same witnessed constructions on the complete owning input. This naturality leaf is aligned; the separate adjunction-bundle baseline and all thirty rejection checks also pass. |
| [Charter.Hom.WitnessNaturalityLeft](../src/DatraCore/Atlases/Derived/Cartography/Charter/Hom/WitnessNaturalityLeft.hs) | chartHomEquivNaturalityLeft compares the actual public lift of the native composite with the preceding map composed into the actual public middle lift. It derives composite ownership by transporting chartCompositeOwners through genuine source, middle and target equalities. Its typed two-result helper retains both constructor equations, reuses chartLiftWitnessAt and composeTransversalsFor, and applies the checked raw source-naturality law to the complete admitted input. cachedLiftForWitness_naturality_left_data models the two actual witnessed lifts and the original preceding map; the dedicated Lean model builds in 3.1 seconds. The external-client positive baseline and all seven complete-output/owner/admitted-input rejection cases pass in 143.6 and 147.4 seconds. The dependency regression excludes lower, both inverse branches and target naturality. The source closure typechecks in 2.9 seconds. All 129 constraints and full interface export pass in 190.2 seconds at 64 GiB. The declaration review covers the public proof and typed two-result helper. Both retain the actual source/middle maps and returned lifts, derive composite ownership from the original arrows, and compare the complete dependent output after genuine index transport. The Lean equation names those same witnessed lifts and original preceding map. This naturality leaf is aligned; the separate adjunction-bundle baseline and all thirty rejection checks also pass. |
| [Charter.Map.Value](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Value.hs) | The review covers normalizedImageOwnersAgree, chartMapValue and its owned-image callback. The callback transfers the complete normalized occurrence/datum pair to the actual target owner and supplies its selected coverage witness to chartCellData; chartMorphismImages derives the exact native-image premise from the materialized input arrow. cachedMapValueCoverage and cachedMapValue retain the original component datum and certify that same covered output. The full 65-constraint proof/export, Lean construction and public baseline with six rejection cases pass. This leaf is aligned under its explicit owning-input and complete-image premises; it does not construct an owning dependent cell from raw trace validity. |
| [Charter.Map.Image](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Image.hs) | The review covers normalization of the installed action, construction of its complete OwnedAtlasInsertion, application and partial-inverse observation. cachedMapActionImage_exact identifies the packet with the evaluated primitive image; cachedMapActionImage_apply retains the canonical forward result at the normalized source, and cachedMapActionImage_preimage retains both stages of the original lookup, including failure on admitted targets outside the image. Full proof/export (181 constraints), Lean build, public baseline and all twelve packet/application/inverse rejection cases pass. withChartMorphismImage consumes the exact packet. This observation leaf is aligned. |
| [Charter.Map.Morphism](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Morphism.hs) | The review covers the private ChartedMorphism record and projections, complete-owner materialization, image and object agreement helpers, forward/action constructors, indexed action elimination, final morphism and image consumer. The retained record binds the actual returned morphism to the original arrow, normalized action, original inverse and chosen forward insertion. withChartMorphismImage preserves the consumer property while exposing that same complete image. cachedMorphismConstruction, ChartedMorphism.image_exact, ChartedMorphism.image_preimage and withCachedMorphismImage model the retained construction; cachedMorphism_interpretation identifies its page and data action with the written Charter map. The full 412-constraint proof/export, production typecheck, Lean build, public baselines and all fourteen construction/object/image rejection cases pass. Scoped Atlas/Charter runtime checks pass. chartHom and the returned-map observation carry the complete construction onward. This morphism boundary is aligned. |
| [Charter.Map.Hom](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Hom.hs) | The review covers chartHom and its materialization, object and complete-insertion equations. cachedHom is the exact indexed primitive wrapper of cachedMorphism; cachedHom_owners retains both complete owners and compatibility, cachedHom_materialize/image retain the whole morphism and insertion, and cachedHom_interpretation identifies the written Charter map. chartMapForHom and chartMapForMaterializes carry these equations through the raw returned transversal, and chartMapWitnessAt retains that construction through the public wrapper. Full proof/export (105 constraints), production typecheck, Lean build, public baseline and all nine rejection cases pass. This Hom boundary is aligned. |
| [Charter.Map.Preimage](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Preimage.hs) | The review covers ChartedObjectElement, chartObjectPreimage, both Maybe branches and the original native left inverse. Relabeling retains the complete raw occurrence and every lookup result; candidate validity is conditional on owning target validity. cachedObjectPreimage_valid/none/some and cachedObjectLeftInverse model those exact branches and the owning-input round trip. chartOrdered derives the actual native target owner and supplies the checked Hom/object equation before installing this inverse. Full proof/export (57 constraints), production typecheck, Lean build, public baseline and all ten lookup/owner/inverse rejection cases pass. The scoped runtime cases cover normalized padded input and off-image lookup results. This inverse leaf is aligned. |
| [Charter.Map.Objects](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Objects.hs) | The review covers chartHomObjectRelabel and its public re-exports. It identifies the complete actual Hom output with the relabeled original native output, using the materialized Hom, normalization and genuine owning-input validity. cachedHom_objectRelabel states the same complete dependent-element equality on the interpreted carrier. chartOrdered supplies the native ownership premise before using it in the inverse callback. Full proof/export (74 constraints), production typecheck, Lean build, public baseline and all four output/input/owner rejection cases pass. This observation leaf is aligned; the separate reverse raw-to-owning payload bridge remains open. |
| [Charter.Map.Order](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Order.hs) | The review covers chartHomPreservesOrder and the re-exported Hom/object equation. Both complete owning inputs and strict input order remain required. The proof transports the original native ordered-transposal law through the two exact Hom/object equalities; cachedHom_preservesOrder and cachedObjectAction_order model the interpreted and raw action laws. chartOrdered installs this callback on the same retained Hom. Full proof/export (160 constraints), production typecheck, Lean build and all six order rejection cases in the shared positive inverse/order fixture pass. Scoped runtime checks exercise the stored order callback. This order leaf is aligned. |
| [Charter.Map.Ordered](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Ordered.hs) | The review covers chartOrdered, chartHomObjectLeftInverse and the re-exported public operations. The constructor derives native source/target ownership, installs the exact chartHom with chartObjectPreimage, and supplies checked inverse and strict-order callbacks for that same Hom. Its contract retains the full native forward action, inverse, owners and both owning-domain predicates. cachedOrderedConstruction_retains preserves these operations; its interpretation keeps native/owning-action agreement explicit. chartMapFor consumes this exact ordered value and covers its actual dependent image. Full proof/export (232 constraints), production typecheck, Lean model, twelve constructor and ten shared inverse/order rejection cases pass. All 26 scoped Atlas/Charter runtime cases pass. This ordered assembly is aligned; the separate owning-payload bridge remains open. |
| [Charter.Owner](../src/DatraCore/Atlases/Derived/Cartography/Charter/Owner.hs) | The full 32-constraint Haskell check proves that equal complete owners preserve canonical-cache validity, allocated charted owners, every inverse lookup and the left-inverse law. The corresponding Lean target builds. Its public baseline and all eight cache/allocation/inverse rejection cases pass in two compiler calls. Finish declaration/interpretation review. The declaration review covers both complete-owner equality lemmas and both original-inverse transport helpers. chartedOwnersAgree and cachedAtlasOwnersAgree model cache predicates and generative allocation; cachedBackwardFor_lookup retains every supplied lookup, and cachedBackwardFor_leftInverse transports its original proof. No scalar owner identifier or trace test substitutes for complete owner equality. The final public baseline and all eight cache/allocation/inverse rejection cases pass; the current full certificate is reused by the upper Charter closure. This owner-transport leaf is aligned; the reverse owning-payload bridge remains separate. |
| [Charter.Map.WitnessDomain](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/WitnessDomain.hs) | chartWitnessAccepts and chartedWitnessValid observe the actual complete owner through projectAtlasWitness. chartWitnessDomainAt and chartedWitnessValidAt retain raw membership, trace and cache validity across elimination. chartWitnessBackward preserves the supplied Maybe result and transports successful cache validity; chartWitnessLeftInverse retains its supplied inverse law. The dedicated Lean model separates complete raw-owner predicate agreement from transport on the interpreted dependent carrier; it does not convert scalar trace validity into an owning dependent cell. The 49-module dependency plan reuses all 48 dependencies and excludes the map component and construction branches. Eleven public rejection cases plan two compiler calls. The production source closure typechecks in 2.3 seconds, the dedicated Lean model builds in 2.7 seconds and all 26 scoped runtime cases pass. Its full 29-constraint proof and interface export pass in 25.9 seconds at 24 GiB. The public positive baseline and all eleven rejection cases pass in two compiler calls. Named reflected observation functions keep the witness projection and elimination proof on the same function value. The declaration review covers both private owner predicates, their two witness projections, the two domain agreements and the original backward/left-inverse adapters. projectAtlasWitnessOwner applies to the exact membership and cache predicates, while rawWitnessDomainAt preserves the raw trace and membership observations without asserting an owning dependent cell. cachedWitnessBackward_lookup and cachedWitnessBackward_leftInverse retain the complete supplied lookup and proof on the interpreted carrier. The public baseline and all eleven domain/lookup/cache/inverse rejection cases pass. The current full certificate and dependent Lean models are checked. This witness-domain leaf is aligned; it does not close the separate reverse owning-payload bridge. |
| [Charter.Map.WitnessConstruction](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/WitnessConstruction.hs) | chartMapWitnessConstruction opens both complete owners and retains the actual chartMapFor result after whole-arrow and original inverse transport. chartMapWitnessConstructionAt composes the indexed projection laws with explicit checked defining equations, without PLE expansion of the constructor. Both endpoint pairs and compatibility predicates are retained. The native ownership proof stays deferred inside the arrow argument, preserving lazy coverage-owner inspection. The full 264-constraint check and interface export pass in 89.7 seconds with a 48 GiB heap and 1 GiB stack, reusing all 109 dependencies. The dedicated Lean model passes. Its external-client baseline and all six rejection cases pass in 71.1 and 71.6 seconds. All 26 scoped runtime cases pass with the final proof calls. The declaration review covers the two indexed owner-opening callbacks, ChartMapRawWitnessOwners, the constructor and its reopened equation. The target callback derives chartMapMorphismOwners on the transported original arrow before calling chartMapFor and transports the original backward/left-inverse callbacks through the checked witness-domain adapters. witnessConstructionAt and cachedMapForWitness retain that complete raw result. The full proof/export, direct public baseline and six rejection cases pass; the aligned chartMapWitnessAt boundary and checked public target-naturality implementation consume this exact retained result. This witness-construction leaf is aligned. |
| [Charter.Map.Construction](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Construction.hs) | chartMapFor assembles the raw transversal from the actual chartOrdered value and its exact-image coverage. Its closure excludes AtlasTransversalMap; the public witness wrapper owns that packaging, and lift composes the raw arrow directly. Its contract retains the whole transversal construction and selected coverage callback, the full stored ordered arrow, both coverage owners, native compatibility and both native endpoint owners. Production chartMap delegates after opening the genuine object indices. The dedicated cachedMapFor Lean model retains the raw forward and inverse operations and chosen dependent-image witness; its interpretation uses explicit native/owning-action agreement. The production GHC typecheck passes in 2.2 seconds, the dedicated Lean model and full Hom/transversal interpretation build in 2.7 seconds, and all 26 scoped runtime cases pass. Its public baseline and all twelve rejection cases pass in two compiler calls at 48 GiB with in-place collection, including separate native and coverage endpoint observations. The strengthened positive fixture requires native compatibility and both native owners directly from the returned transversal; this is the caller gate needed by lift composition and lowering. Its full 33-constraint LiquidHaskell proof and interface export pass in 80.7 seconds at 48 GiB with in-place oldest-generation collection. All 104 modules in this closure have fresh certificates under the production imported-signature filter. The public baseline and rejection batch complete in 115.0 and 130.1 seconds. The native facts are explicit in the constructor postcondition. The declaration review covers the sole constructor and its re-exported checked operations. chartMapFor installs the actual chartOrdered result and chartOrderedImageCoverage callback for that same arrow; the constructor contract retains the complete ordered arrow, chosen coverage, both native owners, both coverage owners and compatibility. The ordered constructor discharges the callback owner premises, and the witnessed constructor supplies native ownership before assembly. cachedMapFor_operations and cachedMapFor_witness retain the exact forward action, every original inverse lookup and selected coverage witness; cachedMapFor_hom_interpretation identifies the retained Hom with the written Charter arrow. Native/owning-action agreement remains explicit in the full transversal interpretation. Full proof/export, public baseline and all twelve construction rejection cases pass, and the current certificate is reused by the outer laws. This assembly leaf is aligned; the separate reverse owning-payload bridge remains open. |
| [Charter.Lift](../src/DatraCore/Atlases/Derived/Cartography/Charter/Lift.hs) | chartLiftFor composes chartMapFor with chartUnitFor at the genuine source and target indices. chartLiftBackward uses the checked unit value; chartLiftLeftInverse reuses its canonical round trip. The returned whole transversal retains both actual components, exports its exact source/target owners for both coverage and native execution, and certifies both compatibility conditions. Its native composition proof reuses atlasTransposalCompositionOwners. Production chartLift delegates to this helper. The dedicated cachedLiftFor Lean model retains the composed Hom, complete raw forward/partial inverse and selected coverage witness, with agreement and written-adjunction interpretation theorems. cachedLiftFor_homEquiv connects it to the cached hom equivalence; cachedLiftFor_lower_hom and cachedLiftFor_lower relate its actual Hom to the checked lowering construction in both directions. The cachedHom_identity and cachedHom_composition statements concern the retained cached Hom. The focused production GHC typecheck passes in 2.2 seconds. The dedicated Lean build passes, including the exact indexed-preimage equation, source witness retention, full Hom equivalence, both lift/lower interpretation laws and cached-Hom identity/composition. Both cachedLiftFor_naturality_left and cachedLiftFor_naturality_right compile, comparing the actual retained Homs under source/target composition. cachedLiftForSemantics_naturality_left and cachedLiftForSemantics_naturality_right prove the corresponding full interpreted transversal equations with explicit native-action agreement; the target-side equation composes the actual returned lift and covered map. The focused Lean build, including both full naturality laws and six unit/factorization/triangle equations, passes in 3.1 seconds. All 26 scoped Atlas/Charter runtime cases pass, including the composed lift's valid round trip, successful and rejected off-domain inverse lookups, and complete covered output. Its full 27-constraint LiquidHaskell proof and interface export pass in 106.8 seconds at 40 GiB with a 1 GiB stack, reusing all 119 dependencies. The public construction baseline and all ten rejection cases pass in 100.9 and 99.4 seconds. The seven inverse cases pass at the separate aligned Inverse leaf. A dependency regression keeps lower/counit, outer Charter and stable assembly out of this lift closure, and lift out of the map-construction closure. The declaration review covers the sole constructor chartLiftFor and the re-exported inverse helpers. cachedLiftFor retains the same mapped arrow, unit, source-map coverage and original partial-inverse composition; the witnessed observation and both public round trips consume this exact result. The current full certificate is reused by all three new naturality/assembly checks, and the dependent Lean lift/adjunction models rebuild successfully. This construction leaf is aligned; the reverse owning-payload interpretation remains separate. |
| [Charter.Lift.WitnessConstruction](../src/DatraCore/Atlases/Derived/Cartography/Charter/Lift/WitnessConstruction.hs) | chartLiftWitnessConstruction opens both complete owners, preserves the original AtlasMap through atlasMapFor and the input arrow through atlasTransversalFor, then extracts the exact chartLiftFor transversal. chartLiftWitnessConstructionAt exposes that complete result at reopened matching owners. Its defining equations reuse the indexed projection laws. The Lean model shares the general witnessConstruction theorem with the cached map and instantiates the actual cachedLiftFor construction. Five public rejection cases plan two compiler calls. The source closure typechecks in 2.2 seconds, the shared witness-construction and actual cached-lift Lean models build, and all 26 scoped runtime cases pass. The raw Lift proof and all required dependency exports pass. This witnessed construction passes its full 172-constraint LiquidHaskell proof and interface export in 121.9 seconds at 64 GiB with a 1 GiB stack, reusing all 121 dependencies. Its raw target carrier is spelled out at the projection boundary so generated newtype casts agree with the constructor type. The current source closure typechecks in 2.3 seconds. The public baseline and all five rejection cases pass in 83.2 and 96.1 seconds. The declaration review covers both indexed owner-opening callbacks, ChartLiftRawWitnessOwners, the public construction and its reopened equation. witnessConstructionAt and cachedLiftForWitness preserve the same whole map and raw arrow; the aligned public WitnessObservation baseline and four rejection cases also exercise the strengthened reopened contract. The current full certificate is reused by both witnessed inverse and naturality proofs. This witness-construction leaf is aligned. |
| [Charter.Lift.Witness](../src/DatraCore/Atlases/Derived/Cartography/Charter/Lift/Witness.hs) | Production chartLift reveals genuine endpoint indices and packages chartLiftWitnessConstruction. Both chartLift and chartHomEquivTo expose opaque reflected names alongside checked constructor contracts and publicly retain the complete raw lift through atlasTransversalIdentity, as well as both native and coverage endpoint pairs and compatibility predicates. chartHomEquivTo also retains the whole chartLift value. The raw construction has one authority in Lift.WitnessConstruction; chartLiftAt only wraps that retained arrow. Nine public rejection cases plan two compiler calls with batch size sixteen. The changed source typechecks in 2.2 seconds, its Lean target builds in 3 seconds, and all 26 scoped runtime cases pass. Its full 41-constraint LiquidHaskell proof and interface export pass in 105.1 seconds at 64 GiB with a 1 GiB stack, reusing all 122 dependencies. The public baseline and all nine rejection cases pass in 106.1 and 105 seconds. The declaration review covers ChartLiftOwners, chartLiftAt, chartLift and chartHomEquivTo. Genuine endpoint equalities only repackage the retained arrow; cachedLiftForWitness_retains identifies the exact constructor and cachedWitnessLift_homEquiv connects that actual witnessed Hom to the written correspondence with native agreement explicit. The aligned observation/output/inverse leaves exercise the public constructor contracts, and the current full certificate remains fresh. This public constructor leaf is aligned; final facade/adjunction assembly and the reverse owning-payload interpretation remain separate. |
| [AtlasTransversal.Index.Target](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Index/Target.hs) | atlasTransversalTargetFrom restores a nominal target using genuine target equality while retaining the entire arrow, both native and coverage owners and compatibility predicates. atlasTransversalTargetFromFor proves that reopening its target preserves the complete original operation. The generic Lean fromTarget model retains all endpoint-independent observations and proves the same round trip. The combined source closure typechecks in 3.2 seconds. 8 external-client rejection cases and a positive baseline are registered. The dedicated Lean target builds in 2.0 seconds. All nine constraints and full interface export pass in 51.9 seconds at 48 GiB. Its public positive baseline and all eight rejection cases pass in 50.8 and 47.1 seconds. The declaration review covers both transports and all retained owner/compatibility projections. fromTarget_retains, fromTarget_observation and fromTarget_forIndices apply to arbitrary complete arrow families, including every inverse result and chosen coverage. This index-only leaf is aligned. |
| [Charter.Lower.WitnessObservation](../src/DatraCore/Atlases/Derived/Cartography/Charter/Lower/WitnessObservation.hs) | chartHomEquivFromAt identifies the entire actual public lowering with chartLower over the genuinely reindexed input map and derives native/coverage ownership after restoring the nominal target. Its typed result helper reuses complete composition transport and chartCompositeOwners; no datum is needed for the owner proof. cachedLower_forIndices models the complete lowering equality and restored owners. The combined source closure typechecks in 3.2 seconds. 6 external-client rejection cases and a positive baseline are registered. The dedicated Lean target builds in 3.0 seconds. All 64 constraints and full interface export pass in 118.3 seconds at 48 GiB. Both new support leaves check with all 90 dependencies reused. Its positive public baseline and all six rejection cases pass in 106.6 and 111.1 seconds. The declaration review covers the public observation and private retained-result helper. cachedLower_forIndices compares the same complete counit composite across genuine indices and retains both restored endpoint owners. The original backward callback and law remain parameters. This public lowering bridge is aligned. |
| [Charter.Hom.WitnessRightInverse](../src/DatraCore/Atlases/Derived/Cartography/Charter/Hom/WitnessRightInverse.hs) | chartHomEquivRightInverse lifts the actual public lowering after restoring its genuine nominal target. chartHomEquivFromAt establishes ownership and the complete indexed lowering equation; atlasTransversalTargetFromFor retains the whole restored arrow. The typed returned-map helper uses chartLiftWitnessAt and the checked chartLiftLowerForImage law on the complete admitted input. The original counit inverse and native action remain explicit. cachedLiftForWitness_lower_image models the actual witnessed output equation. The combined source closure typechecks in 3.2 seconds. 7 external-client rejection cases and a positive baseline are registered. The dedicated Lean target builds in 3.0 seconds. All 93 constraints and full interface export pass in 198.0 seconds at 64 GiB, reusing all 144 dependencies. Its positive public baseline and all seven rejection cases pass in 173.3 and 178.6 seconds. The declaration review covers the public nested constructor equation and typed returned-map helper. cachedLiftForWitness_lower_image transports the complete actual witnessed Hom to the restored target and proves equality of the original complete output. It retains the counit inverse and native/coverage ownership; it does not equate unrelated raw inverse callbacks. This public inverse leaf is aligned; outer assembly remains separate. |
| [Charter.Hom.WitnessLeftInverse](../src/DatraCore/Atlases/Derived/Cartography/Charter/Hom/WitnessLeftInverse.hs) | chartHomEquivLeftInverse observes the actual public chartHomEquivFrom after chartHomEquivTo. Both nominal witnesses and genuine endpoint equalities remain explicit. The typed result helper identifies the complete public lift through chartLiftWitnessAt, transports the retained counit composition with composeTransversalsFor, and reuses chartLowerLiftForImage. The complete admitted input image and original counit inverse remain explicit. cachedLiftForWitness_lower_data states the corresponding witnessed Hom equation. Seven public rejection cases cover the complete output, both owner agreements, native/coverage ownership, owning admitted input and both inverse premises. The dedicated Lean target builds in 2.6 seconds. The combined complete-image source closure typechecks in 2.6 seconds. All 89 constraints and full interface export pass in 183.9 seconds at 64 GiB, reusing all 141 dependencies. Its public positive baseline and all seven rejection cases pass in 118.9 and 126.0 seconds. The declaration review covers the complete public constructor equation and the typed retained-result helper, agreeing with cachedLiftForWitness_lower_data under genuine owner/index transport. This leaf is aligned; replacing the scalar export in Charter.Internal remains an assembly task. |
| [Charter.Lift.WitnessObservation](../src/DatraCore/Atlases/Derived/Cartography/Charter/Lift/WitnessObservation.hs) | chartLiftWitnessAt identifies the actual public lift with chartLiftFor after opening both genuine indices and matching complete owners. The original AtlasMap and arrow pass through whole-value transports; a typed returned-map helper retains the entire constructed arrow, including chosen coverage and partial inverses. cachedLiftForWitness_retains supplies the corresponding executable observation. The source closure typechecks in 2.6 seconds and the dedicated lift model rebuilds in 3.4 seconds. Four public rejection cases cover whole-arrow retention, both actual owners and native/coverage ownership, in two planned compiler calls. All 26 constraints and full interface export pass in 111.3 seconds at 64 GiB. Its public positive baseline and all four rejection cases pass in 108.3 and 108.6 seconds. The declaration review covers chartLiftWitnessAt and its typed returned-map helper. Whole-arrow identity transport agrees with cachedLiftForWitness_retains and the shared witness-construction model; original inverses and chosen coverage stay attached. This observation leaf is aligned; outer hom laws remain separate. |
| [Charter.Lift.WitnessOutput](../src/DatraCore/Atlases/Derived/Cartography/Charter/Lift/WitnessOutput.hs) | chartHomEquivToForgets projects the complete output of the actual public forward hom map, retaining both nominal witnesses and genuinely opened owners. The public boundary retains the whole valid TransversalImage, keeping occurrence validity and dependent admission together across nominal indices. Its typed result helper establishes chartMapMorphismOwners, uses canonical atlasObjectEquality evidence, and applies chartLiftWitnessAt and whole-arrow identity agreement to reuse chartLiftForForgets. cachedLiftForWitness_forget supplies the matching witnessed-construction equation. Five public rejection cases cover complete output, both owner agreements, native/coverage ownership and owning admitted input. The dedicated Lean target builds in 2.6 seconds. The combined complete-image source closure typechecks in 2.6 seconds. All 53 constraints and full interface export pass in 170.2 seconds at 64 GiB. Its public positive baseline and all five rejection cases pass in 126.4 and 122.4 seconds. The declaration review covers chartHomEquivToForgets and its typed returned-result helper. cachedLiftForWitness_forget observes the same complete actual lifted Hom on the owning dependent carrier. This public projection leaf is aligned; the reverse owning-payload bridge remains separate. |
| [Charter.Hom.NaturalityLeft](../src/DatraCore/Atlases/Derived/Cartography/Charter/Hom/NaturalityLeft.hs) | chartLiftNaturalityLeftForImage and its typed two-result helper compare lifting the actual native composite with composing the preceding map into the actual returned lift. Both original AtlasMap values and complete native/coverage owners remain premises. Native complete-image composition, both lift projection equations and canonical-cache injectivity recover the whole cached output. cachedLiftFor_naturality_left_data states the matching actual-Hom equation. Seven public rejection cases cover complete output, both source-map owners, both arrow owners and owning admitted input. The combined source closure typechecks in 2.5 seconds and the dedicated Lean target builds in 2.7 seconds. All 158 constraints and full interface export pass in 202.8 seconds at 64 GiB. Its public positive baseline and all seven rejection cases pass in 123.9 and 105.8 seconds. The declaration review covers the exported equation and typed two-result helper, with source-map choices and complete intermediate inputs retained. This raw naturality leaf is aligned; the nominal public wrapper remains separate. |
| [Charter.Hom.NaturalityRight](../src/DatraCore/Atlases/Derived/Cartography/Charter/Hom/NaturalityRight.hs) | chartLiftNaturalityRightForImage and its typed two-result helper compare lifting the original native composite with composing the actual chartMapFor after the actual first lift. The mapped second arrow retains its supplied inverse and law. Native composition, lift and map projection equations and canonical-cache injectivity recover the complete cached pair. cachedLiftFor_naturality_right_data observes all three actual returned constructor Homs. Eight public rejection cases cover complete output, source-map ownership, both factors, owning admitted input and both map inverse premises. The combined source closure typechecks in 2.5 seconds and the dedicated Lean target builds in 2.7 seconds. All 194 constraints and full interface export pass in 225.8 seconds at 64 GiB. Its public positive baseline and all eight rejection cases pass in 122.7 and 121.1 seconds. The declaration review covers the exported equation and typed two-result helper, retaining the original map inverse and the actual chartMapFor and chartLiftFor outputs. This raw naturality leaf is aligned; the nominal public wrapper remains separate. |
| [Charter.Object](../src/DatraCore/Atlases/Derived/Cartography/Charter/Object.hs) | Both aliases name the same cached carrier modeled by cachedAtlas: ChartedAtlasObjectAt supplies explicit raw indices and ChartedAtlasObject supplies the nominal object projections. No executable operation or unchecked law is introduced. The unchanged type-only module has a fresh full export; declaration review closes it as aligned. |
| [Charter.Owner.Witness](../src/DatraCore/Atlases/Derived/Cartography/Charter/Owner/Witness.hs) | chartAtlasOwner, chartWitnessOwner and chartWitnessOwnerAt match the allocated-owner projection and its complete-owner elimination in CharterTransversal. The review includes the private reflected projection function. The unchanged full proof/export remains fresh; its public baseline and three allocation/owner rejection cases pass. This closes the leaf without closing its outer lift caller. |
| [Charter.Map.Ownership](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Ownership.hs) | The review covers CharterWitnessOwned, CharterMorphismOwned and chartMapMorphismOwners, including the structural-identity owner fallback and independent native/coverage endpoints. cachedMapMorphismOwners states the corresponding coverage and materialized-owner facts; raw premises are explicit at the Haskell boundary. The unchanged full proof/export remains fresh, and its public baseline and all seven rejection cases pass. The separate owning-payload interpretation gate remains open. |
| [Charter.Coverage.Image](../src/DatraCore/Atlases/Derived/Cartography/Charter/Coverage/Image.hs) | chartImageCoverage matches cachedImageCoverage and cachedImageCoverage_retains: the returned witness is the original canonical coverage witness for the exact admitted occurrence/datum pair. Its unchanged full proof/export remains fresh; the targeted Lean model, public baseline and four rejection cases pass. This closes the single-definition leaf; callers still supply validity of their actual image. |
| [Charter.Coverage.Ordered](../src/DatraCore/Atlases/Derived/Cartography/Charter/Coverage/Ordered.hs) | chartOrderedImageCoverage matches cachedOrderedImageCoverage and its retention theorem. It first proves validity for the actual ordered native output, then selects the exact chartImageCoverage witness for that complete pair. Its unchanged full proof/export remains fresh; the targeted Lean model, public baseline and five rejection cases pass. The checked raw chartMapFor constructor consumes this contract. |
| [Charter.Hom.LeftInverse](../src/DatraCore/Atlases/Derived/Cartography/Charter/Hom/LeftInverse.hs) | chartLowerLiftForImage combines the actual lift projection and actual lowering projection to recover the original native arrow's complete normalized occurrence/datum output. The target counit keeps its original inverse callback and law. cachedLiftFor_lower_data proves the complete materialized Hom equation, using the exact composite identified by cachedLower_hom and the actual cachedLiftFor; cachedCounit_normalizedImage shares the normalized-cache projection argument with cachedLower_forget. The combined source closure typechecks in 2.8 seconds and the dedicated Lean target builds in 3.8 seconds. All 39 constraints and full interface export pass in 141.2 seconds at 64 GiB. Seven public rejection cases cover complete output, actual source-map owner, native/coverage ownership, owning occurrence, admitted datum and both counit inverse premises. Public baseline and all seven rejection cases pass in 114.6 and 106.7 seconds. The declaration review closes this leaf as aligned; the outer witnessed hom-map law remains separate. |
| [Charter.Hom.RightInverse](../src/DatraCore/Atlases/Derived/Cartography/Charter/Hom/RightInverse.hs) | chartLiftLowerForImage and its typed retained-result helper compare the actual lift of the actual lowering with the complete original cached output. chartCompositeOwners derives the lowered arrow's native/coverage owners; both output-projection laws and canonical-cache injectivity recover the complete pair. Original partial inverses remain in both constructors. cachedLiftFor_lower_image states the same nested-construction equation and builds in 2.9 seconds. The combined source closure typechecks in 2.8 seconds. All 122 constraints and full interface export pass in 176.7 seconds at 64 GiB. Seven public rejection cases cover complete output, source-map ownership, native/coverage ownership, owning input and both counit inverse premises. Public baseline and all seven rejection cases pass in 115.7 and 113.2 seconds. The declaration review closes this leaf as aligned; the outer witnessed hom-map law remains separate. |
| [Charter.Lower.Output](../src/DatraCore/Atlases/Derived/Cartography/Charter/Lower/Output.hs) | chartLowerForgets and its retained-result helper identify the actual lowering output with the complete supplied arrow output after removing only the canonical cache. They use nativeCompositionImage, chartCounitForgets and normalized output, retaining the original inverse callback and law and both native/coverage owners. cachedLower_forget states the corresponding executable equation. Five public rejection cases cover full output, ownership, admitted input and both inverse premises. The combined source closure typechecks in 2.8 seconds and the dedicated Lean target builds in 2.8 seconds. chartLower and chartHomEquivFrom export opaque reflected names alongside their checked complete constructor contracts, allowing downstream laws to name the actual operations. Its 91-module dependency closure excludes map construction and lift. The caller opens both actual witnesses before invoking chartLower, preserving the cached target owner required by its constructor contract. All 70 constraints and full interface export pass in 122.2 seconds at 48 GiB with all 90 dependencies reused. Its public baseline and all five rejection cases pass in 77.0 and 77.5 seconds. The declaration review closes this leaf as aligned; the outer witnessed hom-map law remains separate. |
| `Charter.Counit.Coverage`, `Charter.Counit.Transversal`, `Charter.Lower` | The witness accessor and private coverage callback match `cachedCounitCachedWitness` and `cachedCounitCoverage_spec`; pointwise application uses `applicationImageAt` and `cachedCounitMorphism_coverage`. `cachedCounit` and `cachedCounit_interpretation` identify the complete constructor with the written counit. `cachedLower` and `cachedCartographyHomEquiv_from` identify lowering with the inverse hom map at the actual cached Atlas. |
| `Charter.Unit.Component`, `Charter.Unit.Action` | Review covers the value constructor, projection, insertion, reverse cache round trip, normalization, transport naturality and primitive assembly. The model retains both insertion directions and the full insertion composition after carrier reindexing. |
| `AtlasTransposal.Element.Reindex`, `Charter.Unit.Ordered` | Relabeling preserves the complete normalized occurrence and owning validity. The raw inverse retains off-domain results, with validity and the full left inverse on owning inputs. The ordered packet retains its exact action, inverse, native owners, compatibility and indexed data evaluation. |
| `Charter.Coverage` | `chartCoverageWitness` and `chartAtlasMap` match the cached witness decoder, final-region construction and allocated Atlas-map owner. |
| `DomanialInsertion.Accepted`, `AtlasMap.Index` | The insertion helpers preserve accepted carriers, complete composition and exact application. `atlasMapFor` and `RawAtlasMap.forIndices` preserve the complete stored map while exposing its nominal indices. |
| `Charter.Unit.Image`, `Charter.Unit.Coverage`, `Charter.Unit.Transversal` | Component and normalized-image laws retain the complete dependent pair and chosen witness. The coverage helpers certify the actual native output. The public unit and private index transport retain the whole witnessed raw construction, with both native and coverage owners. `cachedUnitWitness`, `cachedUnitReindex` and the written-unit interpretation model this boundary. The raw constructor, witnessed construction and returned-image observations have their own checked boundaries below. |
| `Charter.Unit.Construction`, `Charter.Unit.WitnessConstruction`, `Charter.Unit.Observation` | Review covers chartUnitFor's complete constructor, both indexed witness callbacks and the shared owner predicate, and both returned-Hom/data observations. cachedUnit, cachedUnitForWitness, unitWitnessConstructionAt and cachedUnitForWitnessAt retain the whole raw unit and map through genuine owner transport. cachedUnit_hom and cachedUnit_data identify its actual Hom and complete dependent insertion. Full module proofs/exports, direct and dependent Lean models, positive clients, all 27 selected public rejection cases and the 26 scoped runtime cases pass. These helpers are aligned; outer functor/hom-equivalence laws and the reverse owning-payload bridge remain separate obligations. |
| `Charter.Image`, `Charter.Map.Image.Forget` | Review covers the total dependent-pair projection, native validity, normalization on every raw image, and cache removal from the actual mapped insertion. The raw model retains arbitrary codes and the complete occurrence/datum pair; its cache tests remain parameters because validity preservation is uniform in them. cachedMapAction_forget identifies the actual primitive output on the owning carrier. Full six- and 39-constraint proofs/export pass in 26.5 and 45.4 seconds at 24 GiB. Both dedicated Lean models build in 2.6 seconds; both public baselines and all nine selected rejection checks pass in four compiler calls. These structural leaves are aligned. The returned-map assembly and reverse raw-to-owning payload interpretation remain separate gates. |
| `Charter.Image.Equality` | The rank observer, complete-image canonical predicate, canonicality and uniqueness helpers, decoder and its round trip, and forgetChartedImageInjective are checked. The decoder opens the occurrence already stored in the complete native pair; it never identifies cell indices from scalar coordinates. rawForgetCachedImage_injectiveOn models complete-pair injectivity for arbitrary raw codes, with the imported canonical-uniqueness law explicit. Source checking passes in 1.3 seconds, Lean in 2.6 seconds, and the full 38-constraint proof/export in 29.7 seconds at 24 GiB with all 51 dependencies reused. The public baseline and all four rejection checks pass in 27.1 and 26.3 seconds. This equality leaf is aligned; the reverse owning-payload interpretation remains separate. |
| `Charter.Map.Forget` | Review covers chartMorphismForgets, its explicitly typed retained-image callback, and chartMapForForgets. They compare complete native occurrence/datum pairs after removing only the canonical cache from the actual constructed output. The callback retains the complete action, original inverse agreement, whole insertion image and actual owners; withCachedMorphismImage, cachedMorphism_forget and cachedMapFor_forget model those observations. The 108-module source closure typechecks, the full 142-constraint proof/export passes in 120.8 seconds at 48 GiB with all 107 dependencies reused, and the Lean model builds in 2.7 seconds. The public baseline and all nine rejection checks pass in 100.6 and 101.9 seconds. This observation boundary is aligned; it does not certify the outer functor/hom-equivalence laws or the reverse raw-to-owning payload interpretation. |
| `Charter.Functor.Identity` | chartMapForIdentityData proves the complete normalized cached output of the actual returned map of structural identity. The private identityIncludedHom proof retains the supplied native identity Hom, and explicit reflection checks its actual transposal construction. Ownership is certified before the mapped value is admitted. cachedMapFor_identity_data is the matching executable theorem. The 110-module source closure passes in 2.1 seconds, Lean builds in 2.7 seconds, and the full 119-constraint proof/export passes in 113.4 seconds at 48 GiB, reusing all 109 dependencies. The public baseline and all five rejection cases pass in 74.7 and 76.9 seconds, including rejection of omitted normalization. This returned-map law is aligned; the nominal witnessed wrapper and remaining outer functor/hom-equivalence laws are separate obligations. |
| `Charter.Functor.Composition` | Review covers chartMapForCompositionData, which consumes the shared Charter.Image.Composition owner/composition laws and canonical-cache injectivity. It compares actual returned maps on complete cached occurrence/datum pairs; the categorical conclusion concerns normalized forward outputs. cachedMapFor_composition_data states the matching executable law. The source closure typechecks in 2.6 seconds and the matching Lean target builds in 3.0 seconds. Its public baseline and all seven rejection cases pass in 102.6 and 108.3 seconds. The full 216-constraint check and interface export pass in 156.4 seconds at 48 GiB with the shared 203-constraint proof checked separately; the contract and executable statement are unchanged. The hom-equivalence laws and reverse owning-payload interpretation remain separate gates. |
| `Charter.Map.WitnessObservation` | Review covers chartMapWitnessAt and the typed chartMapWitnessResultAt helper. They identify the actual public chartMap arrow at arbitrary nominal objects with chartMapFor at genuinely opened indices and matching complete owners. The helper preserves the returned newtype refinement without forcing away its wrapper. The entire raw arrow retains its native inverse and chosen coverage action. cachedMapForWitness_retains and witnessConstructionAt model the actual constructor and owner transport. The source closure typechecks, the direct/dependent Lean models build, and the full 40-constraint proof/export passes in 106.6 seconds at 48 GiB with all 113 dependencies reused. The public baseline and all six rejection cases pass in 106.3 and 104.4 seconds. This bridge is aligned; the outer functor/hom-equivalence laws and reverse owning-payload interpretation remain separate gates. |
| `AtlasTransversal.Index.Laws` | Review covers identityTransversalFor, the complete IndexedCompositionLaw, its proof record and raw construction, genuine endpoint transport, rawIndexedComposition and composeTransversalsFor. forIndices_identity and forIndices_composition preserve whole identity/composition operations for an arbitrary indexed arrow family, so stored inverse and coverage callbacks remain intact. The source closure typechecks in 2.4 seconds and the direct Lean model builds in 2.6 seconds. The full eight-constraint proof/export passes in 46.7 seconds at 48 GiB with all 73 dependencies reused. The public baseline and all five identity/factor/whole-operation rejection cases pass in 51.6 and 51.8 seconds. This shared transport leaf is aligned; it does not establish the separate owning-payload interpretation. |
| `Charter.Functor.WitnessIdentity` | Review covers charterFunctorIdentity and its typed returned-map helper, genuine whole-arrow identity transport, matching complete owners, the original certified rank-two inverse callbacks and the raw returned-map observation. cachedMapForWitness_identity_data compares the actual public map output with the complete normalized occurrence/datum pair. The source closure passes in 2.4 seconds, the public facade in 3.1 seconds, and the direct Lean model in 2.7 seconds. The full 74-constraint proof/export passes in 141.6 seconds at 48 GiB with all 121 dependencies reused. The public baseline and all seven complete-output/normalization/owner/domain/inverse rejection cases pass in 124.8 and 127.8 seconds. This public identity law is aligned; it does not identify arbitrary inverse callbacks or discharge the separate reverse owning-payload interpretation. |
| `Charter.Functor.WitnessComposition` | Review covers witnessCompositeOwners, charterFunctorComposition and its typed returned-map helper. Composite native/coverage ownership is derived from both factors and matching complete owners, using genuine endpoint transport. All three actual charterFunctorHom maps retain their raw constructions and original certified inverse callbacks. cachedMapForWitness_composition_data proves the same complete normalized-output composition law. Source checking and the direct Lean build pass. The full 246-constraint proof/export passes in 162.3 seconds at 64 GiB with all 121 dependencies reused; the completed run samples 28.23 GB maximum live data and uses 55,669 MiB total compiler memory. The public baseline and all twelve complete-output/owner/domain/inverse rejection cases pass in 112.0 and 116.3 seconds. This public composition law is aligned; arbitrary inverse callbacks and the separate reverse owning-payload interpretation are not equated by its categorical conclusion. |
| `AtlasTransversal.Image.Observation` | Review covers both insertion observations, MaterializedActionDataLaw, its refined proof record, nominal construction and genuine-index transport. The raw adapter retains the actual action owner, original observation callback and whole materialized morphism. acceptedImage_materialized and acceptedImage_action state the corresponding executable equations. The full 44-constraint proof and interface export pass in 68.9 seconds at 32 GiB with all 72 dependencies reused. The positive public baseline and all nine insertion/owner/domain/retention rejection cases pass in 50.9 and 48.7 seconds. No Charter construction or assembly enters this generic dependency closure. |
| `Charter.Unit.Output` | Review covers chartUnitForImage and chartUnitForForgets. The actual returned unit yields the normalized occurrence with its complete canonical cache; forgetting only that cache recovers the normalized complete input. The explicit nominal witness preserves the actual owner through compiler casts. cachedUnit_image and cachedUnit_forget model these equations. All 30 constraints and full interface export pass in 112.3 seconds at 48 GiB, with all 90 dependencies reused. The public baseline and all six complete-image, normalization, owner, occurrence and admitted-data rejection cases pass in 80.2 and 78.0 seconds. |
| `Charter.Counit.Observation` | Review covers chartCounitHom, chartCounitData and chartCounitForgets. The actual returned counit retains its Hom and dependent insertion, and its complete output is the normalized owning occurrence with the projected datum. The original inverse callback and inverse law remain premises. cachedCounit_hom, cachedCounit_data and cachedCounit_forget model these statements. The full 73-constraint proof and interface export pass in 97.6 seconds at 48 GiB. The public baseline and all ten Hom/insertion/output, normalization, owner, occurrence, accepted-cache and inverse-premise rejection cases pass in 75.6 and 78.4 seconds. |
| `Charter.Image.Composition` | Review covers nativeWitnessOwnersEqual, chartCompositeOwners, MaterializedCompositionLaw, its refined proof record, genuine three-endpoint index transport, materializedCompositionImage and nativeCompositionImage. Both factors retain native and coverage ownership; all three materializations retain the complete morphism. comp_mapData reuses the checked symbolic composition equation. The source closure typechecks in 2.6 seconds and the Lean target builds in 3.7 seconds. All 203 constraints and full export pass in 71.1 seconds at 48 GiB; the functor caller also passes its 216-constraint refresh. The public baseline and all five complete-image, factor-ownership, admitted-input and composite-owner rejection cases pass in 50.1 and 48.2 seconds. Its 74-module dependency closure excludes cached allocation and map/functor construction. |
| `Charter.Lift.Output` | Review covers chartLiftForForgets and its typed retained-result helper. The actual lift's complete cache-forgotten output equals the original native arrow's output, using native composition, the actual unit image, map cache projection and input normalization. The source and cached owners have explicitly related normalizers; original callbacks and chosen coverage remain in the constructed arrow. cachedLiftFor_forget states the matching executable equation. Source typechecking takes 2.6 seconds and the Lean target builds in 2.9 seconds. All 96 constraints and full export pass in 190.7 seconds at 64 GiB with all 124 dependencies reused. The public baseline and all five complete-output, actual map owner, native/coverage owner, occurrence and datum rejection cases pass in 115.6 and 114.3 seconds. This closes the lift projection equation; both hom inverse laws remain separate obligations. |
| `Charter.Lift.Observation` | Review covers chartLiftForHom and its typed retained-raw-arrow helper. They identify the Hom of the actual returned chartLiftFor with the map/unit composite at matching owners, retaining the original rank-two inverse callbacks. cachedLiftFor_hom states the same actual-construction equation. The source closure and dedicated Lean model pass. The full 53-constraint proof/export completes in 164.3 seconds at a module-specific 64 GiB cap with all 118 dependencies reused; sampled maximum live data is 30.17 GB and total compiler memory is 59,411 MiB. Its public baseline and all four whole-Hom/owner/native-domain rejection cases pass in 119.6 and 91.8 seconds. This observation is aligned; the public witness observation and full lift/lower inverse and naturality laws remain separate obligations. |
| `Charter.Map.Insertion` | `cachedMapInsertion`, `cachedMapInsertion_functions`, `cachedMapInsertion_preimage` and `cachedMapInsertion_reindex` retain both callbacks and every inverse lookup. The private round-trip proof supplies the constructor's left inverse. |
| `Charter.Map.Component`, `Charter.Insertion` | `cachedMapComponents` retains the forward map and both inverse stages; `cachedMapNaturality` equates the full cache at normalized endpoints. `allocateCachedInsertion` uses the carrier equivalence, preserving the original forward values, all preimage results and the derived left inverse. The review includes all callback refinement aliases and allocated-carrier exports. |
| `Charter.Map.Action` | `cachedMapAction` retains both allocated owners, the object-map witness, callbacks and exact inverse lookup. The declaration review includes the private application, page-law and naturality proofs. Coverage agreement at `chartMapValue` remains a caller obligation. |
| `AtlasTransposal.Syntax.Internal`, `AtlasTransposal` | `OwnedTransposalSyntax.preimage_valid` proves reverse owning membership through primitive, identity and composite syntax. `ownedPreimage_raw` preserves every raw lookup. The private identity inverse-membership callback matches `TransposalAction.identity_preimage_valid`; the public facade transfers the same contract to its retained target witness. |
| `Charter.Map.Preimage` | `cachedObjectPreimage` retains target relabeling, the original raw lookup and source relabeling. Its validity, `none`, `some` and left-inverse theorems match the checked Haskell helper used by chartMap. The left-inverse statement uses the relabeled native object action. `Charter.Map.Objects` identifies the actual Hom output with that action, and `Charter.Map.Ordered` transfers the complete inverse callback at the consuming native constructor. Its full proof/export and public inverse clients pass; carry the retained operation through covered-map assembly. |
| `AtlasTransposal.Element.Index`, `AtlasTransposal.Objects.Index`, `Charter.Map.Objects` | Genuine index equality retains the complete element and witness domain. The object adapters reuse the existing Hom/native evaluators. `cachedHom_transposalObject` and `cachedHom_objectRelabel` identify the actual charted output, `cachedHom_preservesOrder` proves strict order, and `cachedHom_objectLeftInverse` transfers the raw inverse under the retained native-syntax agreement. Their Haskell public observations pass their selected rejection checks; the raw-versus-owning interpretation and Charter-specific premises at the outer constructor remain explicit completion gates. |
| `AtlasTransposal.Objects.Construction`, `OrderedAtlasTransposal.Index` | Full LiquidHaskell checks and interface exports retain the exact supplied Hom, whole inverse, owners and source/path domains. `indexedConstruction_retains` and `indexedOrderedConstruction_retains` retain those operations; their semantic interpretation keeps `TransposalAction.Agrees` explicit. The shared `TransposalAction.semantic_order` also supplies the primitive ordered-action interpretation. Both public baselines and all 25 rejection cases pass. The generic constructors do not discharge the Charter-specific caller premises or the separate core payload bridge. |
| `Atlas.Morphism.ActionData`, `Atlas.Morphism.Complete` | `actionAcceptedImage` retains the complete owned insertion and both callbacks. `CompleteAction`, `composeCompleteActions`, `completeCompositeActions`, `completeActionImage` and the packet eliminators model the single retained-action interpreter, both factor images and the complete composed insertion. |
| `Atlas.Morphism.Data`, `Atlas.Morphism.NormalizedData` | Source-domain validity is the owning witness's predicate. `completeActionImage_interpretation` identifies the accepted image with the original morphism's image; the finite interpretation and accepted-carrier equations retain forward and inverse behavior. `normalizedDataImage` preserves the entire image under repeated normalization. |

The image proof leaves use fully owning `ValidElement` inputs in Lean. Their
checked Haskell observations do not establish the reverse implication from
scalar trace validity to agreement of a cached dependent payload. That remains
the separate core payload gate below.

`Charter.Functor.Object`, `Charter.Map.Observation` and `Charter.Lift.Inverse`
are aligned following declaration and interpretation review. The object action
retains the whole allocated map and its owner; its full two-constraint proof
and export pass in 28.1 seconds, its direct Lean model builds in 2.6 seconds,
and its public baseline and two rejection cases pass in 27.7 and 27.5 seconds.
The map observations retain the entire returned Hom and materialized morphism,
including dependent insertions and inverse operations. Their full 101-constraint
proof/export passes in 98.9 seconds, the Lean observations build, and the public
baseline and six rejection cases pass in 74.3 and 71.2 seconds. The inverse leaf
covers both exported functions: the exact chosen unit result with cached
validity and its canonical round trip. Its full eleven-constraint proof/export
passes in 29.4 seconds, the dedicated Lean model builds in 2.6 seconds, and the
public baseline and seven rejection cases pass in 30.2 and 27.7 seconds. These
structural observation and callback results do not close the remaining outer
Charter laws or the separate raw-to-owning dependent-carrier interpretation.

### Classification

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
| partial | 101 | 19 | 0 | 120 | 0 |
| pending | 3 | 6 | 5 | 14 | 14 |
| **Total** | **104** | **25** | **5** | **134** | **14** |

The P classification is deliberately provisional. A `partial` status does not
identify a missing theorem, and an ALIGN marker is not evidence that every
Haskell input satisfies its Lean counterpart's premises. The inventory checker
checks declarations, markers, imports and trust directives; it does not prove
semantic equivalence or decide that a module can be marked aligned.

### Concrete repair findings

#### Confederation components and presentation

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
syntax, and enforce it in code on both sides. This plan does not rewrite the
written definition or assert that arbitrary countable merging is implementable.

#### Federation evidence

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

#### Kan extension and Day convolution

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

#### Monad law interface

[`StableConfederalDataMonoidal.Internal`](../src/DatraCore/DataTransformations/StableConfederalData/StableConfederalDataMonoidal/Internal.hs)
stores endofunctor and monad law callbacks returning unrefined `()`. Its unit and
multiplication are polymorphic families of base-category homs, without checked
naturality in arrows between presheaves. The supplied Fubini family also needs
checked naturality/coherence and commutativity. Polymorphic families alone do
not provide those laws. Define a complete law-bearing API and connect it to the
repaired horizontal sum. The current Kleisli bind order, `join . fmap continuation
. computation`, is not itself an identified algorithm defect.

#### The remaining core payload gate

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

### Partial modules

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
| [PageElements.Internal](../src/DatraCore/Atlases/Core/PageElements/Internal.hs) | C | Allocation and lookup retain traces and owners. Lean's indexInFolio_elementAt identifies the native lookup's complete optional result with the owning lookup, including the actual heterogeneous cell; indexInFolio_roundtrip preserves the exact source. owning_iff_trace_payload isolates the additional payload premise for arbitrary raw inputs, and a checked counterexample shows that trace validity plus normalization alone is insufficient. The aligned PageElements.Ownership package now retains native lookup/origin evidence through its public observers and normalization. Propagate that evidence into existing Atlas/transposal construction and elimination, and finish the remaining raw-interface review before closing the full owning-payload bridge. |
| [PageElements.Structure](../src/DatraCore/Atlases/Core/PageElements/Structure.hs) | P | Raw trace, arrow and normalization operations have proofs. Close their full scalar-operation coverage and payload-retention equations; this does not by itself solve the owning-payload gap in PageElements.Internal. |
| [Pagination.Internal](../src/DatraCore/Atlases/Core/Pagination/Internal.hs) | C | The owning PageElements projection and morphism constructor are checked. Close the public map/coherence/identity/composition wrappers so their observable contracts retain the same owner and action. |
| [Pagination.LiquidInternal](../src/DatraCore/Atlases/Core/Pagination/LiquidInternal.hs) | C | Arrow-preservation fields and identity/composition proof workers exist. Finish exact map/normalization/identity/composition result contracts and full correspondence; lack of a local ALIGN marker is not itself a missing algorithm. |
| [AtlasMerge.Internal](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasMerge/Internal.hs) | C | Left/right inclusion callbacks still assemble morphisms, inverse and order evidence with unannotated callers and unit callbacks. Supply checked membership, object lookup, inverse, owner and order certificates using the existing merge interpretation. |
| [AtlasSequence](../src/DatraCore/Atlases/Derived/AtlasConfederations/AtlasSequence/AtlasSequence.hs) | C | The top-level Atlas and member-inclusion assemblers still use unannotated callbacks. Connect checked folio/data helpers to exact membership, arrow, inverse, order and Atlas-law obligations. |
| [AtlasExtent.Internal](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasExtent/Internal.hs) | P | Cell Dominions, origin-rank insertion and trace evidence are checked. Close full cell/extent interpretation and observation coverage through the public owner-preserving eliminators. |
| [AtlasTransposal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Internal.hs) | P | The native syntax, ownership, inverse and image interfaces are checked. Close remaining pagination/arrow observations and complete representation coverage; caller assembly and the shared payload bridge remain separate dependencies. |
| [AtlasTransversal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Internal.hs) | P | Constructor, coverage, composition and covered-image contracts are checked. Primitive mapping retains its exact image pair and chosen witness. The covered interpreter retains the exact native Hom through identity and composition; both owned eliminators expose its complete normalized-image equation, with public rejection checks. Structural identity retains its raw covered occurrence while the equation compares normalized occurrence/datum pairs. Close remaining wrapper/interpretation coverage against the exact retained actions. |
| [OrderedAtlasTransposal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Internal.hs) | P | Order, owning-domain composition and execution-normalization are checked. Normalization also preserves the exact included Hom through identity removal and reassociation, with a matching executable Lean theorem. Close remaining order/pagination/inverse observations and full interpretation coverage. |
| [StableAtlasTransversal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Internal.hs) | P | Explicit coalition-inverse evidence, ownership and normalization are checked. Close remaining stable observations and full interpretation coverage; this audit found no reason to replace the repaired inverse design. |
| [AtlasMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/Internal.hs) | P | Owner retention, coverage, Hom wrappers and data images are checked. Close complete public observation/full-subcategory correspondence; derived Atlas-map factories are separate assembly obligations. |
| [AtlasTransversalMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/AtlasTransversalMap/Internal.hs) | P | Underlying-arrow, composition and image/coverage contracts exist. Close projection/inclusion and full-subcategory coverage using those checked wrappers. |
| [ChainedDominionAtlas](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas.hs) | C | chainedDominionInsertionTraversal is an unannotated coaToDomInc caller. Thread the retained target, coalition insertion and component inverse evidence through the completed stable constructor. |
| [RankedDominionAtlas](../src/DatraCore/Atlases/Derived/Cartography/RankedDominionAtlas.hs) | C | rankedDominionInsertionTraversal is an unannotated coaToDomInc caller. Transfer the checked ranked coalition/component inverse and retained target into its stable assembly contract. |
| [TotalAtlasMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/TotalAtlasMap/Internal.hs) | P | Singleton construction, owner-restricted totality and elimination are checked and interpreted. Expose the exact Haskell construction/observation equation, including the selected accepted datum; no singleton representation repair identified. |
| [Coalition.Internal](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Internal.hs) | P | Coalizing identity/composition and complete inverse observations have contracts. Close the complete functor/interpretation inventory over canonical, owning coalition values. |
| [Coalition.Element.Internal](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Internal.hs) | P | This is the private raw carrier and code-based observations. Close its correspondence to canonical certified elements through Coalition.Element.Data; do not claim arbitrary raw records satisfy the certified laws. |
| [DomanialInclusion.Internal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Internal.hs) | C | coaToDomInc and higher functor/hom-equivalence assembly are unannotated. Lean now proves complete source uniqueness and the constant object's raw left inverse for the actual retained DominionAtlas, requiring explicit owning-payload agreement alongside scalar validity. Carry that evidence through the Haskell boundary, connect canonical-origin elimination to the checked primitive, then finish inverse/order/coverage/stable certificates and both hom maps. Preserve all successful off-domain inverse lookups. |
| [DomanialInclusion.LiquidInternal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/LiquidInternal.hs) | P | The constant-origin and coalition insertion/equivalence helpers have checked contracts. Close their complete retained-owner/forward/inverse correspondence; the outer hom construction belongs to DomanialInclusion.Internal. |
| [DataTransformation.Internal](../src/DatraCore/DataTransformations/DataTransformations/DataTransformation/Internal.hs) | C | The generic presheaf core and primitive natural constructor are checked. Finish symbolic Hom naturality/category and Yoneda-map wrapper contracts, retaining their actual presheaf actions through identity/composition. |
| [AtlasTransposal.Element.Index](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Element/Index.hs) | P | Genuine index transport in both directions preserves the complete element; witness transport preserves the complete owner and owning domain. Its full ten-constraint check exports in 19 seconds. The targeted Lean build, public baseline and all seven identity/domain rejection cases pass. Complete the declaration/interpretation review; this is separate from the reverse owning-payload bridge. |
| [AtlasTransposal.Objects.Index](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Index.hs) | P | Explicit-carrier adapters reuse the actual Hom evaluator. The native map retains both its entire element and its complete occurrence equation, using shared materialized-morphism transport. atlasObjectTransposalMapValid supplies the forward owning-domain law from this same boundary. The full 62-constraint check and interface export pass in 32 seconds. unindexAtlasObjectElement preserves the complete element and owning domain; atlasObjectHomIdentity identifies the complete raw/native Hom result. The targeted Lean build, public baseline and all seven whole-value/occurrence/owner/domain rejection cases pass. Finish the declaration and raw-versus-owning interpretation review. |
| [AtlasTransposal.Objects.Construction](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Construction.hs) | P | The explicit-carrier constructor retains the supplied Hom, whole inverse lookup, owners and source/path domains. The GHC source-closure check passes. Its full 108-constraint LiquidHaskell check and interface export pass in 68 seconds at 24 GiB. Native-index Maybe constructors preserve the complete lookup and conditional candidate domain without raw-carrier coercions. The targeted Lean build passes: it retains the map and entire inverse and requires owning-cell agreement for semantic interpretation. Its public baseline and all 18 lookup/domain/owner/Hom/inverse rejection cases pass in two compiler calls. Complete the declaration/interpretation review and the Charter caller contracts. |
| [OrderedAtlasTransposal.Index](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Index.hs) | P | The ordered constructor installs explicit-carrier order evidence on the same Hom and inverse, preserving both owning-input premises and strict input order. The GHC typecheck and full 91-constraint LiquidHaskell check with interface export pass in 49 seconds at 24 GiB. Production chartMap delegates to it. The targeted Lean build passes, including exact Hom/inverse retention and semantic order under owning-cell agreement. Its public baseline and all seven order/domain/retained-action rejection cases pass in two compiler calls. The production typecheck and all 26 scoped Atlas/Charter runtime cases pass, including the stored order callback, normalized-source round trip and off-domain inverse lookup. Discharge the Charter-specific caller premises before closure. |
| [AtlasTransposal.Objects.Preimage](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Preimage.hs) | P | The shared inverse adapter preserves the entire native Maybe lookup, conditional source validity and the native round trip at explicit indices. It re-exports the forward-validity law from Objects.Index. Its full 26-constraint check exports in 30 seconds, with all 50 dependencies reused. The targeted Lean build, public baseline and all eight lookup/owner/validity/inverse rejection cases pass; the public fixture imports forward validity directly from Objects.Index and completes in two compiler calls. Complete the owning-syntax interpretation review; no off-domain lookup is filtered. |
| [AtlasTransposal.Objects.Order](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects/Order.hs) | P | The order leaf transfers the native owned-order law through complete element identity at explicit carrier indices. It retains both input-validity premises and strict input order. Its full 21-constraint check exports in 37 seconds. The targeted Lean build, public baseline and all six order/domain/owner rejection cases pass. Complete the owning-carrier interpretation and declaration review. |
| [Atlas.Witness.Projection](../src/DatraCore/Atlases/Core/Atlas/Witness/Projection.hs) | P | projectAtlasWitness observes the complete stored Atlas. projectAtlasWitnessWithIndex also supplies the genuine object equality and an owner-agreement premise to its callback; projectAtlasWitnessWithIndexAt identifies the entire result when either owner is reopened. Its Lean model builds in 2.6 seconds. The full seven-constraint LiquidHaskell proof and interface export pass in 6.9 seconds at 24 GiB. Its public baseline and all four rejection cases pass in 13.7 and 9.8 seconds, including the indexed callback and owner premise. The separate WitnessProjection model avoids invalidating the core Witness import closure. Finish the declaration/interpretation review. |
| [Charter.Map.Witness](../src/DatraCore/Atlases/Derived/Cartography/Charter/Map/Witness.hs) | C | The declaration review covers chartMap, chartMapAt, charterFunctorHom and ChartMapWitnessOwners. Both genuine endpoint equalities preserve the entire chartMapWitnessConstruction result through atlasTransversalIdentity, including native and coverage owners, compatibility, original inverse and chosen coverage. charterFunctorHom retains the whole chartMap result. cachedMapForWitness_hom_interpretation and cachedMapForWitnessSemantics_interpretation compile and identify that actual witnessed map with the written Charter map; native/owning action agreement remains explicit for the full-subcategory interpretation. The public baseline and all eleven rejection cases pass; the full 50-constraint proof/interface export passed before the grouped carrier cleanup. All 26 scoped runtime cases pass. Refresh the affected proof closure before closing this entry. |
| [Charter.Adjunction](../src/DatraCore/Atlases/Derived/Cartography/Charter/Adjunction.hs) | C | The declaration review covers the four refined law aliases, hidden CartographyAdjunction constructor, all four exported methods, cartographyAdjunction and cartographyLemma. Each field names the actual public lift/lower/map constructors and complete owning input, with original ownership and inverse-callback premises. cachedCartographyAdjunction proves the four witnessed equations; cachedWitnessLift_homEquiv connects the actual forward construction to the written hom correspondence with native agreement explicit. Both Lean targets build, and the full 69-constraint Haskell proof/interface export passed before the grouped carrier cleanup. The public Charter facade accepts all four method declarations and rejects all thirty invalid claims: baseline 144.9 seconds, rejection batches 143.8 and 141.9 seconds. Together with the two naturality fixtures, all 46 rejection cases pass in seven compiler calls. Refresh the affected proof closure before closing this entry. |
| [Charter.Internal](../src/DatraCore/Atlases/Derived/Cartography/Charter/Internal.hs) | C | The declaration review covers the complete re-export surface; this facade introduces no local executable declaration or law callback. Charted data and constructors come from Charter.Data; chartCounit, lowering, the object action, chartMap and chartLift come from their checked construction modules. Functor identity/composition and both hom inverses/naturalities re-export their witnessed proof leaves. CartographyAdjunction, its four refined methods and both bundle constructors are re-exported unchanged. The public Charter client exercises the complete bundle and all four equations, including ownership and original-inverse premises. The current source closure typechecks in 3.1 seconds. All 26 scoped runtime cases pass. Refresh the facade's full proof/interface export before closing this entry. |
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
| [AtlasTransposal.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Action.hs) | C | The current inverse law quantifies over every scalar-valid raw source. The checked Dominion counterexample shows that this domain cannot support the required constant inverse. Require actual owning source evidence and preservation by the original forward and inverse operations. Composition must pass the first owning image into the second inverse law, preserving complete raw lookup behavior. |
| [AtlasTransposal.Objects](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Objects.hs) | P | Materialized object packages retain owners, domains and object-map agreement. Close their complete construction/elimination correspondence under the actual compatibility premises. |
| [AtlasTransposal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/AtlasTransposal.hs) | P | The public native facade carries checked owning/image contracts. atlasTransposalOwnedPreimage preserves the entire raw lookup and certifies owning candidates for owning targets; atlasTransposalPreimageValid exposes the corresponding implication. Its full 94-constraint check exports in 26 seconds. Close full exported-observation coverage without duplicating the private implementation's proofs. |
| [Atlas.Witness.Internal](../src/DatraCore/Atlases/Core/Atlas/Witness/Internal.hs) | P | Construction/elimination retain the complete owner and explicit index evidence. Close witness observation coverage, including the cross-carrier owner agreement laws already provided. |
| [Atlas.Witness](../src/DatraCore/Atlases/Core/Atlas/Witness.hs) | P | The public witness interface exports the checked retained-owner laws. Close the facade inventory and source/target witness observations. |
| [AtlasTransposal.Syntax.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Syntax/Internal.hs) | C | Raw syntax normalization, execution and scalar-domain equations are checked. Migrate atlasTransposalLeftInverse and recursive composition to actual owning inputs and intermediate images, preserving the complete raw map and every inverse lookup. Carry genuine owner compatibility through identity and composition before closing the semantic interpretation. |
| [AtlasTransposal.Primitive.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Primitive/Internal.hs) | C | The primitive-from-action constructor retains exact owners, Hom and inverse. Its inverse-law argument still quantifies over scalar-valid raw sources. Require the owning source and forward/inverse ownership evidence consumed by TransposalAction, propagate it through atlasTransposalFromAction and its callers, and retain exact agreement with the original raw operations. |
| [OrderedAtlasTransposal](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/OrderedAtlasTransposal.hs) | P | The facade preserves checked order and owning data-image behavior. Close public observations against the internal ordered-action model. |
| [Atlas.Materialization](../src/DatraCore/Atlases/Core/Atlas/Materialization.hs) | P | The public materializer retains structural source/target observations. Close complete facade correspondence under compatibility and source-owner agreement. |
| [Atlas.Materialization.Index](../src/DatraCore/Atlases/Core/Atlas/Materialization/Index.hs) | P | Genuine index equalities preserve the complete materialized morphism. atlasObjectHom retains symbolic compatibility, exact owners and whole-morphism identity; atlasObjectHomMaterializes proves exact raw-carrier materialization. The full 28-constraint check exports in 14 seconds and the matching Lean primitive/owner/materialization proofs build. The public baseline and all five ownership/identity/materialization rejection cases pass in two compiler calls. Finish the complete declaration/interpretation review. |
| [Atlas.Morphism](../src/DatraCore/Atlases/Core/Atlas/Morphism.hs) | P | The exposed primitive-action interface retains owners, callbacks and laws. Close facade observation coverage rather than bypassing it through LiquidInternal. |
| [Atlas.Morphism.Index](../src/DatraCore/Atlases/Core/Atlas/Morphism/Index.hs) | P | Identity/type-equality transport retains complete values at matching carriers. Close all index-transport observations needed by dependent image assembly. |
| [OrderedAtlasTransposal.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/OrderedAtlasTransposal/Action.hs) | P | The ordered-action wrapper has normalization and execution equations. Close complete forward/inverse/path and primitive-image observation coverage. |
| [AtlasTransversal.Image](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image.hs) | P | Runtime image operations and exact payload retention are checked. Application/index observations have moved to AtlasTransversal.Image.Application so their edits do not invalidate the runtime transversal implementation. Close the remaining observation/interpretation inventory. |
| [AtlasTransversal.Image.Payload](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Payload.hs) | P | Exact image pairs, normalization, whole-image identity and witness packaging live outside native evaluation. The packaging contract retains the complete pair and selected witness; elimination certifies that witness for both raw and normalized occurrences. Close the raw-to-certified dependent-payload interpretation and declaration review. The generic covered-action/native-image equation through composition is exposed by AtlasTransversal.Internal. |
| [AtlasTransversal.Image.Evaluation](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Evaluation.hs) | P | Evaluate the actual owned insertion and retain its complete dependent image. Its full nine-constraint check exports. Close the raw-to-certified payload interpretation and declaration review; native and covered-application callers share this evaluator. |
| [AtlasTransversal.Image.Action](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Action.hs) | P | Identity and composite dependent-payload laws are isolated from native evaluation. The full 47-constraint proof also identifies the actual evaluated image with its normalized action payload. Close the raw-to-certified interpretation review; normalized covered-action agreement remains in AtlasTransversal.Internal. |
| [AtlasTransversal.Image.Normalization](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Normalization.hs) | P | The full 59-constraint proof preserves the complete dependent payload through action normalization and normalized composition, including the actual evaluator. Close its interpretation and declaration review; the outer owned eliminators expose the complete normalized-image equation. |
| [AtlasTransversal.Image.Materialized](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Materialized.hs) | P | Its full 287-constraint check preserves source-normalization invariance, normalized output and validity of both image fields. Materialized identity equals occurrence normalization with its datum retained; composition equals sequential evaluation of the complete dependent pairs under the actual owners. Close the raw-to-certified interpretation review; the covered-operation relation remains a downstream obligation. |
| [AtlasTransversal.Image.Validity](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Validity.hs) | P | Reuses orderedMaterializedImage to establish validity at the actual native target owner, then transports the complete image through genuine carrier indices. It retains both target trace validity and admitted datum; it does not assert target coverage. The production GHC typecheck and targeted Lean build pass, including genuine carrier-index transport of the same image. The unindexValidTransversalImage helper retains whole-image identity and owning validity across genuine carrier indices. Its current full 26-constraint check and interface export pass in 56 seconds at 24 GiB, and the Lean target builds. Its public baseline and all eight rejection cases pass. Finish the declaration/interpretation review. Charter.Coverage.Ordered uses this evidence before choosing coverage for the exact native output. |
| [AtlasTransversal.Image.Symbolic](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Symbolic.hs) | P | Its full 270-constraint check proves the whole dependent-image composition equation through symbolic identity removal and reassociation under the actual source, middle and target owners. The named executable Lean theorem builds. Close the reverse owning-payload interpretation and declaration review. The outer owned eliminators expose the equation; Charter must consume it at its own construction boundary. |
| [AtlasTransversal.CoveredAction](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/CoveredAction.hs) | P | The full 53-constraint check retains both actual owners, the source witness and an owned symbolic Hom. Its mapper preserves the complete normalized dependent-image equation; composition retains that equation and the composed Hom under equal intermediate owners. The outer interpreter identifies that Hom with the native action and exposes the equation through owned elimination. Close the raw-to-certified interpretation and declaration review. |
| [AtlasTransversal.CoveredAction.Consumer](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/CoveredAction/Consumer.hs) | P | The full 60-constraint check retains the complete materialized morphism, callback image equation and arbitrary result refinement across genuine index equalities. Mapped elimination transfers agreement across equal owners and source witnesses; identity elimination uses normalization. Whole-morphism identity comes from Atlas.Materialization.Index. The public baseline and three identity/ownership rejection cases pass. Close the declaration/interpretation review. |
| [AtlasTransversal.Image.Native](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Native.hs) | P | The full 96-constraint check identifies native ordered evaluation with the complete materialized occurrence/datum pair under the actual owners. It proves normalized output and retains the whole pair through primitive carrier reindexing. Close the raw-to-certified interpretation and declaration review; outer covered/native agreement remains a separate caller obligation. |
| [AtlasTransversal.Image.Application](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransversal/Image/Application.hs) | P | The separately checked application packet retains its indexed action, source, input and complete image. Close the declaration/interpretation review of its public observation equations. |

### Pending modules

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

### Dependency order and closure rules

Follow the [mathematical priorities and post-Charter milestones](#mathematical-priorities-and-work-after-charter)
for implementation order and completion criteria. Module counts do not determine
mathematical priority or prescribe an independent feature or test suite per row.

Close proof/coverage candidates in coherent dependency groups. Review every
exposed declaration and its premises before changing manifest status. Reuse
public contracts and the established inverse interfaces; do not add a duplicate
proof solely to give a private carrier or facade another marker.

Each completed boundary requires its executable Lean interpretation, checked
Haskell public contracts, and focused positive/rejection checks where misuse must
be excluded. Apply the [verification waiting-time rules](#verification-waiting-time-audit)
and the [goal's working requirements](#working-requirements-for-this-goal).
Reserve the final preprint check until implementation is finished; its content
must contain only the Lean relevant to the preprint, not the entire executable
layer. Parsing and interpreting tests remain excluded from this alignment goal.
