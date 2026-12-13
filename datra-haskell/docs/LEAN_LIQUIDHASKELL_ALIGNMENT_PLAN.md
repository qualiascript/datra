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
is still outstanding. Its insertion carries canonicality as a forward-range
refinement while retaining a raw inverse. `singletonOriginElement` supplies the
actual source owner, singleton domain and complete origin occurrence through a
checked contract. The shared coalition image interfaces have current passing full checks;
all native dependencies are certified with the pinned checker.
The materialization, covered-application and generic coalition reconstruction
boundaries are checked. `DomanialInclusion.Map.coalitionForwardImage` identifies
the opened source datum with `coalitionValue`, retains the original component
witness and applies `mappedCoalitionFromImage`. Its full check passes with
96 constraints, and its Lean counterpart builds through the production target.
The native inverse callback consumes this equation and the checked
`coalitionInsertionLeftInverse`. `coalitionInsertionPreimage` is its original
raw lookup, with an explicit contract for complete canonical source recovery.
Certify that assembled use of both interfaces.
`coaToDomInc` opens the target's owning origin and passes that occurrence to
`coalitionToDominionTransversal`. The native worker states its domain and exact
origin premises directly; the public adapter owns both existential eliminations.
The remaining assembled proof obligation is the inverse law for the actual
`mapCoalitionElement` result. The source includes the checked map equation, but
its assembly still needs a full-module certificate. Its dependency
closure is current under the pinned checker. `constantOriginPreserved` supplies
complete mapped-origin equality using the actual morphism and transversal
before establishing the stability predicate.
`Coalition.Element.Witness` projects validity, the actual origin and the transported datum at a retained
Atlas witness. Integrate these observations into the indexed adapter's contract;
the raw `CoalitionElement` type synonym does not establish canonicality.
`coalitionWitnessValidityAt` exposes equality of the complete validity predicate
so the adapter can transfer an insertion's forward-range contract to the opened
owner. The full module passes with 41 constraints; its public baseline and all
11 rejection cases pass, including the two whole-predicate cases.

The native assembly packages its raw morphism, owning callbacks, chosen inverse
and `singletonObjectOrder` proof in `OrderedMorphismAction`, then transports that
complete package through `orderedMorphismActionFor`. This uses the checked
index-transfer boundary already consumed by Charter. `constantObjectImage`
identifies the complete normalized target occurrence before the owning callbacks
assert raw element equality. The Lean production model uses the same one-page
order fact through `singletonOrderedTransposal`; interpreting the assembled
native package remains part of the native completion gate.

The owning-image model retains the complete occurrence/datum pair, the original
owning cell and the supplied coverage witness. Raw normalization covers malformed
inputs, and the raw materialized identity/composition laws preserve the complete
payload. These models build through the production Domanial adjunction. Use the
checked complete-image interfaces for the remaining coalition-map equation;
scalar observations alone cannot replace the dependent pair.
[Haskell ordered constructor](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Ordered.hs) ·
[Image interpretation](../../datra-lean/Executable/Atlas/Transversal.lean)

### What is verified

The audit covers the working tree on 2026-12-13, including the approved
stored-occurrence and page-count conventions in the regenerated preprint.
The inventory check passes with 1,523 registered correspondences and zero
inventoried trust directives. Of 258 inventoried modules, 144 are marked aligned,
100 partial and 14 pending. The 114 module rows below exactly cover the partial
and pending entries; all 14 pending entries need executable models. Inventory
status describes declaration coverage, not whether dependency-sensitive proof
certificates are current. The full-check and client results below describe the
available evidence for the current source. Certificates also depend on the
actual checker artifacts. The native Domanial dependencies have current
certificates under the pinned release build. The cost table records the remaining
consumer and public-interface checks. [Inventory checker](../../scripts/check_alignment.py)

The targeted core suite now also constructs a raw coalition with datum seven
and cached rank eight, checks that it is noncanonical, and exercises failed
and successful off-image inverse lookup through the actual Domanial hom maps.
All nine selected core tests pass, including this raw-input regression and the
native inverse callback's use of `coalitionForwardImage`. This runtime evidence
does not replace the outstanding full LiquidHaskell assembly check.

| Boundary | Current evidence and remaining validation |
| --- | --- |
| Insertion range | `DomanialInsertion.Core` passes its full check (51 constraints). The range client passes its positive baseline and all eight rejection checks. It verifies canonical forward outputs, the original raw inverse, off-image success through composition and exact record retention when exposing an accepted codomain. |
| Lean production path | `Executable.DomanialInsertion` and `Executable.Atlas.DomanialInclusion` build. The coalition unit's model has a raw inverse, a separate range theorem and an unrestricted inverse-retention theorem. The complete-payload image, owning transposal, covered-application, canonical owner-transfer and actual coalition-map reconstruction models are in this build's dependency closure. |
| Coalition insertion boundary | `Coalition.Element.Insertion` passes its full check (53 constraints) and its exported-interface client passes a positive baseline plus all eight rejection cases. The three factories retain the supplied callbacks; the domain view retains the entire original raw record. |
| Dominion coalition constructors | `DomanialInclusion.Coalition` passes its full check (467 constraints). Its available public evidence includes a positive baseline plus 13 rejection cases; refresh that client against the complete-image interfaces. These cover unit/counit premises, canonical forward outputs, exact one-page coverage and the unit inverse on arbitrary raw coalition records. `coalitionValuePreimage` exports the pointwise inverse equation. The owner-specific Lean unit has a separate range theorem and a raw inverse within its owning occurrence carrier, and builds in the production Domanial target. Full native declaration interpretation remains open. |
| Owning Domanial origin and raw inverse | `DomanialInclusion.Preimage` passes its full check (37 constraints), and its client passes a positive baseline plus all 21 rejection cases. `singletonOriginElement` retains the actual owner, page domain and complete origin occurrence; the raw inverse preserves every supplied lookup and explicitly retains the complete source in every successful result. The production Lean transposal uses the same owning-origin construction and builds. |
| Constant object image | `DomanialInclusion.Action` passes its full check (36 constraints), reusing the refreshed 70-constraint component interface. Its available public evidence includes a positive baseline plus eight rejection cases. `constantObjectImage` retains the complete normalized target of the actual constant morphism at every raw source. Its Lean theorem builds in the production Domanial target. |
| Exact Domanial image coverage | `DomanialInclusion.Image` has a 19-constraint check and six public rejection cases; `DomanialInclusion.Coverage` has a 98-constraint check and 14 public rejection cases. Both positive client baselines pass. Both interfaces have current full checks. These retain the complete component pair, original coalition witness, canonical origin, actual owners and the ordered arrow’s stored primitive. `AtlasTransversal.Image.Application` passes its full check (88 constraints), its positive client baseline and all 22 rejection cases. All Lean counterparts build through the production Domanial target. |
| Stable origin and indexed object image | `StableAtlasTransversal.Origin` passes its full check (17 constraints); `AtlasTransposal.Action.Index` passes (five constraints); `DomanialInclusion.Stability` passes its current full check (14 constraints). Their Lean counterparts build through the production Domanial target. The origin retains its actual owner and complete normalized occurrence. Index transport keeps the action and input together; `constantOriginPreserved` establishes complete native origin equality before the page/position predicate. All three public client baselines and all 18 rejection cases pass (nine origin, two indexed-image and seven constant-origin cases), in six compiler calls. |
| Native Domanial path | `DomanialInclusion.Map.coalitionForwardImage` passes its full check (96 constraints); the Lean production target builds. Its public client passes the positive baseline and all seven rejection cases, requiring the original action source, target owner, stored primitive, complete component image, canonical range and source, and the actual full coalition-map result. It identifies the opened input value from the full pair and uses the original component witness to prove the actual public map equation. The native inverse callback invokes it before `coalitionInsertionLeftInverse`; `coalitionInsertionPreimage` retains the original raw lookup. Certify their assembled use, then check the indexed public adapter. |
| Raw coalition inverse | `DomanialInclusion.Coalition` owns the named raw-inverse boundary; its current full check and eight-case public client are required after integrating these contracts. `coalitionInsertionPreimage` retains failed and successful lookups at every raw target and reconstructs the complete canonical source under the original owner. `coalitionInsertionLeftInverse` requires the actual forward image and recovers the entire canonical source. Both executable Lean counterparts build through the production Domanial target. The native callback consumes these contracts. |
| Indexed and ordered transposals | The native action package has a passing full check in `OrderedAtlasTransposal.Action` (76 constraints). Its indexed action client passes its positive baseline and all 27 rejection cases. The separate `AtlasTransposal.Objects.Construction` and `OrderedAtlasTransposal.Index` interfaces still need refreshes before their 20 and seven constructor cases; the ordered data-image client has 13 cases. The Domanial ordered constructor additionally has 17 one-page/order/construction cases. Preserve the entire action and original inverse at every genuine target. |
| Complete coalition image | `Coalition.Element.Data` passes its full check (395 constraints), `Coalition.Action` passes (82), `Coalition.Element.Image` passes (43), and the public `Coalition.Element` facade passes (13). `coalitionTransversalImage` observes the complete input pair. `withMappedCoalitionCoveredImage` retains the actual target owner, complete materialized image and exact `mapCoalitionElement` result. `coalitionFromCoveredImage` reconstructs the full canonical record only from a witness for that same normalized image. The corresponding Lean production target builds. The public client baseline and all 18 rejection cases pass, and the existing coalition-action baseline and all 12 rejection cases pass. The client observes the exact returned Boolean for unrestricted inputs before requiring a true result. All nine affected core tests pass. The remaining completion gate is the Domanial consumer of this interface. |
| Indexed primitive materialization | `Atlas.Materialization.Primitive` passes its full check (eight constraints), its public client baseline and all three rejection cases. `indexedMorphismMaterialization` retains the complete primitive morphism across object indices. `materializeIndexedPrimitive` uses the actual symbolic hom's stored primitive to identify the entire raw materialization with the original action, including its component inverses. Both Lean counterparts build through the production Domanial target. Use this equality with `materializedApplicationImage` and the original coverage witness in the Domanial consumer. |
| Materialized covered application | `AtlasTransversal.Image.Materialized.Application` passes its full check (25 constraints), its public client baseline and all three rejection cases. `materializedApplicationImage` identifies the complete materialized occurrence/datum pair with `applicationImage` at the same certified input and retains its accepted-data validity. `coalitionForwardImage` consumes this equality with the original source datum and coverage witness. |
| Canonical owner transfer | `coalitionFromCoveredOwners` in `Coalition.Element.Image` passes in the full 43-constraint module check; its public client baseline and all three rejection cases pass. Equality of complete Atlas owners retains both covered validity and the entire canonical result for the same covered record. The public `Coalition.Element` facade also passes its 13-constraint refresh. |
| Actual coalition-map reconstruction | `Coalition.Action.Image` passes its full check (44 constraints), its public client baseline and all seven rejection cases. `mappedCoalitionFromImage` observes the actual public map and reconstructs the expected canonical result from a witness for its complete materialized image. Its contract requires the actual raw morphism, retained target owner, canonical source and expected result, full-image coverage and expected witness rank. `coalitionForwardImage` supplies the original Domanial component witness; checking its use in the complete native assembly remains the consumer gate. |
| Owning image and coalition interfaces | The shared image interfaces have current full checks. Refresh the owning-image client's 14 rejection cases. `Coalition.Element.Witness` has a current full check with 41 constraints, a passing public baseline and all 11 rejection cases. It exposes complete validity-predicate equality through `coalitionWitnessValidityAt`, alongside its pointwise validity, origin and transported-datum observations. Integrate those checked contracts into `coaToDomInc`. Refresh the coalition unit/counit and one-page coverage client against the complete-image dependencies. |
| Stable transversals | `StableAtlasTransversal.Core` passes its current full check (316 constraints) for the range-aware insertion, owning origin and complete-image dependencies. Refresh `.Coalition`, `.Normalization` and both interfaces, then rerun all three public client baselines and their 15 rejection cases. The implementation split separates construction, scoped insertion and normalization; full declaration interpretation remains open. |
| Stored convention and production behavior | All nine selected core tests pass against the native coalition-forward wiring: stored folio occurrences/cardinality, Domanial/ranked/chained producers, transposal action composition, Atlas transversals and stable Atlas transversals. They cover off-image decoding, uncovered inverse cases, and failed and successful lookup through the actual Domanial hom maps at a raw coalition with mismatched cached rank. The approved stored-occurrence/page-count convention is retained. Parsing and interpreting tests remain excluded. |
| Adjunctions | `Charter.Map.Witness`, `Charter.Adjunction` and `Charter.Internal` require current-source proofs and public clients. Domanial's public hom laws still project pointwise helpers. Both adjunctions require checks through their actual public hom maps. |

At a fixed Atlas, `OwnedTransposalElement.elementEquiv` identifies genuine native
and semantic transposal elements. `preimageOwned_mapOwned` recovers the complete
owning source, and `cachedOrderedConstruction_preimage` retains the original
chosen inverse at genuine targets, including off-image successes. The
native/semantic action-agreement premise remains explicit.

The pinned LiquidHaskell 0.9.14.1.1 opaque-reflection behavior has been reviewed:
`Bare.Axiom.strengthenSpecWithMeasure` strengthens the original assertion,
`Constraint.Template.varTemplate'` selects the asserted body check, and
`extender` exports the strengthened type. Full checks and public rejection
clients remain required for each affected interface.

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
| `Coalition.Element` | 0 / 84 | — | 0 |
| `Coalition.Element.Image` | 0 / 53 | — | 0 |
| `Coalition.Action.Image` | 0 / 84 | — | 0 |
| `DomanialInclusion.Map` | 0 / 99 | — | 0 |
| `Coalition.Action` | 0 / 82 | — | 0 |
| `Coalition.Element.Data` | 0 / 52 | — | 0 |
| `DomanialInclusion.Ordered` | 2 / 62 | 91 s | 0 |
| `AtlasTransversal.Image` | 0 / 66 | — | 0 |
| `Coalition.Element.Witness` | 0 / 54 | — | 0 |
| `DomanialInclusion.Morphism` | 0 / 66 | — | 0 |
| `Coalition.Element.Insertion` | 0 / 13 | — | 0 |
| `DomanialInclusion.Coalition` | 0 / 59 | — | 0 |
| `DomanialInclusion.Preimage` | 0 / 47 | — | 0 |
| `DomanialInclusion.Action` | 0 / 65 | — | 0 |
| `OrderedAtlasTransposal.Action` | 0 / 57 | — | 0 |
| `DomanialInclusion.Image` | 0 / 67 | — | 0 |
| `DomanialInclusion.Coverage` | 0 / 82 | — | 0 |
| `AtlasTransversal.Image.Application` | 0 / 68 | — | 0 |
| `AtlasTransversal.Image.Materialized.Application` | 0 / 73 | — | 0 |
| `Atlas.Materialization.Primitive` | 0 / 38 | — | 0 |
| `StableAtlasTransversal.Origin` | 0 / 57 | — | 0 |
| `AtlasTransposal.Action.Index` | 0 / 50 | — | 0 |
| `DomanialInclusion.Stability` | 0 / 96 | — | 0 |
| `DomanialInclusion.LiquidInternal` | 1 / 112 | — | 1 |
| `DomanialInclusion.Internal` | 8 / 119 | 385 s | 4 |
| `Charter.Internal` | 81 / 166 | 7,457 s | 0 |
| `AtlasMerge.Internal` | 13 / 71 | — | 13 |
| `AtlasSequence` | 11 / 69 | — | 11 |

The public Domanial adapter and Charter currently need **89 distinct checks**:
8 Domanial-only, 81 Charter-only and 0 shared. Refresh the native constructor's
closure first, then certify its assembly and the indexed adapter before checking
Charter. The combined merge and sequence plan needs 19 distinct fresh checks;
their separate counts must not be added.

The native plan needs 1 checks, reusing 111 of 112 dependencies/targets.
Its measured refresh cost is about 0 seconds, excluding checks without
previous timings. The outer adapter adds 7 checks. Charter's complete refresh has
about 7,457 seconds of measured work, with 0 checks shared with Domanial.
Complete each four-module native batch before selecting the next; inspect the
updated plan before checking the worker itself. Use `--heap-growth 1.1` for that
final worker check. Re-plan after changes to source, imports or checker artifacts.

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

Refresh `DomanialInclusion.LiquidInternal`'s remaining dependencies in batches
of at most four.
Then check the worker directly. The separate `DomanialInclusion.Coalition` module owns
canonical carriers, unit/counit construction and the origin-forward helper.
The native worker imports `StableAtlasTransversal.Core` without its composition
modules. `Coalition.Internal` and `Coalition` are additional dependencies of the
outer public adapter, rather than prerequisites of the native worker.
The coalition client imports the checked interface and validates its positive
baseline plus 13 rejection cases in two compiler calls with `--batch-size 16`.
It preserves the unit/counit and one-page coverage checks while checking the raw
unit inverse and canonical forward range at their exported boundary.

Stable transversals retain four implementation boundaries: `.Origin` constructs
the normalized owning origin and identifies its indexed value; `.Core` owns
native construction and execution; `.Coalition` owns scoped insertion; and
`.Normalization` owns composition and its observations. `withNormalizedStable`
explicitly retains its continuation's result refinement. `Internal` supplies
the category instance and re-exports the public interface. The full `.Core`
check succeeds at the existing 24 GB cap with `--heap-growth 1.2`. The checker remembers successful growth factors as
per-module resource hints; they neither change contracts nor certify a failed
check. Keep the checked contracts intact while refreshing remaining exports.

A source edit to `PageElements.Internal` reaches 97 other unfinished modules;
`Atlas.Internal` reaches 90 and `DatraOrdinal` reaches 106. Review required
foundational contract changes together, then reuse current certificates and
finish consumers before opening unrelated proof work.
[Proof planner](../../scripts/check_liquid_modules.py)

### Next completion gates

| Priority | Concrete result | Gate before moving on |
| --- | --- | --- |
| 1 | `coalitionToDominionTransversal` and `coaToDomInc` carry checked contracts for the actual one-page source, target origin, canonical coalition insertion and native backward callback. | The checked `coalitionForwardImage` supplies the actual map equation in the native inverse callback. Refresh the native dependency closure in bounded batches and certify the assembled worker, including that inverse law. Integrate `Coalition.Element.Witness`, activate the outer adapter's plugin and check a public constructor client. |
| 2 | The public `domIncCoaHomEquiv*` functions carry checked contracts for the actual hom maps. | Prove both inverses and both naturalities through public clients, retaining the supplied native partial inverse on off-image inputs. Replace the pointwise helper projections with laws about the assembled maps. Check the source changes before refreshing downstream interfaces. |
| 3 | `Charter.Map.Witness`, `Charter.Adjunction` and `Charter.Internal` export the completed public adjunction. | Reuse the shared payload evidence, check the current source in bounded batches, and validate the real public hom maps. Do not equate cached GHC compilation or pointwise helper laws with the assembled adjunction. |
| 4 | Merge, sequence and concat consume the same owning-image contracts; confederations carry matching presentations and selected component endpoints. | Native inclusion lookup retains the selected tag, target trace, datum and chosen inverse. Reject mismatched tag/component and composition endpoints; preserve duplicate Atlas values at distinct tags. Prove horizontal-sum laws only after these constructors enforce their premises. |
| 5 | Presheaf actions are lawful and Kan/Day operations descend to the intended quotients. | Tie laws to the stored actions. Kan elimination respects stable reindexing; Day elimination respects reindexing in both factors. Establish the Kan universal property, the Day tensor and its unit. The Kan/navigation branch does not depend on confederation tensor proofs. |
| 6 | The extra executable monad and Kleisli APIs satisfy their actual laws. | After Day, check natural unit/join, monad and Fubini laws, then category and run/return/sequence equations. This code scope extends beyond the preprint's symmetric monoidal conclusion. |

Close observation rows with the production constructor that consumes them.
The completed goal requires every remaining row, but closing unrelated facade
rows first does not unblock the public adjunctions or repair the quotient APIs.

Within priority 1, keep the remaining proof work at these concrete boundaries:

1. Retain the checked forward-range contract and reuse its revalidated dependencies.
   `DomanialInsertion` has an abstract predicate on forward outputs while
   `preimage` still accepts the original raw target type. `applyInsertionRange`
   exposes this predicate and returns exactly `applyInsertion`; composition
   retains the final range. `restrictInsertionRange` and
   `coalitionInsertionDomain` expose accepted codomains to their consumers
   without changing the original records. Coalition unit construction, the
   Dominion unit/origin helper, ranked/chained producers and the native worker
   use the forward-range contract. The public forward hom uses the explicit
   domain view when composing with coalization. No new runtime field or user
   proof callback is introduced. A separate local wrapper could not preserve
   the existing Haskell API and express both capabilities; the shared insertion
   refinement is the authority for this distinction. Refresh its shared dependencies with the pinned checker. Re-plan after edits and check new invalidations in
   batches of at most four.
2. Make the origin action and owning object callbacks explicit proof boundaries.
   `constantObjectImage` supplies normalized target-origin equality. The native
   assembly observes `coalitionOriginForward` before applying the supplied
   component inverse law and packages its callbacks in `OrderedMorphismAction`.
   Certify these applications and the package's transfer to native indices.
   `singletonOriginElement` and its checked `singletonOriginElementAt` worker
   already retain the source owner, singleton domain and complete origin. Use
   their result contract in the native callbacks. Preserve the whole
   `AtlasMorphismAction` and both owner witnesses when transferring these
   observations. Give higher-order eliminations explicit result contracts where
   inference loses the constructor's postcondition. The native worker uses
   explicit contracts with `--fast`; enabling polymorphic inference in this
   assembly reaches a sort-elaboration error on `DominionCellData`. Keep the
   owning-origin elimination in the public adapter and pass its certified
   result into the native worker instead of relying on that inference.
3. Use the checked actual-image coverage boundary in
   [`DomanialInclusion.Coverage`](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Coverage.hs).
   `coalitionActionCoverage` combines complete component-pair equality with
   `normalizedActionPayload` and `actionTransversalImageAgrees`, retaining the
   witness from `coalitionElementCoverageAt`. Its forward premise includes both
   coalition validity and the actual origin occurrence. The pair equation keeps
   dependent cell indices together across `AtlasMappedObject`.
   `coalitionCoveredCoverage` eliminates the original input with
   `withAtlasCoveredPageElementOf` and retains its reconstruction through
   `applicationImageAt`. The shared `primitiveApplicationImageAgrees` identifies
   the ordered image from the exact primitive action stored in the symbolic hom,
   transporting the complete application through both object equalities.
   The named `constantComponentImage` callback in
   [`DomanialInclusion.Image`](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Image.hs)
   uses the exported `constantComponentValue` and keeps its source binder in
   scope across rank-polymorphic application. Refresh the generic application, Domanial coverage and Domanial image interfaces against the pinned checker.
   Their Lean counterparts build through the production Domanial target.
   The native assembly supplies this checked coverage callback.
4. Use the checked complete-origin boundary in
   [`StableAtlasTransversal.Origin`](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Origin.hs)
   and the actual-map proof in
   [`DomanialInclusion.Stability`](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Stability.hs).
   `ownedStableAtlasOrigin` retains the owner, domain and whole normalized
   occurrence; `stableAtlasOriginAt` reconstructs the same native element from
   an independently retained owning origin. `indexedMorphismElementImage` in
   [`AtlasTransposal.Action.Index`](../src/DatraCore/Atlases/Derived/AtlasTransposals/AtlasTransposal/Action/Index.hs)
   transports the action together with its complete input and retains its whole
   object image. `constantOriginPreserved` combines those contracts with
   `constantObjectImage`, observes the indexed target and proves both complete
   native origin equality and `stableOriginPreserved`. The native assembly
   supplies its actual morphism and transversal to this proof. Refresh the
   stability consumer after the image interface, then check the native assembly.
5. Certify the native inverse callback's use of
   [`coalitionForwardImage`](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Map.hs).
   This checked proof retains the whole input through `coalitionCoveredElement`
   and `coalitionTransversalImage`, identifies its opened datum with
   `coalitionValue element`, and keeps the original `coalitionActionCoverage`
   witness and canonical rank. `materializeIndexedPrimitive` observes the actual
   symbolic hom; `materializedApplicationImage` identifies the complete
   application pair. `mappedCoalitionFromImage` uses that evidence and
   `coalitionFromCoveredOwners` to establish
   `mapCoalitionElement sourceAtlas transversal element ==
   forward (coalitionValue element)` for the actual public mapper.
   The native callback consumes this equation, observes `coalitionOriginForward`
   at the same value, and applies `coalitionInsertionLeftInverse`. The latter
   uses the original insertion law and `dominionCoalitionReconstruct` to recover
   the entire source through `coalitionInsertionPreimage`. Check that assembled
   application with its actual
   owners and callbacks. Preserve complete coalition records and every
   successful off-image raw inverse lookup.
6. Transfer the canonical input and component equations through the retained
   `AtlasWitness` using `Coalition.Element.Witness`, then certify and exercise
   the public `coaToDomInc` adapter. Use `coalitionWitnessValidityAt`'s checked
   whole-predicate equality to transfer the original insertion's
   range; retain that insertion and its raw inverse. Open the witness with its
   carrier parameters and index equality together. Use `coalitionWitnessOriginAt`
   for the owning origin and `coalitionWitnessDatumAt` to identify the original
   transported datum before invoking the supplied component inverse law.
   Public clients must require the actual witness owner, canonical range and
   component inverse equation. `Coalition.Internal` and `Coalition` belong to
   this adapter's additional closure and do not block the native worker. Only
   then refresh the public hom-equivalence laws and downstream Charter closure.

Keep the native checks at a 24 GB heap cap with explicit contracts and bounded
SMT queries; use `--heap-growth 1.1` for the native worker. The checked map
equation, range, coverage and origin proofs do not replace a full check of the
assembled native inverse and its owning callbacks.
Re-plan after changing imports or contracts, and retain the four-module batch
limit.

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

Close each of the 81 P-only rows alongside the constructor that consumes its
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
the actual endpoint Atlases in the Lean indices. Their affected LiquidHaskell
certificates require the insertion-range dependency refresh. The constructor
adapters are interpreted only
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
- Build the pinned LiquidHaskell release independently of the enclosing Git
  checkout. [`stable-release-version.patch`](../../scripts/liquid-toolchain/stable-release-version.patch) makes `CmdLine.gitInfo` and
  `SimpleVersion.simpleVersion` report release metadata without reading the
  application's Git index. Both rebuilt interfaces must omit enclosing Git
  dependencies. Keep actual checker artifacts in the certificate fingerprint;
  changing the toolchain still requires genuine proof refreshes.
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
# Complete Domanial images and the actual indexed primitive application
make verify-proof-guards \
  GUARD_FILTER='^(covered (primitive )?application|dominion (image coverage|covered coverage|component image))' \
  GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Owning origin, complete indexed object image and actual native stability
make verify-proof-guards \
  GUARD_FILTER='^(stable origin|indexed object image|constant origin)' \
  GUARD_BATCH_SIZE=16 \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
# Shared owning-image construction, coverage and materialization client
make verify-proof-guards GUARD_FILTER='^owning image' \
  GUARD_INTERFACES="$PWD/.tools/liquid-toolchain/dist-newstyle/alignment-liquid"
make -C datra-haskell check-alignment \
  CORE_TEST_PATTERN='/charter/ || /concatenation owning transposal/ || /domanial inclusion/'
```

Use `DomanialInclusion.LiquidInternal` as `MODULE` with `--heap-growth 1.1`
for the native constructor, then `Coalition` for the outer adapter's remaining coalition interfaces and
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
| [DomanialInclusion.Coalition](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Coalition.hs) | P | Complete declaration interpretation for the unit/counit interface, one-page coverage, canonical reconstruction, the isomorphism and the original forward value at the target origin. Relate raw native coalition occurrence storage to the model's owning occurrence carrier. The 467-constraint interface is current; refresh its 13-case exported client against the complete-image dependencies. |
| [DomanialInclusion.LiquidInternal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/LiquidInternal.hs) | C | Certify the native inverse callback using the checked coalitionForwardImage equation, exact-image coverage and stable-origin proof. Its dependencies are current under the pinned checker. Check the worker's use of the named raw inverse and complete-source round-trip contracts. Finish native-package interpretation while retaining both owners and original inverse results. The owning-origin elimination, indexed public adapter and hom laws belong to DomanialInclusion.Internal. |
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
| [Coalition.Element.Witness](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Witness.hs) | C | Connect checked complete validity-predicate equality, actual-origin equality and the exact transported datum to the indexed coaToDomInc input contract and witness-projection/coalition interpretations. The current full check (41 constraints), public baseline and all 11 rejection cases pass. |
| [AtlasCoveredPageElement](../src/DatraCore/Atlases/Derived/AtlasDerived/AtlasCoveredPageElement/AtlasCoveredPageElement.hs) | P | Close its complete construction/elimination and normalization correspondence. |
| [NaturalEncoding](../src/DatraCore/Atlases/Core/NaturalEncoding.hs) | P | Close the encoding inventory and ordinal integration. |
| [Atlas.Construction](../src/DatraCore/Atlases/Core/Atlas/Construction.hs) | P | Close correspondence for the retained recipe/presentation and its consumers. |
| [PageElements.Construction](../src/DatraCore/Atlases/Core/PageElements/Construction.hs) | P | Close the public allocation/retained-folio correspondence. |
| [DomanialInclusion.Data](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Data.hs) | P | Close all forward/inverse observation coverage without silently filtering the original decoder. |
| [DomanialInclusion.Presentation](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Presentation.hs) | P | Close their allocation/action interpretation and exact retained observations. |
| [AtlasMap](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/AtlasMap.hs) | P | Close public observation coverage using the existing checked owner/coverage interface. |
| [Coalition.Action](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Action.hs) | P | Consume the checked complete materialized-image and canonical-result observations in the Domanial inverse; close the full forward-action interpretation at the public boundary. |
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
