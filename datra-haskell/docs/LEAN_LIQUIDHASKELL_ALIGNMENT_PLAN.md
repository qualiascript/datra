# Lean–LiquidHaskell alignment: remaining work

This is the canonical implementation plan. The objective is correspondence between
Datra's actual Haskell operations, checked LiquidHaskell contracts, executable Lean
models and the written mathematics. A matching type, marker or scalar observation
alone does not establish that correspondence.

The machine-readable module status and declaration inventory live in
[`lean-correspondence.json`](../../datra-lean/lean-correspondence.json). The audit
below lists unfinished modules and their closure conditions. Complete coherent
mathematical boundaries before pursuing module counts.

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

## Current verification boundary

Implementation resumed on 2026-12-12. The work is not fully certified; keep the
remaining affected manifest entries open.

1. **Downstream proof refresh:** the Charter/transversal closure remains
   incomplete after the owning inverse API changes. `Charter.Map.Witness`,
   `Charter.Adjunction`, and `Charter.Internal` remain `partial`. A passing Lean
   adjunction does not certify these Haskell interfaces. The refreshed initial
   dependency plan selects 105 checks, reuses 61 interfaces, and estimates 8,459
   seconds from previous timings (one module has no timing). Continue in batches
   of at most four full checks, using the exact cached interfaces.
2. **Public client validation:** downstream Charter fixtures still need
   positive-baseline and rejection checks after their full module proofs pass.
   Domanial Inclusion's object preimage interface passes its baseline and all 13
   rejection checks. The indexed constructor's baseline and all 20 rejection
   checks pass. The indexed ordered constructor now passes its baseline and all
   seven rejection checks against the current exported interface.
3. **Outer assembly contracts:** the owning callbacks in DomanialInclusion,
   AtlasMerge and AtlasSequence, and the concat integration, do not close their
   remaining constructor/interpretation obligations. Follow the module audit and
   mathematical priorities below.
4. **Opaque-reflection warning validation:** the local LiquidHaskell
   `0.9.14.1.1` implementation creates the opaque signature by strengthening the
   original asserted type (`Bare.Axiom.strengthenSpecWithMeasure`). It retains
   the asserted body check: `Constraint.Template.varTemplate'` selects the
   asserted type before the assumed type, and `extender` then exposes the
   strengthened opaque signature to consumers. Thus the warnings for
   `OrderedAtlasTransposal.Internal.mapOrderedAtlasTransposalData` and
   `OrderedAtlasTransposal.Index.orderedAtlasObjectTransposal` do not themselves
   remove the asserted preconditions or postconditions. The ordered-constructor
   public checks pass. Both data-image public baselines and all 13 rejection
   checks also pass, including complete-image equality, endpoint ownership and
   accepted payload contracts.

The current targeted Lean build passes `Executable.Atlas.CharterAdjunction` and
`Executable.Atlas.DomanialInclusion`, including all previously unverified owning
and ordered adapters and `cachedOrderedConstruction_preimage`. The added
`indexedConstruction_eq`, `indexedConstruction_toTransposal`,
`indexedOrderedConstruction_eq`, and
`indexedOrderedConstruction_toOrderedTransposal` prove retention of the complete
action and interpreted arrow, including the chosen inverse. The unused `simp`
argument was removed and this targeted build has no warnings.

At a fixed Atlas, `OwnedTransposalElement.elementEquiv` identifies native owning
elements with semantic transposal elements. `preimageOwned_mapOwned` recovers the
complete owning source. `TransposalAction.toTransposal` preserves the original
chosen inverse on every genuine target, and its insertion agrees with identity
and composition. `cachedOrderedConstruction_preimage` applies this correspondence
through the interpreted ordered transposal, including successful off-image
inverse lookups. Native/semantic action agreement remains an explicit premise.

All nine selected core runtime cases pass on the current Haskell source,
including the final indexed owning-preimage implementation and the additional
Domanial Inclusion page/position assertions. The selection covers Charter, concat
and Domanial Inclusion: owning composition, the complete source origin, rejection
on a different genuine target page, and successful off-domain raw lookups. Run it
with `make -C datra-haskell check-alignment
CORE_TEST_PATTERN='/charter/ || /concatenation owning transposal/ || /domanial inclusion/'`.
Runtime checks do not replace the outstanding module proofs.

### Indexed-constructor declaration review

`AtlasTransposal.Objects.Construction` and `OrderedAtlasTransposal.Index` retain
the actual endpoint Atlases in the Lean indices. Their existing full
LiquidHaskell certificates are current (the ordered constructor's dependency
plan reuses all 61 interfaces). The constructor adapters are interpreted only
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

`make preprint-full` succeeds and its 66-page output has been rendered and
inspected. Its sole selected source is `Semantics.lean`; all 42 literate prose
blocks are unchanged. The finite presentation certificate does not establish
arbitrary countably infinite merging.

## Order of work

### 1. Close the current Charter and owning-inverse boundary

Finish the current-source LiquidHaskell closure and public client checks for the
indexed owning adapters, ordered construction, Charter unit/counit/map and
`CartographyAdjunction`. Review all exposed declarations, refresh the exact
manifest entries and exercise owning forward/inverse composition through the
production API. A typecheck or binder-only check is not a proof certificate.

The exit condition is agreement of the original raw operation with its owning
operation, actual endpoint ownership, both hom inverse laws and both naturalities,
with valid public declarations accepted and weakened claims rejected. Do not
expand this step into unrelated wrapper coverage.

### 2. Finish DomanialInclusion assembly

`coaToDomInc` uses `constantOwnedObjectPreimage` to return its retained source
origin. The Lean model of the coalition transposal uses the same lookup and
proves that erasing its result recovers the original raw lookup. Its one-page
inverse theorem recovers the entire owning source on every matching raw target,
including targets outside the image. The full LiquidHaskell module check and
public contract checks pass for this inverse.

Connect this object proof to the existing coalition insertion and component
inverse evidence. Supply checked order, coverage and stability contracts at the
actual primitive constructor, then finish the functor, both hom maps, inverse laws
and naturalities. Propagate those contracts to `chainedDominionInsertionTraversal`
and `rankedDominionInsertionTraversal`.

This is a bounded follow-through of the current ownership work. It should produce
a reusable, certified construction rather than start another general API redesign.

### 3. Complete the dependent-payload interpretation

Make this the main sustained mathematical task after the bounded adjunction work.
Follow the original native lookup occurrence through PageElements, Pagination,
Atlas membership/action, materialized morphisms, dependent images and coverage
elimination. Preserve the exact heterogeneous cell and its datum at each boundary.

For each constructor or eliminator, prove that its executable value denotes the
same semantic owning element or dependent pair. State additional admissibility
premises where arbitrary raw values lack that evidence. Reuse the existing owning
carrier, genuine object equalities and complete-value transport; do not infer
payload ownership from scalar normalization.

Finish merge and sequence inclusion assembly against this interpretation, using
their actual native lookups and original inverse behavior. Coverage and stability
need their own evidence even when the object map and order law are available.

### 4. Repair confederation and federation evidence

A component arrow must connect the exact components selected by its source and
target tags. Composition must use the same actual middle component. Nominal
existential endpoint types alone are insufficient.

A confederation must certify that its merge presentation contains exactly its
tagged component occurrences. `StableAtlasFamily` expresses this using
`presentationIndex` and `presentationComponent`; repeated identical Atlases remain
distinct occurrences. The Haskell boundary must enforce the corresponding relation.
An empty presentation cannot represent a nonempty family.

The current semantic merge presentation is finite and binary, hence its certified
tag family is finite and countable. This is an explicit admissibility restriction,
not an implementation of arbitrary countably infinite merging. Resolve any broader
countable-family construction against the unchanged written definition before
claiming full confederation correspondence.

A federation requires a checked separation proof about its two actual components
at a selected page. A page/ordinal hint alone is insufficient. Once this evidence
is enforced, certify the selected components of the braider, associator and
unitors, followed by inverse, naturality and coherence laws.

### 5. Prove presheaf, Kan-extension and Day boundaries

Refine the identity, composition and naturality packages in `DataTransversal` and
`StableConfederalData` against their stored actions. Carry the actual representing
and navigation owner through data-transformation-map and expedition constructors.
Interpret the checked navigation inverse as semantic monicity without assuming
that every semantic mono has an executable partial inverse.

For the stable Kan extension, specify and enforce the coend relation. Expose only
respectful operations and elimination, and prove the extension universal property.
For `HorizontalSum`, use both supplied presheaf actions, enforce the Day relation,
and establish descent before identifying the result with Day convolution. Raw
representatives without a respected relation do not implement these constructions.

### 6. Certify monads and Kleisli execution

Require checked endofunctor and monad laws, natural unit/join families in presheaf
arrows, and the required Fubini coherence. Model the resulting lawful interface.
Then prove Kleisli category/evaluation laws and the syntax's run, return and
sequence equations while retaining intermediate objects and the same supplied
monad. The existing evaluation order—join after fmap after the first arrow—is not
itself an identified defect.

### 7. Close remaining observations and facades

Work through the P entries below by mathematical dependency group. Review every
exported declaration and law-bearing callback, connect its complete observable
result to the executable model and semantic interpretation, and validate the
public API. Reuse existing proofs for facades and private carriers instead of
inventing duplicate algorithms or counting markers as complete coverage.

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
```

`MODULE` and `TARGET` are the affected Haskell module and Lean target, respectively.
Select public proof guards by construction and use the same freshly exported
LiquidHaskell interface directory. Keep focused runtime patterns in
`make -C datra-haskell check-alignment CORE_TEST_PATTERN=...`.

## Preprint and semantic source

The written definitions remain unchanged in the literate blocks of
[`Semantics.lean`](../../datra-lean/Semantics.lean). Keep implementation and
interpretation claims within the scope of their actual hypotheses. Use descriptive
symmetry theorem names, including `stableConfederalDataSymmetricCategory`.

[`datra-docs/Makefile`](../../datra-docs/Makefile) selects only `Semantics.lean` for
the preprint appendix. The extractor's `--exact-sources` mode does not expand
imports. `make preprint-full` builds the complete selected source appendix;
`lake build` separately checks all executable alignment models. The appendix must
correspond to the written sections without copying the entire `Executable` tree.
Preserve the finite-presentation admissibility distinction when reporting the
semantic family certificate.

## Closure criteria

An aligned module has a complete declaration inventory, checked implementation
contracts, an executable Lean counterpart for its actual cases, and an explicit
semantic interpretation with justified premises. All relevant raw observations,
owners, chosen inverse results and dependent payloads must agree. Public clients
must accept the intended contracts and reject materially weakened ones.

No `sorry`, unchecked axiom, LiquidHaskell assumption, omitted law callback or
representation mismatch may be hidden by an aligned status. Runtime tests support
implementation behavior; they do not substitute for these proofs. Update the
manifest and remove a row below only after the full boundary is closed.

## Remaining module audit

P means proof/observation coverage; C means construction, contract or dependent
interpretation work; R means an interface admits mathematically invalid data or
representatives. M additionally means an executable model is missing. These are
work categories, not claims that the implementation is defective in every row.

| Module | Work | Closure condition |
| --- | --- | --- |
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
| [StableAtlasTransversal.Internal](../src/DatraCore/Atlases/Derived/AtlasTransposals/StableAtlasTransversal/Internal.hs) | P | Close remaining stable observations and full interpretation coverage; this audit found no reason to replace the repaired inverse design. |
| [AtlasMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/AtlasMap/Internal.hs) | P | Close complete public observation/full-subcategory correspondence; derived Atlas-map factories are separate assembly obligations. |
| [AtlasTransversalMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/AtlasTransversalMap/Internal.hs) | P | Close projection/inclusion and full-subcategory coverage using those checked wrappers. |
| [ChainedDominionAtlas](../src/DatraCore/Atlases/Derived/Cartography/ChainedDominionAtlas.hs) | C | Thread the retained target, coalition insertion and component inverse evidence through the completed stable constructor. |
| [RankedDominionAtlas](../src/DatraCore/Atlases/Derived/Cartography/RankedDominionAtlas.hs) | C | Transfer the checked ranked coalition/component inverse and retained target into its stable assembly contract. |
| [TotalAtlasMap.Internal](../src/DatraCore/Atlases/Derived/Cartography/TotalAtlasMap/Internal.hs) | P | Expose the exact Haskell construction/observation equation, including the selected accepted datum. |
| [Coalition.Internal](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Internal.hs) | P | Close the complete functor/interpretation inventory over canonical, owning coalition values. |
| [Coalition.Element.Internal](../src/DatraCore/Atlases/Derived/Coalitions/Coalition/Element/Internal.hs) | P | Close its correspondence to canonical certified elements through Coalition.Element.Data; do not claim arbitrary raw records satisfy the certified laws. |
| [DomanialInclusion.Internal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Internal.hs) | C | Refine coaToDomInc and higher functor/hom-equivalence assembly. Prove all primitive inverse, order, coverage and stability obligations, then both hom maps, their inverse laws and naturalities using retained native origin evidence. |
| [DomanialInclusion.Order](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/Order.hs) | C | Validate the one-page coordinate and strict-order proofs and their public contracts, then use them in the primitive inclusion assembly. |
| [DomanialInclusion.LiquidInternal](../src/DatraCore/Atlases/Derived/Coalitions/DomanialInclusion/LiquidInternal.hs) | P | Close their complete retained-owner/forward/inverse correspondence; the outer hom construction belongs to DomanialInclusion.Internal. |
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
