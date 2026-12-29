import Executable.Atlas.DomanialInclusion
import Executable.Atlas.OrderedMorphism
import Executable.Atlas.NativeCoalitionSyntax
import Executable.Atlas.CoalitionWitness

namespace Datra.Executable.DomanialInclusion.Native
open CategoryTheory

/-- The native Dominion producer obtains the actual owning origin before
calling the shared coalition factory, keeping its original datum and witness. -/
-- ALIGN: DOMINC-OWNER-COALITION.
def ownedCoalitionElement {A : Type} (owner : DominionAtlas A) (value : A) :
    Atlas.RawCoalitionData owner.allocation :=
  let source := FolioData.ValidElement.originElement owner.atlas.pages
  let datum := owner.datum source value
  Atlas.RawCoalitionData.ofOwnedOrigin owner.allocation
    (OwnedPageElement.ofOrigin owner.atlas.pages owner.atlas.pagination.folio) rfl rfl rfl
    (owner.allocation.acceptedCarrierEquiv source datum)
    (onePageCoverage owner.atlas owner.onePage source datum)
    (onePageCoverage_spec owner.atlas owner.onePage source datum)

theorem ownedCoalitionElement_interpretation {A : Type} (owner : DominionAtlas A) (value : A) :
    ownedCoalitionElement owner value =
      Atlas.RawCoalitionData.ofElement owner.allocation (dominionCoalitionElement owner value).val := rfl

theorem ownedCoalitionElement_valid {A : Type} (owner : DominionAtlas A) (value : A) :
    (ownedCoalitionElement owner value).Valid := by
  rw [ownedCoalitionElement_interpretation]
  exact Atlas.RawCoalitionData.ofCanonical_valid _

/-- Interpret the retained owner's constant carrier in the production
one-page Atlas. Both directions retain the original Dominion value. -/
def sourceInterpretation {A : Type} (owner : DominionAtlas A) (D : Dominion A) :
    PrimitiveAtlasMorphism owner.atlas (dominionAtlas D) where
  object _ := FolioData.ValidElement.originElement (dominionAtlas D).pages
  component source :=
    { map datum := ⟨(owner.carrierEquiv source datum).value⟩
      preimage datum := some (owner.datum source datum.value)
      leftInverse datum := by
        apply congrArg some
        exact (owner.carrierEquiv source).symm_apply_apply datum }
  arrow _ := 𝟙 _
  naturality arrow datum := by
    change CellData.mk (owner.carrierEquiv _ ((owner.atlas.data.action.normalizedMap arrow).map datum)).value = _
    rw [owner.carrierEquiv_map]
    rfl

section OrderedAssembly
variable {A : Type} (owner : DominionAtlas A) (X : Atlas)
  (insertion : DomanialInsertion A X.CoalitionValue)
  (backward : ∀ occurrence : X.Element, X.cellData occurrence.val.cell → Option A)
  (leftInverse : ∀ (occurrence : X.Element)
    (same : occurrence = FolioData.ValidElement.originElement X.pages) value,
    backward occurrence (Atlas.coalitionElementAt (insertion.map value).presentation.val occurrence
      ((insertion.map value).presentation.val.source.toOrigin ≫ eqToHom same.symm)) = some value)

def sourceOrigin : Atlas.OwnedTransposalElement owner.atlas :=
  singletonOriginElement owner.atlas (by
    rw [owner.atlas.pages.length_eq_depth owner.atlas.pagination.folio.valid]
    exact owner.cardinality)

/-- Assemble the same original morphism, raw inverse, owning callbacks and
one-page order certificate that cross the Haskell native index boundary. -/
def orderedAction : Atlas.OrderedMorphismAction owner.atlas X where
  morphism := coalitionToDominionAction owner X insertion backward leftInverse
  object _ := (FolioData.ValidElement.originElement X.pages).val
  objectMatches _ := rfl
  preservesTrace _ _ := (FolioData.ValidElement.originElement X.pages).traceValid X.pagination.folio.valid
  backward := constantObjectPreimage (sourceOrigin owner).raw (Atlas.ownedStableOrigin X).raw
  backwardValid target source _ found := by
    have same := constantObjectPreimage_retains (sourceOrigin owner).raw (Atlas.ownedStableOrigin X).raw target source found
    rw [same]
    exact (sourceOrigin owner).raw_valid
  owningForward _ := Atlas.ownedStableOrigin X
  owningBackward target := constantOwnedObjectPreimage (sourceOrigin owner) (Atlas.ownedStableOrigin X).raw target.raw
  forwardRetains _ := rfl
  backwardRetains target := constantOwnedObjectPreimage_raw (sourceOrigin owner) _ target.raw
  leftInverse source := by
    apply constantObjectPreimage_owned_leftInverse source
    · rw [source.belongs]
      change owner.atlas.pages.depth - 1 = 0
      rw [owner.cardinality]
    · rw [source.belongs]
      exact (singletonOriginElement_retains owner.atlas _).2.2.1
    · exact (sameObjectPosition_iff _ _).mpr ⟨rfl, rfl⟩
  preservesOrder left right leftValid rightValid ordered := by
    rw [singletonObjectOrder owner.atlas owner.onePage left right leftValid rightValid] at ordered
    cases ordered

theorem orderedAction_raw_inverse (target : Atlas.TransposalElementData X) :
    (orderedAction owner X insertion backward leftInverse).backward target =
      constantObjectPreimage (sourceOrigin owner).raw (Atlas.ownedStableOrigin X).raw target := rfl

def ordered : Atlas.OrderedTransposal owner.atlas X :=
  let action := (orderedAction owner X insertion backward leftInverse).forIndices rfl rfl
  action.raw.toOrderedTransposal action.hom action.raw_agrees action.preservesOrder

theorem ordered_singleton :
    ordered owner X insertion backward leftInverse =
      singletonOrderedTransposal owner.onePage
        ((orderedAction owner X insertion backward leftInverse).raw.toTransposal
          (orderedAction owner X insertion backward leftInverse).hom
          (orderedAction owner X insertion backward leftInverse).raw_agrees) := rfl

theorem action_image (source : owner.atlas.Element) (datum : owner.atlas.cellData source.val.cell) :
    (⟨(coalitionToDominionAction owner X insertion backward leftInverse).object source,
      ((coalitionToDominionAction owner X insertion backward leftInverse).component source).map datum⟩ : X.DataElement) =
      ⟨FolioData.ValidElement.originElement X.pages,
        Atlas.coalitionElementAt (coalitionOriginForward X insertion (owner.carrierEquiv source datum).value).val
          (FolioData.ValidElement.originElement X.pages)
          (coalitionOriginForward X insertion (owner.carrierEquiv source datum).value).val.source.toOrigin⟩ := by
  rfl

def transversal : Atlas.Transversal owner.atlas X :=
  Atlas.atlasTransversal (ordered owner X insertion backward leftInverse) (fun input =>
    ⟨coalitionCoveredCoverage owner (coalitionOriginForward X insertion) input,
      (coalitionOriginForward X insertion (owner.carrierEquiv input.data.1 input.data.2).value).coveredElement.property.1,
      coalitionCoveredCoverage_spec owner (FolioData.ValidElement.originElement X.pages)
        (coalitionOriginForward X insertion) (fun value => (coalitionOriginForward X insertion value).val.source.toOrigin)
        (coalitionToDominionAction owner X insertion backward leftInverse)
        (action_image owner X insertion backward leftInverse)
        (ordered owner X insertion backward leftInverse) rfl input⟩)

theorem transversal_primitive :
    (transversal owner X insertion backward leftInverse).underlying.underlying.hom.primitiveMorphism =
      some (.primitive (coalitionToDominionAction owner X insertion backward leftInverse)) := rfl

theorem transversal_stable :
    Atlas.stableOriginPreserved (transversal owner X insertion backward leftInverse) = true :=
  (Atlas.TransposalElement.equal_iff _ _).mpr rfl

theorem transversal_image (source : owner.atlas.Coalition) :
    Atlas.mapCoalitionElement (transversal owner X insertion backward leftInverse) source =
      coalitionOriginForward X insertion (coalitionValue owner source.val) :=
  coalitionForwardImage owner (FolioData.ValidElement.originElement X.pages)
    (coalitionOriginForward X insertion) (fun value => (coalitionOriginForward X insertion value).val.source.toOrigin)
    (coalitionToDominionAction owner X insertion backward leftInverse)
    (action_image owner X insertion backward leftInverse)
    (transversal owner X insertion backward leftInverse) rfl source

include leftInverse in
theorem originBackwardLeftInverse (value : A) :
    backward (FolioData.ValidElement.originElement X.pages) (insertion.map value).val = some value := by
  have inverse := leftInverse (FolioData.ValidElement.originElement X.pages) rfl value
  change backward (FolioData.ValidElement.originElement X.pages)
    (insertion.map value).presentation.value.val = some value at inverse
  simpa only [Atlas.CoalitionValue.presentation_value] using inverse

/-- After interpreting the retained source owner, the assembled primitive has
the same page action and complete data image as the production constructor. -/
theorem action_interpretation (D : Dominion A)
    (originInverse : ∀ value,
      backward (FolioData.ValidElement.originElement X.pages) (insertion.map value).val = some value) :
    (coalitionToDominionAction owner X insertion backward leftInverse).toSemantics =
      (sourceInterpretation owner D).toSemantics ≫
        (coalitionMorphism D X (coalitionOriginForward X insertion)
          (backward (FolioData.ValidElement.originElement X.pages))
          (fun value => (congrArg (backward (FolioData.ValidElement.originElement X.pages))
            (congrArg Subtype.val (coalitionOriginForward_value X insertion value))).trans
              (originInverse value))).toSemantics := by
  apply Atlas.semanticHom_ext
  · exact CategoryTheory.Functor.ext (fun _ => rfl)
  · intro source
    apply Atlas.fromSemanticData_injective X
    change Atlas.fromSemanticData X (Atlas.mapSemanticData
      (Atlas.Morphism.finiteSemantics (.primitive (coalitionToDominionAction owner X insertion backward leftInverse))) source) =
      Atlas.fromSemanticData X (Atlas.mapSemanticData
        (Atlas.Morphism.finiteSemantics (.composite (.primitive (coalitionMorphism D X
          (coalitionOriginForward X insertion) (backward (FolioData.ValidElement.originElement X.pages))
          (fun value => (congrArg (backward (FolioData.ValidElement.originElement X.pages))
            (congrArg Subtype.val (coalitionOriginForward_value X insertion value))).trans
              (originInverse value))))
          (.primitive (sourceInterpretation owner D)))) source)
    rw [Atlas.Morphism.mapData_interpretation, Atlas.Morphism.mapData_interpretation]
    rfl

end OrderedAssembly

section RawAssembly
variable {A TargetOwner : Type} (owner : DominionAtlas A) (target : AtlasAllocation TargetOwner)
  (insertion : DomanialInsertion A (Atlas.RawCoalitionData target))
  (range : insertion.HasRange Atlas.RawCoalitionData.Valid)

/-- The existing covered-value model is a view of the original raw insertion. -/
def valueInsertion : DomanialInsertion A target.toAtlas.CoalitionValue :=
  (Atlas.RawCoalitionData.canonicalInsertion insertion range).reindex (Equiv.refl A)
    (Atlas.coalitionValueEquiv target.toAtlas)

theorem valueInsertion_map (value : A) :
    Atlas.RawCoalitionData.ofElement target ((valueInsertion target insertion range).map value).presentation.val =
      insertion.map value := by
  let canonical := (Atlas.RawCoalitionData.canonicalInsertion insertion range).map value
  have reconstruct := (Atlas.coalitionValueEquiv target.toAtlas).left_inv canonical
  change canonical.value.presentation = canonical at reconstruct
  change Atlas.RawCoalitionData.ofElement target canonical.value.presentation.val = _
  rw [reconstruct]
  exact Atlas.RawCoalitionData.canonicalInsertion_map insertion range value

theorem valueInsertion_preimage (value : target.toAtlas.CoalitionValue) :
    (valueInsertion target insertion range).preimage value =
      insertion.preimage (Atlas.RawCoalitionData.ofElement target value.presentation.val) := by
  change ((Atlas.RawCoalitionData.canonicalInsertion insertion range).preimage value.presentation).map id = _
  simp only [Option.map_id, id_eq]
  exact Atlas.RawCoalitionData.canonicalInsertion_preimage insertion range value.presentation

theorem valueInsertion_presentation (value : A) :
    ((valueInsertion target insertion range).map value).presentation.val =
      (insertion.map value).toElement (Atlas.RawCoalitionData.validCarrier (range value)) := by
  apply Atlas.RawCoalitionData.ofElement_injective
  rw [valueInsertion_map, Atlas.RawCoalitionData.ofElement_toElement]

variable
  (backward : ∀ occurrence : PageElement target.atlasDescription.pagination.pages,
    target.atlasDescription.cellData occurrence.cell → Option A)

/-- Entering an accepted carrier erases its membership proof only. -/
def acceptedBackward (occurrence : target.toAtlas.Element)
    (datum : target.toAtlas.cellData occurrence.val.cell) : Option A :=
  backward occurrence.val (target.acceptedCarrierEquiv occurrence datum).val

variable
  (leftInverse : ∀ (occurrence : target.toAtlas.Element)
    (same : occurrence = FolioData.ValidElement.originElement target.toAtlas.pages) value,
    acceptedBackward target backward occurrence
      (Atlas.coalitionElementAt ((valueInsertion target insertion range).map value).presentation.val occurrence
        (((valueInsertion target insertion range).map value).presentation.val.source.toOrigin ≫ eqToHom same.symm)) = some value)

/-- The native component accepts the original raw source occurrence. Its target
is the actual owning origin, with the target's existing membership predicate. -/
def component (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    DomanialInsertion (owner.AcceptedConstantDatum source)
      (target.AcceptedDatum (FolioData.ValidElement.originElement target.toAtlas.pages).val) :=
  (constantComponentInsertion owner (FolioData.ValidElement.originElement target.toAtlas.pages)
    (constantObject (FolioData.ValidElement.originElement target.toAtlas.pages)) (fun _ => rfl)
    (coalitionOriginForward target.toAtlas (valueInsertion target insertion range))
    (fun value => (coalitionOriginForward target.toAtlas (valueInsertion target insertion range) value).val.source.toOrigin)
    (acceptedBackward target backward) leftInverse source).reindex (Equiv.refl _)
      (target.acceptedCarrierEquiv (FolioData.ValidElement.originElement target.toAtlas.pages))

theorem component_preimage (source : PageElement owner.allocation.atlasDescription.pagination.pages)
    (datum : target.AcceptedDatum (FolioData.ValidElement.originElement target.toAtlas.pages).val) :
    ((component owner target insertion range backward leftInverse source).preimage datum).map Subtype.val =
      (backward (FolioData.ValidElement.originElement target.toAtlas.pages).val datum.val).map CellData.mk := by
  simp only [component, DomanialInsertion.reindex, Equiv.coe_refl, Option.map_id, id_eq]
  have retained := constantComponentInsertion_preimage (X := target.toAtlas) owner
    (FolioData.ValidElement.originElement target.toAtlas.pages)
    (constantObject (FolioData.ValidElement.originElement target.toAtlas.pages)) (fun _ => rfl)
    (coalitionOriginForward target.toAtlas (valueInsertion target insertion range))
    (fun value => (coalitionOriginForward target.toAtlas (valueInsertion target insertion range) value).val.source.toOrigin)
    (acceptedBackward target backward) leftInverse source
    ((target.acceptedCarrierEquiv (FolioData.ValidElement.originElement target.toAtlas.pages)).symm datum)
  exact retained.trans (by simp only [acceptedBackward, Equiv.apply_symm_apply, constantObject])

theorem component_interpretation (source : owner.atlas.Element) :
    (component owner target insertion range backward leftInverse source.val).reindex
        ((owner.acceptedConstantEquiv source.val).symm.trans (owner.carrierEquiv source).symm)
        (target.acceptedCarrierEquiv (FolioData.ValidElement.originElement target.toAtlas.pages)).symm =
      (coalitionToDominionAction owner target.toAtlas (valueInsertion target insertion range)
        (acceptedBackward target backward) leftInverse).component source := by
  apply DomanialInsertion.ext
  · funext datum
    simp only [component, DomanialInsertion.reindex]
    rfl
  · funext datum
    simp only [component, DomanialInsertion.reindex, Equiv.coe_refl,
      Equiv.symm_symm, Option.map_id, id_eq]
    rfl

def componentPacket (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    DomanialComponentInverse owner.allocation.atlasDescription.pagination.pages
      target.atlasDescription.pagination.pages A target.atlasDescription.cellData :=
  componentInversePacket source (FolioData.ValidElement.originElement target.toAtlas.pages).val
    (target.acceptsDatum (FolioData.ValidElement.originElement target.toAtlas.pages).val)
    (fun datum => ((component owner target insertion range backward leftInverse source).preimage datum).map Subtype.val)

theorem componentPacket_retains (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    componentPacket owner target insertion range backward leftInverse source =
      originalComponentInverse owner backward
        (componentPacket owner target insertion range backward leftInverse source) := by
  apply congrArg (componentInversePacket source (FolioData.ValidElement.originElement target.toAtlas.pages).val
    (target.acceptsDatum (FolioData.ValidElement.originElement target.toAtlas.pages).val))
  funext datum
  exact (component_preimage owner target insertion range backward leftInverse source datum).trans
    (originalComponentInverse_preimage owner backward
      (componentPacket owner target insertion range backward leftInverse source) datum).symm

/-- The packet is observed through the actual hom's materialization and keeps
its original decoder, including every accepted off-image target datum. -/
theorem transversal_component_retains (source : owner.atlas.Element) :
    dominionComponentMap owner
        (transversal owner target.toAtlas (valueInsertion target insertion range)
          (acceptedBackward target backward) leftInverse) source =
      originalComponentInverse owner backward
        (dominionComponentMap owner
          (transversal owner target.toAtlas (valueInsertion target insertion range)
            (acceptedBackward target backward) leftInverse) source) := by
  apply (dominionComponentMapRetains owner
    (coalitionToDominionAction owner target.toAtlas (valueInsertion target insertion range)
      (acceptedBackward target backward) leftInverse) backward ?_
    (transversal owner target.toAtlas (valueInsertion target insertion range)
      (acceptedBackward target backward) leftInverse)
    (transversal_primitive owner target.toAtlas (valueInsertion target insertion range)
      (acceptedBackward target backward) leftInverse) source).property.2
  intro occurrence datum
  simp only [Atlas.Morphism.actionAcceptedImage, Atlas.Morphism.acceptedImage,
    Atlas.Morphism.acceptImage, Atlas.Morphism.ownedImage, DomanialInsertion.reindex,
    Option.map_map, Function.comp_def]
  change (((coalitionToDominionAction owner target.toAtlas (valueInsertion target insertion range)
      (acceptedBackward target backward) leftInverse).component occurrence.normalize.normalize).preimage
      ((target.acceptedCarrierEquiv
        (FolioData.ValidElement.originElement target.toAtlas.pages).normalize.normalize).symm datum)).map
        (owner.carrierEquiv occurrence.normalize.normalize) = _
  rw [coalitionToDominionAction_preimage]
  change (backward (FolioData.ValidElement.originElement target.toAtlas.pages).val datum.val).map CellData.mk =
    (backward (FolioData.ValidElement.originElement target.toAtlas.pages).normalize.normalize.val datum.val).map CellData.mk
  congr 2
  · exact (congrArg Subtype.val ((congrArg FolioData.ValidElement.normalize
      (componentOriginNormalized target.toAtlas _ rfl)).trans
        (componentOriginNormalized target.toAtlas _ rfl))).symm

/-- The native insertion keeps all raw target records, even when their source,
datum or cache fields cannot enter the categorical coalition carrier. -/
def construction : Atlas.StableTransversalConstruction owner.atlas target.toAtlas
    (Atlas.RawCoalitionData target) (Atlas.RawCoalitionData.ofElement target) where
  transversal := transversal owner target.toAtlas (valueInsertion target insertion range)
    (acceptedBackward target backward) leftInverse
  preserves := transversal_stable owner target.toAtlas (valueInsertion target insertion range)
    (acceptedBackward target backward) leftInverse
  insertion :=
    { map source := insertion.map (coalitionValue owner source.val)
      preimage := coalitionInsertionPreimage owner insertion
      leftInverse source := by
        unfold coalitionInsertionPreimage
        rw [insertion.leftInverse]
        exact congrArg some (dominionCoalitionElement_reconstruct owner source) }
  forward source := by
    rw [transversal_image]
    exact (valueInsertion_map target insertion range (coalitionValue owner source.val)).symm

theorem construction_raw_preimage (raw : Atlas.RawCoalitionData target) :
    ((construction owner target insertion range backward leftInverse).insertion.preimage raw).map
        (fun source => Atlas.RawCoalitionData.ofElement owner.allocation source.val) =
      (insertion.preimage raw).map
        (fun value => Atlas.RawCoalitionData.ofElement owner.allocation (dominionCoalitionElement owner value).val) := by
  change ((insertion.preimage raw).map (dominionCoalitionElement owner)).map _ = _
  rw [Option.map_map]
  rfl

/-- Restriction uses the same assembled arrow and the same raw inverse. -/
-- ALIGN: DOMINC-HOM-FROM-CONSTRUCTION.
def toTransversal : Atlas.StableTransversal owner.atlas target.toAtlas :=
  Atlas.StableTransversal.ofAction (construction owner target insertion range backward leftInverse).toAction

theorem toTransversal_underlying :
    (toTransversal owner target insertion range backward leftInverse).underlying =
      transversal owner target.toAtlas (valueInsertion target insertion range)
        (acceptedBackward target backward) leftInverse := rfl

theorem toTransversal_preimage (value : target.toAtlas.Coalition) :
    (toTransversal owner target insertion range backward leftInverse).coalitionCarrierInsertion.preimage value =
      (insertion.preimage (Atlas.RawCoalitionData.ofElement target value.val)).map
        (dominionCoalitionElement owner) := by
  exact Atlas.StableTransversal.coalitionCarrierInsertion_ofAction_preimage _ value

/-- The raw syntax retains this exact construction as its primitive. -/
def nativeSyntax : Atlas.NativeCoalitionSyntax.Syntax ⟨Unit, owner.allocation⟩ ⟨TargetOwner, target⟩ :=
  .primitive (construction owner target insertion range backward leftInverse)

theorem nativeSyntax_toStable :
    Atlas.NativeCoalitionSyntax.toStable (nativeSyntax owner target insertion range backward leftInverse) =
      toTransversal owner target insertion range backward leftInverse := rfl

theorem nativeSyntax_raw_preimage (raw : Atlas.RawCoalitionData target) :
    Atlas.NativeCoalitionSyntax.rawPreimage (nativeSyntax owner target insertion range backward leftInverse) raw =
      (insertion.preimage raw).map
        (fun value => Atlas.RawCoalitionData.ofElement owner.allocation (dominionCoalitionElement owner value).val) :=
  construction_raw_preimage owner target insertion range backward leftInverse raw

/-- Composing the actual Domanial primitive uses the originally supplied raw
callback on every intermediate result, including failure and off-image success. -/
theorem nativeSyntax_composed_preimage {Destination : Atlas.NativeCoalitionSyntax.Allocation}
    (after : Atlas.NativeCoalitionSyntax.Syntax ⟨TargetOwner, target⟩ Destination)
    (raw : Atlas.RawCoalitionData Destination.2) :
    Atlas.NativeCoalitionSyntax.rawPreimage
        (AtlasHom.composeAtlasHoms after (nativeSyntax owner target insertion range backward leftInverse)) raw =
      (Atlas.NativeCoalitionSyntax.rawPreimage after raw).bind (fun middle =>
        (insertion.preimage middle).map
          (fun value => Atlas.RawCoalitionData.ofElement owner.allocation (dominionCoalitionElement owner value).val)) := by
  rw [Atlas.NativeCoalitionSyntax.rawPreimage_comp]
  simp_rw [nativeSyntax_raw_preimage]

theorem toTransversal_image (value : A) :
    Atlas.RawCoalitionData.ofElement target
      (Atlas.mapCoalitionElement (toTransversal owner target insertion range backward leftInverse).underlying
        (dominionCoalitionElement owner value)).val = insertion.map value := by
  rw [toTransversal_underlying, transversal_image, dominionCoalitionElement_value]
  exact valueInsertion_map target insertion range value

theorem toTransversal_component (source : owner.atlas.Element) :
    dominionComponentMap owner (toTransversal owner target insertion range backward leftInverse).underlying source =
      originalComponentInverse owner backward
        (dominionComponentMap owner (toTransversal owner target insertion range backward leftInverse).underlying source) :=
  transversal_component_retains owner target insertion range backward leftInverse source

/-- Both public observations belong to the one assembled arrow. The native
construction remains the authority for unrestricted raw coalition lookup. -/
-- ALIGN: DOMINC-NATIVE-CONSTRUCTION-EVIDENCE.
def evidence :
    DomanialConstruction (Atlas.StableTransversal owner.atlas target.toAtlas) A
      (Atlas.RawCoalitionData target) owner.atlas.Element
      (DomanialComponentInverse owner.allocation.atlasDescription.pagination.pages
        target.atlasDescription.pagination.pages A target.atlasDescription.cellData)
      (fun arrow value image =>
        image = Atlas.RawCoalitionData.ofElement target
          (Atlas.mapCoalitionElement arrow.underlying (dominionCoalitionElement owner value)).val ∧
          image = insertion.map value)
      (fun arrow source packet => packet = dominionComponentMap owner arrow.underlying source ∧
        packet = originalComponentInverse owner backward packet) where
  constructionArrow := toTransversal owner target insertion range backward leftInverse
  constructionImageAt value := ⟨_, rfl, toTransversal_image owner target insertion range backward leftInverse value⟩
  constructionComponentAt source := ⟨_, rfl, toTransversal_component owner target insertion range backward leftInverse source⟩

/-- The assembled native arrow agrees with the production Lean constructor
after the explicit source-carrier interpretation. Raw decoder retention is
proved separately because semantic equality forgets off-image choices. -/
theorem toTransversal_interpretation (D : Dominion A) :
    (toTransversal owner target insertion range backward leftInverse).toSemantics.val.val =
      (sourceInterpretation owner D).toSemantics ≫
        (coaToDomInc D target.toAtlas (valueInsertion target insertion range)
          (acceptedBackward target backward (FolioData.ValidElement.originElement target.toAtlas.pages))
          (originBackwardLeftInverse target.toAtlas (valueInsertion target insertion range)
            (acceptedBackward target backward) leftInverse)).toSemantics.val.val := by
  change (orderedAction owner target.toAtlas (valueInsertion target insertion range)
    (acceptedBackward target backward) leftInverse).hom.finiteSemantics =
    (sourceInterpretation owner D).toSemantics ≫
      (coalitionHom D target.toAtlas (coalitionOriginForward target.toAtlas (valueInsertion target insertion range))
        (acceptedBackward target backward (FolioData.ValidElement.originElement target.toAtlas.pages)) _).finiteSemantics
  rw [Atlas.Hom.finiteSemantics_materialize, Atlas.Hom.finiteSemantics_materialize]
  exact action_interpretation owner target.toAtlas (valueInsertion target insertion range)
    (acceptedBackward target backward) leftInverse D
    (originBackwardLeftInverse target.toAtlas (valueInsertion target insertion range)
      (acceptedBackward target backward) leftInverse)

theorem toTransversal_semantics (D : Dominion A) :
    (toTransversal owner target insertion range backward leftInverse).toSemantics.val.val =
      (sourceInterpretation owner D).toSemantics ≫ interpretationHom D ≫
        (Datra.Semantics.coaToDomInc
          (coalitionInsertionToSemantics D target.toAtlas
            (valueInsertion target insertion range))).val.val := by
  rw [toTransversal_interpretation, coaToDomInc_interpretation]

end RawAssembly

section WitnessAssembly
variable {A TargetOwner : Type} (owner : DominionAtlas A) (target : AtlasAllocation TargetOwner)
  (witness : AtlasWitness)
  (sameOwner : atlasWitnessOwner witness = atlasOwner target.toAtlas)
  (insertion : DomanialInsertion A (Atlas.RawCoalitionData target))
  (sources : insertion.HasRange Atlas.RawCoalitionData.SourceInvariant)
  (checked : ∀ value, Atlas.RawCoalitionData.witnessValid witness sameOwner
    (insertion.map value) (sources value).carrier = true)
  (backward : ∀ occurrence : PageElement target.atlasDescription.pagination.pages,
    target.atlasDescription.cellData occurrence.cell → Option A)
  (leftInverse : ∀ (occurrence : target.toAtlas.Element)
    (same : occurrence = FolioData.ValidElement.originElement target.toAtlas.pages) value,
    backward occurrence.val
      (Atlas.RawCoalitionData.witnessDatum witness sameOwner (insertion.map value)
        (sources value).carrier occurrence
        (((insertion.map value).toElement (sources value).carrier).source.toOrigin ≫
          eqToHom same.symm)) = some value)

include leftInverse in
/-- Opening the owner retains the original datum in the public component
premise. The complete forward presentation is the same stored raw record. -/
theorem componentLeftInverseAtWitness :
    ∀ (occurrence : target.toAtlas.Element)
      (same : occurrence = FolioData.ValidElement.originElement target.toAtlas.pages) value,
    acceptedBackward target backward occurrence
      (Atlas.coalitionElementAt
        ((valueInsertion target insertion
          (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked)).map value).presentation.val
        occurrence
        (((valueInsertion target insertion
          (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked)).map value).presentation.val.source.toOrigin ≫
          eqToHom same.symm)) = some value := by
  intro occurrence same value
  have original := leftInverse occurrence same value
  rw [Atlas.RawCoalitionData.witnessDatumAt] at original
  have transported := congrArg (fun element : target.toAtlas.CoalitionElement =>
    acceptedBackward target backward occurrence
      (Atlas.coalitionElementAt element occurrence (element.source.toOrigin ≫ eqToHom same.symm)))
    (valueInsertion_presentation target insertion
      (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked) value)
  exact transported.trans original

/-- Opening the target supplies both premises for the native construction.
Keep its two observation functions together until the public projections. -/
-- ALIGN: DOMINC-INDEXED-CONSTRUCTION-EVIDENCE.
def evidenceAtWitness :=
  evidence owner target insertion
    (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked) backward
    (componentLeftInverseAtWitness target witness sameOwner insertion sources checked backward leftInverse)

/-- The public owner elimination supplies canonical forward range from the
abstract source invariant and the original witness predicate. Target restoration
retains the same native primitive and its unrestricted raw inverse interpreter. -/
def syntaxAtWitness :
    Atlas.NativeCoalitionSyntax.Syntax ⟨Unit, owner.allocation⟩ ⟨TargetOwner, target⟩ :=
  Atlas.StableCoalitionSyntax.restoreTarget witness
    (nativeSyntax owner target insertion
      (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked) backward
      (componentLeftInverseAtWitness target witness sameOwner insertion sources checked backward leftInverse))

theorem syntaxAtWitness_native :
    syntaxAtWitness owner target witness sameOwner insertion sources checked backward leftInverse =
      nativeSyntax owner target insertion
        (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked) backward
        (componentLeftInverseAtWitness target witness sameOwner insertion sources checked backward leftInverse) :=
  Atlas.StableCoalitionSyntax.restoreTarget_at witness _

/-- The interpreted public arrow is a view of that one retained native syntax. -/
def atWitness : Atlas.StableTransversal owner.atlas target.toAtlas :=
  Atlas.NativeCoalitionSyntax.toStable
    (syntaxAtWitness owner target witness sameOwner insertion sources checked backward leftInverse)

theorem atWitness_native :
    atWitness owner target witness sameOwner insertion sources checked backward leftInverse =
      toTransversal owner target insertion
        (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked) backward
        (componentLeftInverseAtWitness target witness sameOwner insertion sources checked backward leftInverse) := by
  rw [atWitness, syntaxAtWitness_native, nativeSyntax_toStable]

theorem atWitness_constructionArrow :
    atWitness owner target witness sameOwner insertion sources checked backward leftInverse =
      (evidenceAtWitness owner target witness sameOwner insertion sources checked backward leftInverse).constructionArrow :=
  atWitness_native owner target witness sameOwner insertion sources checked backward leftInverse

theorem syntaxAtWitness_raw_preimage (raw : Atlas.RawCoalitionData target) :
    Atlas.NativeCoalitionSyntax.rawPreimage
        (syntaxAtWitness owner target witness sameOwner insertion sources checked backward leftInverse) raw =
      (insertion.preimage raw).map (ownedCoalitionElement owner) := by
  rw [syntaxAtWitness_native, nativeSyntax_raw_preimage]
  rfl

-- ALIGN: DOMINC-INDEXED-CONSTRUCTION-IMAGE.
theorem atWitness_image (value : A) :
    Atlas.RawCoalitionData.ofElement target
      (Atlas.mapCoalitionElement
        (atWitness owner target witness sameOwner insertion sources checked backward leftInverse).underlying
        (dominionCoalitionElement owner value)).val = insertion.map value := by
  rw [atWitness_constructionArrow]
  have image := constructionImage_retains
    (evidenceAtWitness owner target witness sameOwner insertion sources checked backward leftInverse) value
  exact image.1.symm.trans image.2

theorem atWitness_component (source : owner.atlas.Element) :
    dominionComponentMap owner
        (atWitness owner target witness sameOwner insertion sources checked backward leftInverse).underlying source =
      originalComponentInverse owner backward
        (dominionComponentMap owner
          (atWitness owner target witness sameOwner insertion sources checked backward leftInverse).underlying source) := by
  rw [atWitness_constructionArrow]
  have packet := constructionComponent_retains
    (evidenceAtWitness owner target witness sameOwner insertion sources checked backward leftInverse) source
  exact packet.1.symm.trans (packet.2.trans (congrArg (originalComponentInverse owner backward) packet.1))

theorem atWitness_semantics (D : Dominion A) :
    (atWitness owner target witness sameOwner insertion sources checked backward leftInverse).toSemantics.val.val =
      (sourceInterpretation owner D).toSemantics ≫ interpretationHom D ≫
        (Datra.Semantics.coaToDomInc
          (coalitionInsertionToSemantics D target.toAtlas
            (valueInsertion target insertion
              (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked)))).val.val := by
  rw [atWitness_native]
  exact toTransversal_semantics owner target insertion
    (Atlas.RawCoalitionData.witnessRange witness sameOwner insertion sources checked) backward
    (componentLeftInverseAtWitness target witness sameOwner insertion sources checked backward leftInverse) D

end WitnessAssembly
end Datra.Executable.DomanialInclusion.Native
