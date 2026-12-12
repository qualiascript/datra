import Executable.Atlas.Charter

namespace Datra.Executable.Charter
open CategoryTheory

-- ALIGN: CHARTER-COVERAGE-DEPENDENT-IMAGE.
def cachedImageCoverage (X : Atlas) (image : Atlas.TransversalImage (cachedAtlas X)) :
    {w : (cachedAtlas X).CoverageWitness // w.Valid ∧
      Atlas.transversalImageWitnessCovers (cachedAtlas X) image w = true} :=
  cachedCoverageWitness X image.1 image.2

theorem cachedImageCoverage_retains (X : Atlas) (image : Atlas.TransversalImage (cachedAtlas X)) :
    (cachedImageCoverage X image).val = (cachedCoverageWitness X image.1 image.2).val := rfl

-- ALIGN: CHARTER-COVERAGE-ORDERED-IMAGE.
def cachedOrderedImageCoverage {X Y : Atlas} (ordered : Atlas.OrderedTransposal X (cachedAtlas Y))
    (input : X.CertifiedCoveredElement) :
    {w : (cachedAtlas Y).CoverageWitness // w.Valid ∧
      Atlas.transversalImageWitnessCovers (cachedAtlas Y) (Atlas.transversalImage ordered input) w = true} :=
  cachedImageCoverage Y (Atlas.transversalImage ordered input)

theorem cachedOrderedImageCoverage_retains {X Y : Atlas}
    (ordered : Atlas.OrderedTransposal X (cachedAtlas Y)) (input : X.CertifiedCoveredElement) :
    (cachedOrderedImageCoverage ordered input).val =
      (cachedImageCoverage Y (Atlas.transversalImage ordered input)).val := rfl

/-- Equality of the complete owner preserves the canonical-cache decision. -/
-- ALIGN: CHARTER-OWNER-CACHED-DOMAIN.
theorem chartedOwnersAgree (X Y : Atlas) (sameOwner : X = Y)
    (source : X.Element) (target : Y.Element) (sameSource : HEq source target)
    (datum : CachedCellData X source.val.cell) (other : CachedCellData Y target.val.cell)
    (sameDatum : HEq datum other) :
    chartedDatumValid X source datum = chartedDatumValid Y target other := by
  subst Y
  cases eq_of_heq sameSource
  cases eq_of_heq sameDatum
  rfl

/-- Allocating the cached carrier respects equality of the complete owner. -/
-- ALIGN: CHARTER-OWNER-ALLOCATION.
theorem cachedAtlasOwnersAgree (X Y : Atlas) (sameOwner : atlasOwner X = atlasOwner Y) :
    atlasOwner (cachedAtlas X) = atlasOwner (cachedAtlas Y) := by
  have owners : X = Y := congrArg AtlasOwner.value sameOwner
  exact congrArg (fun owner => atlasOwner (cachedAtlas owner)) owners

/-- Recover the input witness from the cached code, retaining the original datum. -/
def cachedMapSource {X : Atlas} (source : X.Element) (datum : CertifiedCachedCellData X source) :
    X.CertifiedCoveredElement :=
  Atlas.coverTransversalImage X ⟨source, datum.val.value⟩
    (chartedCellCoverage source datum.val (CachedCellData.accepted datum.property))
    (chartedCellCoverage_spec source datum.val (CachedCellData.accepted datum.property))

/-- The selected covered output witnesses the complete normalized component image. -/
theorem cachedMapValueCoverage {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (arrow : Atlas.Transversal X Y)
    (images : ∀ source, Atlas.Morphism.image (.primitive action) source =
      arrow.underlying.underlying.hom.materialize.image source)
    (source : X.Element) (datum : CertifiedCachedCellData X source) :
    Y.coverageWitnessCovers (action.normalized.object source)
      ((action.normalized.component source).map datum.val.value)
      (arrow.mapCovered (cachedMapSource source datum)).val.witness = true := by
  have covers := arrow.mapCovered_nativeImageWitness (cachedMapSource source datum)
  have image := congrArg (fun image : Atlas.Morphism.Image X Y source =>
    (⟨image.1, image.2.map datum.val.value⟩ : Y.DataElement)) (images source)
  change (⟨action.normalized.object source,
    (action.normalized.component source).map datum.val.value⟩ : Y.DataElement) =
      Atlas.transversalImage arrow.underlying (cachedMapSource source datum) at image
  rw [← image] at covers
  exact covers

-- ALIGN: CHARTER-MAP-COVERED-VALUE.
def cachedMapValue {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (arrow : Atlas.Transversal X Y)
    (images : ∀ source, Atlas.Morphism.image (.primitive action) source =
      arrow.underlying.underlying.hom.materialize.image source)
    (source : X.Element) (datum : CertifiedCachedCellData X source) :
    CertifiedCachedCellData Y (action.normalized.object source) :=
  let mapped := arrow.mapCovered (cachedMapSource source datum)
  chartCellData (action.normalized.object source)
    ((action.normalized.component source).map datum.val.value)
    ⟨mapped.val.witness, mapped.property.1⟩
    (cachedMapValueCoverage action arrow images source datum)

theorem cachedMapValue_value {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (arrow : Atlas.Transversal X Y)
    (images : ∀ source, Atlas.Morphism.image (.primitive action) source =
      arrow.underlying.underlying.hom.materialize.image source)
    (source : X.Element) (datum : CertifiedCachedCellData X source) :
    (cachedMapValue action arrow images source datum).val.value =
      (action.normalized.component source).map datum.val.value := rfl

/-- Allocation changes only the evidence identifying the accepted carrier. -/
-- ALIGN: CHARTER-INSERTION-ALLOCATED-FORWARD.
def allocateCachedForward {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (CertifiedCachedCellData X source) (CertifiedCachedCellData Y target))
    (datum : IndexedCachedCellData X source.val.cell) : IndexedCachedCellData Y target.val.cell :=
  (indexedCachedCellEquiv Y target).symm (original.map (indexedCachedCellEquiv X source datum))

-- ALIGN: CHARTER-INSERTION-ALLOCATED-PREIMAGE.
def allocateCachedPreimage {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (CertifiedCachedCellData X source) (CertifiedCachedCellData Y target))
    (datum : IndexedCachedCellData Y target.val.cell) : Option (IndexedCachedCellData X source.val.cell) :=
  (original.preimage (indexedCachedCellEquiv Y target datum)).map (indexedCachedCellEquiv X source).symm

-- ALIGN: CHARTER-INSERTION-ALLOCATED-CONSTRUCTION.
def allocateCachedInsertion {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (CertifiedCachedCellData X source) (CertifiedCachedCellData Y target)) :
    DomanialInsertion (IndexedCachedCellData X source.val.cell) (IndexedCachedCellData Y target.val.cell) :=
  original.reindex (indexedCachedCellEquiv X source).symm (indexedCachedCellEquiv Y target).symm

theorem allocateCachedInsertion_functions {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (CertifiedCachedCellData X source) (CertifiedCachedCellData Y target)) :
    (allocateCachedInsertion original).map = allocateCachedForward original ∧
      (allocateCachedInsertion original).preimage = allocateCachedPreimage original := ⟨rfl, rfl⟩

theorem allocateCachedForward_value {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (CertifiedCachedCellData X source) (CertifiedCachedCellData Y target))
    (datum : IndexedCachedCellData X source.val.cell) :
    (allocateCachedForward original datum).val =
      (original.map (indexedCachedCellEquiv X source datum)).val := rfl

theorem allocateCachedPreimage_value {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (CertifiedCachedCellData X source) (CertifiedCachedCellData Y target))
    (datum : IndexedCachedCellData Y target.val.cell) :
    (allocateCachedPreimage original datum).map Subtype.val =
      (original.preimage (indexedCachedCellEquiv Y target datum)).map Subtype.val := by
  simp only [allocateCachedPreimage, Option.map_map]
  rfl

/-- The mapping component keeps the supplied canonical forward map and both
stages of the partial inverse while changing only the carrier evidence. -/
-- ALIGN: CHARTER-MAP-INDEXED-COMPONENT.
-- ALIGN: CHARTER-MAP-ALLOCATED-COMPONENT.
def cachedMapComponents {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    DomanialInsertion (IndexedCachedCellData X source.val.cell)
      (IndexedCachedCellData Y (action.object source).val.cell) :=
  let fromSource := indexedCachedCellEquiv X source
  let toTarget := indexedCachedCellEquiv Y (action.object source)
  let certified := cachedMapInsertion (action.component source)
    (fun datum => toTarget (forward source (fromSource.symm datum)))
    (fun datum => forwardValue source (fromSource.symm datum))
    (fun datum => (backward source datum).map fromSource)
    (by
      intro datum
      change (backward source (fromSource.symm datum).val.value).map fromSource = some datum
      rw [leftInverse source (fromSource.symm datum)]
      rfl)
  allocateCachedInsertion certified

theorem cachedMapComponents_functions {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    (cachedMapComponents action forward forwardValue backward leftInverse source).map = forward source ∧
      (cachedMapComponents action forward forwardValue backward leftInverse source).preimage =
        (fun datum => ((action.component source).preimage datum.val.value).bind (backward source)) := by
  constructor
  · rfl
  · funext datum
    simp [cachedMapComponents, cachedMapInsertion, allocateCachedInsertion, DomanialInsertion.reindex,
      Option.map_bind, Option.map_map, Function.comp_def, indexedCachedCellEquiv]

/-- Canonical cache uniqueness lifts the original action's naturality to the
whole stored datum/code pair, at its actual normalized endpoints. -/
-- ALIGN: CHARTER-MAP-CACHE-NATURALITY.
theorem cachedMapNaturality {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    {source target : X.Element} (arrow : source ⟶ target)
    (datum : IndexedCachedCellData X source.val.cell) :
    forward target.normalize (((cachedAtlas X).data.action.normalizedMap arrow).map datum) =
      ((cachedAtlas Y).data.action.normalizedMap (action.arrow arrow)).map
        (forward source.normalize datum) := by
  apply Subtype.ext
  apply CachedCellData.ext (source := (action.object target.normalize).normalize)
  · exact (indexedCachedCellEquiv Y ((action.object target.normalize).normalize)
      (forward target.normalize (((cachedAtlas X).data.action.normalizedMap arrow).map datum))).property
  · exact (indexedCachedCellEquiv Y ((action.object target.normalize).normalize)
      (((cachedAtlas Y).data.action.normalizedMap (action.arrow arrow)).map
        (forward source.normalize datum))).property
  · rw [forwardValue]
    change (action.component target.normalize).map
        ((X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow arrow)).map datum.val.value) =
      (Y.data.action.normalizedMap
        (FolioData.ValidElement.normalizeArrow (action.arrow arrow))).map
        (forward source.normalize datum).val.value
    rw [forwardValue, AtlasAction.normalizedMap_normalizeArrow,
      AtlasAction.normalizedMap_normalizeArrow]
    exact action.naturality arrow datum.val.value

/-- Reuse the original page action and the complete cached component insertion. -/
-- ALIGN: CHARTER-MAP-ALLOCATED-ACTION.
def cachedMapAction {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    PrimitiveAtlasMorphism (cachedAtlas X) (cachedAtlas Y) where
  object := action.object
  component := cachedMapComponents action forward forwardValue backward leftInverse
  arrow := action.arrow
  naturality := by
    intro source target arrow datum
    change forward target.normalize (((cachedAtlas X).data.action.normalizedMap arrow).map datum) =
      ((cachedAtlas Y).data.action.normalizedMap (action.arrow arrow)).map
        (forward source.normalize datum)
    exact cachedMapNaturality action forward forwardValue arrow datum

theorem cachedMapAction_retains {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedMapAction action forward forwardValue backward leftInverse).object = action.object ∧
      (cachedMapAction action forward forwardValue backward leftInverse).component =
        cachedMapComponents action forward forwardValue backward leftInverse := ⟨rfl, rfl⟩

theorem cachedMapAction_preimage {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) (datum : IndexedCachedCellData Y (action.object source).val.cell) :
    ((cachedMapAction action forward forwardValue backward leftInverse).component source).preimage datum =
      ((action.component source).preimage datum.val.value).bind (backward source) := by
  exact congrFun (cachedMapComponents_functions action forward forwardValue backward leftInverse source).2 datum

/-- The evaluated packet retains the complete insertion at the normalized source. -/
-- ALIGN: CHARTER-MAP-ACTION-IMAGE.
def cachedMapActionImage {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    PrimitiveAtlasMorphism.OwnedAtlasInsertion (cachedAtlas X) (cachedAtlas Y)
      source (action.normalized.object source) :=
  ⟨(cachedMapAction action forward forwardValue backward leftInverse).normalized.component source⟩

theorem cachedMapActionImage_exact {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    (⟨action.normalized.object source,
      (cachedMapActionImage action forward forwardValue backward leftInverse source).insertion⟩ :
        Atlas.Morphism.Image (cachedAtlas X) (cachedAtlas Y) source) =
      Atlas.Morphism.image (.primitive (cachedMapAction action forward forwardValue backward leftInverse)) source := rfl

-- ALIGN: CHARTER-MAP-ACTION-IMAGE-APPLY.
theorem cachedMapActionImage_apply {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) :
    (cachedMapActionImage action forward forwardValue backward leftInverse source).insertion.map datum =
        forward source.normalize datum ∧
      ((cachedMapActionImage action forward forwardValue backward leftInverse source).insertion.map datum).val.value =
        (action.normalized.component source).map datum.val.value := by
  constructor
  · rfl
  · exact forwardValue source.normalize datum

-- ALIGN: CHARTER-MAP-ACTION-IMAGE-PREIMAGE.
theorem cachedMapActionImage_preimage {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element)
    (datum : IndexedCachedCellData Y (action.normalized.object source).val.cell) :
    (cachedMapActionImage action forward forwardValue backward leftInverse source).insertion.preimage datum =
      ((action.normalized.component source).preimage datum.val.value).bind (backward source.normalize) :=
  cachedMapAction_preimage action forward forwardValue backward leftInverse source.normalize datum

/-- Reindex the complete partial inverse, preserving successes and failures. -/
def cachedBackwardFor {X Y : Atlas} (sameOwner : X = Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell)) :
    (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell) := sameOwner ▸ backward

-- ALIGN: CHARTER-MAP-BACKWARD-OWNER.
theorem cachedBackwardFor_lookup {X Y : Atlas} (sameOwner : X = Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (source : X.Element) (target : Y.Element) (sameSource : HEq source target)
    (datum : X.cellData source.val.cell) (other : Y.cellData target.val.cell)
    (sameDatum : HEq datum other) :
    HEq (cachedBackwardFor sameOwner backward target other) (backward source datum) := by
  subst Y
  cases eq_of_heq sameSource
  cases eq_of_heq sameDatum
  rfl

-- ALIGN: CHARTER-MAP-BACKWARD-LEFT-INVERSE.
theorem cachedBackwardFor_leftInverse {X Y : Atlas} (sameOwner : X = Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    ∀ source datum, cachedBackwardFor sameOwner backward source datum.val.value = some datum := by
  subst Y
  exact leftInverse

/-- The checked value constructor supplies the actual allocated forward map. -/
-- ALIGN: CHARTER-MAP-OWNED-FORWARD.
def cachedMorphismForward {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (arrow : Atlas.Transversal X Y)
    (images : ∀ source, Atlas.Morphism.image (.primitive action) source =
      arrow.underlying.underlying.hom.materialize.image source)
    (source : X.Element) (datum : IndexedCachedCellData X source.val.cell) :
    IndexedCachedCellData Y (action.normalized.object source).val.cell :=
  (indexedCachedCellEquiv Y (action.normalized.object source)).symm
    (cachedMapValue action arrow images source (indexedCachedCellEquiv X source datum))

theorem cachedMorphismForward_value {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (arrow : Atlas.Transversal X Y)
    (images : ∀ source, Atlas.Morphism.image (.primitive action) source =
      arrow.underlying.underlying.hom.materialize.image source)
    (source : X.Element) (datum : IndexedCachedCellData X source.val.cell) :
    (cachedMorphismForward action arrow images source datum).val.value =
      (action.normalized.component source).map datum.val.value := rfl

-- ALIGN: CHARTER-MAP-OWNED-ACTION.
def cachedMorphismAction {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (arrow : Atlas.Transversal X Y)
    (images : ∀ source, Atlas.Morphism.image (.primitive action) source =
      arrow.underlying.underlying.hom.materialize.image source)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    PrimitiveAtlasMorphism (cachedAtlas X) (cachedAtlas Y) :=
  cachedMapAction action.normalized (cachedMorphismForward action arrow images)
    (cachedMorphismForward_value action arrow images) backward leftInverse

theorem cachedMorphismAction_components {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (arrow : Atlas.Transversal X Y)
    (images : ∀ source, Atlas.Morphism.image (.primitive action) source =
      arrow.underlying.underlying.hom.materialize.image source)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    ((cachedMorphismAction action arrow images backward leftInverse).component source).map =
      cachedMorphismForward action arrow images source ∧
    ((cachedMorphismAction action arrow images backward leftInverse).component source).preimage =
      (fun datum => ((action.normalized.component source).preimage datum.val.value).bind (backward source)) :=
  cachedMapComponents_functions action.normalized (cachedMorphismForward action arrow images)
    (cachedMorphismForward_value action arrow images) backward leftInverse source

/-- Keep the action, both insertion callbacks and laws of the exact constructed value. -/
structure ChartedMorphism (X Y : Atlas) where
  native : Atlas.Morphism X Y
  backward : (source : X.Element) → X.cellData source.val.cell →
    Option (IndexedCachedCellData X source.val.cell)
  action : PrimitiveAtlasMorphism X Y
  forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
    IndexedCachedCellData Y (action.object source).val.cell
  forwardValue : ∀ source datum,
    (forward source datum).val.value = (action.component source).map datum.val.value
  actionBackward : (source : X.Element) → X.cellData source.val.cell →
    Option (IndexedCachedCellData X source.val.cell)
  leftInverse : ∀ source datum, actionBackward source datum.val.value = some datum
  backwardAgrees : ∀ source datum, actionBackward source datum = backward source datum
  value : Atlas.Morphism (cachedAtlas X) (cachedAtlas Y)
  value_eq : value = .primitive (cachedMapAction action forward forwardValue actionBackward leftInverse)
  objects : ∀ source, value.mapObject source = native.mapObject source
  images : ∀ source, (Atlas.Morphism.image (.primitive action) source) = native.image source

/-- Materialize the transversal itself and retain the exact construction evidence. -/
-- ALIGN: CHARTER-MAP-CONSTRUCTION.
def cachedMorphismConstruction {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    ChartedMorphism X Y where
  native := arrow.underlying.underlying.hom.materialize
  backward := backward
  action := arrow.underlying.underlying.hom.materialize.action.normalized
  forward := cachedMorphismForward arrow.underlying.underlying.hom.materialize.action arrow
    arrow.underlying.underlying.hom.materialize.action_image
  forwardValue := cachedMorphismForward_value arrow.underlying.underlying.hom.materialize.action arrow
    arrow.underlying.underlying.hom.materialize.action_image
  actionBackward := backward
  leftInverse := leftInverse
  backwardAgrees := fun _ _ => rfl
  value :=
    let native := arrow.underlying.underlying.hom.materialize
    .primitive (cachedMorphismAction native.action arrow native.action_image backward leftInverse)
  value_eq := rfl
  objects := by
    intro source
    let native := arrow.underlying.underlying.hom.materialize
    change (Atlas.Morphism.image (.primitive native.action.normalized) source).1 = _
    exact (congrArg Sigma.fst (Atlas.Morphism.normalized_action_image native.action source)).trans
      (native.action_object source)
  images := by
    intro source
    exact (Atlas.Morphism.normalized_action_image _ source).trans
      (arrow.underlying.underlying.hom.materialize.action_image source)

/-- The complete insertion is observed through the retained construction. -/
def ChartedMorphism.image {X Y : Atlas} (construction : ChartedMorphism X Y) (source : X.Element) :
    PrimitiveAtlasMorphism.OwnedAtlasInsertion (cachedAtlas X) (cachedAtlas Y)
      source (construction.action.normalized.object source) :=
  cachedMapActionImage construction.action construction.forward construction.forwardValue
    construction.actionBackward construction.leftInverse source

theorem ChartedMorphism.image_exact {X Y : Atlas} (construction : ChartedMorphism X Y)
    (source : X.Element) :
    (⟨construction.action.normalized.object source, (construction.image source).insertion⟩ :
      Atlas.Morphism.Image (cachedAtlas X) (cachedAtlas Y) source) = construction.value.image source := by
  rw [construction.value_eq]
  exact cachedMapActionImage_exact construction.action construction.forward construction.forwardValue
    construction.actionBackward construction.leftInverse source

theorem ChartedMorphism.image_preimage {X Y : Atlas} (construction : ChartedMorphism X Y)
    (source : X.Element)
    (datum : IndexedCachedCellData Y (construction.action.normalized.object source).val.cell) :
    (construction.image source).insertion.preimage datum =
      ((construction.action.normalized.component source).preimage datum.val.value).bind
        (construction.backward source.normalize) := by
  rw [image, cachedMapActionImage_preimage]
  congr 1
  funext value
  exact construction.backwardAgrees source.normalize value

-- ALIGN: CHARTER-MAP-OWNED-MORPHISM.
def cachedMorphism {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Morphism (cachedAtlas X) (cachedAtlas Y) :=
  (cachedMorphismConstruction arrow backward leftInverse).value

theorem cachedMorphism_owners {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedMorphism arrow backward leftInverse).sourceOwner = atlasOwner (cachedAtlas X) ∧
      (cachedMorphism arrow backward leftInverse).targetOwner = atlasOwner (cachedAtlas Y) ∧
      (cachedMorphism arrow backward leftInverse).ownersCompatible ∧
      (cachedMorphism arrow backward leftInverse).isIdentity = false := ⟨rfl, rfl, trivial, rfl⟩

-- ALIGN: CHARTER-MAP-OBJECTS.
theorem cachedMorphism_object {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    (cachedMorphism arrow backward leftInverse).mapObject source =
      arrow.underlying.underlying.hom.materialize.mapObject source :=
  (cachedMorphismConstruction arrow backward leftInverse).objects source

/-- Open the retained action and the complete image of the exact public morphism. -/
-- ALIGN: CHARTER-MAP-IMAGE-ELIMINATION.
def withCachedMorphismImage {X Y : Atlas} {Result : Type} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element)
    (use : (action : PrimitiveAtlasMorphism X Y) →
      (forward : (occurrence : X.Element) → IndexedCachedCellData X occurrence.val.cell →
        IndexedCachedCellData Y (action.object occurrence).val.cell) →
      (forwardValue : ∀ occurrence datum,
        (forward occurrence datum).val.value = (action.component occurrence).map datum.val.value) →
      (inverse : (occurrence : X.Element) → X.cellData occurrence.val.cell →
        Option (IndexedCachedCellData X occurrence.val.cell)) →
      (inverseLaw : ∀ occurrence datum, inverse occurrence datum.val.value = some datum) →
      (∀ occurrence datum, inverse occurrence datum = backward occurrence datum) →
      (∀ occurrence, Atlas.Morphism.image (.primitive action) occurrence =
        arrow.underlying.underlying.hom.materialize.image occurrence) →
      (packet : PrimitiveAtlasMorphism.OwnedAtlasInsertion (cachedAtlas X) (cachedAtlas Y)
        source (action.normalized.object source)) →
      packet = cachedMapActionImage action forward forwardValue inverse inverseLaw source →
      (⟨action.normalized.object source, packet.insertion⟩ :
        Atlas.Morphism.Image (cachedAtlas X) (cachedAtlas Y) source) =
        (cachedMorphism arrow backward leftInverse).image source → Result) : Result :=
  let construction := cachedMorphismConstruction arrow backward leftInverse
  use construction.action construction.forward construction.forwardValue
    construction.actionBackward construction.leftInverse construction.backwardAgrees
    construction.images (construction.image source) rfl (construction.image_exact source)

/-- Forgetting the certified cache retains the exact native dependent datum. -/
theorem cachedMorphism_mapData {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : (cachedAtlas X).DataElement) :
    forgetCachedData ((cachedMorphism arrow backward leftInverse).mapData source) =
      arrow.underlying.underlying.hom.mapData (forgetCachedData source) := by
  let native := arrow.underlying.underlying.hom.materialize
  change (⟨native.action.normalized.normalized.object source.1,
    (cachedMorphismForward native.action arrow native.action_image source.1.normalize source.2).val.value⟩ :
      Y.DataElement) = _
  rw [cachedMorphismForward_value]
  exact congrArg (fun image : Atlas.Morphism.Image X Y source.1 =>
    (⟨image.1, image.2.map source.2.val.value⟩ : Y.DataElement))
      ((Atlas.Morphism.normalized_action_image native.action source.1).trans
        (native.action_image source.1))

theorem cachedMorphism_page {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.toSemantics.El) :
    (cachedMorphism arrow backward leftInverse).finiteSemantics.Pa.obj source =
      arrow.underlying.underlying.hom.finiteSemantics.Pa.obj source := by
  have charted := Atlas.TransposalElement.mapHom_interpretation
    (.primitive (cachedMorphism arrow backward leftInverse))
    (Atlas.TransposalElement.fromSemantics (cachedAtlas X) source)
  have original := Atlas.TransposalElement.mapHom_interpretation arrow.underlying.underlying.hom
    (Atlas.TransposalElement.fromSemantics X source)
  simp only [Atlas.TransposalElement.toSemantics_fromSemantics] at charted original
  rw [Atlas.Hom.finiteSemantics_materialize] at charted
  simp only [Atlas.Hom.materialize, AtlasHom.materialize] at charted
  rw [← charted, ← original]
  exact congrArg (fun occurrence : Y.Element =>
    Y.pages.toSemantics.collapseElements.obj
      ((FolioData.ValidElement.elementsEquivalence Y.pages).functor.obj occurrence))
    (cachedMorphism_object arrow backward leftInverse
      (Atlas.TransposalElement.fromSemantics X source).val)

/-- The actual cached morphism realizes the written Charter arrow under the
proved source and target carrier interpretations. -/
theorem cachedMorphism_interpretation {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedMorphism arrow backward leftInverse).finiteSemantics =
      (cachedInterpretationIso X).hom ≫ Datra.Semantics.chartMap arrow.toSemantics ≫
        (cachedInterpretationIso Y).inv := by
  apply Atlas.semanticHom_ext
  · exact CategoryTheory.Functor.ext (cachedMorphism_page arrow backward leftInverse)
  · intro source
    apply Atlas.fromSemanticData_injective (cachedAtlas Y)
    apply forgetCachedData_injective Y
    rw [Atlas.Morphism.mapData_interpretation, cachedMorphism_mapData]
    change arrow.underlying.underlying.hom.mapData
        (Atlas.fromSemanticData X ⟨source.1, source.2.val.value⟩) =
      Atlas.fromSemanticData Y
        (Atlas.mapSemanticData arrow.underlying.underlying.hom.finiteSemantics ⟨source.1, source.2.val.value⟩)
    exact (arrow.underlying.underlying.hom.mapData_interpretation _).symm

/-- The symbolic Hom wraps precisely the checked cached morphism. -/
-- ALIGN: CHARTER-MAP-HOM-CONSTRUCTION.
def cachedHom {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Hom (cachedAtlas X) (cachedAtlas Y) :=
  Atlas.Hom.indexedPrimitive (atlasWitness (cachedAtlas X)) (cachedMorphism arrow backward leftInverse)

theorem cachedHom_owners {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedHom arrow backward leftInverse).symbolicCompatible ∧
    (cachedHom arrow backward leftInverse).primitiveMorphism = some (cachedMorphism arrow backward leftInverse) ∧
    (cachedHom arrow backward leftInverse).symbolicSourceOwner = some (atlasOwner (cachedAtlas X)) ∧
    (cachedHom arrow backward leftInverse).symbolicTargetOwner = some (atlasOwner (cachedAtlas Y)) :=
  ⟨trivial, rfl, rfl, rfl⟩

-- ALIGN: CHARTER-MAP-HOM-MATERIALIZATION.
theorem cachedHom_materialize {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedHom arrow backward leftInverse).materialize = cachedMorphism arrow backward leftInverse := rfl

-- ALIGN: CHARTER-MAP-HOM-OBJECTS.
theorem cachedHom_object {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    (cachedHom arrow backward leftInverse).mapObject source =
      arrow.underlying.underlying.hom.materialize.mapObject source :=
  cachedMorphism_object arrow backward leftInverse source

-- ALIGN: CHARTER-MAP-HOM-DATA.
theorem cachedHom_image {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    (cachedHom arrow backward leftInverse).materialize.image source =
      (cachedMorphism arrow backward leftInverse).image source := rfl

theorem cachedHom_interpretation {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedHom arrow backward leftInverse).finiteSemantics =
      (cachedInterpretationIso X).hom ≫ Datra.Semantics.chartMap arrow.toSemantics ≫
        (cachedInterpretationIso Y).inv := by
  rw [Atlas.Hom.finiteSemantics_materialize, cachedHom_materialize]
  exact cachedMorphism_interpretation arrow backward leftInverse

/-- Equality is retained at the complete normalized owning-element type. -/
theorem cachedHom_transposalObject {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : (cachedAtlas X).TransposalElement) :
    Atlas.TransposalElement.mapHom (cachedHom arrow backward leftInverse) source =
      arrow.underlying.underlying.mapObject source := by
  apply Subtype.ext
  change (cachedHom arrow backward leftInverse).materialize.mapObject source.val =
    (arrow.underlying.underlying.objectInsertion.map source).val
  rw [arrow.underlying.underlying.object_eq]
  exact cachedHom_object arrow backward leftInverse source.val

/-- The exact charted Hom and the relabeled native map retain the same complete
owning occurrence, including its dependent cell. -/
-- ALIGN: CHARTER-MAP-HOM-OBJECT-RELABEL.
theorem cachedHom_objectRelabel {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : (cachedAtlas X).TransposalElement) :
    Atlas.TransposalElementData.ofElement
        (Atlas.Transposal.indexedHomObject (cachedHom arrow backward leftInverse) source) =
      Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.TransposalElementData.ofElement
          (Atlas.Transposal.indexedObject arrow.underlying.underlying source)) := by
  apply Atlas.TransposalElementData.source_injective
  rw [(Atlas.TransposalElementData.relabel_valid (X := Y) (Y := cachedAtlas Y) rfl _
    (Atlas.TransposalElementData.ofElement_valid _)).2]
  change ((cachedHom arrow backward leftInverse).materialize.mapObject source.val).val =
    (arrow.underlying.underlying.objectInsertion.map source).val.val
  rw [arrow.underlying.underlying.object_eq]
  exact congrArg Subtype.val (cachedHom_object arrow backward leftInverse source.val)

-- ALIGN: CHARTER-MAP-HOM-OBJECT-ORDER.
theorem cachedHom_preservesOrder {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (left right : (cachedAtlas X).TransposalElement)
    (ordered : Atlas.TransposalElement.lt left right = true) :
    Atlas.TransposalElement.lt
      (Atlas.TransposalElement.mapHom (cachedHom arrow backward leftInverse) left)
      (Atlas.TransposalElement.mapHom (cachedHom arrow backward leftInverse) right) = true := by
  rw [cachedHom_transposalObject, cachedHom_transposalObject]
  exact arrow.underlying.preservesOrder left right ordered

/-- Relabel the raw target, retain the original lookup, and relabel each result. -/
-- ALIGN: CHARTER-MAP-OBJECT-PREIMAGE.
def cachedObjectPreimage {X Y : Atlas} (arrow : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (target : Atlas.TransposalElementData (cachedAtlas Y)) :
    Option (Atlas.TransposalElementData (cachedAtlas X)) :=
  (Atlas.OwnedTransposalSyntax.preimage arrow
    (Atlas.TransposalElementData.relabel (X := cachedAtlas Y) (Y := Y) rfl target)).map
      (Atlas.TransposalElementData.relabel (X := X) (Y := cachedAtlas X) rfl)

theorem cachedObjectPreimage_valid {X Y : Atlas} (arrow : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (target : Atlas.TransposalElementData (cachedAtlas Y))
    (source : Atlas.TransposalElementData (cachedAtlas X))
    (valid : Atlas.TransposalElementData.valid (cachedAtlas Y) target)
    (found : cachedObjectPreimage arrow target = some source) :
    Atlas.TransposalElementData.valid (cachedAtlas X) source := by
  have originalValid := (Atlas.TransposalElementData.relabel_valid
    (X := cachedAtlas Y) (Y := Y) rfl target valid).1
  cases rawFound : Atlas.OwnedTransposalSyntax.preimage arrow
      (Atlas.TransposalElementData.relabel (X := cachedAtlas Y) (Y := Y) rfl target) with
  | none => simp [cachedObjectPreimage, rawFound] at found
  | some original =>
      have originalSourceValid := Atlas.OwnedTransposalSyntax.preimage_valid arrow _ original originalValid rawFound
      have same : Atlas.TransposalElementData.relabel (X := X) (Y := cachedAtlas X) rfl original = source :=
        Option.some.inj (by simpa [cachedObjectPreimage, rawFound] using found)
      rw [← same]
      exact (Atlas.TransposalElementData.relabel_valid rfl original originalSourceValid).1

-- ALIGN: CHARTER-MAP-OBJECT-PREIMAGE-NOTHING.
theorem cachedObjectPreimage_none {X Y : Atlas} (arrow : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (target : Atlas.TransposalElementData (cachedAtlas Y))
    (missing : Atlas.OwnedTransposalSyntax.preimage arrow
      (Atlas.TransposalElementData.relabel (X := cachedAtlas Y) (Y := Y) rfl target) = none) :
    cachedObjectPreimage arrow target = none := by
  simp [cachedObjectPreimage, missing]

-- ALIGN: CHARTER-MAP-OBJECT-PREIMAGE-JUST.
theorem cachedObjectPreimage_some {X Y : Atlas} (arrow : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (target : Atlas.TransposalElementData (cachedAtlas Y)) (source : Atlas.TransposalElementData X)
    (found : Atlas.OwnedTransposalSyntax.preimage arrow
      (Atlas.TransposalElementData.relabel (X := cachedAtlas Y) (Y := Y) rfl target) = some source) :
    cachedObjectPreimage arrow target =
      some (Atlas.TransposalElementData.relabel (X := X) (Y := cachedAtlas X) rfl source) := by
  simp [cachedObjectPreimage, found]

-- ALIGN: CHARTER-MAP-OBJECT-LEFT-INVERSE.
theorem cachedObjectLeftInverse {X Y : Atlas} (arrow : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (owning : Atlas.OwnedTransposalElement (cachedAtlas X)) :
    let source := owning.raw
    cachedObjectPreimage arrow
      (Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject arrow
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) = some source := by
  dsimp only
  let source := owning.raw
  have valid := owning.raw_valid
  let originalOwned := Atlas.OwnedTransposalElement.relabel (X := cachedAtlas X) (Y := X) rfl owning
  let original := Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source
  have originalValid := (Atlas.TransposalElementData.relabel_valid
    (X := cachedAtlas X) (Y := X) rfl source valid).1
  have targetValid := Atlas.OwnedTransposalSyntax.map_valid arrow original originalValid
  have targetRoundTrip := Atlas.TransposalElementData.relabel_roundTrip
    (X := Y) (Y := cachedAtlas Y) rfl (Atlas.OwnedTransposalSyntax.mapObject arrow original) targetValid
  have found : Atlas.OwnedTransposalSyntax.preimage arrow
      (Atlas.TransposalElementData.relabel (X := cachedAtlas Y) (Y := Y) rfl
        (Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
          (Atlas.OwnedTransposalSyntax.mapObject arrow original))) = some original := by
    rw [targetRoundTrip]
    simpa only [originalOwned, Atlas.OwnedTransposalElement.relabel_raw] using
      Atlas.OwnedTransposalSyntax.leftInverse arrow originalOwned
  rw [cachedObjectPreimage_some arrow _ original found]
  exact congrArg some (Atlas.TransposalElementData.relabel_roundTrip
    (X := cachedAtlas X) (Y := X) rfl source valid)

/-- Transfer the raw inverse to the actual constructed Hom once the retained
native syntax has been identified with the supplied transversal. -/
-- ALIGN: CHARTER-MAP-HOM-OBJECT-LEFT-INVERSE.
theorem cachedHom_objectLeftInverse {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : (cachedAtlas X).TransposalElement) :
    cachedObjectPreimage native (Atlas.TransposalElementData.ofElement
      (Atlas.Transposal.indexedHomObject (cachedHom arrow backward leftInverse) source)) =
        some (Atlas.TransposalElementData.ofElement source) := by
  rw [cachedHom_objectRelabel arrow backward leftInverse source]
  change cachedObjectPreimage native
    (Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
      (Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))) = _
  rw [← nativeAgrees source]
  have original : Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl
      (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (X := X) source := by
    apply Atlas.TransposalElementData.source_injective
    exact (Atlas.TransposalElementData.relabel_valid rfl _
      (Atlas.TransposalElementData.ofElement_valid source)).2
  simpa only [Atlas.OwnedTransposalElement.ofElement_raw, original] using cachedObjectLeftInverse native
    (Atlas.OwnedTransposalElement.ofElement source)

/-- The actual raw Hom evaluator is retained, including outside the owning
domain. Its checked relabel equation is used only on owning inputs. -/
def cachedObjectAction {X Y : Atlas} (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (forward : Atlas.TransposalElementData (cachedAtlas X) → Atlas.TransposalElementData (cachedAtlas Y))
    (forwardMatches : ∀ source, Atlas.TransposalElementData.valid (cachedAtlas X) source →
      forward source = Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject native
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) :
    Atlas.TransposalAction (cachedAtlas X) (cachedAtlas Y) where
  map := forward
  preimage := cachedObjectPreimage native
  map_valid source valid := by
    rw [forwardMatches source valid]
    exact (Atlas.TransposalElementData.relabel_valid rfl _
      (Atlas.OwnedTransposalSyntax.map_valid native _
        (Atlas.TransposalElementData.relabel_valid rfl source valid).1)).1
  preimage_valid := cachedObjectPreimage_valid native
  mapOwned source := Atlas.OwnedTransposalElement.relabel (X := Y) (Y := cachedAtlas Y) rfl
    (Atlas.OwnedTransposalSyntax.mapOwned native (Atlas.OwnedTransposalElement.relabel (X := cachedAtlas X) (Y := X) rfl source))
  preimageOwned target :=
    (Atlas.OwnedTransposalSyntax.preimageOwned native (Atlas.OwnedTransposalElement.relabel (X := cachedAtlas Y) (Y := Y) rfl target)).map
      (Atlas.OwnedTransposalElement.relabel (X := X) (Y := cachedAtlas X) rfl)
  mapOwned_raw source := by
    rw [Atlas.OwnedTransposalElement.relabel_raw, Atlas.OwnedTransposalSyntax.mapOwned_raw,
      Atlas.OwnedTransposalElement.relabel_raw, forwardMatches source.raw source.raw_valid]
  preimageOwned_raw target := by
    simpa only [Option.map_map, Function.comp_def, Atlas.OwnedTransposalElement.relabel_raw,
      cachedObjectPreimage] using
      congrArg (Option.map (Atlas.TransposalElementData.relabel (X := X) (Y := cachedAtlas X) rfl))
        (Atlas.OwnedTransposalSyntax.preimageOwned_raw native
          (Atlas.OwnedTransposalElement.relabel (X := cachedAtlas Y) (Y := Y) rfl target))
  leftInverse source := by
    rw [forwardMatches source.raw source.raw_valid]
    exact cachedObjectLeftInverse native source

theorem cachedObjectAction_order {X Y : Atlas} (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder : ∀ left right, Atlas.TransposalElementData.valid X left →
      Atlas.TransposalElementData.valid X right →
      PageElement.elementLT left.source right.source = true →
      PageElement.elementLT (Atlas.OwnedTransposalSyntax.mapObject native left).source
        (Atlas.OwnedTransposalSyntax.mapObject native right).source = true)
    (forward : Atlas.TransposalElementData (cachedAtlas X) → Atlas.TransposalElementData (cachedAtlas Y))
    (forwardMatches : ∀ source, Atlas.TransposalElementData.valid (cachedAtlas X) source →
      forward source = Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject native
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) :
    (cachedObjectAction native forward forwardMatches).PreservesOrder := by
  intro left right leftValid rightValid ordered
  let originalLeft := Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl left
  let originalRight := Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl right
  have leftRelabel := Atlas.TransposalElementData.relabel_valid
    (X := cachedAtlas X) (Y := X) rfl left leftValid
  have rightRelabel := Atlas.TransposalElementData.relabel_valid
    (X := cachedAtlas X) (Y := X) rfl right rightValid
  have inputOrder : PageElement.elementLT originalLeft.source originalRight.source = true := by
    simpa only [originalLeft, originalRight, leftRelabel.2, rightRelabel.2] using ordered
  have outputOrder := nativeOrder originalLeft originalRight leftRelabel.1 rightRelabel.1 inputOrder
  have mappedLeft := Atlas.TransposalElementData.relabel_valid (X := Y) (Y := cachedAtlas Y) rfl
    (Atlas.OwnedTransposalSyntax.mapObject native originalLeft)
    (Atlas.OwnedTransposalSyntax.map_valid native originalLeft leftRelabel.1)
  have mappedRight := Atlas.TransposalElementData.relabel_valid (X := Y) (Y := cachedAtlas Y) rfl
    (Atlas.OwnedTransposalSyntax.mapObject native originalRight)
    (Atlas.OwnedTransposalSyntax.map_valid native originalRight rightRelabel.1)
  change PageElement.elementLT (forward left).source (forward right).source = true
  rw [forwardMatches left leftValid, forwardMatches right rightValid]
  change PageElement.elementLT
    (Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
      (Atlas.OwnedTransposalSyntax.mapObject native originalLeft)).source
    (Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
      (Atlas.OwnedTransposalSyntax.mapObject native originalRight)).source = true
  rw [mappedLeft.2, mappedRight.2]
  exact outputOrder

theorem cachedObjectAction_agrees {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (forward : Atlas.TransposalElementData (cachedAtlas X) → Atlas.TransposalElementData (cachedAtlas Y))
    (forwardMatches : ∀ source, Atlas.TransposalElementData.valid (cachedAtlas X) source →
      forward source = Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject native
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) :
    (cachedObjectAction native forward forwardMatches).Agrees (cachedHom arrow backward leftInverse) := by
  intro source
  change forward (Atlas.TransposalElementData.ofElement source) = _
  rw [forwardMatches _ (Atlas.TransposalElementData.ofElement_valid source)]
  have original : Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl
      (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (X := X) source := by
    apply Atlas.TransposalElementData.source_injective
    exact (Atlas.TransposalElementData.relabel_valid rfl _
      (Atlas.TransposalElementData.ofElement_valid source)).2
  rw [original, nativeAgrees source]
  exact (cachedHom_objectRelabel arrow backward leftInverse source).symm

-- ALIGN: CHARTER-MAP-ORDERED-CONSTRUCTION.
def cachedOrderedConstruction {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder : ∀ left right, Atlas.TransposalElementData.valid X left →
      Atlas.TransposalElementData.valid X right →
      PageElement.elementLT left.source right.source = true →
      PageElement.elementLT (Atlas.OwnedTransposalSyntax.mapObject native left).source
        (Atlas.OwnedTransposalSyntax.mapObject native right).source = true)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (forward : Atlas.TransposalElementData (cachedAtlas X) → Atlas.TransposalElementData (cachedAtlas Y))
    (forwardMatches : ∀ source, Atlas.TransposalElementData.valid (cachedAtlas X) source →
      forward source = Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject native
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) :=
  Atlas.TransposalAction.indexedOrderedConstruction (cachedHom arrow backward leftInverse)
    (cachedObjectAction native forward forwardMatches) (cachedObjectAction_order native nativeOrder forward forwardMatches)

theorem cachedOrderedConstruction_retains {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y) (nativeOrder) (backward) (leftInverse)
    (forward) (forwardMatches) :
    (cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches).1 =
        cachedHom arrow backward leftInverse ∧
      (cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches).2.val.map = forward ∧
      (cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches).2.val.preimage =
        cachedObjectPreimage native :=
  Atlas.TransposalAction.indexedOrderedConstruction_retains _ _ _

theorem cachedOrderedConstruction_interpretation {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    Datra.Semantics.IsOrderedTransposal
      (cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches).1.finiteSemantics :=
  Atlas.TransposalAction.indexedOrderedConstruction_interpretation _ _
    (cachedObjectAction_agrees arrow native nativeAgrees backward leftInverse forward forwardMatches)
    (cachedObjectAction_order native nativeOrder forward forwardMatches)

/-- The interpreted chart map retains the native inverse on every genuine
target, including genuine targets outside the forward image. -/
theorem cachedOrderedConstruction_preimage {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches)
    (target : (cachedAtlas Y).TransposalElement) :
    let built := cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches
    let ordered := built.2.val.toOrderedTransposal built.1
      (cachedObjectAction_agrees arrow native nativeAgrees backward leftInverse forward forwardMatches)
      built.2.property
    (ordered.underlying.preimage target).map Atlas.TransposalElementData.ofElement =
      cachedObjectPreimage native (Atlas.TransposalElementData.ofElement target) := by
  let built := cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches
  exact (built.2.val.toOrderedTransposal_preimage_raw built.1
    (cachedObjectAction_agrees arrow native nativeAgrees backward leftInverse forward forwardMatches)
    built.2.property target).trans
    (Atlas.TransposalAction.indexedPreimage_retains _ _)

theorem cachedOrderedConstruction_hom_interpretation {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y) (nativeOrder) (backward) (leftInverse)
    (forward) (forwardMatches) :
    (cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches).1.finiteSemantics =
      (cachedInterpretationIso X).hom ≫ Datra.Semantics.chartMap arrow.toSemantics ≫
        (cachedInterpretationIso Y).inv :=
  cachedHom_interpretation arrow backward leftInverse

end Datra.Executable.Charter
