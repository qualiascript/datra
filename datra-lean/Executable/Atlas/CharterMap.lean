import Executable.Atlas.Charter

namespace Datra.Executable.Charter
open CategoryTheory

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

/-- Keep the executable morphism with observations about that exact value. -/
structure ChartedMorphism (X Y : Atlas) where
  native : Atlas.Morphism X Y
  value : Atlas.Morphism (cachedAtlas X) (cachedAtlas Y)
  objects : ∀ source, value.mapObject source = native.mapObject source

/-- Materialize the transversal itself and retain its constructed observation. -/
-- ALIGN: CHARTER-MAP-CONSTRUCTION.
def cachedMorphismConstruction {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    ChartedMorphism X Y where
  native := arrow.underlying.underlying.hom.materialize
  value :=
    let native := arrow.underlying.underlying.hom.materialize
    .primitive (cachedMorphismAction native.action arrow native.action_image backward leftInverse)
  objects := by
    intro source
    let native := arrow.underlying.underlying.hom.materialize
    change (Atlas.Morphism.image (.primitive native.action.normalized) source).1 = _
    exact (congrArg Sigma.fst (Atlas.Morphism.normalized_action_image native.action source)).trans
      (native.action_object source)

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

end Datra.Executable.Charter
