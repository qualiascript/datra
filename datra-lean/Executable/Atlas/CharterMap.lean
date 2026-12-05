import Executable.Atlas.Charter

namespace Datra.Executable.Charter
open CategoryTheory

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

end Datra.Executable.Charter
