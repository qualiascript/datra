import Executable.Atlas.CharterCounitObservation
import Executable.Atlas.CharterImage
import Executable.Atlas.TransversalHom

namespace Datra.Executable.Charter

/-- Lowering retains exactly the counit/input Hom composite. -/
theorem cachedLower_hom {X Y : Atlas}
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y)) :
    (cachedLower backward leftInverse arrow).underlying.underlying.hom =
      AtlasHom.composeAtlasHoms (cachedCounit Y backward leftInverse).underlying.underlying.hom
        arrow.transversal.underlying.underlying.hom :=
  Atlas.Transversal.comp_hom _ _

/-- The counit only removes the cache once the entire input image is normalized. -/
theorem cachedCounit_normalizedImage (Y : Atlas)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (image : (cachedAtlas Y).DataElement)
    (normalized : Atlas.normalizeTransversalImage (cachedAtlas Y) image = image) :
    (cachedCounit Y backward leftInverse).underlying.underlying.hom.materialize.mapData image =
      forgetCachedData image := by
  rcases image with ⟨source, datum⟩
  rw [cachedCounit_forget]
  exact congrArg forgetCachedData normalized

/-- Actual lowering removes the canonical cache from the complete normalized
output of the supplied arrow. Its original partial inverse remains retained. -/
-- ALIGN: CHARTER-LOWER-RETURNED-FORGET-IMAGE.
theorem cachedLower_forget {X Y : Atlas}
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y)) (input : X.DataElement) :
    (cachedLower backward leftInverse arrow).underlying.underlying.hom.materialize.mapData input =
      forgetCachedData (arrow.transversal.underlying.underlying.hom.materialize.mapData input) := by
  rw [cachedLower, Atlas.Transversal.comp_mapData]
  let morphism := arrow.transversal.underlying.underlying.hom.materialize
  apply cachedCounit_normalizedImage
  apply Sigma.ext
  · exact (morphism.mapObject_normalized input.1).2
  · rfl

end Datra.Executable.Charter
