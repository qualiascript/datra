import Executable.Atlas.CharterCounitObservation
import Executable.Atlas.CharterImage
import Executable.Atlas.TransversalHom

namespace Datra.Executable.Charter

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
  change _ = forgetCachedData (morphism.mapData input)
  rw [cachedCounit_forget]
  apply Sigma.ext
  · exact (morphism.mapObject_normalized input.1).2
  · rfl

end Datra.Executable.Charter
