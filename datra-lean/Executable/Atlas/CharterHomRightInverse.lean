import Executable.Atlas.CharterLiftOutput
import Executable.Atlas.CharterLowerOutput

namespace Datra.Executable.Charter

/-- Canonical-cache injectivity recovers the entire output of the original map
after the actual lowering and lifting constructions. -/
-- ALIGN: CHARTER-LIFT-LOWER-RETURNED-IMAGE.
theorem cachedLiftFor_lower_image {X Y : Atlas} (value : AtlasMap X)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y))
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (forward) (forwardMatches) (input : X.DataElement) :
    (cachedLiftFor value (cachedLower backward leftInverse arrow) native nativeOrder
      forward forwardMatches).1.hom.materialize.mapData input =
      arrow.transversal.underlying.underlying.hom.materialize.mapData input := by
  apply forgetCachedData_injective Y
  rw [cachedLiftFor_forget]
  exact cachedLower_forget backward leftInverse arrow input

end Datra.Executable.Charter
