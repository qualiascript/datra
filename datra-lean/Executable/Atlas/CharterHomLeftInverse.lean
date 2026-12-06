import Executable.Atlas.CharterLiftOutput
import Executable.Atlas.CharterLowerOutput

namespace Datra.Executable.Charter

/-- Apply the exact Hom composite retained by lowering to the actual returned
lift. Both occurrences and dependent values recover the original native image. -/
-- ALIGN: CHARTER-LOWER-LIFT-RETURNED-IMAGE.
theorem cachedLiftFor_lower_data {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (forward) (forwardMatches)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (input : X.DataElement) :
    (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
      (cachedCounit Y backward leftInverse).underlying.underlying.hom
      (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom)).mapData input =
      arrow.underlying.underlying.hom.materialize.mapData input := by
  rw [Atlas.symbolicMaterializedImage_composite]
  let lifted := (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom.materialize
  have normalized : Atlas.normalizeTransversalImage (cachedAtlas Y) (lifted.mapData input) =
      lifted.mapData input := by
    apply Sigma.ext
    · exact (lifted.mapObject_normalized input.1).2
    · rfl
  rw [cachedCounit_normalizedImage Y backward leftInverse _ normalized]
  exact cachedLiftFor_forget value arrow native nativeOrder forward forwardMatches input

end Datra.Executable.Charter
