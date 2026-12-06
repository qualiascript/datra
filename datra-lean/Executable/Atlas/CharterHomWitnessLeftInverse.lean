import Executable.Atlas.CharterHomLeftInverse

namespace Datra.Executable.Charter

/-- Lower the Hom retained by the actual witnessed forward construction.
Witness opening preserves the entire lift, so the checked raw law applies. -/
-- ALIGN: CHARTER-HOM-WITNESSED-LEFT-INVERSE-IMAGE.
theorem cachedLiftForWitness_lower_data (sourceWitness targetWitness : AtlasWitness)
    (value : AtlasMap sourceWitness.owner)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches)
    (backward : (source : targetWitness.owner.Element) → targetWitness.owner.cellData source.val.cell →
      Option (IndexedCachedCellData targetWitness.owner source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (input : sourceWitness.owner.DataElement) :
    (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
      (cachedCounit targetWitness.owner backward leftInverse).underlying.underlying.hom
      (cachedLiftForWitness sourceWitness targetWitness value arrow native nativeOrder
        forward forwardMatches).1.hom)).mapData input =
      arrow.underlying.underlying.hom.materialize.mapData input := by
  rw [cachedLiftForWitness_retains]
  exact cachedLiftFor_lower_data value arrow native nativeOrder forward forwardMatches backward leftInverse input

end Datra.Executable.Charter
