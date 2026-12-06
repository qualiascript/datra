import Executable.Atlas.CharterHomNaturalityLeft
import Executable.Atlas.CharterHomNaturalityRight

namespace Datra.Executable.Charter

/-- Source naturality for the actual witnessed lift, with the preceding map and
both source-map coverage choices retained. -/
-- ALIGN: CHARTER-HOM-WITNESSED-NATURALITY-LEFT-IMAGE.
theorem cachedLiftForWitness_naturality_left_data
    (sourceWitness middleWitness targetWitness : AtlasWitness)
    (sourceMap : AtlasMap sourceWitness.owner) (middleMap : AtlasMap middleWitness.owner)
    (before : AtlasTransversalMap sourceWitness.owner middleWitness.owner)
    (arrow : Atlas.Transversal middleWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax middleWitness.owner targetWitness.owner)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches)
    (compositeOrder) (compositeForward) (compositeMatches)
    (input : sourceWitness.owner.DataElement) :
    (cachedLiftForWitness sourceWitness targetWitness sourceMap
      (Atlas.Transversal.comp arrow before.transversal) compositeNative compositeOrder
      compositeForward compositeMatches).1.hom.materialize.mapData input =
      (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
        (cachedLiftForWitness middleWitness targetWitness middleMap arrow native
          nativeOrder forward forwardMatches).1.hom
        before.transversal.underlying.underlying.hom)).mapData input := by
  rw [cachedLiftForWitness_retains, cachedLiftForWitness_retains]
  exact cachedLiftFor_naturality_left_data sourceMap middleMap before.transversal arrow
    native compositeNative nativeOrder forward forwardMatches
    compositeOrder compositeForward compositeMatches input

/-- Target naturality compares the witnessed lift of the composite with the
actual witnessed map after the original witnessed lift. -/
-- ALIGN: CHARTER-HOM-WITNESSED-NATURALITY-RIGHT-IMAGE.
theorem cachedLiftForWitness_naturality_right_data
    (sourceWitness middleWitness targetWitness : AtlasWitness)
    (value : AtlasMap sourceWitness.owner)
    (first : Atlas.Transversal sourceWitness.owner middleWitness.owner)
    (second : Atlas.Transversal middleWitness.owner targetWitness.owner)
    (firstNative : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner middleWitness.owner)
    (secondNative : Atlas.OwnedTransposalSyntax.Syntax middleWitness.owner targetWitness.owner)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (firstOrder) (firstForward) (firstMatches)
    (secondOrder) (secondForward) (secondMatches)
    (compositeOrder) (compositeForward) (compositeMatches)
    (backward : (source : middleWitness.owner.Element) → middleWitness.owner.cellData source.val.cell →
      Option (IndexedCachedCellData middleWitness.owner source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (input : sourceWitness.owner.DataElement) :
    (cachedLiftForWitness sourceWitness targetWitness value
      (Atlas.Transversal.comp second first) compositeNative compositeOrder
      compositeForward compositeMatches).1.hom.materialize.mapData input =
      (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
        (cachedMapForWitness middleWitness targetWitness second secondNative secondOrder
          backward leftInverse secondForward secondMatches).1.1
        (cachedLiftForWitness sourceWitness middleWitness value first firstNative
          firstOrder firstForward firstMatches).1.hom)).mapData input := by
  rw [cachedLiftForWitness_retains, cachedMapForWitness_retains, cachedLiftForWitness_retains]
  exact cachedLiftFor_naturality_right_data value first second firstNative secondNative compositeNative
    firstOrder firstForward firstMatches secondOrder secondForward secondMatches
    compositeOrder compositeForward compositeMatches backward leftInverse input

end Datra.Executable.Charter
