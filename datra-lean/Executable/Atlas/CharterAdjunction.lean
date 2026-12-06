import Executable.Atlas.CharterHomWitnessLeftInverse
import Executable.Atlas.CharterHomWitnessRightInverse
import Executable.Atlas.CharterHomWitnessNaturality

namespace Datra.Executable.Charter

/-- A family of laws about the actual witnessed public constructions. The
methods quantify over the original witnesses, native actions, inverses and
complete owning inputs, so an unrelated scalar equation cannot fill a field. -/
structure CachedCartographyAdjunction : Prop where
  leftInverse : ∀ (sourceWitness targetWitness : AtlasWitness)
    (value : AtlasMap sourceWitness.owner)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches)
    (backward : (source : targetWitness.owner.Element) → targetWitness.owner.cellData source.val.cell →
      Option (IndexedCachedCellData targetWitness.owner source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (input : sourceWitness.owner.DataElement),
    (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
      (cachedCounit targetWitness.owner backward leftInverse).underlying.underlying.hom
      (cachedLiftForWitness sourceWitness targetWitness value arrow native nativeOrder
        forward forwardMatches).1.hom)).mapData input =
      arrow.underlying.underlying.hom.materialize.mapData input
  rightInverse : ∀ {Y : Atlas}
    (sourceWitness targetWitness : AtlasWitness)
    (targetEquality : targetWitness.owner = Y)
    (value : AtlasMap sourceWitness.owner)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap sourceWitness.owner (cachedAtlas Y))
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches)
    (input : sourceWitness.owner.DataElement),
    (TransversalIndex.forIndices rfl (congrArg cachedAtlas targetEquality)
      (cachedLiftForWitness sourceWitness targetWitness value
        (TransversalIndex.fromTarget targetEquality (cachedLower backward leftInverse arrow))
        native nativeOrder forward forwardMatches).1.hom).materialize.mapData input =
      arrow.transversal.underlying.underlying.hom.materialize.mapData input
  naturalityLeft : ∀ (sourceWitness middleWitness targetWitness : AtlasWitness)
    (sourceMap : AtlasMap sourceWitness.owner) (middleMap : AtlasMap middleWitness.owner)
    (before : AtlasTransversalMap sourceWitness.owner middleWitness.owner)
    (arrow : Atlas.Transversal middleWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax middleWitness.owner targetWitness.owner)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches)
    (compositeOrder) (compositeForward) (compositeMatches)
    (input : sourceWitness.owner.DataElement),
    (cachedLiftForWitness sourceWitness targetWitness sourceMap
      (Atlas.Transversal.comp arrow before.transversal) compositeNative compositeOrder
      compositeForward compositeMatches).1.hom.materialize.mapData input =
      (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
        (cachedLiftForWitness middleWitness targetWitness middleMap arrow native
          nativeOrder forward forwardMatches).1.hom
        before.transversal.underlying.underlying.hom)).mapData input
  naturalityRight : ∀ (sourceWitness middleWitness targetWitness : AtlasWitness)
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
    (input : sourceWitness.owner.DataElement),
    (cachedLiftForWitness sourceWitness targetWitness value
      (Atlas.Transversal.comp second first) compositeNative compositeOrder
      compositeForward compositeMatches).1.hom.materialize.mapData input =
      (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
        (cachedMapForWitness middleWitness targetWitness second secondNative secondOrder
          backward leftInverse secondForward secondMatches).1.1
        (cachedLiftForWitness sourceWitness middleWitness value first firstNative
          firstOrder firstForward firstMatches).1.hom)).mapData input

-- ALIGN: CHARTER-ADJUNCTION-PUBLIC-LAWS.
def cachedCartographyAdjunction : CachedCartographyAdjunction where
  leftInverse := cachedLiftForWitness_lower_data
  rightInverse := cachedLiftForWitness_lower_image
  naturalityLeft := cachedLiftForWitness_naturality_left_data
  naturalityRight := cachedLiftForWitness_naturality_right_data

-- ALIGN: CHARTER-CARTOGRAPHY-PUBLIC-LAWS.
theorem cachedCartographyLemma : CachedCartographyAdjunction := cachedCartographyAdjunction

/-- The actual witnessed forward construction realizes the written hom
correspondence at the allocated target; native/owning agreement stays explicit. -/
theorem cachedWitnessLift_homEquiv (sourceWitness targetWitness : AtlasWitness)
    (value : AtlasMap sourceWitness.owner)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeAgrees : ∀ source : sourceWitness.owner.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (forward) (forwardMatches) :
    (cachedLiftForWitness sourceWitness targetWitness value arrow native nativeOrder
      forward forwardMatches).1.hom.finiteSemantics =
        (cachedCartographyHomEquiv value targetWitness.owner arrow.toSemantics).val := by
  rw [cachedLiftForWitness_retains]
  exact congrArg Subtype.val
    (cachedLiftFor_homEquiv value arrow native nativeAgrees nativeOrder forward forwardMatches)

end Datra.Executable.Charter
