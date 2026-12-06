import Executable.Atlas.CharterHomRightInverse
import Executable.Atlas.CharterLowerWitnessObservation

namespace Datra.Executable.Charter

/-- The actual witnessed lift recovers the complete original map output after
lowering and restoring the genuine target index. Both constructions retain the
original counit inverse and native action. -/
-- ALIGN: CHARTER-HOM-WITNESSED-RIGHT-INVERSE-IMAGE.
theorem cachedLiftForWitness_lower_image {Y : Atlas}
    (sourceWitness targetWitness : AtlasWitness)
    (targetEquality : targetWitness.owner = Y)
    (value : AtlasMap sourceWitness.owner)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap sourceWitness.owner (cachedAtlas Y))
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches)
    (input : sourceWitness.owner.DataElement) :
    (TransversalIndex.forIndices rfl (congrArg cachedAtlas targetEquality)
      (cachedLiftForWitness sourceWitness targetWitness value
        (TransversalIndex.fromTarget targetEquality (cachedLower backward leftInverse arrow))
        native nativeOrder forward forwardMatches).1.hom).materialize.mapData input =
      arrow.transversal.underlying.underlying.hom.materialize.mapData input := by
  cases targetEquality
  dsimp only [TransversalIndex.forIndices, TransversalIndex.fromTarget]
  rw [cachedLiftForWitness_retains]
  exact cachedLiftFor_lower_image value backward leftInverse arrow
    native nativeOrder forward forwardMatches input

end Datra.Executable.Charter
