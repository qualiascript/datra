import Executable.Atlas.CharterLowerOutput
import Executable.Atlas.TransversalTargetIndex

namespace Datra.Executable.Charter

/-- Reopening the source commutes with actual lowering. Restoring the nominal
target retains both coverage ownership and the materialized owners. -/
-- ALIGN: CHARTER-HOM-FROM-WITNESSED-RETURNED-ARROW.
theorem cachedLower_forIndices {X indexedX Y target : Atlas}
    (sourceEquality : X = indexedX) (targetEquality : target = Y)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y)) :
    let restored := TransversalIndex.fromTarget targetEquality (cachedLower backward leftInverse arrow)
    TransversalIndex.forIndices sourceEquality rfl (cachedLower backward leftInverse arrow) =
        cachedLower backward leftInverse
          ⟨TransversalIndex.forIndices sourceEquality rfl arrow.transversal⟩ ∧
      restored.CoverageOwnedBy (atlasOwner X) ∧
      restored.coveredTargetOwner (atlasOwner X) = atlasOwner target ∧
      restored.underlying.underlying.hom.materialize.ownersCompatible ∧
      restored.underlying.underlying.hom.materialize.sourceOwner = atlasOwner X ∧
      restored.underlying.underlying.hom.materialize.targetOwner = atlasOwner target := by
  cases sourceEquality
  cases targetEquality
  dsimp only [TransversalIndex.fromTarget, TransversalIndex.forIndices]
  exact ⟨rfl, (cachedLower backward leftInverse arrow).coverage_owned.1,
    (cachedLower backward leftInverse arrow).coverage_owned.2,
    Atlas.Morphism.owners_compatible _, Atlas.Morphism.owners _⟩

end Datra.Executable.Charter
