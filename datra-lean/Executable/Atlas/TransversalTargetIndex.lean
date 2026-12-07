import Executable.Atlas.TransversalIndex

namespace Datra.Executable.TransversalIndex

/-- Restore only the target's nominal index, keeping the complete arrow. -/
-- ALIGN: ATLAS-TRANSVERSAL-TARGET-INDEX-RESTORE.
def fromTarget {Object : Type u} {Arrow : Object → Object → Type v}
    {source target indexedTarget : Object} (targetEquality : target = indexedTarget)
    (arrow : Arrow source indexedTarget) : Arrow source target :=
  forIndices rfl targetEquality.symm arrow

theorem fromTarget_retains {Object : Type u} {Arrow : Object → Object → Type v}
    {source target indexedTarget : Object} (targetEquality : target = indexedTarget)
    (arrow : Arrow source indexedTarget) :
    identity (fromTarget targetEquality arrow) = identity arrow :=
  forIndices_retains rfl targetEquality.symm arrow

theorem fromTarget_observation {Object : Type u} {Arrow : Object → Object → Type v}
    {Observation : Sort w} (observe : ∀ {source target}, Arrow source target → Observation)
    {source target indexedTarget : Object} (targetEquality : target = indexedTarget)
    (arrow : Arrow source indexedTarget) :
    observe (fromTarget targetEquality arrow) = observe arrow := by
  cases targetEquality
  rfl

/-- Restoring and reopening the target preserves the whole operation, including
all inverse lookups and the selected coverage action. -/
-- ALIGN: ATLAS-TRANSVERSAL-TARGET-INDEX-ROUNDTRIP.
theorem fromTarget_forIndices {Object : Type u} {Arrow : Object → Object → Type v}
    {source target indexedSource indexedTarget : Object}
    (sourceEquality : source = indexedSource) (targetEquality : target = indexedTarget)
    (arrow : Arrow source indexedTarget) :
    forIndices sourceEquality targetEquality (fromTarget targetEquality arrow) =
      forIndices sourceEquality rfl arrow := by
  cases targetEquality
  rfl

end Datra.Executable.TransversalIndex
