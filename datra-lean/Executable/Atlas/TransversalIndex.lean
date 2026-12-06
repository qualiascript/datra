import Executable.Atlas.Transversal

namespace Datra.Executable.TransversalIndex

/-- Erase only the nominal endpoint indices, retaining the complete arrow.
The arrow family can include native actions, inverses and chosen coverage. -/
inductive Identity {Object : Type u} (Arrow : Object → Object → Type v) where
  | mk {source target : Object} (arrow : Arrow source target) : Identity Arrow

-- ALIGN: ATLAS-TRANSVERSAL-INDEX-IDENTITY.
def identity {Object : Type u} {Arrow : Object → Object → Type v}
    {source target : Object} (arrow : Arrow source target) : Identity Arrow := .mk arrow

-- ALIGN: ATLAS-TRANSVERSAL-INDEX-IDENTITY-AGREEMENT.
theorem identity_agrees {Object : Type u} {Arrow : Object → Object → Type v}
    {source target : Object} (first second : Arrow source target)
    (same : identity second = identity first) : first = second := by
  simpa [identity] using same.symm

/-- Genuine endpoint equalities transport the entire stored arrow. No action,
inverse or witness is reconstructed from scalar observations. -/
-- ALIGN: ATLAS-TRANSVERSAL-INDEX.
def forIndices {Object : Type u} {Arrow : Object → Object → Type v}
    {source target indexedSource indexedTarget : Object}
    (sourceEquality : source = indexedSource) (targetEquality : target = indexedTarget)
    (arrow : Arrow source target) : Arrow indexedSource indexedTarget := by
  cases sourceEquality
  cases targetEquality
  exact arrow

theorem forIndices_retains {Object : Type u} {Arrow : Object → Object → Type v}
    {source target indexedSource indexedTarget : Object}
    (sourceEquality : source = indexedSource) (targetEquality : target = indexedTarget)
    (arrow : Arrow source target) :
    identity (forIndices sourceEquality targetEquality arrow) = identity arrow := by
  cases sourceEquality
  cases targetEquality
  rfl

/-- Every endpoint-independent observation, including each stored owner and
compatibility predicate, is preserved by the same whole-arrow transport. -/
theorem forIndices_observation {Object : Type u} {Arrow : Object → Object → Type v}
    {Observation : Sort w} (observe : ∀ {source target}, Arrow source target → Observation)
    {source target indexedSource indexedTarget : Object}
    (sourceEquality : source = indexedSource) (targetEquality : target = indexedTarget)
    (arrow : Arrow source target) :
    observe (forIndices sourceEquality targetEquality arrow) = observe arrow := by
  cases sourceEquality
  cases targetEquality
  rfl

/-- Transport preserves the chosen identity value of an arbitrary arrow family. -/
-- ALIGN: ATLAS-TRANSVERSAL-INDEX-IDENTITY-LAW.
theorem forIndices_identity {Object : Type u} {Arrow : Object → Object → Type v}
    (unit : (object : Object) → Arrow object object)
    {source indexedSource : Object} (equality : source = indexedSource)
    (arrow : Arrow source source) (same : arrow = unit source) :
    forIndices equality equality arrow = unit indexedSource := by
  cases equality
  cases same
  rfl

/-- Index transport commutes with the complete composition operation, without
replacing any stored action, inverse or coverage callback. -/
-- ALIGN: ATLAS-TRANSVERSAL-INDEX-COMPOSITION-LAW.
theorem forIndices_composition {Object : Type u} {Arrow : Object → Object → Type v}
    (compose : {source middle target : Object} → Arrow middle target →
      Arrow source middle → Arrow source target)
    {source middle target indexedSource indexedMiddle indexedTarget : Object}
    (sourceEquality : source = indexedSource) (middleEquality : middle = indexedMiddle)
    (targetEquality : target = indexedTarget)
    (first : Arrow source middle) (second : Arrow middle target) :
    forIndices sourceEquality targetEquality (compose second first) =
      compose (forIndices middleEquality targetEquality second)
        (forIndices sourceEquality middleEquality first) := by
  cases sourceEquality
  cases middleEquality
  cases targetEquality
  rfl

end Datra.Executable.TransversalIndex
