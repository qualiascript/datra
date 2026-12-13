import Executable.Atlas.Materialization

namespace Datra.Executable.PrimitiveAtlasMorphism

-- ALIGN: ATLAS-MORPHISM-INDEX-EVIDENCE.
def indexEvidence (X : Atlas) : X = X := rfl

/-- Object-index evidence changes the presentation of the indices, preserving
the original action and its owning Atlases. -/
-- ALIGN: ATLAS-MORPHISM-INDEX.
def forIndices {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : PrimitiveAtlasMorphism X Y) : PrimitiveAtlasMorphism X' Y' :=
  source ▸ target ▸ action

/-- The complete action with its source and target hidden in dependent pairs. -/
abbrev ActionIdentity := Σ X : Atlas, Σ Y : Atlas, PrimitiveAtlasMorphism X Y

-- ALIGN: ATLAS-MORPHISM-ACTION-IDENTITY.
def actionIdentity {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y) : ActionIdentity :=
  ⟨X, Y, action⟩

-- ALIGN: ATLAS-MORPHISM-ACTION-IDENTITY-AGREES.
theorem actionIdentity_agrees {X Y : Atlas} (first second : PrimitiveAtlasMorphism X Y)
    (same : actionIdentity first = actionIdentity second) : first = second := by
  have targets := eq_of_heq (Sigma.mk.inj same).2
  exact eq_of_heq (Sigma.mk.inj targets).2

theorem forIndices_identity {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : PrimitiveAtlasMorphism X Y) :
    actionIdentity (forIndices source target action) = actionIdentity action := by
  cases source
  cases target
  rfl

theorem forIndices_retains {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : PrimitiveAtlasMorphism X Y) :
    atlasOwner X' = atlasOwner X ∧ atlasOwner Y' = atlasOwner Y ∧
      HEq (forIndices source target action) action := by
  cases source
  cases target
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- Promotion to a materialized primitive retains the entire indexed action,
including every component's original partial inverse. -/
-- ALIGN: ATLAS-INDEXED-ACTION-MATERIALIZATION.
theorem forIndices_materialization {X Y X' Y' : Atlas}
    (source : X = X') (target : Y = Y') (action : PrimitiveAtlasMorphism X Y) :
    HEq (AtlasMorphism.primitive (forIndices source target action))
      (AtlasMorphism.primitive action) := by
  cases source
  cases target
  rfl

/-- Observe the actual primitive stored in the symbolic hom before returning
the original complete materialized morphism. -/
-- ALIGN: ATLASHOM-INDEXED-ACTION-MATERIALIZATION.
theorem materializeIndexedPrimitive {X Y X' Y' : Atlas}
    (source : X = X') (target : Y = Y') (action : PrimitiveAtlasMorphism X Y)
    (hom : Atlas.Hom X' Y')
    (stored : hom.primitiveMorphism = some (.primitive (forIndices source target action))) :
    HEq hom.materialize (AtlasMorphism.primitive action) := by
  rw [Atlas.Hom.materialize_primitive hom _ stored]
  exact forIndices_materialization source target action

end Datra.Executable.PrimitiveAtlasMorphism
