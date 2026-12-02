import Executable.Atlas.Morphism

namespace Datra.Executable.PrimitiveAtlasMorphism

-- ALIGN: ATLAS-MORPHISM-INDEX-EVIDENCE.
def indexEvidence (X : Atlas) : X = X := rfl

/-- Object-index evidence changes the presentation of the indices, preserving
the original action and its owning Atlases. -/
-- ALIGN: ATLAS-MORPHISM-INDEX.
def forIndices {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : PrimitiveAtlasMorphism X Y) : PrimitiveAtlasMorphism X' Y' :=
  source ▸ target ▸ action

-- ALIGN: ATLAS-MORPHISM-INDEX-OBJECT.
def objectForIndices {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : PrimitiveAtlasMorphism X Y) : X'.Element → Y'.Element :=
  (forIndices source target action).object

-- ALIGN: ATLAS-MORPHISM-INDEX-COMPONENT.
def componentForIndices {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : PrimitiveAtlasMorphism X Y) (occurrence : X'.Element) :
    DomanialInsertion (X'.cellData occurrence.val.cell)
      (Y'.cellData ((forIndices source target action).object occurrence).val.cell) :=
  (forIndices source target action).component occurrence

theorem forIndices_retains {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : PrimitiveAtlasMorphism X Y) :
    atlasOwner X' = atlasOwner X ∧ atlasOwner Y' = atlasOwner Y ∧
      HEq (forIndices source target action) action := by
  cases source
  cases target
  exact ⟨rfl, rfl, HEq.rfl⟩

end Datra.Executable.PrimitiveAtlasMorphism
