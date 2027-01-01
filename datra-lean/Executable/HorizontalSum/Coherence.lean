import Executable.HorizontalSum.Native
import Executable.StableConfederalData.EmptyMap

namespace Datra.Executable.HorizontalSum
open CategoryTheory MonoidalCategory
open Datra.Semantics (StaConfDa StaConfDaInc IsStableConfederalData)
open StableConfederalData.EmptyMap (reports dayIso)

noncomputable section

/-- The same presheaves, with the explicit quotient as tensor and the
empty-family representable as unit. Keep the preprint instance separate. -/
def Model := StaConfDa

namespace Model

instance : Category Model := (inferInstance : Category StaConfDa)

def view : Model ⥤ StaConfDa := 𝟭 StaConfDa

instance : view.Faithful := (inferInstance : (𝟭 StaConfDa).Faithful)
instance : view.Full := (inferInstance : (𝟭 StaConfDa).Full)

def product (X Y : Model) : Model :=
  (⟨horizontalSum (view.obj X) (view.obj Y), trivial⟩ : StaConfDa)

def empty : Model := (⟨reports, trivial⟩ : StaConfDa)

def compare (X Y : Model) : view.obj (product X Y) ≅ view.obj X ⊗ view.obj Y :=
  (ObjectProperty.fullyFaithfulι IsStableConfederalData).preimageIso
    (interpretationIso (view.obj X) (view.obj Y))

def compareUnit : view.obj empty ≅ 𝟙_ StaConfDa :=
  (ObjectProperty.fullyFaithfulι IsStableConfederalData).preimageIso dayIso

private def inModel {X Y : Model} (f : view.obj X ⟶ view.obj Y) : X ⟶ Y := f
private def isoInModel {X Y : Model} (e : view.obj X ≅ view.obj Y) : X ≅ Y := e

/-- Transport the structural isomorphisms along the actual quotient
comparison and the comparison sending the empty identity to the unit point. -/
instance operations : MonoidalCategoryStruct Model where
  tensorObj := product
  tensorUnit := empty
  whiskerLeft X {_ _} f := inModel <| (compare X _).hom ≫ (view.obj X ◁ view.map f) ≫ (compare X _).inv
  whiskerRight {_ _} f Y := inModel <| (compare _ Y).hom ≫ (view.map f ▷ view.obj Y) ≫ (compare _ Y).inv
  tensorHom {_ _ _ _} f g := inModel <| (compare _ _).hom ≫ (view.map f ⊗ₘ view.map g) ≫ (compare _ _).inv
  associator X Y Z := isoInModel <|
    (compare (product X Y) Z ≪≫ (compare X Y ⊗ᵢ Iso.refl (view.obj Z))) ≪≫
      α_ (view.obj X) (view.obj Y) (view.obj Z) ≪≫
        ((Iso.refl (view.obj X) ⊗ᵢ (compare Y Z).symm) ≪≫ (compare X (product Y Z)).symm)
  leftUnitor X := isoInModel <|
    (compare empty X ≪≫ (compareUnit ⊗ᵢ Iso.refl (view.obj X))) ≪≫ λ_ (view.obj X)
  rightUnitor X := isoInModel <|
    (compare X empty ≪≫ (Iso.refl (view.obj X) ⊗ᵢ compareUnit)) ≪≫ ρ_ (view.obj X)

def comparison : Monoidal.InducingFunctorData view where
  μIso X Y := (compare X Y).symm
  εIso := compareUnit.symm
  whiskerLeft_eq _ {_ _} _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

instance monoidal : MonoidalCategory Model := Monoidal.induced view comparison

instance : view.Monoidal := Monoidal.fromInducedMonoidal view comparison

/-- This checks the pentagon, triangle, both hexagons and symmetry with
the explicit quotient objects and represented unit. -/
-- ALIGN: HOR-SUM-COHERENCE.
def symmetric : SymmetricCategory Model :=
  symmetricCategoryOfFullyFaithful view

/-- The transported action is exactly the componentwise map under the
quotient. This identifies the action used by Native.observe_map. -/
-- ALIGN: HOR-SUM-TENSOR-MAP.
theorem tensor_map {X X' Y Y' : Model} (a : X ⟶ X') (b : Y ⟶ Y') :
    StaConfDaInc.map (view.map (a ⊗ₘ b)) = horizontalSumHom (view.map a) (view.map b) := by
  change StaConfDaInc.map ((compare X Y).hom ≫ (view.map a ⊗ₘ view.map b) ≫
    (compare X' Y').inv) = _
  rw [StaConfDaInc.map_comp, StaConfDaInc.map_comp]
  change (interpretationIso (view.obj X) (view.obj Y)).hom ≫
    StaConfDaInc.map (view.map a ⊗ₘ view.map b) ≫
      (interpretationIso (view.obj X') (view.obj Y')).inv = _
  have h : horizontalSumHom (view.map a) (view.map b) ≫
      (interpretationIso (view.obj X') (view.obj Y')).hom =
      (interpretationIso (view.obj X) (view.obj Y)).hom ≫
        StaConfDaInc.map (view.map a ⊗ₘ view.map b) := interpret_map (view.map a) (view.map b)
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Model
end
end Datra.Executable.HorizontalSum
