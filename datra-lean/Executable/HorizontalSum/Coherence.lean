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

open Opposite
open AtlasConfederation (Object interpretation)
open StableConfederalData (Action Observation represented)
open StableConfederalData.EmptyMap (observe unique_arrow)
open Native (Raw present observation observe_map)

/-- Read exactly the path stored by the empty map, before transporting
it to the chosen Day unit. -/
def emptyReport : Observation (represented StableConfederalData.EmptyMap.empty) reports where
  read f := ULift.up (interpretation.map f ≫ eqToHom AtlasHorizontalSum.interpret_unit)
  along _ _ := congrArg ULift.up (unique_arrow _ _)

theorem emptyReport_day {S : Object} (f : S ⟶ StableConfederalData.EmptyMap.empty) :
    dayIso.hom.app (op (interpretation.obj S)) (emptyReport.read f) = observe.read f := rfl

variable {A : Action.{2}} {S : Object} {X : Model}
  (p : Observation A (StaConfDaInc.obj (view.obj X)))

/-- On either side, applying the transported unitor to the represented
survey agrees with observing the same two reports in the Day tensor. -/
-- ALIGN: HOR-SUM-LEFT-UNIT.
theorem leftUnit_observe (v : Raw (represented StableConfederalData.EmptyMap.empty) A S) :
    (StaConfDaInc.map (view.map (λ_ X).hom)).app (op (interpretation.obj S))
        (present (F := view.obj empty) (G := view.obj X) emptyReport p v) =
      (StaConfDaInc.map (λ_ (view.obj X)).hom).app (op (interpretation.obj S))
        ((observation (F := 𝟙_ StaConfDa) (G := view.obj X) observe p).read v) := by
  change (StaConfDaInc.map (((compare empty X).hom ≫ (compareUnit.hom ⊗ₘ 𝟙 (view.obj X))) ≫
    (λ_ (view.obj X)).hom)).app _ _ = _
  rw [StaConfDaInc.map_comp, StaConfDaInc.map_comp]
  exact congrArg ((StaConfDaInc.map (λ_ (view.obj X)).hom).app _)
    (observe_map (F := view.obj empty) (G := view.obj X) (H := 𝟙_ StaConfDa) (K := view.obj X)
      emptyReport p observe p (𝟙 _) (𝟙 _) compareUnit.hom (𝟙 (view.obj X))
      (fun x => (emptyReport_day x).symm) (fun _ => rfl) v).symm

-- ALIGN: HOR-SUM-RIGHT-UNIT.
theorem rightUnit_observe (v : Raw A (represented StableConfederalData.EmptyMap.empty) S) :
    (StaConfDaInc.map (view.map (ρ_ X).hom)).app (op (interpretation.obj S))
        (present (F := view.obj X) (G := view.obj empty) p emptyReport v) =
      (StaConfDaInc.map (ρ_ (view.obj X)).hom).app (op (interpretation.obj S))
        ((observation (F := view.obj X) (G := 𝟙_ StaConfDa) p observe).read v) := by
  change (StaConfDaInc.map (((compare X empty).hom ≫ (𝟙 (view.obj X) ⊗ₘ compareUnit.hom)) ≫
    (ρ_ (view.obj X)).hom)).app _ _ = _
  rw [StaConfDaInc.map_comp, StaConfDaInc.map_comp]
  exact congrArg ((StaConfDaInc.map (ρ_ (view.obj X)).hom).app _)
    (observe_map (F := view.obj X) (G := view.obj empty) (H := view.obj X) (K := 𝟙_ StaConfDa)
      p emptyReport p observe (𝟙 _) (𝟙 _) (𝟙 (view.obj X)) compareUnit.hom
      (fun _ => rfl) (fun x => (emptyReport_day x).symm) v).symm

attribute [local instance] symmetric

/-- The symmetry transported along the quotient comparison acts by
exchanging the two stored reports and postcomposing their survey. -/
theorem exchange_observe {B : Action.{2}} {Y : Model}
    (q : Observation B (StaConfDaInc.obj (view.obj Y))) (v : Raw A B S) :
    (StaConfDaInc.map (view.map (β_ X Y).hom)).app (op (interpretation.obj S))
      (present p q v) = present q p v.exchange := by
  have via : view.map (β_ X Y).hom ≫ (compare Y X).hom =
      (compare X Y).hom ≫ (β_ (view.obj X) (view.obj Y)).hom := by
    change view.map (view.preimage ((compare X Y).hom ≫
      (β_ (view.obj X) (view.obj Y)).hom ≫ (compare Y X).inv)) ≫ _ = _
    rw [view.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let e := ((interpretationIso (view.obj Y) (view.obj X)).app (op (interpretation.obj S))).toEquiv
  apply e.injective
  change (StaConfDaInc.map (compare Y X).hom).app _
      ((StaConfDaInc.map (view.map (β_ X Y).hom)).app _ (present p q v)) =
    (observation q p).read v.exchange
  rw [Native.observe_exchange]
  have h := congrArg StaConfDaInc.map via
  rw [StaConfDaInc.map_comp, StaConfDaInc.map_comp] at h
  exact congrFun (NatTrans.congr_app h (op (interpretation.obj S))) (present p q v)

end Model
end
end Datra.Executable.HorizontalSum
