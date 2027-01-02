import Executable.StableConfederalData.Forget
import Executable.Atlas.HorizontalSum

namespace Datra.Executable.StableConfederalData.EmptyMap

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AtlasConfederation
open Datra.Semantics (StableAtlasFamily stableAtlasUnit StaConfDaPresheaf StaConfDaInc
  I I_dayConvolutionUnit)

noncomputable section

def empty : Object := ⟨Empty, AtlasHorizontalSum.unit⟩

abbrev reports : StaConfDaPresheaf := uliftYoneda.obj stableAtlasUnit
abbrev day : StaConfDaPresheaf := StaConfDaInc.obj I

attribute [local instance] I_dayConvolutionUnit

/-- The canonical point of the Day unit generates it by restriction. -/
local instance : day.IsLeftKanExtension (DayConvolutionUnit.φ day) :=
  (DayConvolutionUnit.isPointwiseLeftKanExtensionCan (F := day)).isLeftKanExtension

def point : Functor.fromPUnit.{0} (𝟙_ (Type 3)) ⟶
    Functor.fromPUnit.{0} (𝟙_ StableAtlasFamilyᵒᵖ) ⋙ reports where
  app _ _ := ULift.up (𝟙 stableAtlasUnit)

def toDay : reports ⟶ day :=
  uliftYonedaEquiv.symm (DayConvolutionUnit.can (F := day) PUnit.unit)

def fromDay : day ⟶ reports :=
  Functor.descOfIsLeftKanExtension _ (DayConvolutionUnit.φ day) _ point

theorem fromDay_point :
    (fromDay.app (op stableAtlasUnit)) (DayConvolutionUnit.can (F := day) PUnit.unit) =
      ULift.up (𝟙 stableAtlasUnit) :=
  congrFun (Functor.descOfIsLeftKanExtension_fac_app _
    (DayConvolutionUnit.φ day) _ point ⟨PUnit.unit⟩) PUnit.unit

theorem toDay_identity :
    toDay.app (op stableAtlasUnit) (ULift.up (𝟙 stableAtlasUnit)) =
      DayConvolutionUnit.can (F := day) PUnit.unit :=
  uliftYonedaEquiv.apply_symm_apply _

/-- The empty-family representable and the chosen Day unit are naturally
isomorphic. The two maps exchange the identity report and canonical point. -/
-- ALIGN: STACONFDA-EMPTY-UNIT.
def dayIso : reports ≅ day where
  hom := toDay
  inv := fromDay
  hom_inv_id := by
    apply uliftYonedaEquiv.injective
    change fromDay.app (op stableAtlasUnit)
      (toDay.app (op stableAtlasUnit) (ULift.up (𝟙 stableAtlasUnit))) = _
    rw [toDay_identity, fromDay_point]
    rfl
  inv_hom_id := by
    apply Functor.hom_ext_of_isLeftKanExtension _ (DayConvolutionUnit.φ day)
    apply NatTrans.ext
    funext X u
    cases u
    change toDay.app (op stableAtlasUnit)
      (fromDay.app (op stableAtlasUnit) (DayConvolutionUnit.can (F := day) PUnit.unit)) = _
    rw [fromDay_point, toDay_identity]
    rfl

/-- A map into the empty family rules out every source tag. Consequently
all such maps agree on both the index function and the components. -/
theorem unique_arrow {S : StableAtlasFamily} (a b : S ⟶ stableAtlasUnit) : a = b := by
  apply Datra.Semantics.StableAtlasFamilyHom.ext
  · funext i
    exact Empty.elim (a.index i)
  · intro i
    exact Empty.elim (a.index i)

-- ALIGN: STACONFDA-EMPTY-OBSERVATION.
def observe : Observation (represented empty) day where
  read {S} f := toDay.app (op (interpretation.obj S))
    (ULift.up (interpretation.map f ≫ eqToHom AtlasHorizontalSum.interpret_unit))
  along {S T} f x := by
    have h := congrFun (toDay.naturality (interpretation.map f).op)
      (ULift.up (interpretation.map x ≫ eqToHom AtlasHorizontalSum.interpret_unit))
    simp only [types_comp_apply] at h
    refine Eq.trans (congrArg (toDay.app _) (congrArg ULift.up ?_)) h
    exact unique_arrow _ _

/-- There is a primitive syntax arrow for each semantic report. Its tag
function comes from the report and there is no component to supply. -/
-- ALIGN: STACONFDA-EMPTY-ONTO.
theorem onto (S : Object) : Function.Surjective (observe.read (S := S)) := by
  intro x
  let a := (fromDay.app (op (interpretation.obj S)) x).down
  let f : Syntax S empty := .primitive ⟨a.index, fun i => Empty.elim (a.index i)⟩
  refine ⟨f, ?_⟩
  change toDay.app _ (ULift.up (interpretation.map f ≫ eqToHom AtlasHorizontalSum.interpret_unit)) = x
  rw [unique_arrow (interpretation.map f ≫ eqToHom AtlasHorizontalSum.interpret_unit) a]
  exact congrFun (NatTrans.congr_app dayIso.inv_hom_id (op (interpretation.obj S))) x

end
end Datra.Executable.StableConfederalData.EmptyMap
