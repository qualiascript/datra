import Executable.HorizontalSum
import Executable.Atlas.Confederation

namespace Datra.Executable.HorizontalSum
open Datra.Semantics CategoryTheory Opposite MonoidalCategory

noncomputable section

/-- In testSurveyLookups each office reports an arrow into its fixed family. -/
def surveyReports (T : StableAtlasFamily) : StaConfDa :=
  ⟨uliftYoneda.obj T, trivial⟩

variable {X A B : StableAtlasFamily}

def Generator.destinations (g : Generator (surveyReports A) (surveyReports B) X) :
    X ⟶ A ⊗ B :=
  g.survey ≫ (g.first.down ⊗ₘ g.second.down)

/-- An observer can follow all the arrows without learning which one
of the two offices performed a lookup. -/
def surveyDestinations : Value (surveyReports A) (surveyReports B) X → (X ⟶ A ⊗ B) :=
  Quot.lift Generator.destinations (by
    rintro _ _ ⟨u, a, b, x, y⟩
    simp only [Generator.destinations, Category.assoc, tensorHom_comp_tensorHom]
    rfl)

/-- For representable reports the resulting arrow is a complete invariant.
Both offices may submit identity reports and leave all lookups to the survey. -/
def surveyEquiv : Value (surveyReports A) (surveyReports B) X ≃ (X ⟶ A ⊗ B) where
  toFun := surveyDestinations
  invFun u := introduce u (ULift.up (𝟙 A)) (ULift.up (𝟙 B))
  left_inv v := by
    induction v using Quot.inductionOn with
    | _ g =>
      have step := Quot.sound (Move.restrict (F := surveyReports A) (G := surveyReports B)
        g.survey g.first.down g.second.down (ULift.up (𝟙 A)) (ULift.up (𝟙 B)))
      change _ = Quot.mk (Move (surveyReports A) (surveyReports B) X)
        ⟨g.left, g.right, g.survey, ULift.up (g.first.down ≫ 𝟙 A),
          ULift.up (g.second.down ≫ 𝟙 B)⟩ at step
      rw [Category.comp_id, Category.comp_id] at step
      exact step
  right_inv u := by
    change u ≫ (𝟙 A ⊗ₘ 𝟙 B) = u
    rw [id_tensorHom_id, Category.comp_id]

open AtlasConfederation

/-- As in the core test, let one office select the second of two copies
of the same Atlas. The two descriptions have respectively one and two
source tags. This counterexample requires no comparison of Atlas data. -/
theorem duplicate_tag_count (w : AtlasWitness) :
    let l := ofTree (.atom w)
    let t := (merge l l).interpret
    ¬∃ read : Value (surveyReports t) (surveyReports t) (l.interpret ⊗ l.interpret) → Nat,
      ∀ g : Generator (surveyReports t) (surveyReports t) (l.interpret ⊗ l.interpret),
        read (Quot.mk _ g) = Nat.card g.left.Index := by
  intro l t
  apply left_count_cannot_descend (F := surveyReports t) (G := surveyReports t)
    (L := l.interpret) (R := l.interpret) (𝟙 _) (Hom.right l l).interpret _
    (ULift.up (𝟙 t)) (ULift.up (Hom.left l l).interpret)
  change Nat.card Unit ≠ Nat.card (Unit ⊕ Unit)
  simp

end
end Datra.Executable.HorizontalSum
