import Executable.StableConfederalDataKleisli

namespace Datra.Executable.StableConfederalDataKleisli.Syntax

open CategoryTheory StableConfederalDataMonoidal
open HorizontalSum (Model)

noncomputable section

/-- ProgramResult stores the target and a builder. The target indexes
the result of that very builder, including in the middle of a chain. -/
inductive Program (T : Model → Model) (X : Model) : Model → Type 4 where
  | mk (target : Model) (build : MonadPackage T → Hom T X target) : Program T X target

variable {T : Model → Model} {W X Y Z : Model}

def target : {Y : Model} → Program T X Y → Model
  | _, .mk y _ => y

-- ALIGN: STACONFDA-PROGRAM-TARGET.
theorem target_eq (p : Program T X Y) : target p = Y := by cases p; rfl

def run (m : MonadPackage T) : Program T X Y → Hom T X Y
  | .mk _ build => build m

theorem ext {p q : Program T X Y} (h : ∀ m, run m p = run m q) : p = q := by
  cases p with
  | mk a =>
    cases q with
    | mk b =>
      exact congrArg (Program.mk Y) (funext h)

def step (Y : Model) (a : Hom T X Y) : Program T X Y := .mk Y (fun _ => a)

def lift (Y : Model) (a : X ⟶ Y) : Program T X Y :=
  .mk Y (fun m => ⟨a ≫ (ret m Y).arrow⟩)

def retProgram (X : Model) : Program T X X := .mk X (fun m => ret m X)

def sequence : {Y Z : Model} → Program T X Y → Program T Y Z → Program T X Z
  | _, _, .mk middle first, .mk finish second =>
    .mk finish (fun m => bind (Y := middle) m (first m) (second m))

-- ALIGN: STACONFDA-PROGRAM-SEQUENCE-TARGET.
theorem target_sequence (p : Program T X Y) (q : Program T Y Z) :
    target (sequence p q) = target q := by cases p; cases q; rfl

variable (m : MonadPackage T)

-- ALIGN: STACONFDA-PROGRAM-STEP.
theorem run_step (a : Hom T X Y) : run m (step Y a) = a := rfl

-- ALIGN: STACONFDA-PROGRAM-LIFT.
theorem run_lift (a : X ⟶ Y) : (run m (lift Y a)).arrow = a ≫ (ret m Y).arrow := rfl

-- ALIGN: STACONFDA-PROGRAM-RETURN.
theorem run_return (X : Model) : run m (retProgram X) = ret m X := rfl

-- ALIGN: STACONFDA-PROGRAM-SEQUENCE.
theorem run_sequence (p : Program T X Y) (q : Program T Y Z) :
    run m (sequence p q) = bind m (run m p) (run m q) := by
  cases p
  cases q
  rfl

-- ALIGN: STACONFDA-PROGRAM-FORWARD.
theorem run_forward (p : Program T X Y) (q : Program T Y Z) :
    realize m (run m (sequence p q)) = realize m (run m p) ≫ realize m (run m q) := by
  rw [run_sequence, bind_order, realize_compose]

-- ALIGN: STACONFDA-PROGRAM-REVERSE.
theorem run_reverse (q : Program T Y Z) (p : Program T X Y) :
    run m (sequence p q) = compose m (run m q) (run m p) :=
  run_sequence m p q

theorem lift_agrees (a : X ⟶ Y) :
    realize m (run m (lift Y a)) =
      (CategoryTheory.Kleisli.Adjunction.toKleisli m.monad).map a := by
  cases m with
  | mk M same =>
    subst T
    rfl

-- ALIGN: STACONFDA-PROGRAM-LIFT-COMP.
theorem lift_compose (a : X ⟶ Y) (b : Y ⟶ Z) :
    lift (T := T) Z (a ≫ b) = sequence (lift Y a) (lift Z b) := by
  apply ext
  intro effect
  apply (realize effect).injective
  rw [run_forward, lift_agrees, lift_agrees, lift_agrees, Functor.map_comp]

-- ALIGN: STACONFDA-PROGRAM-FIRST.
theorem return_first (p : Program T X Y) : sequence (retProgram X) p = p := by
  apply ext
  intro effect
  rw [run_sequence, run_return, bind_order, right_identity]

-- ALIGN: STACONFDA-PROGRAM-LAST.
theorem return_last (p : Program T X Y) : sequence p (retProgram Y) = p := by
  apply ext
  intro effect
  rw [run_sequence, run_return, bind_order, left_identity]

-- ALIGN: STACONFDA-PROGRAM-ASSOC.
theorem sequence_assoc (p : Program T W X) (q : Program T X Y) (r : Program T Y Z) :
    sequence (sequence p q) r = sequence p (sequence q r) := by
  apply ext
  intro effect
  simp only [run_sequence, bind_order, associative]

end
end Datra.Executable.StableConfederalDataKleisli.Syntax
