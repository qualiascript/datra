import Executable.StableConfederalDataMonoidal

namespace Datra.Executable.StableConfederalDataKleisli
open CategoryTheory StableConfederalDataMonoidal
open HorizontalSum (Model)
open Datra.Semantics (StableAtlasFamily)

noncomputable section

/-- A step stores an ordinary natural transformation. The effect is
chosen only when returning or composing. -/
structure Hom (T : Model → Model) (X Y : Model) where
  arrow : X ⟶ T Y

variable {T : Model → Model} {W X Y Z : Model}

-- ALIGN: STACONFDA-KLEISLI-WRAP.
def wrap (f : X ⟶ T Y) : Hom T X Y := ⟨f⟩

-- ALIGN: STACONFDA-KLEISLI-UNWRAP.
theorem unwrap (f : X ⟶ T Y) : (wrap (T := T) (Y := Y) f).arrow = f := rfl

-- ALIGN: STACONFDA-KLEISLI-APPLY.
def apply (f : Hom T X Y) {S : StableAtlasFamily} (x : Report X S) : Report (T Y) S :=
  evaluate f.arrow x

variable (m : MonadPackage T)

def object (X : Model) : CategoryTheory.Kleisli m.monad := X

/-- Identify the stored arrow with the corresponding hom in the Kleisli
category of the particular monad supplied by the caller. -/
def realize : Hom T X Y ≃
    ((object m X) ⟶ (object m Y)) := by
  cases m with
  | mk M same =>
    subst T
    exact ⟨fun f => f.arrow, fun f => ⟨f⟩, fun _ => rfl, fun _ => rfl⟩

def ret (X : Model) : Hom T X X := (realize m).symm (m.pure X)

def compose (g : Hom T Y Z) (f : Hom T X Y) : Hom T X Z :=
  (realize m).symm (m.bind (realize m f) (realize m g))

def bind (f : Hom T X Y) (g : Hom T Y Z) : Hom T X Z := compose m g f

-- ALIGN: STACONFDA-KLEISLI-RETURN.
theorem realize_ret (X : Model) :
    realize m (ret m X) = 𝟙 (object m X) :=
  (realize m).apply_symm_apply _

-- ALIGN: STACONFDA-KLEISLI-COMPOSE.
theorem realize_compose (g : Hom T Y Z) (f : Hom T X Y) :
    realize m (compose m g f) = realize m f ≫ realize m g :=
  (realize m).apply_symm_apply _

-- ALIGN: STACONFDA-KLEISLI-LEFT.
theorem left_identity (f : Hom T X Y) : compose m (ret m Y) f = f := by
  apply (realize m).injective
  rw [realize_compose, realize_ret, Category.comp_id]

-- ALIGN: STACONFDA-KLEISLI-RIGHT.
theorem right_identity (f : Hom T X Y) : compose m f (ret m X) = f := by
  apply (realize m).injective
  rw [realize_compose, realize_ret, Category.id_comp]

-- ALIGN: STACONFDA-KLEISLI-ASSOC.
theorem associative (h : Hom T Y Z) (g : Hom T X Y) (f : Hom T W X) :
    compose m h (compose m g f) = compose m (compose m h g) f := by
  apply (realize m).injective
  simp only [realize_compose, Category.assoc]

-- ALIGN: STACONFDA-KLEISLI-BIND.
theorem bind_order (f : Hom T X Y) (g : Hom T Y Z) : bind m f g = compose m g f := rfl

-- ALIGN: STACONFDA-KLEISLI-EVAL-RETURN.
theorem eval_return {S : StableAtlasFamily} (x : Report X S) :
    evaluate (X := X) (Y := m.monad.obj X) (realize m (ret m X)) x = evaluate (m.pure X) x := by
  rw [realize_ret]
  rfl

-- ALIGN: STACONFDA-KLEISLI-EVAL-COMP.
theorem eval_compose (g : Hom T Y Z) (f : Hom T X Y)
    {S : StableAtlasFamily} (x : Report X S) :
    evaluate (X := X) (Y := m.monad.obj Z) (realize m (compose m g f)) x =
      evaluate (m.join Z) (evaluate (m.fmap (X := Y) (Y := m.monad.obj Z) (realize m g))
        (evaluate (X := X) (Y := m.monad.obj Y) (realize m f) x)) := by
  rw [realize_compose]
  rfl

theorem eval_identity (f : Hom id X Y) (g : Hom id Y Z)
    {S : StableAtlasFamily} (x : Report X S) :
    apply (bind Effect.identity.toMonadPackage f g) x = apply g (apply f x) := rfl

end
end Datra.Executable.StableConfederalDataKleisli
