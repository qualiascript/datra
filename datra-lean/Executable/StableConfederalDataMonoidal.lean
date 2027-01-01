import Executable.HorizontalSum.Coherence

namespace Datra.Executable.StableConfederalDataMonoidal

open CategoryTheory MonoidalCategory
open HorizontalSum (Model)
open Datra.Semantics (StableAtlasFamily StaConfDaInc)

noncomputable section

attribute [local instance] Model.symmetric

/-- The second operation takes its actual source and target objects. -/
-- ALIGN: STACONFDA-MONAD-FUNCTOR.
def endofunctor (obj : Model → Model)
    (arrow : ∀ {X Y}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (identity : ∀ X, arrow (𝟙 X) = 𝟙 (obj X))
    (composition : ∀ {X Y Z} (g : Y ⟶ Z) (f : X ⟶ Y),
      arrow (f ≫ g) = arrow f ≫ arrow g) : Model ⥤ Model where
  obj := obj
  map := arrow
  map_id := identity
  map_comp f g := composition g f

/-- Multiple packages may share an object action. Each run chooses its
entire monad, including the arrow action, unit, multiplication and Fubini
map. Monoidality ties both natural transformations to that same map. -/
structure Effect (T : Model → Model) where
  monad : CategoryTheory.Monad Model
  object_eq : monad.obj = T
  fubini : monad.toFunctor.LaxBraided
  unit : letI := fubini
         monad.η.IsMonoidal
  multiplication : letI := fubini
                   monad.μ.IsMonoidal

variable {T : Model → Model} {X Y Z : Model}

namespace Effect

variable (m : Effect T)

-- ALIGN: STACONFDA-MONAD-PURE.
def pure (X : Model) : X ⟶ m.monad.obj X := m.monad.η.app X

-- ALIGN: STACONFDA-MONAD-FMAP.
def fmap (a : X ⟶ Y) : m.monad.obj X ⟶ m.monad.obj Y := m.monad.map a

-- ALIGN: STACONFDA-MONAD-JOIN.
def join (X : Model) : m.monad.obj (m.monad.obj X) ⟶ m.monad.obj X := m.monad.μ.app X

-- ALIGN: STACONFDA-MONAD-FUNCTOR-IDENTITY.
theorem fmap_identity (X : Model) : m.fmap (𝟙 X) = 𝟙 (m.monad.obj X) :=
  m.monad.map_id X

-- ALIGN: STACONFDA-MONAD-FUNCTOR-COMP.
theorem fmap_comp (g : Y ⟶ Z) (f : X ⟶ Y) :
    m.fmap (f ≫ g) = m.fmap f ≫ m.fmap g :=
  m.monad.map_comp f g

-- ALIGN: STACONFDA-MONAD-PURE-NATURAL.
theorem pure_natural (f : X ⟶ Y) :
    f ≫ m.pure Y = m.pure X ≫ m.fmap f := m.monad.η.naturality f

-- ALIGN: STACONFDA-MONAD-JOIN-NATURAL.
theorem join_natural (f : X ⟶ Y) :
    m.fmap (m.fmap f) ≫ m.join Y = m.join X ≫ m.fmap f := m.monad.μ.naturality f

-- ALIGN: STACONFDA-MONAD-LEFT.
theorem left_identity (X : Model) :
    m.pure (m.monad.obj X) ≫ m.join X = 𝟙 (m.monad.obj X) := m.monad.left_unit X

-- ALIGN: STACONFDA-MONAD-RIGHT.
theorem right_identity (X : Model) :
    m.fmap (m.pure X) ≫ m.join X = 𝟙 (m.monad.obj X) := m.monad.right_unit X

-- ALIGN: STACONFDA-MONAD-ASSOC.
theorem associativity (X : Model) :
    m.fmap (m.join X) ≫ m.join X = m.join (m.monad.obj X) ≫ m.join X := m.monad.assoc X

/-- First compute, then map the continuation into the effect, then join. -/
-- ALIGN: STACONFDA-MONAD-BIND.
def bind (compute : X ⟶ m.monad.obj Y) (next : Y ⟶ m.monad.obj Z) :
    X ⟶ m.monad.obj Z :=
  compute ≫ m.fmap next ≫ m.join Z

-- ALIGN: STACONFDA-MONAD-FUBINI.
def combine (X Y : Model) :
    m.monad.obj X ⊗ m.monad.obj Y ⟶ m.monad.obj (X ⊗ Y) :=
  m.fubini.μ X Y

-- ALIGN: STACONFDA-MONAD-FUBINI-NATURAL.
@[reassoc] theorem combine_natural {W : Model} (f : X ⟶ Y) (g : Z ⟶ W) :
    (m.fmap f ⊗ₘ m.fmap g) ≫ m.combine Y W =
      m.combine X Z ≫ m.fmap (f ⊗ₘ g) := by
  letI := m.fubini
  exact Functor.LaxMonoidal.μ_natural m.monad.toFunctor f g

-- ALIGN: STACONFDA-MONAD-COMMUTES.
theorem commutativity (X Y : Model) :
    m.combine X Y ≫ m.fmap (β_ X Y).hom =
      (β_ (m.monad.obj X) (m.monad.obj Y)).hom ≫ m.combine Y X :=
  m.fubini.braided X Y

-- ALIGN: STACONFDA-MONAD-FUBINI-ASSOC.
theorem combine_assoc (X Y Z : Model) :
    m.combine X Y ▷ m.monad.obj Z ≫ m.combine (X ⊗ Y) Z ≫ m.fmap (α_ X Y Z).hom =
      (α_ (m.monad.obj X) (m.monad.obj Y) (m.monad.obj Z)).hom ≫
        m.monad.obj X ◁ m.combine Y Z ≫ m.combine X (Y ⊗ Z) :=
  m.fubini.associativity X Y Z

-- ALIGN: STACONFDA-MONAD-FUBINI-PURE.
theorem combine_pure (X Y : Model) :
    (m.pure X ⊗ₘ m.pure Y) ≫ m.combine X Y = m.pure (X ⊗ Y) := by
  letI := m.fubini
  exact (m.unit.tensor X Y).symm.trans (Category.id_comp _)

-- ALIGN: STACONFDA-MONAD-FUBINI-JOIN.
theorem combine_join (X Y : Model) :
    (m.join X ⊗ₘ m.join Y) ≫ m.combine X Y =
      m.combine (m.monad.obj X) (m.monad.obj Y) ≫
        m.fmap (m.combine X Y) ≫ m.join (X ⊗ Y) := by
  letI := m.fubini
  rw [← Category.assoc]
  exact (m.multiplication.tensor X Y).symm


/-- Independent Kleisli computations can run in parallel before or
after sequencing. Naturality moves the two continuations past Fubini,
then monoidality of join combines their multiplications. -/
-- ALIGN: STACONFDA-MONAD-INTERCHANGE.
theorem interchange {X' Y' Z' : Model}
    (f : X ⟶ m.monad.obj Y) (g : X' ⟶ m.monad.obj Y')
    (a : Y ⟶ m.monad.obj Z) (b : Y' ⟶ m.monad.obj Z') :
    m.bind ((f ⊗ₘ g) ≫ m.combine Y Y') ((a ⊗ₘ b) ≫ m.combine Z Z') =
      (m.bind f a ⊗ₘ m.bind g b) ≫ m.combine Z Z' := by
  simp only [bind, fmap_comp, Category.assoc]
  rw [← m.combine_natural_assoc, ← m.combine_join,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

/-- An inhabitant with the same observable behavior as one layer of the
identity wrapper after unwrapping. -/
def identity : Effect id where
  monad := CategoryTheory.Monad.id Model
  object_eq := rfl
  fubini := inferInstanceAs (CategoryTheory.Functor.LaxBraided (𝟭 Model))
  unit := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 Model)))
  multiplication := inferInstanceAs (NatTrans.IsMonoidal (Functor.leftUnitor (𝟭 Model)).hom)

end Effect

/-- Evaluate at one stable Atlas family using the original report. -/
abbrev Report (X : Model) (S : StableAtlasFamily) :=
  (StaConfDaInc.obj (Model.view.obj X)).obj (Opposite.op S)

def evaluate (f : X ⟶ Y) {S : StableAtlasFamily} (x : Report X S) : Report Y S :=
  (StaConfDaInc.map (Model.view.map f)).app _ x

-- ALIGN: STACONFDA-MONAD-EVALUATE.
theorem bind_evaluate (m : Effect T) (compute : X ⟶ m.monad.obj Y)
    (next : Y ⟶ m.monad.obj Z) {S : StableAtlasFamily} (x : Report X S) :
    evaluate (m.bind compute next) x =
      evaluate (m.join Z) (evaluate (m.fmap next) (evaluate compute x)) := rfl

end
end Datra.Executable.StableConfederalDataMonoidal
