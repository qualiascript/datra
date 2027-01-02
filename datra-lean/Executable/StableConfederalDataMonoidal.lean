import Executable.HorizontalSum.Coherence

namespace Datra.Executable.StableConfederalDataMonoidal

open CategoryTheory MonoidalCategory
open HorizontalSum (Model)
open Datra.Semantics (StableAtlasFamily StaConfDaInc)

noncomputable section

attribute [local instance] Model.symmetric

variable {T : Model → Model} {X Y Z : Model}

/-- Evaluate at one stable Atlas family using the original report. -/
abbrev Report (X : Model) (S : StableAtlasFamily) :=
  (StaConfDaInc.obj (Model.view.obj X)).obj (Opposite.op S)

def evaluate (f : X ⟶ Y) {S : StableAtlasFamily} (x : Report X S) : Report Y S :=
  (StaConfDaInc.map (Model.view.map f)).app _ x

/-- Compare both paths on every report, including non-identity surveys. -/
def AgreeOnReports {A B : Model} (f g : A ⟶ B) : Prop :=
  ∀ S (p : Report A S), evaluate f p = evaluate g p

/-- A natural transformation is determined by its value on every report. -/
theorem report_ext {f g : X ⟶ Y}
    (h : AgreeOnReports f g) : f = g := by
  apply Model.view.map_injective
  apply StaConfDaInc.map_injective
  apply NatTrans.ext
  funext S
  exact ConcreteCategory.hom_ext _ _ (h S.unop)

theorem agreeOnReports_iff {f g : X ⟶ Y} : AgreeOnReports f g ↔ f = g :=
  ⟨report_ext, fun e _ p => congrArg (fun h => evaluate h p) e⟩

/-- The arrow action preserves identity and composition at each input. -/
-- ALIGN: STACONFDA-MONAD-FUNCTOR.
def endofunctor (obj : Model → Model)
    (arrow : ∀ {X Y}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (identity : ∀ X S (p : Report (obj X) S), evaluate (arrow (𝟙 X)) p = p)
    (composition : ∀ {X Y Z} (g : Y ⟶ Z) (f : X ⟶ Y) S (p : Report (obj X) S),
      evaluate (arrow (f ≫ g)) p = evaluate (arrow g) (evaluate (arrow f) p)) : Model ⥤ Model where
  obj := obj
  map := arrow
  map_id X := report_ext (identity X)
  map_comp f g := report_ext (composition g f)

/-- Sequencing needs only the monad at the chosen object action. -/
structure MonadPackage (T : Model → Model) where
  monad : CategoryTheory.Monad Model
  object_eq : monad.obj = T

/-- Construct the monad from the five pointwise laws checked on the
stored unit, multiplication and arrow action. -/
def MonadPackage.ofReports (F : Model ⥤ Model)
    (unit : ∀ X, X ⟶ F.obj X)
    (join : ∀ X, F.obj (F.obj X) ⟶ F.obj X)
    (unitNatural : ∀ {X Y} (f : X ⟶ Y) S (p : Report X S),
      evaluate (unit Y) (evaluate f p) = evaluate (F.map f) (evaluate (unit X) p))
    (joinNatural : ∀ {X Y} (f : X ⟶ Y) S (p : Report (F.obj (F.obj X)) S),
      evaluate (join Y) (evaluate (F.map (F.map f)) p) =
        evaluate (F.map f) (evaluate (join X) p))
    (left : ∀ X S (p : Report (F.obj X) S),
      evaluate (join X) (evaluate (unit (F.obj X)) p) = p)
    (right : ∀ X S (p : Report (F.obj X) S),
      evaluate (join X) (evaluate (F.map (unit X)) p) = p)
    (assoc : ∀ X S (p : Report (F.obj (F.obj (F.obj X))) S),
      evaluate (join X) (evaluate (F.map (join X)) p) =
        evaluate (join X) (evaluate (join (F.obj X)) p)) : MonadPackage F.obj where
  monad := {
    toFunctor := F
    η := { app := unit, naturality := fun _ _ f => report_ext (unitNatural f) }
    μ := { app := join, naturality := fun _ _ f => report_ext (joinNatural f) }
    left_unit := fun X => report_ext (left X)
    right_unit := fun X => report_ext (right X)
    assoc := fun X => report_ext (assoc X) }
  object_eq := rfl

/-- The comparison and its monoidal unit and multiplication share this monad. -/
structure Effect (T : Model → Model) extends MonadPackage T where
  fubini : monad.toFunctor.LaxBraided
  unit : letI := fubini
         monad.η.IsMonoidal
  multiplication : letI := fubini
                   monad.μ.IsMonoidal

namespace MonadPackage

variable (m : MonadPackage T)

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

end MonadPackage

namespace Effect

/-- The comparison consumes two computations and returns one computation
of a Day value. Its source and target use the same object action. -/
abbrev Comparison (m : MonadPackage T) :=
  ∀ X Y : Model, m.monad.obj X ⊗ m.monad.obj Y ⟶ m.monad.obj (X ⊗ Y)

/-- The unit comparison is fixed by return at the represented empty family.
A single naturality square allows either argument to stay fixed. -/
structure ComparisonLaws (m : MonadPackage T) (c : Comparison m) : Prop where
  natural : ∀ {X Y Z W : Model} (f : X ⟶ Y) (g : Z ⟶ W),
    AgreeOnReports ((m.fmap f ⊗ₘ m.fmap g) ≫ c Y W) (c X Z ≫ m.fmap (f ⊗ₘ g))
  left : ∀ X, AgreeOnReports (λ_ (m.monad.obj X)).hom
    (m.pure (𝟙_ Model) ▷ m.monad.obj X ≫ c (𝟙_ Model) X ≫ m.fmap (λ_ X).hom)
  right : ∀ X, AgreeOnReports (ρ_ (m.monad.obj X)).hom
    (m.monad.obj X ◁ m.pure (𝟙_ Model) ≫ c X (𝟙_ Model) ≫ m.fmap (ρ_ X).hom)
  assoc : ∀ X Y Z, AgreeOnReports (c X Y ▷ m.monad.obj Z ≫ c (X ⊗ Y) Z ≫ m.fmap (α_ X Y Z).hom)
    ((α_ (m.monad.obj X) (m.monad.obj Y) (m.monad.obj Z)).hom ≫
      m.monad.obj X ◁ c Y Z ≫ c X (Y ⊗ Z))
  braid : ∀ X Y, AgreeOnReports (c X Y ≫ m.fmap (β_ X Y).hom)
    ((β_ (m.monad.obj X) (m.monad.obj Y)).hom ≫ c Y X)
  unit : ∀ X Y, AgreeOnReports ((m.pure X ⊗ₘ m.pure Y) ≫ c X Y) (m.pure (X ⊗ Y))
  join : ∀ X Y, AgreeOnReports ((m.join X ⊗ₘ m.join Y) ≫ c X Y)
    (c (m.monad.obj X) (m.monad.obj Y) ≫ m.fmap (c X Y) ≫ m.join (X ⊗ Y))

/-- Construct the lax braided functor on the selected monad. The equation
for multiplication at the tensor unit follows from the monad right unit. -/
def ofReports (m : MonadPackage T) (c : Comparison m) (laws : ComparisonLaws m c) :
    Effect T := by
  letI b : m.monad.toFunctor.LaxBraided := {
    ε := m.pure (𝟙_ Model)
    μ := c
    μ_natural_left := fun {_ _} f Z => by
      simpa only [m.fmap_identity, tensorHom_id] using
        report_ext (laws.natural f (𝟙 Z))
    μ_natural_right := fun {_ _} Z f => by
      simpa only [m.fmap_identity, id_tensorHom] using
        report_ext (laws.natural (𝟙 Z) f)
    associativity := fun X Y Z => report_ext (laws.assoc X Y Z)
    left_unitality := fun X => report_ext (laws.left X)
    right_unitality := fun X => report_ext (laws.right X)
    braided := fun X Y => report_ext (laws.braid X Y) }
  exact { toMonadPackage := m
          fubini := b
          unit := {
            unit := Category.id_comp _
            tensor := fun X Y => (Category.id_comp _).trans (report_ext (laws.unit X Y)).symm }
          multiplication := {
            unit := by
              change (m.pure (𝟙_ Model) ≫ m.fmap (m.pure (𝟙_ Model))) ≫ m.join (𝟙_ Model) = _
              rw [Category.assoc, m.right_identity, Category.comp_id]
              rfl
            tensor := fun X Y => by
              change (c (m.monad.obj X) (m.monad.obj Y) ≫ m.fmap (c X Y)) ≫ m.join (X ⊗ Y) = _
              rw [Category.assoc]
              exact (report_ext (laws.join X Y)).symm } }

variable (m : Effect T)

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

/-- The monoidal unit axiom identifies the functor's unit with return.
All seven diagrams can therefore be recovered on the given reports. -/
theorem reports : ComparisonLaws m.toMonadPackage m.combine := by
  have h : m.fubini.ε = m.pure (𝟙_ Model) := by
    letI := m.fubini
    exact m.unit.unit.symm.trans (Category.id_comp _)
  exact {
    natural := fun f g => agreeOnReports_iff.mpr (m.combine_natural f g)
    left := fun X => agreeOnReports_iff.mpr (by
      rw [← h]
      exact m.fubini.left_unitality X)
    right := fun X => agreeOnReports_iff.mpr (by
      rw [← h]
      exact m.fubini.right_unitality X)
    assoc := fun X Y Z => agreeOnReports_iff.mpr (m.combine_assoc X Y Z)
    braid := fun X Y => agreeOnReports_iff.mpr (m.commutativity X Y)
    unit := fun X Y => agreeOnReports_iff.mpr (m.combine_pure X Y)
    join := fun X Y => agreeOnReports_iff.mpr (m.combine_join X Y) }

/-- Independent Kleisli computations can run in parallel before or
after sequencing. Naturality moves the two continuations past Fubini,
then monoidality of join combines their multiplications. -/
-- ALIGN: STACONFDA-MONAD-INTERCHANGE.
theorem interchange {X' Y' Z' : Model}
    (f : X ⟶ m.monad.obj Y) (g : X' ⟶ m.monad.obj Y')
    (a : Y ⟶ m.monad.obj Z) (b : Y' ⟶ m.monad.obj Z') :
    m.bind ((f ⊗ₘ g) ≫ m.combine Y Y') ((a ⊗ₘ b) ≫ m.combine Z Z') =
      (m.bind f a ⊗ₘ m.bind g b) ≫ m.combine Z Z' := by
  simp only [MonadPackage.bind, MonadPackage.fmap_comp, Category.assoc]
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

-- ALIGN: STACONFDA-MONAD-EVALUATE.
theorem bind_evaluate (m : MonadPackage T) (compute : X ⟶ m.monad.obj Y)
    (next : Y ⟶ m.monad.obj Z) {S : StableAtlasFamily} (x : Report X S) :
    evaluate (m.bind compute next) x =
      evaluate (m.join Z) (evaluate (m.fmap next) (evaluate compute x)) := rfl

end
end Datra.Executable.StableConfederalDataMonoidal
