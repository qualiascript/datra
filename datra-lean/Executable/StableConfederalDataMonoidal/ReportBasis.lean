import Executable.StableConfederalDataMonoidal

namespace Datra.Executable.StableConfederalDataMonoidal

open CategoryTheory MonoidalCategory
open HorizontalSum (Model)

noncomputable section

attribute [local instance] Model.symmetric

variable {T : Model → Model}

/- Generators for the seven Fubini diagrams. Each criterion is equivalent
to the corresponding field of `Effect.ComparisonLaws`. -/
namespace ReportBasis

open HorizontalSum Opposite Datra.Semantics

variable {S L M R : StableAtlasFamily} {X Y Z W : Model} {F G H F' G' : StaConfDa}

def restrict (u : S ⟶ L) (x : Report X L) : Report X S :=
  (StaConfDaInc.obj (Model.view.obj X)).map u.op x

theorem eval_restrict (f : X ⟶ Y) (u : S ⟶ L) (x : Report X L) :
    evaluate f (restrict u x) = restrict u (evaluate f x) :=
  congrFun ((StaConfDaInc.map (Model.view.map f)).naturality u.op) x

/-- The report constructed by `horizontalSumValue`, with the identity survey. -/
-- ALIGN: STACONFDA-MONAD-PAIR.
def pair (x : Report X L) (y : Report Y R) : Report (X ⊗ Y) (L ⊗ R) :=
  introduce (F := Model.view.obj X) (G := Model.view.obj Y) (𝟙 (L ⊗ R)) x y

/-- Every report is a restriction from at least one chosen input. -/
structure Family (X : Model) where
  Index : Type 3
  office : Index → StableAtlasFamily
  value : ∀ i, Report X (office i)
  covers : ∀ {S} (x : Report X S), ∃ i, ∃ u : S ⟶ office i, restrict u (value i) = x

def all (X : Model) : Family X where
  Index := Σ S, Report X S
  office := Sigma.fst
  value := Sigma.snd
  covers {S} x := by
    refine ⟨⟨S, x⟩, 𝟙 S, ?_⟩
    exact congrFun ((StaConfDaInc.obj (Model.view.obj X)).map_id (op S)) x

/-- The identity path at the empty Atlas family generates the represented unit. -/
-- ALIGN: STACONFDA-MONAD-EMPTY.
def emptyPoint : Report (𝟙_ Model) stableAtlasUnit := ULift.up (𝟙 stableAtlasUnit)

def empty : Family (𝟙_ Model) where
  Index := PUnit
  office _ := stableAtlasUnit
  value _ := emptyPoint
  covers {S} x := by
    change ULift (S ⟶ stableAtlasUnit) at x
    refine ⟨PUnit.unit, x.down, ?_⟩
    change ULift.up (x.down ≫ 𝟙 _) = x
    rw [Category.comp_id]

/-- Move both restrictions into the survey before pairing the inputs. -/
def Family.tensor (a : Family X) (b : Family Y) : Family (X ⊗ Y) where
  Index := a.Index × b.Index
  office i := a.office i.1 ⊗ b.office i.2
  value i := pair (a.value i.1) (b.value i.2)
  covers {S} x := by
    change Value (Model.view.obj X) (Model.view.obj Y) S at x
    induction x using Quot.inductionOn with
    | _ g =>
      obtain ⟨i, u, hu⟩ := a.covers g.first
      obtain ⟨j, v, hv⟩ := b.covers g.second
      refine ⟨(i, j), g.survey ≫ (u ⊗ₘ v), ?_⟩
      change introduce (F := Model.view.obj X) (G := Model.view.obj Y)
        ((g.survey ≫ (u ⊗ₘ v)) ≫ 𝟙 _) (a.value i) (b.value j) = Quot.mk _ g
      rw [Category.comp_id]
      refine (Quot.sound (Move.restrict (F := Model.view.obj X) (G := Model.view.obj Y)
        g.survey u v (a.value i) (b.value j))).trans ?_
      change Quot.mk _ (Generator.mk g.left g.right g.survey
        (restrict u (a.value i)) (restrict v (b.value j))) = _
      rw [hu, hv]

def Family.tests (a : Family X) (f g : X ⟶ Y) : Prop :=
  ∀ i, evaluate f (a.value i) = evaluate g (a.value i)

theorem Family.tests_iff (a : Family X) {f g : X ⟶ Y} : a.tests f g ↔ f = g := by
  refine ⟨fun h => report_ext ?_, fun e i => congrArg (fun k => evaluate k (a.value i)) e⟩
  intro S x
  obtain ⟨i, u, rfl⟩ := a.covers x
  rw [eval_restrict, eval_restrict, h i]

/-- A comparison followed by the image of a structural arrow can be
tested against every compatible pair of maps to a common codomain. -/
theorem structural_iff (m : MonadPackage T) (a : Family X) (b : Family Y)
    (f : X ⟶ m.monad.obj Y) (s : Y ⟶ Z) (g : X ⟶ m.monad.obj Z) :
    f ≫ m.fmap s = g ↔
      ∀ (D : Model) (l : Y ⟶ D) (r : Z ⟶ D), b.tests l (s ≫ r) →
        a.tests (f ≫ m.fmap l) (g ≫ m.fmap r) := by
  simp only [Family.tests_iff]
  constructor
  · intro h D l r hl
    rw [hl, m.fmap_comp, ← Category.assoc, h]
  · intro h
    simpa only [m.fmap_identity, Category.comp_id] using h Z s (𝟙 Z) (Category.comp_id _).symm

/- Resolve the comparison maps through the universal Day unit, keeping the
structural arrows in the category of Atlas families explicit. -/
attribute [local instance] I_dayConvolutionUnit

abbrev Input (F : StaConfDa) (L : StableAtlasFamily) := (StaConfDaInc.obj F).obj (op L)

def insert (x : Input F L) (y : Input G R) : Input (F ⊗ G) (L ⊗ R) :=
  (dayUnit F G).app (op L, op R) (x, y)

def applyAt (f : F ⟶ G) (x : Input F L) : Input G L :=
  (StaConfDaInc.map f).app _ x

def along (u : L ⟶ R) (x : Input F R) : Input F L :=
  (StaConfDaInc.obj F).map u.op x

theorem map_insert (a : F ⟶ F') (b : G ⟶ G') (x : Input F L) (y : Input G R) :
    applyAt (a ⊗ₘ b) (insert x y) = insert (applyAt a x) (applyAt b y) := by
  unfold applyAt
  rw [staConfDaInc_map_tensorHom]
  exact congrFun (DayConvolution.unit_app_map_app
    (StaConfDaInc.map a) (StaConfDaInc.map b) (op L) (op R)) (x, y)

theorem assoc_insert (x : Input F L) (y : Input G M) (z : Input H R) :
    applyAt (α_ F G H).hom (insert (insert x y) z) =
      along (α_ L M R).hom (insert x (insert y z)) := by
  unfold applyAt
  rw [staConfDaInc_map_associator_hom]
  exact congrFun (DayConvolution.associator_hom_unit_unit
    (StaConfDaInc.obj F) (StaConfDaInc.obj G) (StaConfDaInc.obj H)
    (op L) (op M) (op R)) ((x, y), z)

theorem braid_insert (x : Input F L) (y : Input G R) :
    applyAt (β_ F G).hom (insert x y) =
      along (β_ L R).hom (insert y x) := by
  change (StaConfDaInc.map (staConfDaBraiding F G).hom).app _ _ = _
  rw [staConfDaInc_map_braiding_hom]
  exact congrFun (DayConvolution.unit_app_braiding_hom_app
    (StaConfDaInc.obj F) (StaConfDaInc.obj G) (op L) (op R)) (x, y)

def one : Input (𝟙_ StaConfDa) stableAtlasUnit :=
  DayConvolutionUnit.can (F := StaConfDaInc.obj I) PUnit.unit

theorem left_insert (x : Input F L) :
    applyAt (λ_ F).hom (insert one x) = along (λ_ L).hom x := by
  have e : StaConfDaInc.map (λ_ F).hom =
      (DayConvolutionUnit.leftUnitor (StaConfDaInc.obj I) (StaConfDaInc.obj F)).hom := by
    simpa [StaConfDaInc, staConfDaLawful] using
      (LawfulDayConvolutionMonoidalCategoryStruct.ι_map_leftUnitor_hom_eq_leftUnitor_hom
        StableAtlasFamilyᵒᵖ (Type 3) StaConfDa F)
  unfold applyAt
  rw [e]
  exact congrFun (DayConvolutionUnit.leftUnitor_hom_unit_app
    (StaConfDaInc.obj I) (StaConfDaInc.obj F) (op L)) (PUnit.unit, x)

theorem right_insert (x : Input F L) :
    applyAt (ρ_ F).hom (insert x one) = along (ρ_ L).hom x := by
  have e : StaConfDaInc.map (ρ_ F).hom =
      (DayConvolutionUnit.rightUnitor (StaConfDaInc.obj I) (StaConfDaInc.obj F)).hom := by
    simpa [StaConfDaInc, staConfDaLawful] using
      (LawfulDayConvolutionMonoidalCategoryStruct.ι_map_rightUnitor_hom_eq_rightUnitor_hom
        StableAtlasFamilyᵒᵖ (Type 3) StaConfDa F)
  unfold applyAt
  rw [e]
  exact congrFun (DayConvolutionUnit.rightUnitor_hom_unit_app
    (StaConfDaInc.obj I) (StaConfDaInc.obj F) (op L)) (x, PUnit.unit)

open Model (view compareUnit)

theorem apply_comp (f : F ⟶ G) (g : G ⟶ H) (x : Input F L) :
    applyAt (f ≫ g) x = applyAt g (applyAt f x) := by
  unfold applyAt
  rw [StaConfDaInc.map_comp]
  rfl

theorem apply_id (x : Input F L) : applyAt (𝟙 F) x = x := by
  unfold applyAt
  rw [StaConfDaInc.map_id]
  rfl

theorem apply_along (f : F ⟶ G) (u : L ⟶ R) (x : Input F R) :
    applyAt f (along u x) = along u (applyAt f x) :=
  congrFun ((StaConfDaInc.map f).naturality u.op) x

theorem compare_pair (x : Report X L) (y : Report Y R) :
    applyAt (Model.compare X Y).hom (pair x y) =
      insert (F := view.obj X) (G := view.obj Y) x y :=
  FunctorToTypes.map_id_apply (convolution (view.obj X) (view.obj Y))
    ((dayUnit (view.obj X) (view.obj Y)).app (op L, op R) (x, y))

theorem compare_insert (x : Report X L) (y : Report Y R) :
    applyAt (Model.compare X Y).inv (insert (F := view.obj X) (G := view.obj Y) x y) =
      pair x y :=
  fromDay_unit L R x y

theorem compare_empty : applyAt compareUnit.hom emptyPoint = one :=
  StableConfederalData.EmptyMap.toDay_identity

theorem eval_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Report X L) :
    evaluate (f ≫ g) x = evaluate g (evaluate f x) := rfl

theorem eval_tensor (a : X ⟶ Y) (b : Z ⟶ W) (x : Report X L) (y : Report Z R) :
    evaluate (a ⊗ₘ b) (pair x y) = pair (evaluate a x) (evaluate b y) := by
  unfold evaluate
  rw [Model.tensor_map]
  rfl

theorem eval_left (x : Report X L) :
    evaluate (λ_ X).hom (pair emptyPoint x) = restrict (λ_ L).hom x := by
  change applyAt (((Model.compare Model.empty X).hom ≫ (compareUnit.hom ⊗ₘ 𝟙 (view.obj X))) ≫
    (λ_ (view.obj X)).hom) (pair emptyPoint x) = _
  rw [apply_comp, apply_comp, compare_pair, map_insert, compare_empty, apply_id, left_insert]
  rfl

theorem eval_right (x : Report X L) :
    evaluate (ρ_ X).hom (pair x emptyPoint) = restrict (ρ_ L).hom x := by
  change applyAt (((Model.compare X Model.empty).hom ≫ (𝟙 (view.obj X) ⊗ₘ compareUnit.hom)) ≫
    (ρ_ (view.obj X)).hom) (pair x emptyPoint) = _
  rw [apply_comp, apply_comp, compare_pair, map_insert, compare_empty, apply_id, right_insert]
  rfl

theorem eval_assoc (x : Report X L) (y : Report Y M) (z : Report Z R) :
    evaluate (α_ X Y Z).hom (pair (pair x y) z) =
      restrict (α_ L M R).hom (pair x (pair y z)) := by
  change applyAt (((Model.compare (X ⊗ Y) Z).hom ≫
    ((Model.compare X Y).hom ⊗ₘ 𝟙 (view.obj Z))) ≫
    (α_ (view.obj X) (view.obj Y) (view.obj Z)).hom ≫
      (𝟙 (view.obj X) ⊗ₘ (Model.compare Y Z).inv) ≫ (Model.compare X (Y ⊗ Z)).inv)
      (pair (pair x y) z) = _
  simp only [apply_comp, compare_pair, map_insert, apply_id, assoc_insert,
    apply_along, compare_insert]
  rfl

theorem eval_braid (x : Report X L) (y : Report Y R) :
    evaluate (β_ X Y).hom (pair x y) = restrict (β_ L R).hom (pair y x) := by
  change applyAt (view.map (view.preimage ((Model.compare X Y).hom ≫
    (β_ (view.obj X) (view.obj Y)).hom ≫ (Model.compare Y X).inv))) (pair x y) = _
  rw [view.map_preimage, apply_comp, apply_comp, compare_pair, braid_insert,
    apply_along, compare_insert]
  rfl

theorem eval_whiskerLeft (f : Y ⟶ Z) (x : Report X L) (y : Report Y R) :
    evaluate (X ◁ f) (pair x y) = pair x (evaluate f y) := by
  rw [← id_tensorHom, eval_tensor]
  rfl

theorem eval_whiskerRight (f : X ⟶ Y) (x : Report X L) (y : Report Z R) :
    evaluate (f ▷ Z) (pair x y) = pair (evaluate f x) y := by
  rw [← tensorHom_id, eval_tensor]
  rfl

theorem left_tests {f g : 𝟙_ Model ⊗ X ⟶ W} :
    (empty.tensor (all X)).tests f g ↔
      ∀ L (x : Report X L), evaluate f (pair emptyPoint x) = evaluate g (pair emptyPoint x) := by
  exact ⟨fun h L x => h (PUnit.unit, ⟨L, x⟩), fun h i => h i.2.1 i.2.2⟩

theorem right_tests {f g : X ⊗ 𝟙_ Model ⟶ W} :
    ((all X).tensor empty).tests f g ↔
      ∀ L (x : Report X L), evaluate f (pair x emptyPoint) = evaluate g (pair x emptyPoint) := by
  exact ⟨fun h L x => h (⟨L, x⟩, PUnit.unit), fun h i => h i.1.1 i.1.2⟩

theorem assoc_tests {f g : (X ⊗ Y) ⊗ Z ⟶ W} :
    (((all X).tensor (all Y)).tensor (all Z)).tests f g ↔
      ∀ L (x : Report X L) M (y : Report Y M) R (z : Report Z R),
        evaluate f (pair (pair x y) z) = evaluate g (pair (pair x y) z) := by
  exact ⟨fun h L x M y R z => h ((⟨L, x⟩, ⟨M, y⟩), ⟨R, z⟩),
    fun h i => h i.1.1.1 i.1.1.2 i.1.2.1 i.1.2.2 i.2.1 i.2.2⟩

theorem pair_tests {f g : X ⊗ Y ⟶ W} :
    ((all X).tensor (all Y)).tests f g ↔
      ∀ L (x : Report X L) R (y : Report Y R), evaluate f (pair x y) = evaluate g (pair x y) := by
  exact ⟨fun h L x R y => h (⟨L, x⟩, ⟨R, y⟩), fun h i => h i.1.1 i.1.2 i.2.1 i.2.2⟩

variable (m : MonadPackage T) (c : Effect.Comparison m)

/-- Combine computations at their own offices, using the identity survey. -/
def combine (x : Report (m.monad.obj X) L) (y : Report (m.monad.obj Y) R) :
    Report (m.monad.obj (X ⊗ Y)) (L ⊗ R) := evaluate (c X Y) (pair x y)

theorem natural_iff (f : X ⟶ Y) (g : Z ⟶ W) :
    AgreeOnReports ((m.fmap f ⊗ₘ m.fmap g) ≫ c Y W) (c X Z ≫ m.fmap (f ⊗ₘ g)) ↔
      ∀ L (p : Report (m.monad.obj X) L) R (q : Report (m.monad.obj Z) R),
        combine m c (evaluate (m.fmap f) p) (evaluate (m.fmap g) q) =
          evaluate (m.fmap (f ⊗ₘ g)) (combine m c p q) := by
  rw [agreeOnReports_iff, ← ((all (m.monad.obj X)).tensor (all (m.monad.obj Z))).tests_iff]
  simp only [pair_tests, eval_comp, eval_tensor, combine]

theorem pure_iff (X Y : Model) :
    AgreeOnReports ((m.pure X ⊗ₘ m.pure Y) ≫ c X Y) (m.pure (X ⊗ Y)) ↔
      ∀ L (x : Report X L) R (y : Report Y R),
        combine m c (evaluate (m.pure X) x) (evaluate (m.pure Y) y) =
          evaluate (m.pure (X ⊗ Y)) (pair x y) := by
  rw [agreeOnReports_iff, ← ((all X).tensor (all Y)).tests_iff]
  simp only [pair_tests, eval_comp, eval_tensor, combine]

theorem join_iff (X Y : Model) :
    AgreeOnReports ((m.join X ⊗ₘ m.join Y) ≫ c X Y)
      (c (m.monad.obj X) (m.monad.obj Y) ≫ m.fmap (c X Y) ≫ m.join (X ⊗ Y)) ↔
      ∀ L (p : Report (m.monad.obj (m.monad.obj X)) L)
        R (q : Report (m.monad.obj (m.monad.obj Y)) R),
        combine m c (evaluate (m.join X) p) (evaluate (m.join Y) q) =
          evaluate (m.join (X ⊗ Y)) (evaluate (m.fmap (c X Y)) (combine m c p q)) := by
  rw [agreeOnReports_iff, ← ((all (m.monad.obj (m.monad.obj X))).tensor
    (all (m.monad.obj (m.monad.obj Y)))).tests_iff]
  simp only [pair_tests, eval_comp, eval_tensor, combine]

/-- Test a unitor using an arbitrary pair of maps with the same codomain.
Agreement is required at every office before lifting the maps through the monad. -/
-- ALIGN: STACONFDA-MONAD-FUBINI-LEFT.
theorem left_iff (X : Model) :
    AgreeOnReports (λ_ (m.monad.obj X)).hom
      (m.pure (𝟙_ Model) ▷ m.monad.obj X ≫ c (𝟙_ Model) X ≫ m.fmap (λ_ X).hom) ↔
    ∀ (D : Model) (l : 𝟙_ Model ⊗ X ⟶ D) (r : X ⟶ D),
      (∀ L (x : Report X L), evaluate l (pair emptyPoint x) = restrict (λ_ L).hom (evaluate r x)) →
      ∀ L (p : Report (m.monad.obj X) L),
        evaluate (m.fmap l) (combine m c (evaluate (m.pure _) emptyPoint) p) =
          restrict (λ_ L).hom (evaluate (m.fmap r) p) := by
  rw [agreeOnReports_iff, eq_comm, ← Category.assoc,
    structural_iff m (empty.tensor (all (m.monad.obj X))) (empty.tensor (all X))]
  simp only [left_tests, eval_comp, eval_left, eval_whiskerRight, eval_restrict, combine]

-- ALIGN: STACONFDA-MONAD-FUBINI-RIGHT.
theorem right_iff (X : Model) :
    AgreeOnReports (ρ_ (m.monad.obj X)).hom
      (m.monad.obj X ◁ m.pure (𝟙_ Model) ≫ c X (𝟙_ Model) ≫ m.fmap (ρ_ X).hom) ↔
    ∀ (D : Model) (l : X ⊗ 𝟙_ Model ⟶ D) (r : X ⟶ D),
      (∀ L (x : Report X L), evaluate l (pair x emptyPoint) = restrict (ρ_ L).hom (evaluate r x)) →
      ∀ L (p : Report (m.monad.obj X) L),
        evaluate (m.fmap l) (combine m c p (evaluate (m.pure _) emptyPoint)) =
          restrict (ρ_ L).hom (evaluate (m.fmap r) p) := by
  rw [agreeOnReports_iff, eq_comm, ← Category.assoc,
    structural_iff m ((all (m.monad.obj X)).tensor empty) ((all X).tensor empty)]
  simp only [right_tests, eval_comp, eval_right, eval_whiskerLeft, eval_restrict, combine]

theorem assoc_iff (X Y Z : Model) :
    AgreeOnReports (c X Y ▷ m.monad.obj Z ≫ c (X ⊗ Y) Z ≫ m.fmap (α_ X Y Z).hom)
      ((α_ (m.monad.obj X) (m.monad.obj Y) (m.monad.obj Z)).hom ≫
        m.monad.obj X ◁ c Y Z ≫ c X (Y ⊗ Z)) ↔
    ∀ (D : Model) (l : (X ⊗ Y) ⊗ Z ⟶ D) (r : X ⊗ (Y ⊗ Z) ⟶ D),
      (∀ L (x : Report X L) M (y : Report Y M) R (z : Report Z R),
        evaluate l (pair (pair x y) z) = restrict (α_ L M R).hom (evaluate r (pair x (pair y z)))) →
      ∀ L (p : Report (m.monad.obj X) L) M (q : Report (m.monad.obj Y) M)
        R (u : Report (m.monad.obj Z) R),
        evaluate (m.fmap l) (combine m c (combine m c p q) u) =
          restrict (α_ L M R).hom (evaluate (m.fmap r) (combine m c p (combine m c q u))) := by
  rw [agreeOnReports_iff, ← Category.assoc, structural_iff m
    (((all (m.monad.obj X)).tensor (all (m.monad.obj Y))).tensor (all (m.monad.obj Z)))
    (((all X).tensor (all Y)).tensor (all Z))]
  simp only [assoc_tests, eval_comp, eval_assoc, eval_whiskerRight, eval_whiskerLeft,
    eval_restrict, combine]

theorem braid_iff (X Y : Model) :
    AgreeOnReports (c X Y ≫ m.fmap (β_ X Y).hom)
      ((β_ (m.monad.obj X) (m.monad.obj Y)).hom ≫ c Y X) ↔
    ∀ (D : Model) (l : X ⊗ Y ⟶ D) (r : Y ⊗ X ⟶ D),
      (∀ L (x : Report X L) R (y : Report Y R),
        evaluate l (pair x y) = restrict (β_ L R).hom (evaluate r (pair y x))) →
      ∀ L (p : Report (m.monad.obj X) L) R (q : Report (m.monad.obj Y) R),
        evaluate (m.fmap l) (combine m c p q) =
          restrict (β_ L R).hom (evaluate (m.fmap r) (combine m c q p)) := by
  rw [agreeOnReports_iff, structural_iff m
    ((all (m.monad.obj X)).tensor (all (m.monad.obj Y))) ((all X).tensor (all Y))]
  simp only [pair_tests, eval_comp, eval_braid, eval_restrict, combine]

/-- Test interchange after evaluating both first steps. The observation of
the joint bind starts at their pair, which avoids choosing a representative
for the input survey. -/
theorem interchange_iff {X' Y' Z' : Model}
    (f : X ⟶ m.monad.obj Y) (g : X' ⟶ m.monad.obj Y')
    (a : Y ⟶ m.monad.obj Z) (b : Y' ⟶ m.monad.obj Z') :
    m.bind ((f ⊗ₘ g) ≫ c Y Y') ((a ⊗ₘ b) ≫ c Z Z') =
      (m.bind f a ⊗ₘ m.bind g b) ≫ c Z Z' ↔
    ∀ L (x : Report X L) R (y : Report X' R),
      evaluate (m.bind (c Y Y') ((a ⊗ₘ b) ≫ c Z Z')) (pair (evaluate f x) (evaluate g y)) =
        combine m c (evaluate (m.bind f a) x) (evaluate (m.bind g b) y) := by
  rw [← ((all X).tensor (all X')).tests_iff]
  simp only [pair_tests, MonadPackage.bind, eval_comp, eval_tensor, combine]

end ReportBasis

end
end Datra.Executable.StableConfederalDataMonoidal
