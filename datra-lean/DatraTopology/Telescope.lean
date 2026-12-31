import DatraTopology.Args

/-!
# Finite calls in a dependent telescope

The fiber of the last projection is the next argument type. Generalized
elements of the total presheaf classify compatible prefixes, each defined
on precisely those parameters for which the prefix exists.
-/

namespace Datra.Topology

open CategoryTheory Datra.Semantics Opposite

universe u

structure Telescope where
  stage : ℕ → DaTra.{u}
  root : ∀ X, Nonempty (Unique ((stage 0).obj X))
  drop : ∀ k, stage (k + 1) ⟶ stage k

namespace Telescope

variable (P : Telescope.{u}) {Γ Δ : DaTra.{u}}

def total : DaTra.{u} where
  obj X := Σ n, (P.stage n).obj X
  map f a := ⟨a.1, (P.stage a.1).map f a.2⟩
  map_id X := by funext a; simp
  map_comp f g := by funext a; simp

def length : P.total ⟶ Args.lengths where
  app _ a := ⟨a.1⟩

/-- The next argument depends on the entire legal prefix. -/
def Next {k : ℕ} {X : Atlᵒᵖ} (x : (P.stage k).obj X) :=
  {y : (P.stage (k + 1)).obj X // (P.drop k).app X y = x}

def restrictNext {k : ℕ} {X Y : Atlᵒᵖ} (f : X ⟶ Y) {x : (P.stage k).obj X}
    (y : P.Next x) : P.Next ((P.stage k).map f x) :=
  ⟨(P.stage (k + 1)).map f y.val, (congrFun ((P.drop k).naturality f) y.val).trans
    (congrArg ((P.stage k).map f) y.property)⟩

/-- A stage is the dependent sum of the next types over the preceding stage. -/
def step (k : ℕ) (X : Atlᵒᵖ) :
    (P.stage (k + 1)).obj X ≃ Σ x : (P.stage k).obj X, P.Next x :=
  (Equiv.sigmaFiberEquiv ((P.drop k).app X)).symm

def trunc {m k : ℕ} (h : k ≤ m) : P.stage m ⟶ P.stage k :=
  Nat.decreasingInduction (motive := fun i _ => P.stage m ⟶ P.stage i)
    (fun j _ a => a ≫ P.drop j) (𝟙 _) h

@[simp] theorem trunc_self (m : ℕ) : P.trunc (le_refl m) = 𝟙 _ :=
  Nat.decreasingInduction_self _ _

theorem trunc_step {m k : ℕ} (h : k + 1 ≤ m) :
    P.trunc (Nat.le_of_succ_le h) = P.trunc h ≫ P.drop k :=
  Nat.decreasingInduction_succ_left _ _ h _

/-- The subobject of parameters for which the kth prefix exists. -/
def above (n : Γ ⟶ Args.lengths) (k : ℕ) : DaTra.{u} where
  obj X := {x : Γ.obj X // k ≤ (n.app X x).down}
  map {X Y} f x := ⟨Γ.map f x.val, by
    rw [show n.app Y (Γ.map f x.val) = n.app X x.val from congrFun (n.naturality f) _]
    exact x.property⟩
  map_id X := by funext p; apply Subtype.ext; simp
  map_comp f g := by funext p; apply Subtype.ext; simp

def includeAbove (n : Γ ⟶ Args.lengths) (k : ℕ) : above n (k+1) ⟶ above n k where
  app _ x := ⟨x.val, Nat.le_of_succ_le x.property⟩

structure History (Γ : DaTra.{u}) where
  n : Γ ⟶ Args.lengths
  part : ∀ k, above n k ⟶ P.stage k
  compat : ∀ k, part (k+1) ≫ P.drop k = includeAbove n k ≫ part k

/-- Take the prefix of length k at every parameter of length at least k. -/
def partOf (a : Γ ⟶ P.total) (k : ℕ) : above (a ≫ P.length) k ⟶ P.stage k where
  app X x := (P.trunc (m := (a.app X x.val).1) x.property).app X (a.app X x.val).2
  naturality X Y f := by
    funext x
    let cut (w : P.total.obj Y) (h : k ≤ w.1) := (P.trunc h).app Y w.2
    have eq (b c : P.total.obj Y) (e : b = c) (hb : k ≤ b.1) (hc : k ≤ c.1) :
        cut b hb = cut c hc := by subst c; rfl
    exact (eq _ _ (congrFun (a.naturality f) x.val)
      ((above (a ≫ P.length) k).map f x).property x.property).trans
      (congrFun ((P.trunc (m := (a.app X x.val).1) x.property).naturality f) _)

def decompose (a : Γ ⟶ P.total) : P.History Γ where
  n := a ≫ P.length
  part := P.partOf a
  compat k := by
    apply NatTrans.ext
    funext X x
    exact congrFun (NatTrans.congr_app (P.trunc_step (m := (a.app X x.val).1)
      (k := k) x.property).symm X) (a.app X x.val).2

/-- The longest available prefix may vary with the parameter. -/
def assemble (s : P.History Γ) : Γ ⟶ P.total where
  app X x := ⟨(s.n.app X x).down, (s.part _).app X ⟨x, le_rfl⟩⟩
  naturality X Y f := by
    funext x
    have e : (s.n.app Y (Γ.map f x)).down = (s.n.app X x).down :=
      congrArg ULift.down (congrFun (s.n.naturality f) x)
    have pack (k : ℕ) (h : k = (s.n.app Y (Γ.map f x)).down) :
        (Sigma.mk k ((s.part k).app Y ⟨Γ.map f x, h.le⟩) : P.total.obj Y) =
        ⟨(s.n.app Y (Γ.map f x)).down, (s.part _).app Y ⟨Γ.map f x, le_rfl⟩⟩ := by
      subst k; rfl
    exact (pack _ e.symm).symm.trans (congrArg (Sigma.mk _)
      (congrFun ((s.part (s.n.app X x).down).naturality f) ⟨x, le_rfl⟩))

theorem recover (s : P.History Γ) (k : ℕ) : P.partOf (P.assemble s) k = s.part k := by
  apply NatTrans.ext
  funext X x
  have all (j : ℕ) (h : j ≤ (s.n.app X x.val).down) :
      (P.trunc h).app X ((s.part _).app X ⟨x.val, le_rfl⟩) =
      (s.part j).app X ⟨x.val, h⟩ := by
    induction h using Nat.decreasingInduction with
    | self => rw [trunc_self]; rfl
    | of_succ j hj ih =>
      rw [P.trunc_step hj, NatTrans.comp_app]
      change (P.drop j).app X ((P.trunc hj).app X _) = _
      rw [ih]
      exact congrFun (NatTrans.congr_app (s.compat j) X) ⟨x.val, hj⟩
  exact all k x.property

def classify (Γ : DaTra.{u}) : (Γ ⟶ P.total) ≃ P.History Γ where
  toFun := P.decompose
  invFun := P.assemble
  left_inv a := by
    apply NatTrans.ext
    funext X x
    change Sigma.mk (a.app X x).1
      ((P.trunc (le_refl (a.app X x).1)).app X (a.app X x).2) = a.app X x
    rw [trunc_self]; rfl
  right_inv s := by
    have e := funext (P.recover s)
    change History.mk s.n _ _ = s
    cases s
    congr 1

def pullAbove (g : Δ ⟶ Γ) (n : Γ ⟶ Args.lengths) (k : ℕ) :
    above (g ≫ n) k ⟶ above n k where
  app X x := ⟨g.app X x.val, x.property⟩
  naturality X Y f := by funext x; exact Subtype.ext (congrFun (g.naturality f) _)

def reindex (g : Δ ⟶ Γ) (s : P.History Γ) : P.History Δ where
  n := g ≫ s.n
  part k := pullAbove g s.n k ≫ s.part k
  compat k := by rw [Category.assoc, s.compat]; rfl

theorem baseChange (g : Δ ⟶ Γ) (s : P.History Γ) :
    g ≫ P.assemble s = P.assemble (P.reindex g s) := rfl

open CategoryTheory.Limits

/-- Choosing the next value is giving a section in the slice over Γ. -/
noncomputable def sectionEquiv (k : ℕ) (b : Γ ⟶ P.stage k) :
    {a : Γ ⟶ P.stage (k+1) // a ≫ P.drop k = b} ≃
    {s : Γ ⟶ pullback b (P.drop k) // s ≫ pullback.fst b (P.drop k) = 𝟙 Γ} where
  toFun a := ⟨pullback.lift (𝟙 _) a.val (by rw [Category.id_comp, a.property]), by simp⟩
  invFun s := ⟨s.val ≫ pullback.snd _ _, by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, s.property, Category.id_comp]⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv s := by apply Subtype.ext; apply pullback.hom_ext <;> simp [s.property]

theorem forced_iff (k : ℕ) : IsIso (P.drop k) ↔
    ∀ (X : Atlᵒᵖ) (x : (P.stage k).obj X), ∃! y, (P.drop k).app X y = x := by
  rw [NatTrans.isIso_iff_isIso_app]
  simp only [isIso_iff_bijective, Function.bijective_iff_existsUnique]

/-- Truncation by first omitting the very last position. -/
theorem trunc_last {r t : ℕ} (h : r ≤ t) :
    P.trunc (h.trans (Nat.le_succ t)) = P.drop t ≫ P.trunc h := by
  induction h using Nat.decreasingInduction with
  | self => rw [P.trunc_step (le_refl (t+1)), trunc_self, trunc_self, Category.id_comp,
      Category.comp_id]
  | of_succ j hj ih =>
    rw [P.trunc_step (Nat.le_trans hj (Nat.le_succ t)), ih, Category.assoc, P.trunc_step hj]

/-- The tests are the prefixes ending in an unforced choice. -/
def topology : GrothendieckTopology ℕ :=
  topologyFromObjects (fun t => ∃ k, t = k+1 ∧ ¬ IsIso (P.drop k))

/-- A sieve with longest visible positive prefix r, with r = 0 also
allowing the empty sieve, covers precisely when reconstruction is unique
after all changes of prefix. -/
theorem stable_descent_iff {r m : ℕ} (S : Sieve m)
    (visible : ∀ k (h : k+1 ≤ m), S (homOfLE h) ↔ k+1 ≤ r) :
    S ∈ P.topology m ↔ ∀ t (h : r ≤ t), t ≤ m → IsIso (P.trunc h) := by
  constructor
  · intro cover t h ht
    induction h with
    | refl => rw [trunc_self]; infer_instance
    | @step t h ih =>
      haveI : IsIso (P.drop t) := by
        by_contra no
        exact (Nat.not_succ_le_self t) (((visible t ht).mp
          (cover _ ⟨t, rfl, no⟩ (homOfLE ht))).trans h)
      haveI := ih (Nat.le_of_succ_le ht)
      rw [P.trunc_last h]
      infer_instance
  · rintro glue _ ⟨k, rfl, no⟩ f
    have hk := leOfHom f
    rw [Subsingleton.elim f (homOfLE hk), visible k hk]
    by_contra! h
    have hr : r ≤ k := Nat.le_of_lt_succ h
    haveI := glue k hr (Nat.le_of_succ_le hk)
    haveI := glue (k+1) (hr.trans (Nat.le_succ k)) hk
    exact no (IsIso.of_isIso_fac_right (P.trunc_last hr).symm)

def power (T : DaTra.{u}) (k : ℕ) : DaTra.{u} where
  obj X := Fin k → T.obj X
  map f a := T.map f ∘ a
  map_id X := by funext a i; simp
  map_comp f g := by funext a i; simp

def homogeneous (T : DaTra.{u}) : Telescope.{u} where
  stage := power T
  root X := ⟨inferInstanceAs (Unique (Fin 0 → T.obj X))⟩
  drop k := { app := fun _ a i => a i.castSucc }

def homogeneousIso (T : DaTra.{u}) : (homogeneous T).total ≅ Args.obj T := Iso.refl _

/-- Finite draws without replacement. -/
def distinct (A : Type u) : Telescope.{u} where
  stage k := (Functor.const _).obj (Fin k ↪ A)
  root _ := ⟨⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩,
    fun _ => Function.Embedding.ext (fun i => Fin.elim0 i)⟩⟩
  drop k := { app := fun _ => Fin.Embedding.init }

def unused {A : Type u} {k : ℕ} (x : Fin k ↪ A) :
    {y : Fin (k+1) ↪ A // Fin.Embedding.init y = x} ≃ {a : A // a ∉ Set.range x} where
  toFun y := ⟨y.val (Fin.last k), by
    rintro ⟨i, hi⟩
    have e := (congrArg (fun z : Fin k ↪ A => z i) y.property).trans hi
    exact Fin.castSucc_ne_last i (y.val.injective e)⟩
  invFun a := ⟨Fin.Embedding.snoc x a.property, Fin.Embedding.init_snoc _ _⟩
  left_inv := by
    rintro ⟨y, rfl⟩
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    cases i using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ => A) (y (Fin.last k)) (Fin.Embedding.init y)
    | cast i => exact Fin.snoc_castSucc (α := fun _ => A) (y (Fin.last k)) (Fin.Embedding.init y) i
  right_inv a := Subtype.ext (Fin.Embedding.snoc_last (ha := a.property))


/-- The fiber computation in the telescope of draws, at any atlas. -/
def distinctNext {A : Type u} {k : ℕ} {X : Atlᵒᵖ}
    (x : Fin k ↪ A) :
    (distinct A).Next (k := k) (X := X) x ≃
      {a : A // a ∉ Set.range x} :=
  unused x

/-- In a homogeneous telescope, evaluation at the last slot identifies
every next type with the same payload. -/
def homogeneousNext (T : DaTra.{u}) {k : ℕ} {X : Atlᵒᵖ}
    (x : ((homogeneous T).stage k).obj X) :
    (homogeneous T).Next (k := k) (X := X) x ≃ T.obj X where
  toFun y := y.val (Fin.last k)
  invFun a := ⟨Fin.snoc (α := fun _ => T.obj X) x a,
    funext (Fin.snoc_castSucc (α := fun _ => T.obj X) a x)⟩
  left_inv := by
    rintro ⟨y, rfl⟩
    exact Subtype.ext (Fin.snoc_init_self (α := fun _ => T.obj X) y)
  right_inv a := Fin.snoc_last (α := fun _ => T.obj X) a x

/-- Group the slots by index. The component at k exists exactly
where there are at least k+1 arguments. -/
def slotCoordinates (n : Γ ⟶ Args.lengths) (T : DaTra.{u}) :
    (Args.slots n ⟶ T) ≃ (∀ k, above n (k+1) ⟶ T) where
  toFun v k :=
    { app := fun X x => v.app X ⟨(x.val, k), x.property⟩
      naturality := fun _ _ f => funext fun x =>
        congrFun (v.naturality f) ⟨(x.val, k), x.property⟩ }
  invFun v :=
    { app := fun X x => (v x.val.2).app X ⟨x.val.1, x.property⟩
      naturality := fun _ _ f => funext fun x =>
        congrFun ((v x.val.2).naturality f) ⟨x.val.1, x.property⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first selection specifies the set available for all subsequent draws. -/
def poolStage (U : Type u) : ℕ → Type u
  | 0 => PUnit
  | k+1 => Σ A : Set U, Fin k ↪ A

def poolDrop (U : Type u) : ∀ k, poolStage U (k+1) → poolStage U k
  | 0, _ => PUnit.unit
  | _+1, ⟨A, b⟩ => ⟨A, Fin.Embedding.init b⟩

def pool (U : Type u) : Telescope.{u} where
  stage k := (Functor.const _).obj (poolStage U k)
  root _ := ⟨inferInstanceAs (Unique PUnit)⟩
  drop k := { app := fun _ => poolDrop U k }

noncomputable def poolNext {U : Type u} {X : Atlᵒᵖ} {k : ℕ} (A : Set U) (b : Fin k ↪ A) :
    (pool U).Next (X := X) (k := k+1) (Sigma.mk A b : Σ B : Set U, Fin k ↪ B) ≃
      {a : A // a ∉ Set.range b} := by
  refine Equiv.trans ?_ (unused b)
  change {y : Σ B : Set U, Fin (k+1) ↪ B // Sigma.mk y.1 (Fin.Embedding.init y.2) =
      (Sigma.mk A b : Σ B : Set U, Fin k ↪ B)} ≃ _
  refine Equiv.symm (Equiv.ofBijective (fun y => ⟨⟨A, y.val⟩, ?_⟩) ?_)
  · exact congrArg (fun z : Fin k ↪ A => (Sigma.mk A z : Σ B : Set U, Fin k ↪ B)) y.property
  constructor
  · intro x y e
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2)
  · rintro ⟨⟨B, c⟩, e⟩
    obtain ⟨rfl, he⟩ := Sigma.mk.inj e
    exact ⟨⟨c, eq_of_heq he⟩, rfl⟩

end Telescope
end Datra.Topology
