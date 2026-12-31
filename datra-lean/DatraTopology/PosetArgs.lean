import DatraTopology.DependentOrder
import DatraTopology.Telescope

/-!
# Dependent variadic assignments with a prerequisite order

Finite lower sets are shapes. A shape can vary with a parameter, and a
value at a position is required precisely on the locus containing it.
Atlas restriction preserves the shape. Restriction of a call to a smaller
lower set is a different operation.
-/

namespace Datra.Topology.PosetArgs

open CategoryTheory Datra.Semantics Opposite Dependent
open LowerSet (Iic Iio)

universe u
variable {I : Type u} [PartialOrder I]

abbrev Shape (I : Type u) [PartialOrder I] :=
  {X : LowerSet I // (X : Set I).Finite}

def shapes (I : Type u) [PartialOrder I] : DaTra.{u} :=
  (Functor.const _).obj (Shape I)

/-- A dependent rule at each atlas, stable under change of atlas. -/
structure Family (I : Type u) [PartialOrder I] where
  V : I → DaTra.{u}
  rule : ∀ S, Rule (fun i => (V i).obj S)
  stable : ∀ {S T : Atlᵒᵖ} (f : S ⟶ T) (i : I) b v, rule S i b v →
    rule T i (fun j h => (V j).map f (b j h)) ((V i).map f v)

namespace Family

variable (R : Family I) {Γ Δ : DaTra.{u}}

def page (X : LowerSet I) : DaTra.{u} where
  obj S := Call (R.rule S) X
  map f a := ⟨fun i h => (R.V i).map f (a.val i h),
    fun i h => R.stable f i _ _ (a.valid i h)⟩
  map_id S := by funext a; apply Call.ext; intro i h; simp
  map_comp f g := by funext a; apply Call.ext; intro i h; simp

def restrict {X Y : LowerSet I} (h : X ≤ Y) : R.page Y ⟶ R.page X where
  app _ a := a.restrict h

def total : DaTra.{u} where
  obj S := Σ X : Shape I, (R.page X.val).obj S
  map f a := ⟨a.1, (R.page a.1.val).map f a.2⟩
  map_id S := by funext a; simp
  map_comp f g := by funext a; simp

def shape : R.total ⟶ shapes I where
  app _ a := a.1

def locus (d : Γ ⟶ shapes I) (i : I) : DaTra.{u} where
  obj S := {x : Γ.obj S // i ∈ (d.app S x : Shape I).val}
  map {S T} f x := ⟨Γ.map f x.val, by
    rw [show d.app T (Γ.map f x.val) = d.app S x.val from congrFun (d.naturality f) _]
    exact x.property⟩
  map_id S := by funext x; apply Subtype.ext; simp
  map_comp f g := by funext x; apply Subtype.ext; simp

def atPoint {d : Γ ⟶ shapes I} (v : ∀ i, locus d i ⟶ R.V i)
    {S : Atlᵒᵖ} (x : Γ.obj S) : Values (fun i => (R.V i).obj S) (d.app S x : Shape I).val :=
  fun i hi => (v i).app S ⟨x, hi⟩

structure Assignment (Γ : DaTra.{u}) where
  d : Γ ⟶ shapes I
  v : ∀ i, locus d i ⟶ R.V i
  legal : ∀ S (x : Γ.obj S) i (hi : i ∈ (d.app S x : Shape I).val),
    R.rule S i (fun j hj => R.atPoint v x j ((d.app S x : Shape I).val.lower (le_of_lt hj) hi))
      (R.atPoint v x i hi)

def read (a : Γ ⟶ R.total) : R.Assignment Γ where
  d := a ≫ R.shape
  v i :=
    { app := fun S x => (a.app S x.val).2.val i x.property
      naturality := by
        intro S T f
        funext x
        have eq (b c : R.total.obj T) (e : b = c) (hb : i ∈ b.1.val) (hc : i ∈ c.1.val) :
            b.2.val i hb = c.2.val i hc := by subst c; rfl
        exact eq _ _ (congrFun (a.naturality f) x.val)
          ((locus (a ≫ R.shape) i).map f x).property x.property }
  legal S x i hi := (a.app S x).2.valid i hi

def assemble (s : R.Assignment Γ) : Γ ⟶ R.total where
  app S x := ⟨s.d.app S x, R.atPoint s.v x, s.legal S x⟩
  naturality S T f := by
    funext x
    have eq : (s.d.app T (Γ.map f x) : Shape I) = s.d.app S x :=
      congrFun (s.d.naturality f) x
    have pack (X : Shape I) (a : Call (R.rule T) X.val)
        (h : (s.d.app T (Γ.map f x) : Shape I) = X)
        (e : ∀ i (hi : i ∈ X.val), R.atPoint s.v (Γ.map f x) i (h.symm ▸ hi) = a.val i hi) :
        (Sigma.mk (s.d.app T (Γ.map f x) : Shape I)
          (⟨R.atPoint s.v (Γ.map f x), s.legal T _⟩ : Call (R.rule T) _) : R.total.obj T) =
          ⟨X, a⟩ := by
      subst X
      exact congrArg (Sigma.mk _) (Call.ext e)
    exact pack _ _ eq (fun i hi => congrFun ((s.v i).naturality f) ⟨x, hi⟩)

def classify (Γ : DaTra.{u}) : (Γ ⟶ R.total) ≃ R.Assignment Γ where
  toFun := R.read
  invFun := R.assemble
  left_inv _ := rfl
  right_inv _ := rfl

def pullLocus (g : Δ ⟶ Γ) (d : Γ ⟶ shapes I) (i : I) :
    locus (g ≫ d) i ⟶ locus d i where
  app S x := ⟨g.app S x.val, x.property⟩
  naturality S T f := by funext x; exact Subtype.ext (congrFun (g.naturality f) _)

def reindex (g : Δ ⟶ Γ) (s : R.Assignment Γ) : R.Assignment Δ where
  d := g ≫ s.d
  v i := pullLocus g s.d i ≫ s.v i
  legal S x := s.legal S (g.app S x)

theorem baseChange (g : Δ ⟶ Γ) (s : R.Assignment Γ) :
    g ≫ R.assemble s = R.assemble (R.reindex g s) := rfl

def ordered : DaTra.{u} where
  obj S := Σ X : Shape I, (R.page X.val).obj S × Extension X.val
  map f a := ⟨a.1, (R.page a.1.val).map f a.2.1, a.2.2⟩
  map_id S := by funext a; simp
  map_comp f g := by funext a; simp

def forget : R.ordered ⟶ R.total where
  app _ a := ⟨a.1, a.2.1⟩

noncomputable def present : R.total ⟶ R.ordered where
  app S a := ⟨a.1, (written (R.rule S)).app (op a.1.val) a.2⟩

@[simp] theorem present_forget : R.present ≫ R.forget = 𝟙 _ := rfl

/-- A common topology for all atlases. A position is a test as soon
as one atlas supplies a counterexample to unique extension. -/
def Test (i : I) := ∃ S, ¬ Inferable (R.rule S) i

def topology : GrothendieckTopology (LowerSet I) :=
  topologyFromObjects (fun X => ∃ i, X = Iic i ∧ R.Test i)

theorem descent_iff [WellFoundedLT I] (J : GrothendieckTopology (LowerSet I)) :
    (∀ S, Presieve.IsSheaf J (assignments (R.rule S))) ↔ J ≤ R.topology := by
  simp only [assignments_isSheaf_iff_le]
  constructor
  · rintro h X s hs _ ⟨i, rfl, S, hi⟩ f
    exact h S X hs _ ⟨i, rfl, hi⟩ f
  · rintro h S X s hs _ ⟨i, rfl, hi⟩ f
    exact h X hs _ ⟨i, rfl, S, hi⟩ f

theorem forget_W_iff :
    (∀ S, R.topology.W (forgetOrder (R.rule S))) ↔
    ∀ i, R.Test i → (∃ S, Nonempty (Call (R.rule S) (Iic i))) →
      IsChain (· ≤ ·) (Iic i : Set I) := by
  unfold topology
  simp only [testObjects_W_iff, forgetOrder_bijective_iff]
  constructor
  · rintro h i test ⟨S, a⟩
    exact h S _ ⟨i, rfl, test⟩ a
  · rintro h S _ ⟨i, rfl, test⟩ a
    exact h i test ⟨S, a⟩

variable {X : LowerSet I}

/-- Two positions can be compared by a single test of the completed shape. -/
def Observed (X : LowerSet I) (j k : I) : Prop :=
  ∃ i ∈ X, R.Test i ∧ j ≤ i ∧ k ≤ i

attribute [local instance] Types.instFunLike Types.instConcreteCategory

/-- The observable comparisons, evaluated on the common topology rather
than a topology depending on the chosen atlas. -/
theorem sameImage_iff (S : Atlᵒᵖ) (a : Call (R.rule S) X) (p q : Extension X) :
    (toSheafify R.topology (presentations (R.rule S))).app (op X) (a, p) =
    (toSheafify R.topology (presentations (R.rule S))).app (op X) (a, q) ↔
    ∀ j k : (X : Set I), R.Observed X j.val k.val →
      (p.val.before j k ↔ q.val.before j k) := by
  let J := R.topology
  let E := presentations (R.rule S)
  let η := toSheafify J E
  let G := (presheafToSheaf J (Type u)).obj E
  let x : E.obj (op X) := (a, p)
  let y : E.obj (op X) := (a, q)
  let B := Presheaf.equalizerSieve (F := E) (X := op X) x y
  constructor
  · rintro eq j k ⟨i, hi, test, hj, hk⟩
    have h := (GrothendieckTopology.W_iff_isLocallyBijective _ _).mp (J.W_toSheafify E)
    have same : B (view hi) := h.1.equalizerSieve_mem x y eq _ ⟨i, rfl, test⟩ (view hi)
    have e : p.restrict (view hi) = q.restrict (view hi) :=
      congrArg Prod.snd (show E.map (view hi).op x = E.map (view hi).op y from same)
    exact Iff.of_eq (congrArg (fun o : Extension (Iic i) =>
      o.val.before ⟨j.val, hj⟩ ⟨k.val, hk⟩) e)
  · intro agree
    have cover : B ∈ J X := by
      rintro _ ⟨i, rfl, test⟩ f
      refine Prod.ext rfl (show p.restrict f = q.restrict f from ?_)
      apply Subtype.ext
      apply Signature.Argumentative.Order.ext
      funext j k
      exact propext (agree ⟨j.val, leOfHom f j.property⟩ ⟨k.val, leOfHom f k.property⟩
        ⟨i, leOfHom f le_rfl, test, j.property, k.property⟩)
    apply (((isSheaf_iff_isSheaf_of_type J G.val).mp G.cond) B cover).isSeparatedFor.ext
    intro Y f hf
    change G.val.map f.op (η.app _ x) = G.val.map f.op (η.app _ y)
    exact (congrFun (η.naturality f.op) x).symm.trans
      ((congrArg (η.app _) (show E.map f.op x = E.map f.op y from hf)).trans
        (congrFun (η.naturality f.op) y))

end Family
end Datra.Topology.PosetArgs
