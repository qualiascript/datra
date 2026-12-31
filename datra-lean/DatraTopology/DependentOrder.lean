import DatraTopology.Argumentative
import DatraTopology.Dependent
import DatraTopology.TestObjects

/-!
# When can a dependency remember the order of a matched call?

The order is a linear extension of the prerequisites. A completed call on an
unforced principal view can distinguish the two orders of any incomparable
pair there. Empty views of completed calls provide no such witness.
-/

namespace Datra.Topology.Dependent

open CategoryTheory Opposite Signature.Argumentative
open LowerSet (Iic)

universe u
variable {I : Type u} [PartialOrder I] {X Y : LowerSet I}

/-- A strict linear order of the occurrences respecting all prerequisites. -/
def Extension (X : LowerSet I) :=
  {o : Order (X : Set I) // ∀ i j, i.val < j.val → o.before i j}

def Extension.restrict (f : X ⟶ Y) (o : Extension Y) : Extension X :=
  ⟨o.val.restrict (homOfLE (show (X : Set I) ⊆ (Y : Set I) from leOfHom f)),
   fun _ _ h => o.property _ _ h⟩

noncomputable section

/-- Sort by a strictly increasing key into any linear order. -/
def Extension.byKey {K : Type*} [LinearOrder K] (key : I → K) (h : StrictMono key)
    (hinj : Function.Injective key) (X : LowerSet I) : Extension X :=
  ⟨⟨fun i j => key i.val < key j.val, fun _ => lt_irrefl _, lt_trans,
     fun ne => lt_or_gt_of_ne fun eq => ne (Subtype.ext (hinj eq))⟩,
    fun _ _ lt => h lt⟩

private theorem increasing : StrictMono (toLinearExtension : I → LinearExtension I) :=
  toLinearExtension.monotone.strictMono_of_injective (fun _ _ h => h)

/-- Put the lower set of a chosen position first. Within each of the two
pieces retain a fixed linear extension of the whole prerequisite order. -/
def Extension.first (a : I) (X : LowerSet I) : Extension X := by
  classical
  let key (i : I) := toLex (if i ≤ a then (0 : ℕ) else 1, toLinearExtension i)
  refine byKey key ?_ (fun _ _ eq => congrArg (fun z => (ofLex z).2) eq) X
  intro i j hij
  apply Prod.Lex.lt_iff.mpr
  change (if i ≤ a then 0 else 1 : ℕ) < (if j ≤ a then 0 else 1) ∨
    (if i ≤ a then 0 else 1 : ℕ) = (if j ≤ a then 0 else 1) ∧
      toLinearExtension i < toLinearExtension j
  by_cases hj : j ≤ a
  · exact Or.inr ⟨by simp [hj, hij.le.trans hj], increasing hij⟩
  · by_cases hi : i ≤ a
    · exact Or.inl (by simp [hi, hj])
    · exact Or.inr ⟨by simp [hi, hj], increasing hij⟩

theorem Extension.first_before (a b : (X : Set I)) (h : ¬ b.val ≤ a.val) :
    (Extension.first a.val X).val.before a b := by
  classical
  apply Prod.Lex.lt_iff.mpr
  left
  change (if a.val ≤ a.val then 0 else 1 : ℕ) < (if b.val ≤ a.val then 0 else 1)
  simp [h]

/-- A pair of incomparable prerequisites can be seen in either order. -/
theorem Extension.subsingleton_iff :
    Subsingleton (Extension X) ↔ IsChain (· ≤ ·) (X : Set I) := by
  constructor
  · intro unique a ha b hb _
    by_contra! h
    let x : (X : Set I) := ⟨a, ha⟩
    let y : (X : Set I) := ⟨b, hb⟩
    have xy := first_before x y h.2
    have yx := first_before y x h.1
    rw [unique.elim (first x.val X) (first y.val X)] at xy
    exact (first y.val X).val.irrefl _ ((first y.val X).val.trans xy yx)
  · intro chain
    constructor
    intro p q
    apply Subtype.ext
    apply Order.ext
    funext x y
    by_cases e : x = y
    · subst y
      exact propext (iff_of_false (p.val.irrefl x) (q.val.irrefl x))
    have ne : x.val ≠ y.val := fun eq => e (Subtype.ext eq)
    rcases chain.total x.property y.property with le | le
    · have lt := lt_of_le_of_ne le ne
      exact propext (iff_of_true (p.property x y lt) (q.property x y lt))
    · have lt := lt_of_le_of_ne le ne.symm
      have no (o : Extension X) : ¬ o.val.before x y :=
        fun h => o.val.irrefl _ (o.val.trans h (o.property y x lt))
      exact propext (iff_of_false (no p) (no q))

variable {V : I → Type u} (R : Rule V)

def presentations : (LowerSet I)ᵒᵖ ⥤ Type u where
  obj X := Call R X.unop × Extension X.unop
  map f p := (p.1.restrict (leOfHom f.unop), p.2.restrict f.unop)

def forgetOrder : presentations R ⟶ assignments R where
  app _ p := p.1

def written : assignments R ⟶ presentations R where
  app X a := (a, Extension.byKey toLinearExtension increasing (fun _ _ eq => eq) X.unop)

@[simp] theorem written_forget : written R ≫ forgetOrder R = 𝟙 _ := rfl

attribute [local instance] Types.instFunLike Types.instConcreteCategory

/-- Section 30. Two orders on the same call become equal precisely when
they agree on every unforced principal view of the call. -/
theorem sameImage_iff (a : Call R X) (p q : Extension X) :
    (toSheafify (assignmentTopology R) (presentations R)).app (op X) (a, p) =
    (toSheafify (assignmentTopology R) (presentations R)).app (op X) (a, q) ↔
    ∀ i, ¬ Inferable R i → ∀ f : Iic i ⟶ X, p.restrict f = q.restrict f := by
  let J := assignmentTopology R
  let E := presentations R
  let η := toSheafify J E
  let G := (presheafToSheaf J (Type u)).obj E
  let x : E.obj (op X) := (a, p)
  let y : E.obj (op X) := (a, q)
  let S := Presheaf.equalizerSieve (F := E) (X := op X) x y
  constructor
  · intro eq i hi f
    have h := (GrothendieckTopology.W_iff_isLocallyBijective _ _).mp
      (J.W_toSheafify E)
    have same : S f := h.1.equalizerSieve_mem x y eq _ ⟨i, rfl, hi⟩ f
    exact congrArg Prod.snd (show E.map f.op x = E.map f.op y from same)
  · intro agree
    have cover : S ∈ J X := by
      rintro _ ⟨i, rfl, hi⟩ f
      exact Prod.ext rfl (agree i hi f)
    apply (((isSheaf_iff_isSheaf_of_type J G.val).mp G.cond) S cover).isSeparatedFor.ext
    intro Y f hf
    change G.val.map f.op (η.app _ x) = G.val.map f.op (η.app _ y)
    refine (congrFun (η.naturality f.op) x).symm.trans ?_
    exact (congrArg (η.app _) (show E.map f.op x = E.map f.op y from hf)).trans
      (congrFun (η.naturality f.op) y)

theorem forgetOrder_bijective_iff (X : LowerSet I) :
    Function.Bijective ((forgetOrder R).app (op X)) ↔
      (Nonempty (Call R X) → IsChain (· ≤ ·) (X : Set I)) := by
  rw [← Extension.subsingleton_iff]
  constructor
  · rintro h ⟨a⟩
    exact ⟨fun p q => congrArg Prod.snd (h.injective (a₁ := (a,p)) (a₂ := (a,q)) rfl)⟩
  · intro h
    exact ⟨fun p q eq => Prod.ext eq ((h ⟨p.1⟩).elim p.2 q.2),
      fun a => ⟨(written R).app _ a, rfl⟩⟩

/-- Section 30. The projection is a local equivalence precisely when every
unforced principal view admitting a completed call is linearly ordered. -/
theorem forgetOrder_W_iff :
    (assignmentTopology R).W (forgetOrder R) ↔
      ∀ i, ¬ Inferable R i → Nonempty (Call R (Iic i)) →
        IsChain (· ≤ ·) (Iic i : Set I) := by
  unfold assignmentTopology
  rw [testObjects_W_iff]
  constructor
  · exact fun h i hi => (forgetOrder_bijective_iff R _).mp (h _ ⟨i, rfl, hi⟩)
  · rintro h _ ⟨i, rfl, hi⟩
    exact (forgetOrder_bijective_iff R _).mpr (h i hi)

/-- The target is a sheaf by dependent descent. Together with the universal
property W this gives sheafification, including the finite case of the paper. -/
theorem forgetOrder_isSheafification_iff [WellFoundedLT I] :
    (Presieve.IsSheaf (assignmentTopology R) (assignments R) ∧
      (assignmentTopology R).W (forgetOrder R)) ↔
      ∀ i, ¬ Inferable R i → Nonempty (Call R (Iic i)) →
        IsChain (· ≤ ·) (Iic i : Set I) := by
  rw [and_iff_right (assignments_descent R), forgetOrder_W_iff]

end
end Datra.Topology.Dependent
