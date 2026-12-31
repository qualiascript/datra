import DatraTopology.Arguments

/-!
# Presentations of a matched argumentative map

Fix the slot identities and one choice of alternatives. An ordered
presentation consists of the assignment together with a strict total
order on its slots. The order is local data only on views of two or
more slots. This construction starts after the interpreter's matching
step and does not assert that every raw call has a unique match.
-/

namespace Datra.Topology.Signature.Argumentative

open CategoryTheory Opposite

universe u v

variable {I : Type u}

/-- A strict total order of the occurrences in one view. -/
@[ext] structure Order (X : Set I) where
  before : X → X → Prop
  irrefl : ∀ i, ¬ before i i
  trans : ∀ {i j k}, before i j → before j k → before i k
  total : ∀ {i j}, i ≠ j → before i j ∨ before j i

def Order.restrict {X Y : Set I} (f : X ⟶ Y) (o : Order Y) : Order X where
  before i j := o.before ((slots I).map f i) ((slots I).map f j)
  irrefl _ := o.irrefl _
  trans := o.trans
  total h := o.total (fun e => h (Subtype.ext (congrArg (fun z : Y => z.val) e)))

theorem Order.unique {X : Set I} (h : X.Subsingleton) (p q : Order X) : p = q := by
  apply Order.ext
  funext i j
  have e : i = j := Subtype.ext (h i.property j.property)
  subst j
  exact propext (iff_of_false (p.irrefl i) (q.irrefl i))

variable (R : I → Type v)

def presentations : (Set I)ᵒᵖ ⥤ Type (max u v) where
  obj X := (assignments R).obj X × Order X.unop
  map f p := ((assignments R).map f p.1, p.2.restrict f.unop)

def forgetOrder : presentations R ⟶ assignments R where
  app _ p := p.1

/-- The written order on the declaration supplies a natural section. -/
def written [LinearOrder I] : assignments R ⟶ presentations R where
  app _ a := (a, ⟨(· < ·), lt_irrefl, lt_trans, fun h => lt_or_gt_of_ne h⟩)

@[simp] theorem written_forget [LinearOrder I] :
    written R ≫ forgetOrder R = 𝟙 _ := rfl

/-- The covering sieve of all empty and one-slot views. -/
def singles (X : Set I) : Sieve X where
  arrows Y _ := Y.Subsingleton
  downward_closed h f := h.anti (leOfHom f)

theorem singles_cover (X : Set I) : singles X ∈ assignmentTopology R X := by
  rintro _ ⟨i, rfl, _⟩ _
  exact Set.subsingleton_singleton

/-- Any sheaf observation of a presentation depends only on its
assignment. In particular the projection has the universal property of
sheafification, since the assignment presheaf is already a sheaf. -/
theorem forgetOrder_isSheafification [LinearOrder I]
    {G : (Set I)ᵒᵖ ⥤ Type (max u v)} (hG : Presieve.IsSheaf (assignmentTopology R) G)
    (a : presentations R ⟶ G) :
    ∃! b : assignments R ⟶ G, forgetOrder R ≫ b = a := by
  refine ⟨written R ≫ a, ?_, ?_⟩
  · ext X p
    apply (hG _ (singles_cover R X.unop)).isSeparatedFor.ext
    intro Y f hf
    change G.map f.op (a.app X ((written R).app X p.1)) = G.map f.op (a.app X p)
    refine (congrFun (a.naturality f.op) ((written R).app X p.1)).symm.trans ?_
    refine Eq.trans ?_ (congrFun (a.naturality f.op) p)
    exact congrArg (a.app _) (Prod.ext rfl (Order.unique hf _ _))
  · intro b eq
    rw [← eq, ← Category.assoc, written_forget, Category.id_comp]

/-- Even when the two payloads coincide, the two slot orders are
different presentations. They have identical one-slot restrictions. -/
theorem two_orders (R : Bool → Type v) (a : (assignments R).obj (op Set.univ)) :
    ∃ p q : (presentations R).obj (op Set.univ), p ≠ q ∧
      (forgetOrder R).app _ p = (forgetOrder R).app _ q ∧
      ∀ (Y : Set Bool) (f : Y ⟶ Set.univ), Y.Subsingleton →
        (presentations R).map f.op p = (presentations R).map f.op q := by
  let rev : Order (Set.univ : Set Bool) :=
    ⟨(· > ·), lt_irrefl, fun h k => lt_trans k h, fun h => (lt_or_gt_of_ne h).symm⟩
  refine ⟨(written R).app _ a, (a, rev), ?_, rfl, ?_⟩
  · intro h
    let i : (Set.univ : Set Bool) := ⟨false, trivial⟩
    let j : (Set.univ : Set Bool) := ⟨true, trivial⟩
    have e : (i < j) = (j < i) :=
      congrArg (fun p : (presentations R).obj (op Set.univ) => p.2.before i j) h
    exact (show ¬ (true < false) by decide) (e.mp (show false < true by decide))
  · intro Y f h
    exact Prod.ext rfl (Order.unique h _ _)

end Datra.Topology.Signature.Argumentative
