import DatraTopology.Implications
import DatraTopology.ExchangeGraph

/-! # Deciding zero, one or several filling plans from explicit lists -/

namespace Datra.Topology.Exchange.Binary
open DFS Imp PosetArgs
universe u v
variable {I : Type u} {J : Type v} {xs : List I} {js : List J} {es : List (I × I)}
    {r : I → I → Prop}

def both (xs : List I) : List (Pick I) :=
  xs.flatMap (fun i => [(i,false),(i,true)])

def literals (xs : List I) : List (Lit I) :=
  both (xs.map Sum.inl ++ (both xs).map Sum.inr)

theorem both_mem (xs : List I) (i : I) (s : Bool) :
    (i,s) ∈ both xs ↔ i ∈ xs := by
  cases s <;> simp [both]

theorem both_all (h : ListsAll xs) : ListsAll (both xs) := by
  refine ⟨?_, fun ⟨i,s⟩ => (both_mem xs i s).mpr (h.2 i)⟩
  have nd := h.1
  clear h
  induction nd with
  | nil => simp [both]
  | @cons x xs fresh _ ih =>
    change ((x,false)::(x,true)::both xs).Nodup
    simp [List.nodup_cons,both_mem,ih]; exact fun m => fresh _ m rfl

theorem literals_all (h : ListsAll xs) : ListsAll (literals xs) := by
  apply both_all
  constructor
  · apply List.nodup_append.mpr
    refine ⟨h.1.map Sum.inl_injective, (both_all h).1.map Sum.inr_injective,?_⟩
    simp
  · rintro (i|l)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,h.2 i,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨l,(both_all h).2 l,rfl⟩)

variable [DecidableEq I] [LinearOrder J]

omit [DecidableEq I] in
def buckets (all : ListsAll xs) (dest : I → Bool → J) : Buckets dest :=
  let key := fun l : Pick I => dest l.1 l.2
  { atSlot := scatter key (both xs)
    once := fun j => by rw [scatter_eq]; exact (both_all all).1.filter _
    exactList := fun j l => by simp [scatter_mem, (both_all all).2,key] }

inductive Answer where
  | zero | one | many
  deriving BEq, Repr, DecidableEq

def Spec {A : Type*} (P : A → Prop) : Answer → Prop
  | .zero => ¬ ∃ a, P a
  | .one => ∃! a, P a
  | .many => (∃ a, P a) ∧ ¬ ∃! a, P a

def decideBits (all : ListsAll xs) (js : List J) (es : List (I × I))
    (dest : I → Bool → J) : Answer :=
  match solve (literals xs) (constraints (buckets all dest) js es) with
  | none => .zero
  | some b =>
    if Move.unique xs js es (fun i => dest i (b i)) (fun i => dest i (!b i))
    then .one else .many

variable [Fintype I]

theorem bits_correct (all : ListsAll xs) (slots : ListsAll js)
    (listed : ∀ i j, r i j ↔ (i,j) ∈ es) (dest : I → Bool → J) :
    Spec (Valid r (fun i j => ∃ t, dest i t = j)) (decideBits all js es dest) := by
  have h := seed_spec (buckets all dest) slots.2 listed (literals_all all)
  unfold decideBits
  cases eq : solve (literals xs) (constraints (buckets all dest) js es) with
  | none => rw [eq] at h; exact h
  | some b =>
    rw [eq] at h
    have hd := (clauses_iff (buckets all dest) b).mp (show Clauses r _ b from h)
    have uniq := Move.unique_iff all slots listed hd
      (a := fun i => dest i (!b i)) (fun i => ⟨_,rfl⟩) (by
        rintro i _ ⟨t,rfl⟩; cases e : b i <;> cases t <;> simp [e])
    dsimp only
    split
    · exact uniq.mp ‹_›
    · exact ⟨⟨_,hd⟩,mt uniq.mpr ‹_›⟩

def nonemptyRows (xs : List I) (rows : I → List J) :=
  xs.all fun i => !(rows i).isEmpty

omit [DecidableEq I] [Fintype I] [LinearOrder J] in
theorem head_ok (all : ListsAll xs) (rows : I → List J) (h : nonemptyRows xs rows = true)
    (i : I) : rows i ≠ [] := by
  have m := List.all_eq_true.mp h i (all.2 i)
  intro e
  simp [e] at m

def two (all : ListsAll xs) (rows : I → List J) (h : nonemptyRows xs rows = true)
    (i : I) (s : Bool) : J :=
  let first := (rows i).head (head_ok all rows h i)
  if s then (rows i)[1]?.getD first else first

omit [DecidableEq I] [Fintype I] [LinearOrder J] in
theorem two_iff (all : ListsAll xs) (rows : I → List J) (h : nonemptyRows xs rows = true)
    (bound : ∀ i, (rows i).length ≤ 2) (i : I) (j : J) :
    (∃ s, two all rows h i s = j) ↔ j ∈ rows i := by
  have m := head_ok all rows h i
  have b := bound i
  have aux (l : List J) (ne : l ≠ []) (small : l.length ≤ 2) :
      (∃ s : Bool, (if s then l[1]?.getD (l.head ne) else l.head ne) = j) ↔ j ∈ l := by
    match l with
    | [] => contradiction
    | [x] => simp [eq_comm]
    | [x,y] => simp [eq_comm]
    | _::_::_::_ => simp at small
  exact aux _ m b

def classify (all : ListsAll xs) (js : List J) (es : List (I × I))
    (rows : I → List J) : Answer :=
  if h : nonemptyRows xs rows then decideBits all js es (two all rows h)
  else .zero

theorem correct (all : ListsAll xs) (slots : ListsAll js)
    (listed : ∀ i j, r i j ↔ (i,j) ∈ es) (rows : I → List J) (bound : ∀ i, (rows i).length ≤ 2) :
    Spec (Valid r (fun i j => j ∈ rows i)) (classify all js es rows) := by
  unfold classify
  split
  next h =>
    have eq : (fun i j => ∃ t, two all rows h i t = j) = (fun i j => j ∈ rows i) :=
      funext fun i => funext fun j => propext (two_iff all rows h bound i j)
    rw [← eq]
    exact bits_correct all slots listed _
  next h =>
    rintro ⟨d,hd⟩
    apply h
    apply List.all_eq_true.mpr
    intro i _
    have ne : rows i ≠ [] := List.ne_nil_of_mem (hd.1 i)
    simp [ne]

theorem plans [PartialOrder I] {n : ℕ} {slots : List (Fin n)}
    (all : ListsAll xs) (hs : ListsAll slots) (listed : ∀ i j, r i j ↔ (i,j) ∈ es)
    (gen : ∀ i j, i < j ↔ Relation.TransGen r i j) (rows : I → List (Fin n))
    (bound : ∀ i, (rows i).length ≤ 2) :
    Spec (fun w : Routing.Plan I n => Routing.Legal (fun i j => j ∈ rows i) w)
      (classify all slots es rows) := by
  let M (i : I) (j : Fin n) := j ∈ rows i
  have exists_iff : (∃ w : Routing.Plan I n, Routing.Legal M w) ↔ ∃ d, Valid r M d := by
    constructor
    · rintro ⟨⟨d,o⟩,h⟩
      refine ⟨d,(valid_plan_iff gen).mpr ⟨o,h,fun p hp => ?_⟩⟩
      apply Subtype.ext
      apply Signature.Argumentative.Order.ext
      exact funext fun i => funext fun j => propext ((hp.2 i j).trans (h.2 i j).symm)
    · rintro ⟨d,h⟩
      obtain ⟨o,ho,_⟩ := (valid_plan_iff gen).mp h
      exact ⟨(d,o),ho⟩
  have h := correct all hs listed rows bound
  change Spec (Routing.Legal M) _
  cases e : classify all slots es rows <;> rw [e] at h <;>
    simp only [Spec, exists_iff, plan_unique_iff gen] <;> exact h

end Datra.Topology.Exchange.Binary
