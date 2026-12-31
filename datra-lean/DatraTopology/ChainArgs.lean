import DatraTopology.PosetArgs

/-!
# From a telescope to a prerequisite order

The value stored at i is the entire prefix of length i+1. Legality
requires its truncations to be exactly the prefixes already stored.
-/

namespace Datra.Topology.PosetArgs

open CategoryTheory Datra.Semantics Opposite Dependent

universe u

abbrev Index := ULift.{u} ℕ

def initial (n : ℕ) : Shape Index.{u} :=
  ⟨LowerSet.Iio (ULift.up n), by
    exact (Set.finite_Iio n).preimage (f := fun i : Index.{u} => i.down)
      (fun _ _ _ _ h => ULift.ext _ _ h)⟩

theorem initial_bijective : Function.Bijective initial.{u} := by
  constructor
  · intro m n h
    have no (k : ℕ) : (ULift.up k : Index.{u}) ∉ (initial k).val := Nat.lt_irrefl k
    apply le_antisymm
    · by_contra! lt
      exact no n (by rw [← h]; exact lt)
    · by_contra! lt
      exact no m (by rw [h]; exact lt)
  · intro X
    classical
    have miss : ∃ n, (ULift.up n : Index.{u}) ∉ X.val := by
      obtain ⟨b, hb⟩ := (X.property.image ULift.down).bddAbove
      exact ⟨b+1, fun h => Nat.not_succ_le_self b (hb ⟨_, h, rfl⟩)⟩
    refine ⟨Nat.find miss, Subtype.ext ?_⟩
    apply SetLike.ext
    rintro ⟨j⟩
    change j < Nat.find miss ↔ _
    constructor
    · exact fun lt => not_not.mp (Nat.find_min miss lt)
    · intro hj
      by_contra! le
      exact Nat.find_spec miss (X.val.lower (show ULift.up (Nat.find miss) ≤ ULift.up j from le) hj)

noncomputable def lengthsEquiv : ℕ ≃ Shape Index.{u} :=
  Equiv.ofBijective initial initial_bijective

variable (P : Telescope.{u})

def chain : Family Index.{u} where
  V i := P.stage (i.down+1)
  rule S i b v := ∀ j (h : j < i),
    (P.trunc (show j.down+1 ≤ i.down+1 from Nat.succ_le_succ (le_of_lt h))).app S v = b j h
  stable f i b v valid j h := by
    exact (congrFun ((P.trunc (show j.down+1 ≤ i.down+1 from
      Nat.succ_le_succ (le_of_lt h))).naturality f) v).trans
        (congrArg ((P.stage (j.down+1)).map f) (valid j h))

theorem trunc_comp {k m n : ℕ} (h : k ≤ m) (e : m ≤ n) :
    P.trunc e ≫ P.trunc h = P.trunc (h.trans e) := by
  induction h using Nat.decreasingInduction with
  | self => rw [Telescope.trunc_self, Category.comp_id]
  | of_succ j hj ih =>
    rw [P.trunc_step hj, ← Category.assoc, ih, P.trunc_step (Nat.le_trans hj e)]

def prefixes (S : Atlᵒᵖ) (n : ℕ) (x : (P.stage n).obj S) :
    Call ((chain P).rule S) (initial n).val where
  val i hi := (P.trunc (show i.down+1 ≤ n from hi)).app S x
  valid i hi j hj := by
    exact congrFun (NatTrans.congr_app (trunc_comp P
      (show j.down+1 ≤ i.down+1 from Nat.succ_le_succ (le_of_lt hj))
      (show i.down+1 ≤ n from hi)) S) x

theorem prefixes_last (S : Atlᵒᵖ) (n : ℕ) (x : (P.stage (n+1)).obj S) :
    (prefixes P S (n+1) x).val (ULift.up n) (Nat.lt_succ_self n) = x := by
  change (P.trunc (le_refl (n+1))).app S x = x
  rw [Telescope.trunc_self]; rfl

theorem prefixes_bijective (S : Atlᵒᵖ) (n : ℕ) : Function.Bijective (prefixes P S n) := by
  cases n with
  | zero =>
    letI := (P.root S).some
    refine ⟨fun x y _ => Subsingleton.elim x y, fun b => ⟨default, Call.ext ?_⟩⟩
    exact fun i hi => False.elim (Nat.not_lt_zero i.down hi)
  | succ n =>
    have top : ULift.up n ∈ (initial (n+1) : Shape Index.{u}).val := Nat.lt_succ_self n
    constructor
    · intro x y e
      exact (prefixes_last P S n x).symm.trans
        ((congrArg (fun c => c.val (ULift.up n) top) e).trans (prefixes_last P S n y))
    · intro b
      refine ⟨b.val (ULift.up n) top, Call.ext ?_⟩
      rintro ⟨j⟩ hj
      rcases lt_or_eq_of_le (show j ≤ n from Nat.le_of_lt_succ hj) with h | rfl
      · exact b.valid (ULift.up n) top (ULift.up j) h
      · exact prefixes_last P S j _

noncomputable def chainIso : P.total ≅ (chain P).total :=
  NatIso.ofComponents (fun S => Equiv.toIso (Equiv.sigmaCongr lengthsEquiv
    (fun n => Equiv.ofBijective (prefixes P S n) (prefixes_bijective P S n))))
    (by
      intro S T f
      funext x
      refine Sigma.ext ?_ ?_
      · rfl
      apply heq_of_eq
      apply Call.ext
      intro i hi
      exact congrFun ((P.trunc (show i.down+1 ≤ x.1 from hi)).naturality f) x.2)

end Datra.Topology.PosetArgs
