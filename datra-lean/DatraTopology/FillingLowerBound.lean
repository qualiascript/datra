import DatraTopology.ZoneFilling

/-!
# Pairwise access to prerequisites can require quadratically many queries

Two layers of k atoms have unique destinations, with the right layer first.
Any left-to-right dependency invalidates the unique candidate. A deterministic
decision tree given only edge queries must inspect every cross pair on the
empty graph, even though all of its atoms form a single symmetry zone.
-/

namespace Datra.Topology.PosetArgs.PairQueries

open Routing

variable {k : ℕ}

abbrev Graph (k : ℕ) := Fin k × Fin k → Bool

inductive Atom (G : Graph k)
  | left (i : Fin k)
  | right (j : Fin k)

variable {G : Graph k}

def edge : Atom G → Atom G → Prop
  | .left i, .right j => G (i, j) = true
  | _, _ => False

theorem no_path {x y z : Atom G} (xy : edge x y) (yz : edge y z) : False := by
  cases x <;> cases y <;> cases z <;> simp [edge] at *

instance : PartialOrder (Atom G) where
  le x y := x = y ∨ edge x y
  lt := edge
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h g := by
    rcases h with rfl | h
    · exact g
    rcases g with rfl | g
    · exact Or.inr h
    exact (no_path h g).elim
  le_antisymm _ _ h g := by
    rcases h with rfl | h
    · rfl
    rcases g with rfl | g
    · rfl
    exact (no_path h g).elim
  lt_iff_le_not_ge x y := by
    constructor
    · intro e
      refine ⟨Or.inr e, ?_⟩
      rintro (rfl | g)
      · exact no_path e e
      · exact no_path e g
    · rintro ⟨rfl | e, no⟩
      · exact (no (Or.inl rfl)).elim
      · exact e

def dest : Atom G → Fin (k+k)
  | .left i => ⟨k + i.val, by omega⟩
  | .right j => ⟨j.val, by omega⟩

theorem dest_injective : Function.Injective (dest (G := G)) := by
  intro x y eq
  have h := congrArg Fin.val eq
  cases x <;> cases y <;> simp only [dest] at h <;> first
    | omega
    | congr 1; apply Fin.ext; omega

def feasible (G : Graph k) : Prop :=
  ∃! w : Plan (Atom G) (k+k), Legal (fun i j => dest i = j) w

theorem feasible_iff (G : Graph k) : feasible G ↔ ∀ e, G e = false := by
  let p : Routing.Index (Atom G) (k+k) := ⟨fun x => some (dest x), fun _ => []⟩
  have idx : Exact p (fun i j => dest i = j) := fun _ _ => Option.some.injEq _ _ |>.symm.to_iff
  constructor
  · rintro ⟨w, hw, _⟩ ⟨i, j⟩
    cases e : G (i, j) with
    | false => rfl
    | true =>
      have lt : (Atom.left i : Atom G) < .right j := e
      have bad := (valid_of_plan p idx hw).2.2 lt
      rw [← hw.1, ← hw.1] at bad
      change k + i.val < j.val at bad
      omega
  · intro empty
    have mono : StrictMono (dest (G := G)) := by
      intro x y lt
      change edge x y at lt
      cases x <;> cases y <;> simp [edge, empty] at lt
    obtain ⟨o, ho, _⟩ := (unique_order_iff _).mpr ⟨dest_injective, mono⟩
    have good : Legal (fun i j => dest i = j) (dest (G := G), o) := ⟨fun _ => rfl, ho⟩
    exact ⟨_, good, fun _ h => plan_unique p idx h good⟩

/-- A deterministic adaptive algorithm, branching on a single cross pair. -/
inductive Tree (k : ℕ)
  | done (answer : Bool)
  | ask (e : Fin k × Fin k) (no yes : Tree k)

def eval (G : Graph k) : Tree k → Bool
  | .done b => b
  | .ask e no yes => if G e then eval G yes else eval G no

def path : Tree k → List (Fin k × Fin k)
  | .done _ => []
  | .ask e no _ => e :: path no

theorem unchanged (T : Tree k) (h : ∀ e ∈ path T, G e = false) :
    eval G T = eval (fun _ => false) T := by
  induction T with
  | done b => rfl
  | ask e no yes ih _ =>
    have empty := h e List.mem_cons_self
    simp [eval, empty, ih (fun x hx => h x (List.mem_cons_of_mem e hx))]

def Correct (T : Tree k) := ∀ G, eval G T = true ↔ feasible G

theorem every_pair (T : Tree k) (correct : Correct T) (e : Fin k × Fin k) :
    e ∈ path T := by
  by_contra miss
  let G : Graph k := fun x => decide (x = e)
  have h : ∀ x ∈ path T, G x = false := by
    intro x hx
    have ne : x ≠ e := by rintro rfl; contradiction
    simp [G, ne]
  have ok := (correct (fun _ => false)).mpr ((feasible_iff _).mpr (fun _ => rfl))
  have bad := (feasible_iff G).mp ((correct G).mp ((unchanged T h).trans ok)) e
  simp [G] at bad

theorem quadratic (T : Tree k) (correct : Correct T) : k*k ≤ (path T).length := by
  have all : (path T).toFinset = Finset.univ := by
    ext x
    simp [every_pair T correct x]
  have h := List.toFinset_card_le (path T)
  rw [all, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  exact h

theorem no_linear_bound (T : ∀ k, Tree k) (correct : ∀ k, Correct (T k))
    (C N : ℕ) : ∃ k ≥ N, C*(k+k) < (path (T k)).length := by
  let k := 2*C + N + 1
  refine ⟨k, by unfold k; omega, lt_of_lt_of_le ?_ (quadratic _ (correct k))⟩
  have h : 2*C < k := by unfold k; omega
  have pos : 0 < k := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_right h pos]

end Datra.Topology.PosetArgs.PairQueries
