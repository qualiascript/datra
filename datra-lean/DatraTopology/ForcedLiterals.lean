import DatraTopology.Kosaraju

/-!
# Forced literals and unit closure in binary implication graphs

Extends `DatraTopology.BinaryFilling`'s linear-time 2-SAT consistency theorem
(`satisfiable_iff`) with the exact characterization of forced literals
(backbone) and unit-assertion consistency on a skew-symmetric implication graph:

- A literal `p` is forced true in every satisfying valuation iff `neg p` reaches
  `p` in the implication graph.
- Rank pruning (`rank (neg p) > rank p`) rejects unforced literals in O(1),
  and any forcing path stays inside the rank slice `[rank (neg p), rank p]`.
- Asserting a unit literal `q` is consistent iff `q` does not reach `neg q`,
  forcing precisely the forward-reachable set of `q`.
-/

namespace Datra.Topology.ForcedLiterals
open Datra.Topology.Exchange

universe u
variable {L : Type u}

/-- A consistent Boolean valuation respecting every implication arrow. -/
structure ValidVal (E : L → L → Prop) (neg : L → L) (v : L → Prop) : Prop where
  flip : ∀ x, v (neg x) ↔ ¬ v x
  step : ∀ x y, E x y → v x → v y

/-- A literal `p` is forced true if it holds in every valid valuation. -/
def Forced (E : L → L → Prop) (neg : L → L) (p : L) : Prop :=
  ∀ v, ValidVal E neg v → v p

/-- Reachability along implication arrows. -/
abbrev ImpPath (E : L → L → Prop) : L → L → Prop :=
  Relation.ReflTransGen E

theorem path_dual {E : L → L → Prop} {neg : L → L}
    (dual : ∀ x y, E x y → E (neg y) (neg x))
    {x y : L} (p : ImpPath E x y) : ImpPath E (neg y) (neg x) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact Relation.ReflTransGen.head (dual _ _ e) ih

theorem ValidVal.path {E : L → L → Prop} {neg : L → L} {v : L → Prop}
    (hv : ValidVal E neg v) {x y : L} (p : ImpPath E x y) (hx : v x) : v y := by
  induction p with
  | refl => exact hx
  | tail _ e ih => exact hv.step _ _ e ih

theorem rank_le_of_path {E : L → L → Prop} (C : Ranking E)
    {x y : L} (p : ImpPath E x y) : C.rank x ≤ C.rank y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (C.step _ _ e)

/-- Exact backbone theorem for satisfiable 2-SAT implication graphs:
`p` holds in every valid valuation iff `neg p` reaches `p`. -/
theorem forced_iff_reach_self {E : L → L → Prop} (C : Ranking E)
    (neg : L → L) (inv : Function.Involutive neg)
    (dual : ∀ x y, E x y → E (neg y) (neg x))
    (sat : ∀ x, C.rank x ≠ C.rank (neg x)) (p : L) :
    Forced E neg p ↔ ImpPath E (neg p) p := by
  classical
  constructor
  · intro hforced
    by_contra hno
    -- Forward-closed set reachable from `neg p`.
    let A (x : L) : Prop := ImpPath E (neg p) x
    -- `A` cannot contain both `x` and `neg x`, otherwise `neg p ~> p`.
    have hdisj : ∀ x, ¬ (A x ∧ A (neg x)) := by
      intro x ⟨hx, hnx⟩
      have hback : ImpPath E (neg (neg x)) (neg (neg p)) := path_dual dual hnx
      rw [inv x, inv p] at hback
      exact hno (hx.trans hback)
    -- Override the standard Kosaraju valuation on `A` and `neg A`.
    let v (x : L) : Prop :=
      if A x then True
      else if A (neg x) then False
      else C.rank (neg x) < C.rank x
    have hv : ValidVal E neg v := by
      refine ⟨?_, ?_⟩
      · intro x
        dsimp only [v]
        rw [inv x]
        by_cases hx : A x
        · have hnx : ¬ A (neg x) := fun h => hdisj x ⟨hx, h⟩
          simp [hx, hnx]
        · by_cases hnx : A (neg x)
          · simp [hx, hnx]
          · simp only [hx, hnx, ↓reduceIte]
            have hne := sat x
            omega
      · intro x y e hx_val
        dsimp only [v] at hx_val ⊢
        by_cases hAx : A x
        · have hAy : A y := hAx.tail e
          simp [hAy]
        · by_cases hAnx : A (neg x)
          · simp [hAx, hAnx] at hx_val
          · simp only [hAx, hAnx, ↓reduceIte] at hx_val
            by_cases hAy : A y
            · simp [hAy]
            · by_cases hAny : A (neg y)
              · -- Contrapositive: `neg p ~> neg y` and `neg y -> neg x` gives `A (neg x)`.
                exact (hAnx (hAny.tail (dual x y e))).elim
              · simp only [hAy, hAny, ↓reduceIte]
                exact lt_of_le_of_lt (C.step _ _ (dual x y e))
                  (lt_of_lt_of_le hx_val (C.step _ _ e))
    have hvp : v p := hforced v hv
    dsimp only [v] at hvp
    have hAnp : A (neg p) := .refl
    simp [hAnp] at hvp
    exact hno hvp
  · intro hreach v hv
    by_contra hnp
    have hvn : v (neg p) := (hv.flip p).mpr hnp
    exact hnp (hv.path hreach hvn)

/-- O(1) rank pruning for forced-literal queries: if `rank (neg p) > rank p`,
`p` cannot be forced true. -/
theorem forced_prune_rank {E : L → L → Prop} (C : Ranking E)
    (neg : L → L) (inv : Function.Involutive neg)
    (dual : ∀ x y, E x y → E (neg y) (neg x))
    (sat : ∀ x, C.rank x ≠ C.rank (neg x)) {p : L}
    (h : C.rank p < C.rank (neg p)) : ¬ Forced E neg p := by
  rw [forced_iff_reach_self C neg inv dual sat p]
  intro reach
  have := rank_le_of_path C reach
  omega

/-- Any path witnessing that `p` is forced stays inside `[rank (neg p), rank p]`. -/
theorem forced_path_in_slice {E : L → L → Prop} (C : Ranking E)
    (neg : L → L) {p w : L}
    (p1 : ImpPath E (neg p) w) (p2 : ImpPath E w p) :
    C.rank (neg p) ≤ C.rank w ∧ C.rank w ≤ C.rank p :=
  ⟨rank_le_of_path C p1, rank_le_of_path C p2⟩

/-- Asserting a unit literal `q` is consistent with a satisfiable implication
graph iff `q` does not reach `neg q` (equivalently `neg q` is not forced). -/
theorem unit_consistent_iff {E : L → L → Prop} (C : Ranking E)
    (neg : L → L) (inv : Function.Involutive neg)
    (dual : ∀ x y, E x y → E (neg y) (neg x))
    (sat : ∀ x, C.rank x ≠ C.rank (neg x)) (q : L) :
    (∃ v, ValidVal E neg v ∧ v q) ↔ ¬ ImpPath E q (neg q) := by
  have hforced := forced_iff_reach_self C neg inv dual sat (neg q)
  rw [inv q] at hforced
  constructor
  · rintro ⟨v, hv, hvq⟩ hreach
    have hvnq : v (neg q) := hv.path hreach hvq
    exact ((hv.flip q).mp hvnq) hvq
  · intro hno
    have hnf : ¬ Forced E neg (neg q) := fun hf => hno (hforced.mp hf)
    unfold Forced at hnf
    push_neg at hnf
    obtain ⟨v, hv, hvnq⟩ := hnf
    refine ⟨v, hv, ?_⟩
    by_contra hnq
    exact hvnq ((hv.flip q).mpr hnq)

/-- Soundness of forward unit closure: asserting `q` forces every literal
reachable from `q` to be true (and its negation false). -/
theorem unit_closure_sound {E : L → L → Prop} {neg : L → L} {v : L → Prop}
    (hv : ValidVal E neg v) {q x : L} (hq : v q) (hreach : ImpPath E q x) :
    v x ∧ ¬ v (neg x) := by
  have hx := hv.path hreach hq
  exact ⟨hx, fun hnx => (hv.flip x).mp hnx hx⟩

end Datra.Topology.ForcedLiterals
