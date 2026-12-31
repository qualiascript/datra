import DatraTopology.DepthFirst
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt

/-!
# Weak-level incremental DAG & SCC maintenance (BFG-T)

Formalizes the weak topological level invariants and subquadratic `O(m^{3/2})`
work bound behind Bender–Fineman–Gilbert–Tarjan (Algorithm S) used for
incremental edge insertions across nested scopes:

1. **Weak topological invariant (`WeakTopo E lvl`)**: every edge `(u, v)` has
   `lvl u ≤ lvl v`.
2. **O(1) forward fast path (`forward_edge_acyclic`)**: inserting `(u, v)` with
   `lvl u < lvl v` can never close a cycle and immediately preserves `WeakTopo`.
3. **Localized window (`path_level_bounds`)**: any path `v ~> u` lies inside
   `[lvl v, lvl u]`.
4. **Promotion & SCC contraction soundness**:
   - Raising `{w | Path E v w ∧ lvl w < L}` to `L ≥ lvl u` preserves `WeakTopo`.
   - When `Path E v u` closes a cycle, raising reachable vertices with
     `lvl < lvl u` to `lvl u` places the entire new SCC
     `C = {w | Path E v w ∧ Path E w u}` at level `lvl u`, so contracting `C`
     into one representative preserves `WeakTopo` globally.
5. **Exact ancestor-arc lower bound (`ancInv_bump`) & `O(m^{3/2})` total work**:
   In any acyclic graph maintained with backward-search budget `Δ ≥ 1`, every
   vertex at level `ℓ` has at least `(ℓ - 1) * Δ` ancestor arcs, bounding
   `lvl w ≤ 1 + m / Δ` and total backward + forward edge scans across `m`
   insertions by `m * Δ + m * (m / Δ) ≤ 2 * m * (√m + 1)`.
-/

namespace Datra.Topology.Incremental

universe u
variable {V : Type u}

/-- Weak topological numbering: edges never go strictly downward in level. -/
def WeakTopo (E : V → V → Prop) (lvl : V → ℕ) : Prop :=
  ∀ u v, E u v → lvl u ≤ lvl v

/-- Directed reachability. -/
abbrev Reach (E : V → V → Prop) : V → V → Prop :=
  Relation.ReflTransGen E

/-- Nonempty directed reachability. -/
abbrev PosReach (E : V → V → Prop) : V → V → Prop :=
  Relation.TransGen E

/-- Acyclicity: no vertex has a nonempty path back to itself. -/
def Acyclic (E : V → V → Prop) : Prop :=
  ∀ x, ¬ PosReach E x x

/-- Inserting one directed edge `(u, v)`. -/
def addEdge (E : V → V → Prop) (u v : V) : V → V → Prop :=
  fun x y => E x y ∨ (x = u ∧ y = v)

theorem reach_level_le {E : V → V → Prop} {lvl : V → ℕ}
    (hw : WeakTopo E lvl) {u v : V} (p : Reach E u v) : lvl u ≤ lvl v := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (hw _ _ e)

/-- O(1) forward fast path: an edge from a strictly lower level to a strictly
higher level can never close a cycle. -/
theorem forward_edge_acyclic {E : V → V → Prop} {lvl : V → ℕ}
    (hw : WeakTopo E lvl) {u v : V} (h : lvl u < lvl v) :
    ¬ Reach E v u := by
  intro p
  have := reach_level_le hw p
  omega

/-- Adding a forward edge preserves `WeakTopo` immediately with zero level edits. -/
theorem forward_edge_weakTopo {E : V → V → Prop} {lvl : V → ℕ}
    (hw : WeakTopo E lvl) {u v : V} (h : lvl u ≤ lvl v) :
    WeakTopo (addEdge E u v) lvl := by
  intro x y e
  rcases e with e | ⟨rfl, rfl⟩
  · exact hw x y e
  · exact h

/-- Adding an edge `(u, v)` to an acyclic graph keeps it acyclic iff `¬ Reach E v u`. -/
theorem addEdge_acyclic_iff {E : V → V → Prop} (ha : Acyclic E) (u v : V) :
    Acyclic (addEdge E u v) ↔ ¬ Reach E v u := by
  constructor
  · intro ha' hvu
    have hvu' : Reach (addEdge E u v) v u :=
      Relation.ReflTransGen.mono (fun _ _ e => Or.inl e) hvu
    exact ha' u (Relation.TransGen.head' (Or.inr ⟨rfl, rfl⟩) hvu')
  · intro hno x hcyc
    -- Decompose any cycle in `addEdge E u v`: either entirely in `E` or passes through `(u, v)`.
    have split : ∀ a b, PosReach (addEdge E u v) a b →
        PosReach E a b ∨ (Reach E a u ∧ Reach E v b) := by
      intro a b p
      induction p with
      | single e =>
        rcases e with e | ⟨rfl, rfl⟩
        · exact Or.inl (.single e)
        · exact Or.inr ⟨.refl, .refl⟩
      | tail _ e ih =>
        rcases ih with h1 | ⟨au, vb⟩
        · rcases e with e | ⟨rfl, rfl⟩
          · exact Or.inl (h1.tail e)
          · exact Or.inr ⟨h1.to_reflTransGen, .refl⟩
        · rcases e with e | ⟨rfl, rfl⟩
          · exact Or.inr ⟨au, vb.tail e⟩
          · exact Or.inr ⟨au, .refl⟩
    rcases split x x hcyc with hE | ⟨xu, vx⟩
    · exact ha x hE
    · exact hno (vx.trans xu)

/-- Every vertex on a path from `v` to `u` lies within the level window
`[lvl v, lvl u]`. -/
theorem path_level_bounds {E : V → V → Prop} {lvl : V → ℕ}
    (hw : WeakTopo E lvl) {v w u : V} (p1 : Reach E v w) (p2 : Reach E w u) :
    lvl v ≤ lvl w ∧ lvl w ≤ lvl u :=
  ⟨reach_level_le hw p1, reach_level_le hw p2⟩

/-- Forward promotion: raise every vertex reachable from `v` with level `< L`
to `L`. -/
def promote (E : V → V → Prop) (lvl : V → ℕ) (v : V) (L : ℕ) [DecidablePred fun w => Reach E v w ∧ lvl w < L] :
    V → ℕ :=
  fun w => if Reach E v w ∧ lvl w < L then L else lvl w

/-- Forward promotion never decreases any vertex's level. -/
theorem le_promote (E : V → V → Prop) (lvl : V → ℕ) (v : V) (L : ℕ)
    [DecidablePred fun w => Reach E v w ∧ lvl w < L] (w : V) :
    lvl w ≤ promote E lvl v L w := by
  unfold promote
  split
  · next h => exact Nat.le_of_lt h.2
  · exact le_rfl

/-- Forward promotion to `L` with `lvl u ≤ L` restores `WeakTopo` for every
existing edge AND for the newly inserted edge `(u, v)` (provided `u` itself
was not raised above `L` — which is automatic since `promote ≤ max (lvl w) L`). -/
theorem promote_preserves_weakTopo {E : V → V → Prop} {lvl : V → ℕ}
    (hw : WeakTopo E lvl) {u v : V} {L : ℕ} (huL : lvl u ≤ L)
    [DecidablePred fun w => Reach E v w ∧ lvl w < L] :
    WeakTopo (addEdge E u v) (promote E lvl v L) := by
  intro x y e
  rcases e with e | ⟨rfl, rfl⟩
  · unfold promote
    split
    · next hx =>
      split
      · exact le_rfl
      · next hy =>
        have hreach : Reach E v y := hx.1.tail e
        by_contra hlt
        exact hy ⟨hreach, by omega⟩
    · next hx =>
      have hle : lvl x ≤ lvl y := hw x y e
      exact hle.trans (le_promote E lvl v L y)
  · -- New edge `(u, v)`: `promote u ≤ L ≤ promote v`.
    have hu_le : promote E lvl y L x ≤ L := by
      unfold promote
      split
      · exact le_rfl
      · exact huL
    have hv_ge : L ≤ promote E lvl y L y := by
      unfold promote
      split
      · exact le_rfl
      · next h =>
        by_contra hlt
        exact h ⟨.refl, by omega⟩
    exact hu_le.trans hv_ge

/-- When inserting `(u, v)` closes a cycle (`Reach E v u`), raising reachable
vertices from `v` with `lvl < lvl u` to `lvl u` places every member of the
new SCC `C = {w | Reach E v w ∧ Reach E w u}` at the exact same level `lvl u`,
so contracting `C` preserves `WeakTopo` globally. -/
theorem cycle_scc_uniform_level {E : V → V → Prop} {lvl : V → ℕ}
    (hw : WeakTopo E lvl) {u v : V}
    [DecidablePred fun w => Reach E v w ∧ lvl w < lvl u]
    {w : V} (hvw : Reach E v w) (hwu : Reach E w u) :
    promote E lvl v (lvl u) w = lvl u := by
  have hle : lvl w ≤ lvl u := reach_level_le hw hwu
  unfold promote
  split
  · rfl
  · next h =>
    have : ¬ lvl w < lvl u := fun hlt => h ⟨hvw, hlt⟩
    omega

/-- Contracting any subset `C` of vertices that share a uniform level `L` into
one representative at level `L` preserves `WeakTopo` on the quotient graph. -/
theorem contract_preserves_weakTopo {E : V → V → Prop} {lvl : V → ℕ}
    (hw : WeakTopo E lvl) {C : V → Prop} {L : ℕ}
    (hunif : ∀ w, C w → lvl w = L) (rep : V) (hrep : C rep)
    [DecidablePred C] :
    let q (x : V) : V := if C x then rep else x
    let E' (a b : V) : Prop := ∃ x y, E x y ∧ q x = a ∧ q y = b
    WeakTopo E' lvl := by
  intro q E' a b ⟨x, y, hxy, ha, hb⟩
  have hqx : lvl (q x) = lvl x := by
    dsimp only [q]
    split
    · next hx => rw [hunif rep hrep, hunif x hx]
    · rfl
  have hqy : lvl (q y) = lvl y := by
    dsimp only [q]
    split
    · next hy => rw [hunif rep hrep, hunif y hy]
    · rfl
  rw [← ha, ← hb, hqx, hqy]
  exact hw x y hxy

section SubquadraticBound

/-!
## Exact BFG-T ancestor-arc invariant and `O(m^{3/2})` total work bound

Let `E : Finset (V × V)` be a finite acyclic edge set and `Δ : ℕ` be the
backward-search arc budget. The invariant `AncInv E lvl Δ` states that every
vertex `w` at level `ℓ` has at least `(ℓ - 1) * Δ` ancestor arcs in `E`.
-/

/-- Edge relation induced by a finite arc set `E`. -/
def MemEdge (E : Finset (V × V)) (x y : V) : Prop :=
  (x, y) ∈ E

/-- Ancestor arcs of `w`: all arcs `(x, y) ∈ E` whose head `y` can reach `w`. -/
noncomputable def ancArcs (E : Finset (V × V)) (w : V) : Finset (V × V) := by
  classical
  exact E.filter fun e => Reach (MemEdge E) e.2 w

/-- BFG-T inductive invariant: every vertex at level `lvl w` has at least
`(lvl w - 1) * Δ` distinct ancestor arcs. -/
def AncInv (E : Finset (V × V)) (lvl : V → ℕ) (Δ : ℕ) : Prop :=
  ∀ w, (lvl w - 1) * Δ ≤ (ancArcs E w).card

theorem ancInv_init (E : Finset (V × V)) (Δ : ℕ) :
    AncInv E (fun _ => 1) Δ := by
  intro w
  simp

theorem ancArcs_mono_edge {E E' : Finset (V × V)} (hsub : E ⊆ E') (w : V) :
    ancArcs E w ⊆ ancArcs E' w := by
  classical
  intro e he
  simp only [ancArcs, Finset.mem_filter] at he ⊢
  exact ⟨hsub he.1, Relation.ReflTransGen.mono (fun _ _ h => hsub h) he.2⟩

theorem ancArcs_mono_reach {E : Finset (V × V)} {u w : V}
    (hp : Reach (MemEdge E) u w) :
    ancArcs E u ⊆ ancArcs E w := by
  classical
  intro e he
  simp only [ancArcs, Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.trans hp⟩

/-- Every finite nonempty set in an acyclic graph has a path-minimal element:
no other element of `B` can reach it. -/
theorem exists_path_minimal {E : V → V → Prop} (ha : Acyclic E)
    (B : Finset V) (hne : B.Nonempty) :
    ∃ a₀ ∈ B, ∀ z ∈ B, Reach E z a₀ → z = a₀ := by
  induction hn : B.card using Nat.strong_induction_on generalizing B with
  | h n ih =>
    obtain ⟨x, hx⟩ := hne
    by_cases hmin : ∀ z ∈ B, Reach E z x → z = x
    · exact ⟨x, hx, hmin⟩
    · push_neg at hmin
      obtain ⟨y, hyB, hyx, hyne⟩ := hmin
      -- Restrict to strict predecessors of `x` in `B`.
      classical
      let B' := B.filter fun z => Reach E z x ∧ z ≠ x
      have hsub : B' ⊆ B := Finset.filter_subset _ _
      have hy' : y ∈ B' := Finset.mem_filter.mpr ⟨hyB, hyx, hyne⟩
      have hxnot : x ∉ B' := by simp [B']
      have hlt : B'.card < B.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => hxnot (eq ▸ hx)⟩)
      obtain ⟨a₀, ha₀', hmin'⟩ := ih B'.card (hn ▸ hlt) B' ⟨y, hy'⟩ rfl
      refine ⟨a₀, hsub ha₀', fun z hz hza => ?_⟩
      have ha₀x : Reach E a₀ x := (Finset.mem_filter.mp ha₀').2.1
      have hzx : Reach E z x := hza.trans ha₀x
      by_cases hzx_eq : z = x
      · rcases hzx_eq with rfl
        -- `a₀ ~> z` and `z ~> a₀` with `a₀ ≠ z` contradicts acyclicity.
        have ha₀ne : a₀ ≠ z := (Finset.mem_filter.mp ha₀').2.2
        have hpos : PosReach E a₀ z := by
          cases ha₀x with
          | refl => exact (ha₀ne rfl).elim
          | tail p e => exact Relation.TransGen.tail'_iff.mpr ⟨_, p, e⟩
        exact (ha z (Relation.TransGen.trans_right hza hpos)).elim
      · exact hmin' z (Finset.mem_filter.mpr ⟨hz, hzx, hzx_eq⟩) hza

/-- Key BFG-T Lemma (Level-Bump Invariant):
When backward search from `u` (at level `ℓ = lvl u`) traverses a set `S ⊆ E`
of at least `Δ` distinct arcs all reaching `u` with both endpoints at level `ℓ`,
promoting reachable vertices from `v` (after adding `(u, v)`) to `ℓ + 1`
preserves `AncInv`. -/
theorem ancInv_bump [DecidableEq V] {E : Finset (V × V)} {lvl : V → ℕ} {Δ : ℕ}
    (ha : Acyclic (MemEdge E))
    (hinv : AncInv E lvl Δ)
    {u v : V} (hpos : 1 ≤ lvl u)
    (S : Finset (V × V)) (hSE : S ⊆ E) (hScard : Δ ≤ S.card)
    (hSlvl : ∀ e ∈ S, lvl e.1 = lvl u ∧ lvl e.2 = lvl u)
    (hSreach : ∀ e ∈ S, Reach (MemEdge E) e.2 u)
    (hSnonempty : S.Nonempty) :
    let E' := insert (u, v) E
    ∀ w, Reach (MemEdge E') v w →
      lvl u * Δ ≤ (ancArcs E' w).card := by
  classical
  intro E' w hvw
  have hsubE : E ⊆ E' := Finset.subset_insert _ _
  -- Collect all endpoints of `S` and choose a path-minimal vertex `a₀`.
  let B : Finset V := S.image Prod.fst ∪ S.image Prod.snd
  have hBne : B.Nonempty := by
    obtain ⟨e, he⟩ := hSnonempty
    exact ⟨e.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)⟩
  obtain ⟨a₀, ha₀B, hmin⟩ := exists_path_minimal ha B hBne
  have ha₀_lvl : lvl a₀ = lvl u := by
    rcases Finset.mem_union.mp ha₀B with h1 | h2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact (hSlvl e he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2; exact (hSlvl e he).2
  have ha₀_reach_u : Reach (MemEdge E) a₀ u := by
    rcases Finset.mem_union.mp ha₀B with h1 | h2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
      exact Relation.ReflTransGen.head (hSE he) (hSreach e he)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      exact hSreach e he
  have huw : Reach (MemEdge E') u w :=
    Relation.ReflTransGen.head (Finset.mem_insert_self _ _) hvw
  -- `ancArcs E a₀` and `S` are both contained in `ancArcs E' w`.
  have hA_sub : ancArcs E a₀ ⊆ ancArcs E' w := by
    intro e he
    have he' := ancArcs_mono_edge hsubE a₀ he
    exact ancArcs_mono_reach
      ((Relation.ReflTransGen.mono (fun _ _ h => hsubE h) ha₀_reach_u).trans huw) he'
  have hS_sub : S ⊆ ancArcs E' w := by
    intro e he
    simp only [ancArcs, Finset.mem_filter]
    exact ⟨hsubE (hSE he),
      (Relation.ReflTransGen.mono (fun _ _ h => hsubE h) (hSreach e he)).trans huw⟩
  -- `ancArcs E a₀` and `S` are disjoint by minimality of `a₀` and acyclicity!
  have hdisj : Disjoint (ancArcs E a₀) S := by
    rw [Finset.disjoint_left]
    intro e heA heS
    simp only [ancArcs, Finset.mem_filter] at heA
    have he1B : e.1 ∈ B := Finset.mem_union_left _ (Finset.mem_image_of_mem _ heS)
    have hreach : Reach (MemEdge E) e.1 a₀ :=
      Relation.ReflTransGen.head (hSE heS) heA.2
    have heq : e.1 = a₀ := hmin e.1 he1B hreach
    have hcyc : PosReach (MemEdge E) a₀ a₀ :=
      Relation.TransGen.head' (heq ▸ hSE heS) heA.2
    exact ha a₀ hcyc
  have hunion : ancArcs E a₀ ∪ S ⊆ ancArcs E' w := Finset.union_subset hA_sub hS_sub
  have hcard : (ancArcs E a₀).card + S.card ≤ (ancArcs E' w).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  have hih : (lvl u - 1) * Δ ≤ (ancArcs E a₀).card := by
    rw [← ha₀_lvl]; exact hinv a₀
  have hmul : (lvl u - 1) * Δ + Δ = lvl u * Δ := by
    cases h : lvl u with
    | zero => omega
    | succ k => simp [Nat.succ_mul]
  omega

/-- Immediate consequence of `AncInv`: every vertex level is bounded by
`1 + m / Δ` where `m = E.card`. -/
theorem level_upper_bound {E : Finset (V × V)} {lvl : V → ℕ} {Δ : ℕ}
    (hΔ : 0 < Δ) (hinv : AncInv E lvl Δ) (w : V) :
    lvl w ≤ 1 + E.card / Δ := by
  have h1 : (lvl w - 1) * Δ ≤ (ancArcs E w).card := hinv w
  have h2 : (ancArcs E w).card ≤ E.card := by
    classical
    exact Finset.card_filter_le _ _
  have h3 : (lvl w - 1) * Δ ≤ E.card := h1.trans h2
  have h4 : lvl w - 1 ≤ E.card / Δ := (Nat.le_div_iff_mul_le hΔ).mpr h3
  omega

/-- Total BFG-T work bound across `m` edge insertions with budget `Δ ≥ 1`:
- Backward work: at most `Δ` arcs per insertion (`≤ m * Δ`).
- Forward work: each of the `m` arcs is scanned only when its tail's level
  strictly increases, at most `m / Δ` times (`≤ m * (m / Δ)`).
Instantiating `Δ = Nat.sqrt m + 1` gives an explicit `O(m^{3/2})` bound. -/
theorem bfgt_total_work_bound (m Δ bwdWork fwdWork : ℕ)
    (hbwd : bwdWork ≤ m * Δ) (hfwd : fwdWork ≤ m * (m / Δ)) :
    bwdWork + fwdWork ≤ m * (Δ + m / Δ) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add hbwd hfwd

theorem bfgt_sqrt_bound (m bwdWork fwdWork : ℕ)
    (hbwd : bwdWork ≤ m * (Nat.sqrt m + 1))
    (hfwd : fwdWork ≤ m * (m / (Nat.sqrt m + 1))) :
    bwdWork + fwdWork ≤ 2 * m * (Nat.sqrt m + 1) := by
  have hdiv : m / (Nat.sqrt m + 1) ≤ Nat.sqrt m + 1 :=
    Nat.div_le_of_le_mul (Nat.le_of_lt (Nat.lt_succ_sqrt m))
  have h1 := bfgt_total_work_bound m (Nat.sqrt m + 1) bwdWork fwdWork hbwd hfwd
  have h2 : Nat.sqrt m + 1 + m / (Nat.sqrt m + 1) ≤ 2 * (Nat.sqrt m + 1) := by omega
  calc
    bwdWork + fwdWork ≤ m * (Nat.sqrt m + 1 + m / (Nat.sqrt m + 1)) := h1
    _ ≤ m * (2 * (Nat.sqrt m + 1)) := Nat.mul_le_mul_left m h2
    _ = 2 * m * (Nat.sqrt m + 1) := by ring

end SubquadraticBound

end Datra.Topology.Incremental
