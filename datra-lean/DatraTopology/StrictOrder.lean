import DatraTopology.Kosaraju
import Mathlib.Order.Lattice

/-!
# Sparse strict/non-strict order graphs via Kosaraju SCCs

An order system is given directly by a sparse generating edge list labeled
with `le` or `lt`, never by an explicit quadratic transitive closure.
Kosaraju's linear-time SCC ranking simultaneously:
- collapses `u ≤ v ∧ v ≤ u` into SCC equivalence classes,
- decides strict-cycle consistency (with the rank itself as a witnessing model),
- prunes pairwise reachability queries to the rank slice `[rank u, rank v]`, and
- computes the exact greatest forward bound refinement over any semilattice in
  a single topological pass over the SCC blocks.
-/

namespace Datra.Topology.Order
open Datra.Topology.Exchange Datra.Topology.Exchange.DFS

universe u v

/-- Generating order edge polarity: non-strict (`≤`) or strict (`<`). -/
inductive Rel where
  | le
  | lt
  deriving DecidableEq, Repr

/-- Composing edge relations along a path: strict absorbs non-strict. -/
def Rel.comp : Rel → Rel → Rel
  | .le, .le => .le
  | _, _ => .lt

variable {V : Type u}

/-- Underlying directed edges, forgetting strictness. -/
def underlying (es : List (V × V × Rel)) : List (V × V) :=
  es.map fun e => (e.1, e.2.1)

/-- Directed adjacency of the generating edges. -/
def Edge (es : List (V × V × Rel)) (u v : V) : Prop :=
  (u, v) ∈ underlying es

/-- Non-strict reachability (`u ≤* v`). -/
abbrev LePath (es : List (V × V × Rel)) : V → V → Prop :=
  Relation.ReflTransGen (Edge es)

/-- Strict reachability (`u <* v`): a path containing at least one strict edge. -/
def LtPath (es : List (V × V × Rel)) (u v : V) : Prop :=
  ∃ a b, LePath es u a ∧ (a, b, .lt) ∈ es ∧ LePath es b v

/-- A numerical valuation satisfying all generating constraints. -/
def Satisfies (es : List (V × V × Rel)) (φ : V → ℕ) : Prop :=
  ∀ u v r, (u, v, r) ∈ es →
    match r with
    | .le => φ u ≤ φ v
    | .lt => φ u < φ v

/-- Consistency: no vertex has a strict path back to itself. -/
def Consistent (es : List (V × V × Rel)) : Prop :=
  ∀ u, ¬ LtPath es u u

theorem mem_edge_of_mem {es : List (V × V × Rel)} {u v : V} {r : Rel}
    (h : (u, v, r) ∈ es) : Edge es u v :=
  List.mem_map.mpr ⟨(u, v, r), h, rfl⟩

theorem rank_le_of_path {es : List (V × V × Rel)} (R : Ranking (Edge es))
    {u v : V} (p : LePath es u v) : R.rank u ≤ R.rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (R.step _ _ e)

theorem rank_lt_of_lt_path {es : List (V × V × Rel)} (R : Ranking (Edge es))
    (ok : ∀ u v, (u, v, .lt) ∈ es → R.rank u ≠ R.rank v)
    {u v : V} (p : LtPath es u v) : R.rank u < R.rank v := by
  obtain ⟨a, b, ua, ab, bv⟩ := p
  have h1 := rank_le_of_path R ua
  have h2 := R.step a b (mem_edge_of_mem ab)
  have hne := ok a b ab
  have h3 := rank_le_of_path R bv
  omega

/-- The SCC rank itself satisfies every constraint whenever no strict edge stays
within a single SCC. -/
theorem satisfies_rank {es : List (V × V × Rel)} (R : Ranking (Edge es))
    (ok : ∀ u v, (u, v, .lt) ∈ es → R.rank u ≠ R.rank v) :
    Satisfies es R.rank := by
  intro u v r h
  have step := R.step u v (mem_edge_of_mem h)
  cases r with
  | le => exact step
  | lt =>
    have hne := ok u v h
    omega

theorem satisfies_le_path {es : List (V × V × Rel)} {φ : V → ℕ}
    (h : Satisfies es φ) {u v : V} (p : LePath es u v) : φ u ≤ φ v := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨⟨a, b, r⟩, mem, eq⟩ := List.mem_map.mp e
    simp only [Prod.mk.injEq] at eq
    rcases eq with ⟨rfl, rfl⟩
    have hr := h a b r mem
    cases r with
    | le => exact ih.trans hr
    | lt => exact ih.trans (Nat.le_of_lt hr)

theorem consistent_of_satisfies {es : List (V × V × Rel)} {φ : V → ℕ}
    (h : Satisfies es φ) : Consistent es := by
  intro u ⟨a, b, ua, ab, bu⟩
  have h1 := satisfies_le_path h ua
  have h2 : φ a < φ b := h a b .lt ab
  have h3 := satisfies_le_path h bu
  omega

/-- Exact SCC characterization of strict-order consistency:
no strict cycle iff no strict generating edge has both endpoints in the same SCC,
iff the constraints admit a `ℕ`-valued model (witnessed directly by `R.rank`). -/
theorem consistent_iff_no_strict_in_scc {es : List (V × V × Rel)} (R : Ranking (Edge es)) :
    Consistent es ↔ ∀ u v, (u, v, .lt) ∈ es → R.rank u ≠ R.rank v := by
  constructor
  · intro hc u v h eq
    obtain ⟨_, vu⟩ := (R.same u v).mp eq
    exact hc u ⟨u, v, .refl, h, vu⟩
  · intro ok
    exact consistent_of_satisfies (satisfies_rank R ok)

theorem satisfiable_iff_consistent {es : List (V × V × Rel)} (R : Ranking (Edge es)) :
    (∃ φ : V → ℕ, Satisfies es φ) ↔ Consistent es := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact consistent_of_satisfies hφ
  · intro hc
    exact ⟨R.rank, satisfies_rank R ((consistent_iff_no_strict_in_scc R).mp hc)⟩

/-- Mutual `≤`-reachability is identical to SCC rank equality. -/
theorem rank_equiv_iff {es : List (V × V × Rel)} (R : Ranking (Edge es)) (u v : V) :
    R.rank u = R.rank v ↔ LePath es u v ∧ LePath es v u :=
  R.same u v

/-- O(1) topological-rank pruning for pairwise order queries. -/
theorem query_prune {es : List (V × V × Rel)} (R : Ranking (Edge es)) {u v : V}
    (h : R.rank v < R.rank u) : ¬ LePath es u v := by
  intro p
  have := rank_le_of_path R p
  omega

/-- Every intermediate vertex on a path from `u` to `v` lies in the rank slice
`[R.rank u, R.rank v]`. -/
theorem path_in_rank_slice {es : List (V × V × Rel)} (R : Ranking (Edge es))
    {u w v : V} (p1 : LePath es u w) (p2 : LePath es w v) :
    R.rank u ≤ R.rank w ∧ R.rank w ≤ R.rank v :=
  ⟨rank_le_of_path R p1, rank_le_of_path R p2⟩

/-- Explicit linear-time consistency check using Kosaraju SCCs. -/
def checkConsistent [DecidableEq V] (vs : List V) (es : List (V × V × Rel)) : Bool :=
  let r := componentNo vs (underlying es)
  es.all fun e => match e.2.2 with
    | .le => true
    | .lt => decide (r e.1 ≠ r e.2.1)

theorem checkConsistent_iff [DecidableEq V] [Fintype V] {vs : List V}
    (hv : ListsAll vs) (es : List (V × V × Rel)) :
    checkConsistent vs es = true ↔ Consistent es := by
  let R : Ranking (Edge es) := ranking (es := underlying es) hv (fun _ _ => Iff.rfl)
  rw [consistent_iff_no_strict_in_scc R]
  unfold checkConsistent
  simp only [List.all_eq_true]
  constructor
  · intro h u v mem
    have := h (u, v, .lt) mem
    simpa [R, ranking] using this
  · intro h e mem
    rcases e with ⟨u, v, r⟩
    cases r with
    | le => rfl
    | lt => simpa [R, ranking] using h u v mem

/-- Combined work bound for Kosaraju SCC decomposition plus one linear pass
over the generating edges: at most `11V + 6E`. -/
theorem linear_consistency_cost [DecidableEq V] [Fintype V] {vs : List V}
    (hv : ListsAll vs) (es : List (V × V × Rel)) :
    ∃ cost, Execution vs (underlying es) cost ∧
      cost + es.length ≤ 11 * vs.length + 6 * es.length := by
  obtain ⟨cost, hrun⟩ := executes hv (underlying es)
  have hlin := linear hv hrun
  rw [underlying, List.length_map] at hlin
  exact ⟨cost, hrun, by omega⟩

section SinglePassPropagation

/-!
## Single-pass linear DAG bound propagation over an arbitrary semilattice

Given any domain semilattice `(D, ≤, ⊓)` and a monotone forward-bound operator
`fwd : Rel → D → D` with `d ≤ fwd .le d` (every value satisfies `≤` itself),
one forward pass in topological SCC order computes the exact greatest
consistent refinement below `init` — without fixed-point iteration or fuel.
-/

variable {D : Type v} [SemilatticeInf D]

/-- A domain assignment refining `init`, equating equivalent SCC members, and
respecting every forward generating edge constraint. -/
structure ValidDomain (es : List (V × V × Rel)) (R : Ranking (Edge es))
    (init : V → D) (fwd : Rel → D → D) (ψ : V → D) : Prop where
  le_init : ∀ x, ψ x ≤ init x
  scc_eq : ∀ x y, R.rank x = R.rank y → ψ x = ψ y
  edge_ok : ∀ u v r, (u, v, r) ∈ es → ψ v ≤ fwd r (ψ u)

variable [DecidableEq V]

/-- Meet of a list of domain values, seeded by `acc`. -/
def listInf (acc : D) : List D → D
  | [] => acc
  | d :: ds => listInf (acc ⊓ d) ds

theorem listInf_le_acc (acc : D) (ds : List D) : listInf acc ds ≤ acc := by
  induction ds generalizing acc with
  | nil => exact le_rfl
  | cons d ds ih => exact (ih _).trans inf_le_left

theorem listInf_le_mem (acc : D) {ds : List D} {x : D} (hx : x ∈ ds) :
    listInf acc ds ≤ x := by
  induction ds generalizing acc with
  | nil => cases hx
  | cons d ds ih =>
    rw [listInf]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (listInf_le_acc (acc ⊓ x) ds).trans inf_le_right
    · exact ih _ hx

theorem le_listInf {z acc : D} {ds : List D} (hacc : z ≤ acc)
    (hds : ∀ d ∈ ds, z ≤ d) : z ≤ listInf acc ds := by
  induction ds generalizing acc with
  | nil => exact hacc
  | cons d ds ih =>
    exact ih (le_inf hacc (hds d List.mem_cons_self))
      (fun x hx => hds x (List.mem_cons_of_mem _ hx))

/-- Update all members of a single SCC block `cs` to the meet of their initial
domains and all incoming cross-SCC edge constraints from already-finalized
predecessors. -/
def updateBlock (es : List (V × V × Rel)) (r : V → ℕ) (init : V → D)
    (fwd : Rel → D → D) (k : ℕ) (cs : List V) (cur : V → D) : V → D :=
  match cs with
  | [] => cur
  | c0 :: rest =>
    let base := listInf (init c0) (rest.map init)
    let incoming := es.filterMap fun e =>
      if e.2.1 ∈ cs ∧ r e.1 < k then some (fwd e.2.2 (cur e.1)) else none
    let val := listInf base incoming
    fun x => if x ∈ cs then val else cur x

/-- Single topological forward pass over the SCC blocks `bs`, numbered from `k`. -/
def propagateBlocks (es : List (V × V × Rel)) (r : V → ℕ) (init : V → D)
    (fwd : Rel → D → D) : List (List V) → ℕ → (V → D) → (V → D)
  | [], _, cur => cur
  | cs :: bs, k, cur =>
    propagateBlocks es r init fwd bs (k + 1) (updateBlock es r init fwd k cs cur)

/-- End-to-end single-pass forward propagation using Kosaraju SCC blocks. -/
def propagateForward (vs : List V) (es : List (V × V × Rel))
    (init : V → D) (fwd : Rel → D → D) : V → D :=
  let bs := decompose vs (underlying es)
  propagateBlocks es (label bs 0) init fwd bs 0 init

private theorem updateBlock_eq_of_not_mem (es : List (V × V × Rel)) (r : V → ℕ)
    (init : V → D) (fwd : Rel → D → D) (k : ℕ) (cs : List V) (cur : V → D)
    {x : V} (hx : x ∉ cs) :
    updateBlock es r init fwd k cs cur x = cur x := by
  cases cs with
  | nil => rfl
  | cons c0 rest =>
    dsimp only [updateBlock]
    rw [if_neg hx]

private theorem propagateBlocks_eq_of_lt (es : List (V × V × Rel)) (r : V → ℕ)
    (init : V → D) (fwd : Rel → D → D) (bs : List (List V)) (k : ℕ) (cur : V → D)
    {x : V} (hfresh : ∀ cs ∈ bs, x ∉ cs) :
    propagateBlocks es r init fwd bs k cur x = cur x := by
  induction bs generalizing k cur with
  | nil => rfl
  | cons cs bs ih =>
    rw [propagateBlocks, ih (k + 1) _ (fun c hc => hfresh c (List.mem_cons_of_mem _ hc)),
      updateBlock_eq_of_not_mem _ _ _ _ _ _ _ (hfresh cs List.mem_cons_self)]

/-- Exact soundness and optimality of the single topological pass over a
partition `bs` whose blocks are pairwise disjoint and ordered by `r`
(precisely the output of Kosaraju's `decompose`). -/
theorem propagateBlocks_spec
    {es : List (V × V × Rel)} (R : Ranking (Edge es))
    (ok : ∀ u v, (u, v, .lt) ∈ es → R.rank u ≠ R.rank v)
    (init : V → D) (fwd : Rel → D → D)
    (mono : ∀ rel {a b : D}, a ≤ b → fwd rel a ≤ fwd rel b)
    (refl_le : ∀ d : D, d ≤ fwd .le d)
    (bs : List (List V)) (k : ℕ) (cur : V → D)
    (hpart : ∀ (j : ℕ) (hj : j < bs.length) (x : V), x ∈ bs[j] ↔ R.rank x = k + j)
    (hprev_init : ∀ x, R.rank x < k → cur x ≤ init x)
    (hprev_scc : ∀ x y, R.rank x < k → R.rank x = R.rank y → cur x = cur y)
    (hprev_edge : ∀ u v rel, (u, v, rel) ∈ es → R.rank v < k → cur v ≤ fwd rel (cur u))
    (hprev_max : ∀ ψ, ValidDomain es R init fwd ψ → ∀ x, R.rank x < k → ψ x ≤ cur x) :
    let res := propagateBlocks es R.rank init fwd bs k cur
    (∀ x, R.rank x < k + bs.length → res x ≤ init x) ∧
    (∀ x y, R.rank x < k + bs.length → R.rank x = R.rank y → res x = res y) ∧
    (∀ u v rel, (u, v, rel) ∈ es → R.rank v < k + bs.length → res v ≤ fwd rel (res u)) ∧
    (∀ ψ, ValidDomain es R init fwd ψ → ∀ x, R.rank x < k + bs.length → ψ x ≤ res x) := by
  induction bs generalizing k cur with
  | nil =>
    exact ⟨hprev_init, hprev_scc, hprev_edge, hprev_max⟩
  | cons cs bs ih =>
    let next := updateBlock es R.rank init fwd k cs cur
    have hcs : ∀ x, x ∈ cs ↔ R.rank x = k := by
      intro x
      simpa using hpart 0 (by simp) x
    have hnext_lt : ∀ x, R.rank x < k → next x = cur x := by
      intro x hx
      apply updateBlock_eq_of_not_mem
      intro hmem
      have := (hcs x).mp hmem
      omega
    have hnext_init : ∀ x, R.rank x < k + 1 → next x ≤ init x := by
      intro x hx
      by_cases hlt : R.rank x < k
      · rw [hnext_lt x hlt]; exact hprev_init x hlt
      · have heq : R.rank x = k := by omega
        have hmem : x ∈ cs := (hcs x).mpr heq
        cases cs with
        | nil => cases hmem
        | cons c0 rest =>
          dsimp only [next, updateBlock]
          rw [if_pos hmem]
          refine (listInf_le_acc _ _).trans ?_
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact listInf_le_acc _ _
          · exact listInf_le_mem _ (List.mem_map.mpr ⟨x, hrest, rfl⟩)
    have hnext_scc : ∀ x y, R.rank x < k + 1 → R.rank x = R.rank y → next x = next y := by
      intro x y hx hxy
      by_cases hlt : R.rank x < k
      · rw [hnext_lt x hlt, hnext_lt y (hxy ▸ hlt)]
        exact hprev_scc x y hlt hxy
      · have hkx : R.rank x = k := by omega
        have hky : R.rank y = k := hxy.symm.trans hkx
        have hmx : x ∈ cs := (hcs x).mpr hkx
        have hmy : y ∈ cs := (hcs y).mpr hky
        cases cs with
        | nil => cases hmx
        | cons c0 rest =>
          dsimp only [next, updateBlock]
          rw [if_pos hmx, if_pos hmy]
    have hnext_edge : ∀ u v rel, (u, v, rel) ∈ es → R.rank v < k + 1 →
        next v ≤ fwd rel (next u) := by
      intro u v rel hmem hv
      have huv : R.rank u ≤ R.rank v := R.step u v (mem_edge_of_mem hmem)
      by_cases hlt : R.rank v < k
      · rw [hnext_lt v hlt, hnext_lt u (lt_of_le_of_lt huv hlt)]
        exact hprev_edge u v rel hmem hlt
      · have hkv : R.rank v = k := by omega
        have hmv : v ∈ cs := (hcs v).mpr hkv
        by_cases hlu : R.rank u < k
        · rw [hnext_lt u hlu]
          cases cs with
          | nil => cases hmv
          | cons c0 rest =>
            dsimp only [next, updateBlock]
            rw [if_pos hmv]
            apply listInf_le_mem
            exact List.mem_filterMap.mpr ⟨(u, v, rel), hmem, by simp [hmv, hlu]⟩
        · have hku : R.rank u = k := by omega
          have hrel : rel = .le := by
            cases rel with
            | le => rfl
            | lt => exact absurd (hku.trans hkv.symm) (ok u v hmem)
          subst hrel
          have heq : next u = next v := hnext_scc u v (by omega) (hku.trans hkv.symm)
          rw [heq]
          exact refl_le (next v)
    have hnext_max : ∀ ψ, ValidDomain es R init fwd ψ → ∀ x, R.rank x < k + 1 → ψ x ≤ next x := by
      intro ψ hψ x hx
      by_cases hlt : R.rank x < k
      · rw [hnext_lt x hlt]; exact hprev_max ψ hψ x hlt
      · have hkx : R.rank x = k := by omega
        have hmx : x ∈ cs := (hcs x).mpr hkx
        cases cs with
        | nil => cases hmx
        | cons c0 rest =>
          dsimp only [next, updateBlock]
          rw [if_pos hmx]
          apply le_listInf
          · apply le_listInf
            · have h0 : R.rank x = R.rank c0 := hkx.trans ((hcs c0).mp List.mem_cons_self).symm
              rw [hψ.scc_eq x c0 h0]
              exact hψ.le_init c0
            · intro d hd
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
              have hyr : R.rank x = R.rank y :=
                hkx.trans ((hcs y).mp (List.mem_cons_of_mem _ hy)).symm
              rw [hψ.scc_eq x y hyr]
              exact hψ.le_init y
          · intro d hd
            obtain ⟨⟨u, v, rel⟩, hmem, hcond⟩ := List.mem_filterMap.mp hd
            split at hcond
            · rename_i hc
              simp only [Option.some.injEq] at hcond
              subst hcond
              have hvr : R.rank x = R.rank v := hkx.trans ((hcs v).mp hc.1).symm
              rw [hψ.scc_eq x v hvr]
              exact (hψ.edge_ok u v rel hmem).trans (mono rel (hprev_max ψ hψ u hc.2))
            · cases hcond
    have hpart' : ∀ (j : ℕ) (hj : j < bs.length) (x : V), x ∈ bs[j] ↔ R.rank x = (k + 1) + j := by
      intro j hj x
      have := hpart (j + 1) (by simpa using Nat.succ_lt_succ hj) x
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    simpa [propagateBlocks, next, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (k + 1) next hpart' hnext_init hnext_scc hnext_edge hnext_max

/-- Complete soundness and greatest-fixed-point optimality of `propagateForward`
in one topological Kosaraju pass. -/
theorem propagateForward_spec [Fintype V] {vs : List V} (hv : ListsAll vs)
    {es : List (V × V × Rel)} (hc : Consistent es)
    (init : V → D) (fwd : Rel → D → D)
    (mono : ∀ rel {a b : D}, a ≤ b → fwd rel a ≤ fwd rel b)
    (refl_le : ∀ d : D, d ≤ fwd .le d) :
    let R : Ranking (Edge es) := ranking (es := underlying es) hv (fun _ _ => Iff.rfl)
    let res := propagateForward vs es init fwd
    ValidDomain es R init fwd res ∧
    ∀ ψ, ValidDomain es R init fwd ψ → ∀ x, ψ x ≤ res x := by
  intro R res
  obtain ⟨_, hrun⟩ := executes hv (underlying es)
  obtain ⟨S, exits, p, q, hw, hs, _⟩ := hrun.trace
  set bs := decompose vs (underlying es)
  have hnodup : bs.flatten.Nodup := hs.nodup
  have hall : ∀ x, x ∈ bs.flatten := by
    intro x
    have hready := ready_first hv.2 hw
    -- Every vertex is in `exits`, hence visited by `hs`.
    have hex : x ∈ exits := hready.2.1 x (by simp)
    -- Show by induction on `Sweep` that every `x ∈ xs` not in `S` appears in `bs.flatten`.
    suffices ∀ {b : V → List V} {S' : Set V} {xs' : List V} {bs' : List (List V)} {t : ℕ},
        Sweep b S' xs' bs' t → ∀ z ∈ xs', z ∉ S' → z ∈ bs'.flatten by
      exact this hs x hex (by simp)
    intro b S' xs' bs' t hsw
    induction hsw with
    | nil _ => intro _ hz; cases hz
    | skip old _ ih =>
      intro z hz hns
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (hns old).elim
      · exact ih z hz hns
    | @start S' y ys U cs bs' _ _ _ tree tail ih =>
      intro z hz hns
      rw [List.flatten_cons, List.mem_append]
      by_cases hU : z ∈ U
      · exact Or.inl ((tree.added z).mpr ⟨hU, hns⟩)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact (hU (tree.cover _ List.mem_cons_self)).elim
        · exact Or.inr (ih z hz hU)
  -- Key block-membership ↔ label lemma for pairwise-disjoint lists covering `V`.
  have hlabel_iff : ∀ (ls : List (List V)) (k : ℕ),
      ls.flatten.Nodup →
      (∀ x ∈ ls.flatten, ∀ j (hj : j < ls.length), x ∈ ls[j] ↔ label ls k x = k + j) := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _ _ hj; cases hj
    | cons c ls ih =>
      intro k hnd x hx j hj
      rw [List.flatten_cons, List.nodup_append] at hnd
      rcases hnd with ⟨hcnd, hlsnd, hdisj⟩
      rw [label, paint_eq]
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        by_cases hxc : x ∈ c
        · simp [hxc]
        · simp only [hxc, ↓reduceIte, false_iff]
          have hxls : x ∈ ls.flatten := (List.mem_append.mp (by simpa using hx)).resolve_left hxc
          -- Every element of `ls.flatten` gets label ≥ k + 1.
          have hge : k + 1 ≤ label ls (k + 1) x := by
            obtain ⟨j', hj', hmem'⟩ := List.mem_flatten.mp hxls
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj'
            have := (ih (k + 1) hlsnd x hxls idx hidx).mp hmem'
            omega
          omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hj' : j' < ls.length := Nat.lt_of_succ_lt_succ hj
        by_cases hxc : x ∈ c
        · simp only [hxc, ↓reduceIte]
          constructor
          · intro hmem
            have hxls : x ∈ ls.flatten := List.mem_flatten.mpr ⟨ls[j'], List.getElem_mem hj', hmem⟩
            exact (hdisj x hxc x hxls rfl).elim
          · intro heq; omega
        · simp only [hxc, ↓reduceIte]
          have hxls : x ∈ ls.flatten := (List.mem_append.mp (by simpa using hx)).resolve_left hxc
          rw [ih (k + 1) hlsnd x hxls j' hj']
          omega
  have hpart : ∀ (j : ℕ) (hj : j < bs.length) (x : V), x ∈ bs[j] ↔ R.rank x = 0 + j := by
    intro j hj x
    have hr : R.rank x = label bs 0 x := rfl
    rw [hr]
    exact hlabel_iff bs 0 hnodup x (hall x) j hj
  have hlt_len : ∀ x : V, R.rank x < 0 + bs.length := by
    intro x
    obtain ⟨c, hc_mem, hxc⟩ := List.mem_flatten.mp (hall x)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc_mem
    have := (hpart j hj x).mp hxc
    omega
  have hok : ∀ u v, (u, v, .lt) ∈ es → R.rank u ≠ R.rank v :=
    (consistent_iff_no_strict_in_scc R).mp hc
  have hspec := propagateBlocks_spec R hok init fwd mono refl_le bs 0 init hpart
    (fun _ h => (Nat.not_lt_zero _ h).elim)
    (fun _ _ h => (Nat.not_lt_zero _ h).elim)
    (fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim)
    (fun _ _ _ h => (Nat.not_lt_zero _ h).elim)
  refine ⟨⟨fun x => hspec.1 x (hlt_len x),
           fun x y hxy => hspec.2.1 x y (hlt_len x) hxy,
           fun u v rel hmem => hspec.2.2.1 u v rel hmem (hlt_len v)⟩,
          fun ψ hψ x => hspec.2.2.2 ψ hψ x (hlt_len x)⟩

end SinglePassPropagation

end Datra.Topology.Order
