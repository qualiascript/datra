import DatraTopology.ZoneFilling

/-!
# Sharp linearity criteria for the indexed filling algorithm

The trace counts actual predecessor probes, independently of the numerical
cost of the evaluator. Failed reservations need not examine an entire list.
On successful inputs all listed edges are read. Hasse edges are the smallest
explicit presentation by generating pairs on the original atoms.
-/

namespace Datra.Topology.PosetArgs.Routing

open Filter Asymptotics

universe u v
variable {I : Type u} {A : Type v} {n : ℕ} (p : Index I n)

/-- Number of list entries visited, including a possible final failed test. -/
def visits (j : Fin n) : List I → ℕ
  | [] => 0
  | k :: ks =>
    match p.dest k with
    | none => 1
    | some t => if t < j then visits j ks + 1 else 1

theorem visits_spec (j : Fin n) (ks : List I) :
    visits p j ks ≤ (probe p j ks).1 ∧
    (probe p j ks).1 ≤ 3 * visits p j ks + 1 ∧
    ((probe p j ks).2 = true → (probe p j ks).1 = 3 * ks.length + 1) := by
  induction ks with
  | nil => simp [probe, visits]
  | cons k ks ih =>
    cases e : p.dest k with
    | none => simp [probe, visits, e]
    | some t =>
      by_cases h : t < j
      · simp only [probe, visits, e, if_pos h, List.length_cons]
        exact ⟨by omega, by omega, fun pass => by rw [ih.2.2 pass]; omega⟩
      · simp [probe, visits, e, h]

def checked (i : I) (t : Table I n) : ℕ :=
  match p.dest i with
  | none => 0
  | some j => if t[j.val].isSome then 0 else visits p j (p.pred i)

theorem checked_spec (i : I) (t : Table I n) :
    checked p i t ≤ (insert p i t).1 ∧
    (insert p i t).1 ≤ 3 * checked p i t + 6 ∧
    ((insert p i t).2.isSome → (insert p i t).1 = 3 * (p.pred i).length + 6) := by
  cases e : p.dest i with
  | none => simp [checked, insert, e]
  | some j =>
    have h := visits_spec p j (p.pred i)
    cases occ : t[j.val].isSome with
    | true => simp [checked, insert, e, occ]
    | false =>
      cases pass : (probe p j (p.pred i)).2 <;>
        simp [checked, insert, e, occ, pass] <;> first | omega | (have := h.2.2 pass; omega)

/-- A mathematical trace of the scan. It is not evaluated by the program. -/
def inspected : List I → ℕ
  | [] => 0
  | i :: xs => inspected xs +
    match (scan p xs).2 with
    | none => 0
    | some t => checked p i t

theorem scan_tight (xs : List I) :
    n + 1 + xs.length + inspected p xs ≤ (scan p xs).1 ∧
    (scan p xs).1 ≤ n + 1 + 7 * xs.length + 3 * inspected p xs ∧
    ((scan p xs).2.isSome → (scan p xs).1 = n + 1 + 7 * xs.length + 3 * edges p xs) := by
  induction xs with
  | nil => simp [scan, inspected, edges]
  | cons i xs ih =>
    rw [show edges p (i :: xs) = (p.pred i).length + edges p xs by simp [edges]]
    cases h : (scan p xs).2 with
    | none => simp [inspected, scan, h]; omega
    | some t =>
      have c := checked_spec p i t
      have eq := ih.2.2 (by simp [h])
      simp only [inspected, scan, h, List.length_cons]
      exact ⟨by omega, by omega, fun ok => by rw [c.2.2 ok]; omega⟩

theorem run_tight (xs : List I) (old : Fin n → A) (new : I → A) :
    n + xs.length + inspected p xs ≤ (run p xs old new).1 ∧
    (run p xs old new).1 ≤ 6*n + 7*xs.length + 3*inspected p xs + 4 ∧
    ((run p xs old new).2.isSome →
      (run p xs old new).1 = 6*n + 7*xs.length + 3*edges p xs + 4) := by
  have h := scan_tight p xs
  cases e : (scan p xs).2 with
  | none => simp [run, e]; omega
  | some b =>
    have eq := h.2.2 (by simp [e])
    simp [run, e, emit_spec]; omega

theorem fits_target [PartialOrder I] (gen : Generates p) {xs : List I}
    (all : ∀ i, i ∈ xs) (nd : xs.Nodup) {old : Fin n → A} {new : I → A}
    (ok : (run p xs old new).2.isSome) : xs.length ≤ n := by
  cases h : (scan p xs).2 with
  | none => simp [run, h] at ok
  | some b =>
    obtain ⟨d, vd, _⟩ := placement p gen all h
    have le := Finset.card_le_univ (xs.map d).toFinset
    simpa [List.toFinset_card_of_nodup (nd.map vd.2.1)] using le

/-- Additional work includes actual setup charges and any excess over the
unit-cost assumptions, measured in the same units as the scan. -/
structure Case (n : ℕ) where
  Source : Type u
  Payload : Type v
  idx : Index Source n
  xs : List Source
  old : Fin n → Payload
  new : Source → Payload
  extra : ℕ

def Case.time (c : Case n) := c.extra + (run c.idx c.xs c.old c.new).1
def Case.work (c : Case n) := c.extra + c.xs.length + inspected c.idx c.xs
def Case.accepted (c : Case n) := (run c.idx c.xs c.old c.new).2.isSome = true

def Linear (f : ℕ → ℕ) : Prop :=
  (fun n => (f n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ))

theorem linear_comparison (f g : ℕ → ℕ)
    (bounds : ∀ n, g n ≤ f n ∧ f n ≤ 14 * (n + g n) + 4) :
    Linear f ↔ Linear g := by
  unfold Linear
  simp only [isBigO_iff, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C, ?_⟩
    filter_upwards [h] with n hn
    exact le_trans (Nat.cast_le.mpr (bounds n).1) hn
  · rintro ⟨C, h⟩
    refine ⟨18 + 14*C, ?_⟩
    filter_upwards [h, eventually_ge_atTop 1] with n hn pos
    have hp : (1 : ℝ) ≤ n := by exact_mod_cast pos
    have hb : (f n : ℝ) ≤ 14 * ((n : ℝ) + g n) + 4 := by exact_mod_cast (bounds n).2
    linarith

theorem linear_iff (c : ∀ n, Case.{u,v} n) :
    Linear (fun n => (c n).time) ↔ Linear (fun n => (c n).work) := by
  apply linear_comparison
  intro n
  have h := run_tight (c n).idx (c n).xs (c n).old (c n).new
  unfold Case.time Case.work
  omega

theorem accepted_linear_iff (c : ∀ n, Case.{u,v} n) (ok : ∀ n, (c n).accepted)
    (fits : ∀ n, (c n).xs.length ≤ n) :
    Linear (fun n => (c n).time) ↔
      Linear (fun n => (c n).extra + edges (c n).idx (c n).xs) := by
  apply linear_comparison
  intro n
  have eq := (run_tight (c n).idx (c n).xs (c n).old (c n).new).2.2 (ok n)
  have := fits n
  unfold Case.time
  omega

section Minimal
variable [PartialOrder I]

/-- Every generating list must contain every Hasse edge, since a longer
path would supply an intermediate element. -/
theorem cover_required (gen : Generates p) {x y : I} (h : x ⋖ y) : x ∈ p.pred y := by
  have path := (gen x y).mp h.1
  cases path with
  | single e => exact e
  | @tail z _ prev step =>
    exact False.elim (h.2 ((gen _ _).mpr prev) ((gen _ _).mpr (.single step)))

variable [Fintype I]

/-- A size witness for minimality. Constructing this description from a dense
relation is not assumed to take linear time. -/
noncomputable def hasse (d : I → Option (Fin n)) : Index I n := by
  classical
  exact ⟨d, fun y => (Finset.univ.filter (fun x => x ⋖ y)).toList⟩

@[simp] theorem mem_hasse (d : I → Option (Fin n)) (x y : I) :
    x ∈ (hasse d).pred y ↔ x ⋖ y := by
  classical
  simp [hasse]

theorem hasse_generates [LocallyFiniteOrder I] (d : I → Option (Fin n)) :
    Generates (hasse d) := by
  intro i j
  simp only [mem_hasse, lt_iff_transGen_covBy]

theorem hasse_minimal (gen : Generates p) (xs : List I) :
    edges (hasse p.dest) xs ≤ edges p xs := by
  classical
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    have sub : ((hasse p.dest).pred i).toFinset ⊆ (p.pred i).toFinset := by
      intro k hk
      exact List.mem_toFinset.mpr (cover_required p gen ((mem_hasse _ _ _).mp
        (List.mem_toFinset.mp hk)))
    have nd : ((hasse p.dest).pred i).Nodup := Finset.nodup_toList _
    have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    rw [List.toFinset_card_of_nodup nd] at bound
    simp only [edges, List.map_cons, List.sum_cons] at *
    exact Nat.add_le_add bound ih

/-- A budget of B generating pairs on these atoms suffices iff the Hasse
diagram fits it. This is about description size, not its discovery cost. -/
theorem generator_budget_iff [LocallyFiniteOrder I] (d : I → Option (Fin n))
    (xs : List I) (B : ℕ) :
    (∃ q : Index I n, q.dest = d ∧ Generates q ∧ edges q xs ≤ B) ↔
      edges (hasse d) xs ≤ B := by
  constructor
  · rintro ⟨q, rfl, gen, bound⟩
    exact (hasse_minimal q gen xs).trans bound
  · exact fun h => ⟨hasse d, rfl, hasse_generates d, h⟩

end Minimal

/-- A complete block of dependencies can instead be checked by two extrema.
This is why minimality among explicit edge lists is representation-specific. -/
theorem rectangle_iff (d : I → Fin n) (L U : Finset I) (hl : L.Nonempty) (hu : U.Nonempty) :
    (∀ i ∈ L, ∀ j ∈ U, d i < d j) ↔ L.sup' hl d < U.inf' hu d := by
  rw [Finset.sup'_lt_iff]
  simp only [Finset.lt_inf'_iff]

end Datra.Topology.PosetArgs.Routing
