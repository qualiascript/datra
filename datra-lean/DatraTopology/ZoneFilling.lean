import DatraTopology.SymmetryZones

/-!
# Indexed filling of finite atomic confederations

A source atom has at most one compatible target slot. Its admissible
restructurings are exactly the linear extensions of a prerequisite poset.
The program uses a direct-address table and checks generating edges only.
Costs count RAM operations, with no charge hidden for a search for an order.
-/

namespace Datra.Topology.PosetArgs

open Dependent LowerSet

universe u v
variable {I : Type u} {A : Type v} {n : ℕ}

section Zones
variable [PartialOrder I]

/-- The largest zone starting at X, including the positions already filled. -/
def frontier (X : LowerSet I) : LowerSet I :=
  ⟨{i | Iio i ≤ X}, fun _ _ h hi _ hj => hi (lt_of_lt_of_le hj h)⟩

theorem frontier_zone (X : LowerSet I) : Zone X (frontier X) :=
  ⟨fun _ hi _ hj => X.lower (le_of_lt hj) hi, fun _ hi => hi.1⟩

theorem zone_iff_le_frontier {X Y : LowerSet I} (h : X ≤ Y) :
    Zone X Y ↔ Y ≤ frontier X := by
  constructor
  · intro z i hi
    by_cases old : i ∈ X
    · exact (frontier_zone X).1 old
    · exact z.2 i ⟨hi, old⟩
  · exact fun le => ⟨h, fun _ hi => le hi.1⟩

/-- The target order is legal exactly when each atom is enabled at its turn. -/
theorem strictMono_iff_frontier (d : I → Fin n) :
    StrictMono d ↔ ∀ i, ∃ X : LowerSet I,
      (∀ k, k ∈ X ↔ d k < d i) ∧ i ∈ block X (frontier X) := by
  constructor
  · intro mono i
    let X : LowerSet I :=
      ⟨{k | d k < d i}, fun _ _ h hk => lt_of_le_of_lt (mono.monotone h) hk⟩
    exact ⟨X, fun _ => Iff.rfl, fun _ hj => mono hj, lt_irrefl (d i)⟩
  · intro ready j i h
    obtain ⟨X, cut, hi⟩ := ready i
    exact (cut j).mp (hi.1 h)

/-- A placement into the ordered target determines the restructuring. -/
def Embeds (d : I → Fin n) (o : Extension (⊤ : LowerSet I)) :=
  ∀ i j : ((⊤ : LowerSet I) : Set I), o.val.before i j ↔ d i.val < d j.val

theorem unique_order_iff (d : I → Fin n) :
    (∃! o, Embeds d o) ↔ Function.Injective d ∧ StrictMono d := by
  constructor
  · rintro ⟨o, emb, _⟩
    let s (i : I) : ((⊤ : LowerSet I) : Set I) := ⟨i, trivial⟩
    constructor
    · intro i j eq
      by_contra ne
      rcases o.val.total (show s i ≠ s j from fun e => ne (congrArg Subtype.val e)) with lt | gt
      · exact (ne_of_lt ((emb _ _).mp lt)) eq
      · exact (ne_of_lt ((emb _ _).mp gt)) eq.symm
    · exact fun i j lt => (emb (s i) (s j)).mp (o.property _ _ lt)
  · rintro ⟨inj, mono⟩
    refine ⟨Extension.byKey d mono inj ⊤, fun _ _ => Iff.rfl, ?_⟩
    intro o e
    apply Subtype.ext
    apply Signature.Argumentative.Order.ext
    exact funext fun i => funext fun j => propext (e i j)

end Zones

namespace Routing

/-- Slot lookup can fail. The edge list points from an atom to its immediate
prerequisites. Redundant edges are permitted and charged. -/
structure Index (I : Type u) (n : ℕ) where
  dest : I → Option (Fin n)
  pred : I → List I

variable (p : Index I n)

def Generates [PartialOrder I] : Prop :=
  ∀ i j, i < j ↔ Relation.TransGen (fun x y => x ∈ p.pred y) i j

def Good (i : I) (j : Fin n) : Prop :=
  p.dest i = some j ∧ ∀ k ∈ p.pred i, ∃ t, p.dest k = some t ∧ t < j

def Valid [PartialOrder I] (d : I → Fin n) : Prop :=
  (∀ i, p.dest i = some (d i)) ∧ Function.Injective d ∧ StrictMono d

theorem good_iff [PartialOrder I] (gen : Generates p) (d : I → Fin n) :
    (∀ i, Good p i (d i)) ↔ (∀ i, p.dest i = some (d i)) ∧ StrictMono d := by
  constructor
  · intro h
    have edge (i j) (e : i ∈ p.pred j) : d i < d j := by
      obtain ⟨t, ht, lt⟩ := (h j).2 i e
      exact (Option.some.inj ((h i).1.symm.trans ht)).trans_lt lt
    refine ⟨fun i => (h i).1, ?_⟩
    intro i j lt
    have path := (gen i j).mp lt
    clear lt
    induction path with
    | single e => exact edge _ _ e
    | tail _ e ih => exact lt_trans ih (edge _ _ e)
  · rintro ⟨dest, mono⟩ i
    exact ⟨dest i, fun k hk => ⟨d k, dest k, mono ((gen k i).mpr (.single hk))⟩⟩

/-- The edge probes implement the maximal-zone test without constructing all
lower sets or enumerating the permutations of the enabled positions. -/
theorem probe_frontier_iff [PartialOrder I] (gen : Generates p) (d : I → Fin n)
    (located : ∀ i, p.dest i = some (d i)) :
    (∀ i, Good p i (d i)) ↔ ∀ i, ∃ X : LowerSet I,
       (∀ k, k ∈ X ↔ d k < d i) ∧ i ∈ block X (frontier X) := by
  rw [good_iff p gen, and_iff_right located, strictMono_iff_frontier]

abbrev Table (I : Type u) (n : ℕ) := Vector (Option I) n

/-- Probe the prerequisites against the current cut. Stop at the first failure. -/
def probe (j : Fin n) : List I → ℕ × Bool
  | [] => (1, true)
  | k :: ks =>
    match p.dest k with
    | none => (2, false)
    | some t =>
      if t < j then
        let r := probe j ks
        (r.1 + 3, r.2)
      else (3, false)

theorem probe_spec (j : Fin n) (ks : List I) :
    (probe p j ks).2 = true ↔ ∀ k ∈ ks, ∃ t, p.dest k = some t ∧ t < j := by
  induction ks with
  | nil => simp [probe]
  | cons k ks ih =>
    cases e : p.dest k with
    | none => simp [probe, e]
    | some t => by_cases h : t < j <;> simp [probe, e, h, ih]

theorem probe_bound (j : Fin n) (ks : List I) :
    (probe p j ks).1 ≤ 3 * ks.length + 1 := by
  induction ks with
  | nil => simp [probe]
  | cons k ks ih =>
    cases e : p.dest k with
    | none => simp [probe, e]; omega
    | some t => by_cases h : t < j <;> simp [probe, e, h] <;> omega

/-- Reserve a unique position, checking its generating edges first. -/
def insert (i : I) (t : Table I n) : ℕ × Option (Table I n) :=
  match p.dest i with
  | none => (1, none)
  | some j =>
    if t[j.val].isSome then (2, none) else
      let r := probe p j (p.pred i)
      if r.2 then (r.1 + 5, some (t.set j.val (some i))) else (r.1 + 4, none)

theorem insert_iff (i : I) (t b : Table I n) :
    (insert p i t).2 = some b ↔
      ∃ j, Good p i j ∧ t[j.val] = none ∧ t.set j.val (some i) = b := by
  cases e : p.dest i with
  | none => simp [insert, Good, e]
  | some j =>
    cases empty : t[j.val] with
    | some x => simp [insert, Good, e, empty]
    | none =>
      cases pass : (probe p j (p.pred i)).2 <;>
        simp [insert, Good, e, empty, ← probe_spec, pass]

theorem insert_bound (i : I) (t : Table I n) :
    (insert p i t).1 ≤ 3 * (p.pred i).length + 6 := by
  unfold insert
  split
  · simp
  · rename_i j _
    have h := probe_bound p j (p.pred i)
    split
    · simp
    · dsimp only; split <;> simp only <;> omega

/-- The table is threaded linearly. Source enumeration order is immaterial. -/
def scan : List I → ℕ × Option (Table I n)
  | [] => (n + 1, some (Vector.replicate n none))
  | i :: xs =>
    let r := scan xs
    match r.2 with
    | none => (r.1 + 1, none)
    | some t =>
      let s := insert p i t
      (r.1 + 1 + s.1, s.2)

def edges (xs : List I) : ℕ := (xs.map fun i => (p.pred i).length).sum

theorem scan_bound (xs : List I) :
    (scan p xs).1 ≤ n + 1 + 7 * xs.length + 3 * edges p xs := by
  induction xs with
  | nil => simp [scan, edges]
  | cons i xs ih =>
    rw [show edges p (i :: xs) = (p.pred i).length + edges p xs by simp [edges]]
    simp only [scan, List.length_cons]
    cases h : (scan p xs).2 with
    | none => simp only; omega
    | some t => have := insert_bound p i t; simp only; omega

/-- Every input is accounted for and the table contains no spurious entries. -/
def Represents (xs : List I) (b : Table I n) : Prop :=
  (∀ i ∈ xs, ∃ j, Good p i j ∧ b[j.val] = some i) ∧
  (∀ j : Fin n, ∀ i, b[j.val] = some i → i ∈ xs ∧ p.dest i = some j)

theorem scan_sound {xs : List I} {b : Table I n} (h : (scan p xs).2 = some b) :
    Represents p xs b := by
  induction xs generalizing b with
  | nil =>
    simp only [scan, Option.some.injEq] at h
    subst b
    simp [Represents]
  | cons i xs ih =>
    cases e : (scan p xs).2 with
    | none => simp [scan, e] at h
    | some t =>
      have rep := ih e
      simp only [scan, e] at h
      obtain ⟨j, good, empty, rfl⟩ := (insert_iff p i t b).mp h
      constructor
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | mem
        · exact ⟨j, good, Vector.getElem_set_self _⟩
        obtain ⟨l, hl, hit⟩ := rep.1 k mem
        have ne : j.val ≠ l.val := by
          intro eq
          obtain rfl := Fin.ext eq
          simp [empty] at hit
        exact ⟨l, hl, (Vector.getElem_set_ne _ _ ne).trans hit⟩
      · intro k a hit
        by_cases eq : j.val = k.val
        · obtain rfl := Fin.ext eq
          simp at hit
          subst a
          exact ⟨List.mem_cons_self, good.1⟩
        · rw [Vector.getElem_set_ne _ _ eq] at hit
          obtain ⟨mem, dest⟩ := rep.2 k a hit
          exact ⟨List.mem_cons_of_mem _ mem, dest⟩

theorem scan_complete [PartialOrder I] (gen : Generates p) {d : I → Fin n}
    (valid : Valid p d) (xs : List I) (nd : xs.Nodup) :
    ∃ b, (scan p xs).2 = some b := by
  induction xs with
  | nil => exact ⟨_, rfl⟩
  | cons i xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨t, ht⟩ := ih nd
    have empty : t[(d i).val] = none := by
      cases hit : t[(d i).val] with
      | none => rfl
      | some k =>
        obtain ⟨mem, dest⟩ := (scan_sound p ht).2 (d i) k hit
        have eq := valid.2.1 (Option.some.inj ((valid.1 k).symm.trans dest))
        exact False.elim (fresh (eq ▸ mem))
    refine ⟨t.set (d i).val (some i), ?_⟩
    simp only [scan, ht]
    exact (insert_iff p i t _).mpr ⟨d i,
      (good_iff p gen d).mpr ⟨valid.1, valid.2.2⟩ i, empty, rfl⟩

theorem placement [PartialOrder I] (gen : Generates p) {xs : List I}
    (all : ∀ i, i ∈ xs) {b : Table I n} (ok : (scan p xs).2 = some b) :
    ∃ d, Valid p d ∧ ∀ i, b[(d i).val] = some i := by
  choose d good hit using fun i => (scan_sound p ok).1 i (all i)
  obtain ⟨dest, mono⟩ := (good_iff p gen d).mp good
  refine ⟨d, ⟨dest, ?_, mono⟩, hit⟩
  intro i j e
  have h := hit i
  rw [e] at h
  exact Option.some.inj (h.symm.trans (hit j))

theorem valid_unique [PartialOrder I] {d e : I → Fin n} (hd : Valid p d) (he : Valid p e) :
    d = e := funext fun i => Option.some.inj ((hd.1 i).symm.trans (he.1 i))

/-- Emit in increasing target order, retaining gaps. -/
def value (old : Fin n → A) (new : I → A) (b : Table I n) (j : Fin n) : A :=
  match b[j.val] with
  | none => old j
  | some i => new i

def emit (old : Fin n → A) (new : I → A) (b : Table I n) : List (Fin n) → ℕ × List A
  | [] => (1, [])
  | j :: js =>
    let r := emit old new b js
    (r.1 + 4, value old new b j :: r.2)

theorem emit_spec (old : Fin n → A) (new : I → A) (b : Table I n) (js : List (Fin n)) :
    emit old new b js = (4 * js.length + 1, js.map (value old new b)) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [emit, ih]; omega

/-- Charge one dispatch after scanning and n+1 units to enumerate output slots. -/
def run (xs : List I) (old : Fin n → A) (new : I → A) : ℕ × Option (List A) :=
  let r := scan p xs
  match r.2 with
  | none => (r.1 + 1, none)
  | some b =>
    let s := emit old new b (List.finRange n)
    (r.1 + 1 + (n+1) + s.1, some s.2)

theorem run_bound (xs : List I) (old : Fin n → A) (new : I → A) :
    (run p xs old new).1 ≤ 6*n + 7*xs.length + 3*edges p xs + 4 := by
  have h := scan_bound p xs
  cases e : (scan p xs).2 with
  | none => simp only [run, e]; omega
  | some b => simp only [run, e, emit_spec, List.length_finRange]; omega

/-- The intended override is specified without reference to the table. -/
def Override (d : I → Fin n) (old : Fin n → A) (new : I → A) (ys : List A) :=
  ∃ f : Fin n → A, ys = (List.finRange n).map f ∧
    (∀ i, f (d i) = new i) ∧ (∀ j, j ∉ Set.range d → f j = old j)

theorem override_unique (d : I → Fin n) {old : Fin n → A} {new : I → A} {xs ys : List A}
    (hx : Override d old new xs) (hy : Override d old new ys) : xs = ys := by
  obtain ⟨f, rfl, put, keep⟩ := hx
  obtain ⟨g, rfl, put', keep'⟩ := hy
  congr 1
  funext j
  by_cases h : j ∈ Set.range d
  · obtain ⟨i, rfl⟩ := h
    rw [put, put']
  · rw [keep j h, keep' j h]

theorem run_sound [PartialOrder I] (gen : Generates p) {xs : List I}
    (all : ∀ i, i ∈ xs) {old : Fin n → A} {new : I → A} {ys : List A}
    (h : (run p xs old new).2 = some ys) :
    ∃ d, Valid p d ∧ Override d old new ys := by
  cases ok : (scan p xs).2 with
  | none => simp [run, ok] at h
  | some b =>
    simp only [run, ok, emit_spec, Option.some.injEq] at h
    obtain ⟨d, valid, hit⟩ := placement p gen all ok
    refine ⟨d, valid, value old new b, h.symm, ?_, ?_⟩
    · intro i
      simp [value, hit]
    · intro j outside
      cases e : b[j.val] with
      | none => simp [value, e]
      | some i =>
        have dest := ((scan_sound p ok).2 j i e).2
        exact False.elim (outside ⟨i, Option.some.inj ((valid.1 i).symm.trans dest)⟩)

theorem run_iff [PartialOrder I] (gen : Generates p) {xs : List I}
    (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (old : Fin n → A) (new : I → A) (ys : List A) :
    (run p xs old new).2 = some ys ↔ ∃ d, Valid p d ∧ Override d old new ys := by
  refine ⟨run_sound p gen all, ?_⟩
  rintro ⟨d, valid, spec⟩
  obtain ⟨b, ok⟩ := scan_complete p gen valid xs nd
  have h : (run p xs old new).2 = some ((List.finRange n).map (value old new b)) := by
    simp [run, ok, emit_spec]
  obtain ⟨e, he, out⟩ := run_sound p gen all h
  obtain rfl := valid_unique p valid he
  exact h.trans (congrArg some (override_unique _ out spec))

/-- A plan consists of a destination for every atom and an admissible
restructuring, with no reference to the algorithm or its index. -/
abbrev Plan (I : Type u) [PartialOrder I] (n : ℕ) :=
  (I → Fin n) × Extension (⊤ : LowerSet I)

def Legal [PartialOrder I] (matchesAt : I → Fin n → Prop) (w : Plan I n) :=
  (∀ i, matchesAt i (w.1 i)) ∧ Embeds w.1 w.2

def Exact (matchesAt : I → Fin n → Prop) :=
  ∀ i j, matchesAt i j ↔ p.dest i = some j

theorem valid_of_plan [PartialOrder I] {M : I → Fin n → Prop} (idx : Exact p M)
    {w : Plan I n} (h : Legal M w) : Valid p w.1 := by
  refine ⟨fun i => (idx i _).mp (h.1 i), (unique_order_iff w.1).mp ?_⟩
  refine ⟨w.2, h.2, fun o e => ?_⟩
  apply Subtype.ext
  apply Signature.Argumentative.Order.ext
  exact funext fun i => funext fun j => propext ((e i j).trans (h.2 i j).symm)

theorem plan_unique [PartialOrder I] {M : I → Fin n → Prop} (idx : Exact p M)
    {w z : Plan I n} (hw : Legal M w) (hz : Legal M z) : w = z := by
  obtain ⟨d, o⟩ := w
  obtain ⟨e, q⟩ := z
  have vd := valid_of_plan p idx hw
  have same : d = e := valid_unique p vd (valid_of_plan p idx hz)
  subst e
  exact Prod.ext rfl (((unique_order_iff d).mpr vd.2).unique hw.2 hz.2)

/-- Unique restructuring, unique embedding, and the exact override including gaps. -/
theorem filling_iff [PartialOrder I] {M : I → Fin n → Prop} (idx : Exact p M)
    (gen : Generates p) {xs : List I} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (old : Fin n → A) (new : I → A) (ys : List A) :
    (run p xs old new).2 = some ys ↔
      ∃! w : Plan I n, Legal M w ∧ Override w.1 old new ys := by
  rw [run_iff p gen all nd]
  constructor
  · rintro ⟨d, vd, out⟩
    obtain ⟨o, ho, _⟩ := (unique_order_iff d).mpr vd.2
    have h : Legal M (d, o) := ⟨fun i => (idx i _).mpr (vd.1 i), ho⟩
    exact ⟨(d, o), ⟨h, out⟩, fun _ hz => plan_unique p idx hz.1 h⟩
  · rintro ⟨w, ⟨hw, out⟩, _⟩
    exact ⟨w.1, valid_of_plan p idx hw, out⟩

/-- Acceptance is equivalent to existence of the unique legal plan. -/
theorem accepts_iff [PartialOrder I] {M : I → Fin n → Prop} (idx : Exact p M)
    (gen : Generates p) {xs : List I} (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (old : Fin n → A) (new : I → A) :
    (run p xs old new).2.isSome ↔ ∃! w : Plan I n, Legal M w := by
  constructor
  · intro h
    obtain ⟨ys, hy⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨w, ⟨hw, _⟩, _⟩ := (filling_iff p idx gen all nd old new ys).mp hy
    exact ⟨w, hw, fun _ hz => plan_unique p idx hz hw⟩
  · rintro ⟨w, hw, _⟩
    obtain ⟨b, ok⟩ := scan_complete p gen (valid_of_plan p idx hw) xs nd
    simp [run, ok]

/-- Includes preprocessing. No bounded degree or bound on zone width is needed. -/
theorem linear_bound (xs : List I) (old : Fin n → A) (new : I → A)
    (setup C : ℕ) (hn : 0 < n) (budget : setup + xs.length + edges p xs ≤ C*n) :
    setup + (run p xs old new).1 ≤ (10 + 7*C)*n := by
  have := run_bound p xs old new
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

open Asymptotics Filter in
theorem linear_family {ι : ℕ → Type u} (idx : ∀ n, Index (ι n) n)
    (xs : ∀ n, List (ι n)) (old : ∀ n, Fin n → A) (new : ∀ n, ι n → A)
    (setup : ℕ → ℕ) (C : ℕ)
    (budget : ∀ n > 0, setup n + (xs n).length + edges (idx n) (xs n) ≤ C*n) :
    (fun n => ((setup n + (run (idx n) (xs n) (old n) (new n)).1 : ℕ) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply IsBigO.of_bound ((10 + 7*C : ℕ) : ℝ)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast linear_bound (idx n) (xs n) (old n) (new n) (setup n) C hn (budget n hn)

section Examples

private def sample (d : Fin 2 → Option (Fin 4)) (deps : Fin 2 → List (Fin 2)) :=
  run (⟨d, deps⟩ : Index (Fin 2) 4) [0, 1] (fun j => j.val) (fun i => 10 + i.val)

/-- Reordered input, two untouched slots, a collision, a missing destination,
a backward edge, a forward edge, and the empty input. -/
theorem examples :
    (sample ![some 3, some 1] ![[], []]).2 = some [0, 11, 2, 10] ∧
    (sample ![some 1, some 1] ![[], []]).2 = none ∧
    (sample ![some 3, none] ![[], []]).2 = none ∧
    (sample ![some 3, some 1] ![[], [0]]).2 = none ∧
    (sample ![some 3, some 1] ![[1], []]).2 = some [0, 11, 2, 10] ∧
    (run (⟨fun _ => none, fun _ => []⟩ : Index (Fin 0) 0) [] Fin.val Fin.val) = (4, some []) := by
  decide

end Examples

end Routing
end Datra.Topology.PosetArgs
