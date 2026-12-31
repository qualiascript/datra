import DatraTopology.AddressedDecision

/-! # Charging the addressed classifier

The price of an access can depend on the size of its table. The searches
supply their counters. Remaining scans reserve the full list even if a
test stops early. In addition to its cells each initialization gets one
credit, so a blank tree of capacity zero is covered as well.
-/

namespace Datra.Topology.Exchange.Addressed
open DFS Imp Binary

variable {m n : ℕ}

/-- The five component tables have the same capacity as the graph.
Each chosen or alternate destination uses at most two candidate reads
and two literal ranks. Count these requests separately from accesses
to the owner and collision buckets, component labels and scratch cells. -/
def finishCount (M : Memory) (price : ℕ → ℕ) (es : List (Fin m × Fin m))
    (d a : Fin m → Fin n) : Answer × ℕ :=
  let xs := List.finRange m
  let g := edges M xs es d a
  let z := components M (direct m) xs g
  let bad := marks M z.1.get xs (List.finRange n) es g d a
  let size := xs.length
  let flags := flagTable M size bad
  let ok := xs.all fun i => (flags.get (cell size (z.1.get i))).isSome
  let requests := 5*m + 6*es.length
  (if ok then .one else .many,
   (z.2 + 5 + 3*g.length + 5*m + 3*es.length) * price m +
   2*requests * (price m + price (6*m)) +
   (3*n + 4*m + 2) * price n + (5*m + 4 + bad.length) * price (m+1))

/-- Input here is already resident. The first two terms after the
preflight pay for incidence buckets and candidate reads. -/
def counted (M : Memory) (price : ℕ → ℕ) (rows : Table M (direct m) (List (Fin n)))
    (es : List (Fin m × Fin m)) : Answer × ℕ :=
  let pre := m * price m
  if h : nonemptyRows (List.finRange m) rows.get then
    let dest := two (enumeration m) rows.get h
    let vs := literals (List.finRange m)
    let z := components M (literalLayout m) vs (arcs (clauses M es dest))
    let cost := pre + (2*n + 4*m + 1) * price n + (4*m + 16*es.length) * price m +
      (z.2 + 5 + 12*m) * price (6*m)
    if consistent vs z.1.get then
      let b := bits z.1.get
      let out := finishCount M price es (fun i => dest i (b i)) (fun i => dest i (!b i))
      (out.1,cost + out.2)
    else (.zero,cost)
  else (.zero,pre)

theorem counted_eq (M : Memory) (price : ℕ → ℕ) (rows : Table M (direct m) (List (Fin n)))
    (es : List (Fin m × Fin m)) :
    (counted M price rows es).1 = classify M rows es := by
  unfold counted classify
  split
  · dsimp only [decideTwo,seed]
    split <;> rfl
  · rfl

theorem finish_bound (M : Memory) {price : ℕ → ℕ} {k : ℕ}
    (hm : price m ≤ k) (hn : price n ≤ k) (hl : price (6*m) ≤ k)
    (hs : price (m+1) ≤ k) (es : List (Fin m × Fin m)) (d a : Fin m → Fin n) :
    (finishCount M price es d a).2 ≤ (11 + 64*m + 3*n + 52*es.length) * k := by
  let xs := List.finRange m
  let g := edges M xs es d a
  let z := components M (direct m) xs g
  let bad := marks M z.1.get xs (List.finRange n) es g d a
  have bg : g.length ≤ m + 2*es.length := by
    simpa only [g,edges_eq,xs,List.length_finRange] using
      Move.arrows_size (List.finRange m) es d a
  have bz : z.2 ≤ 16*m + 8*g.length := by
    have h := (components_spec M (direct m) (enumeration m) g).2
    simp only [direct,List.length_finRange] at h
    unfold z xs
    simp only [direct]
    omega
  have bb : bad.length ≤ g.length + 2*m + es.length := by
    have r : ∀ i, z.1.get i ≤ xs.length := by
      rw [show z.1.get = componentNo xs g from (components_spec M _ (enumeration m) g).1]
      exact rank_bound (enumeration m) g
    unfold bad
    rw [marks_eq _ _ _ _ _ _ _ _ r]
    simpa only [xs,List.length_finRange] using
      Move.flags_size z.1.get xs (enumeration n) es g d a
  dsimp only [finishCount]
  apply le_trans (b := (z.2 + 5 + 3*g.length + 5*m + 3*es.length) * k +
    2*(5*m + 6*es.length) * (k+k) + (3*n + 4*m + 2) * k + (5*m + 4 + bad.length) * k)
  · gcongr
  · rw [Nat.mul_add, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

theorem counted_bound (M : Memory) {price : ℕ → ℕ} {k : ℕ}
    (hm : price m ≤ k) (hn : price n ≤ k) (hl : price (6*m) ≤ k)
    (hs : price (m+1) ≤ k) (rows : Table M (direct m) (List (Fin n)))
    (es : List (Fin m × Fin m)) :
    (counted M price rows es).2 ≤ (17 + 277*m + 5*n + 132*es.length) * k := by
  unfold counted
  split
  next h =>
    let dest := two (enumeration m) rows.get h
    let vs := literals (List.finRange m)
    let graph := arcs (clauses M es dest)
    let z := components M (literalLayout m) vs graph
    have bg : graph.length ≤ 12*m + 8*es.length := by
      unfold graph
      rw [clauses_eq]
      simpa using arc_count (buckets (enumeration m) dest) (enumeration n) es
    have lv : vs.length = 6*m := by simpa using lit_count (literals_all (enumeration m))
    have bz : z.2 ≤ 192*m + 64*es.length := by
      have h' := (components_spec M (literalLayout m) (literals_all (enumeration m)) graph).2
      change z.2 ≤ 5*(6*m) + 11*vs.length + 8*graph.length at h'
      omega
    have pre : m * price m + (2*n + 4*m + 1) * price n +
        (4*m + 16*es.length) * price m + (z.2 + 5 + 12*m) * price (6*m) ≤
        (6 + 213*m + 2*n + 80*es.length) * k := by
      apply le_trans (b := m*k + (2*n + 4*m + 1)*k +
        (4*m + 16*es.length)*k + (z.2 + 5 + 12*m)*k)
      · gcongr
      · simp only [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
    dsimp only
    split
    · apply (Nat.add_le_add pre (finish_bound M hm hn hl hs es _ _)).trans
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact pre.trans (Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.mul_le_mul_left m hm).trans (Nat.mul_le_mul_right _ (by omega))

open PosetArgs

def depth (s : ℕ) := Nat.clog 2 s + 1

theorem operations_cost {s : ℕ} {A : Type} (t : Tree A (Nat.clog 2 s)) (ops : List (Op s A)) :
    (runTree t ops).2.2 = ops.length * depth s := stream_cost t ops

/-- The largest table needed on the branch that runs both searches. -/
def capacity (m n : ℕ) := max n (max (6*m) (m+1))

theorem capacity_iff (m n w : ℕ) :
    (depth m ≤ w+1 ∧ depth n ≤ w+1 ∧ depth (6*m) ≤ w+1 ∧ depth (m+1) ≤ w+1) ↔
      capacity m n ≤ 2^w := by
  simp only [depth,Nat.add_le_add_iff_right,width_iff,capacity,max_le_iff]
  omega

def countedTree (m : ℕ) (stream : List (Fin m × List (Fin n))) (es : List (Fin m × Fin m)) :=
  let z := counted trees depth (load trees m stream) es
  (z.1,z.2 + (1+m+stream.length) * depth m)

theorem tree_bound (stream : List (Fin m × List (Fin n))) (es : List (Fin m × Fin m))
    {w : ℕ} (fits : capacity m n ≤ 2^w) :
    (countedTree m stream es).2 ≤
      (18 + 278*m + 5*n + 132*es.length + stream.length) * (w+1) := by
  obtain ⟨hm,hn,hl,hs⟩ := (capacity_iff m n w).mpr fits
  apply (Nat.add_le_add (counted_bound trees hm hn hl hs (load trees m stream) es)
    (Nat.mul_le_mul_left (1+m+stream.length) hm)).trans
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The counted implementation on a stream agrees with the dense one.
No external address-width hypothesis is needed for this bound. -/
theorem verified_tree (order : PartialOrder (Fin m)) {r : Fin m → Fin m → Prop}
    {es : List (Fin m × Fin m)} (listed : ∀ i j, r i j ↔ (i,j) ∈ es)
    (gen : ∀ i j, order.lt i j ↔ Relation.TransGen r i j)
    (rows : Vector (List (Fin n)) m) (bound : ∀ i, (rows.get i).length ≤ 2)
    (stream : List (Fin m × List (Fin n)))
    (agree : ∀ e ∈ stream, e.2 = rows.get e.1)
    (complete : ∀ i, (i,rows.get i) ∈ stream) :
    letI := order
    let z := countedTree m stream es
    Spec (fun w : Routing.Plan (Fin m) n => Routing.Legal (fun i j => j ∈ rows.get i) w) z.1 ∧
      z.2 ≤ (18 + 278*m + 5*n + 132*es.length + stream.length) * depth (capacity m n) := by
  letI := order
  refine ⟨?_,tree_bound stream es (Nat.le_pow_clog (by decide : 1 < 2) _)⟩
  dsimp only [countedTree]
  rw [counted_eq,← treeDecision,backends_agree rows stream es agree complete]
  exact plan_spec order listed gen rows bound

theorem array_count (rows : Vector (List (Fin n)) m) (es : List (Fin m × Fin m)) :
    let z := counted arrays (fun _ => 1) (m := m) (n := n) ⟨rows⟩ es
    z.1 = arrayDecision rows es ∧ z.2 ≤ 17 + 277*m + 5*n + 132*es.length := by
  refine ⟨counted_eq _ _ _ _,?_⟩
  simpa only [Nat.mul_one] using counted_bound arrays (price := fun _ => 1)
    (m := m) (n := n) (k := 1) le_rfl le_rfl le_rfl le_rfl ⟨rows⟩ es

end Datra.Topology.Exchange.Addressed
