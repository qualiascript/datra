import DatraTopology.Exchange

/-!
# Finding a reference placement with two choices per atom

The slot constraints use a linear number of binary clauses even at
unbounded in-degree. The graph decision theorem takes a topological
numbering of the strongly connected components. Kosaraju constructs it
and BinaryWork proves the complete indexed decision bound.
-/

namespace Datra.Topology.Exchange

universe u v
variable {I : Type u} {J : Type v}

/-- One existential variable per incidence. A true flag bars all later uses. -/
def Guard (p : I → Prop) (seen : Prop) : List I → Prop
  | [] => True
  | i :: xs => ∃ z : Prop, (p i → z) ∧ (seen → z) ∧ (seen → ¬ p i) ∧ Guard p z xs

theorem guard_iff (p : I → Prop) (seen : Prop) (xs : List I) :
    Guard p seen xs ↔
      (seen → ∀ i ∈ xs, ¬ p i) ∧ xs.Pairwise (fun i j => p i → ¬ p j) := by
  induction xs generalizing seen with
  | nil => simp [Guard]
  | cons i xs ih =>
    simp only [Guard, ih, List.pairwise_cons]
    constructor
    · rintro ⟨z, hz, hs, no, rest, pairs⟩
      refine ⟨fun h j hj => ?_, fun j hj hi => rest (hz hi) j hj, pairs⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact no h
      · exact rest (hs h) j hj
    · rintro ⟨no, first, pairs⟩
      refine ⟨seen ∨ p i, Or.inr, Or.inl, fun h => no h i List.mem_cons_self, ?_, pairs⟩
      rintro (h|h) j hj
      · exact no h j (List.mem_cons_of_mem _ hj)
      · exact first j hj h

/-- Buckets list the literals selecting a particular slot, once each. -/
structure Buckets (dest : I → Bool → J) where
  atSlot : J → List (I × Bool)
  once : ∀ j, (atSlot j).Nodup
  exactList : ∀ j l, l ∈ atSlot j ↔ dest l.1 l.2 = j

variable [LinearOrder J] {dest : I → Bool → J} {r : I → I → Prop}

def Clauses (r : I → I → Prop) (B : Buckets dest) (b : I → Bool) :=
  (∀ j, Guard (fun l => b l.1 = l.2) False (B.atSlot j)) ∧
  ∀ i k, r i k → ∀ x y, ¬ dest i x < dest k y → b i = x → b k ≠ y

theorem clauses_iff (B : Buckets dest) (b : I → Bool) :
    Clauses r B b ↔ Valid r (fun i j => ∃ t, dest i t = j) (fun i => dest i (b i)) := by
  rw [valid_iff]
  constructor
  · rintro ⟨guards, edges⟩
    refine ⟨fun i => ⟨b i, rfl⟩, ?_, fun i k e => ?_⟩
    · intro i k eq
      have pairs := ((guard_iff _ _ _).mp (guards (dest k (b k)))).2
      have hi := (B.exactList (dest k (b k)) (i,b i)).mpr eq
      have hk := (B.exactList (dest k (b k)) (k,b k)).mpr rfl
      by_contra ne
      have sym : Symmetric (fun l t : I × Bool => b l.1 = l.2 → ¬ b t.1 = t.2) := by
        intro l t h x y
        exact h y x
      exact pairs.forall sym hi hk
        (fun e => ne (congrArg Prod.fst e)) rfl rfl
    · by_contra bad
      exact edges i k e _ _ bad rfl rfl
  · rintro ⟨_, inj, edges⟩
    constructor
    · intro j
      refine (guard_iff _ _ _).mpr ⟨fun h => h.elim,
        (B.once j).pairwise_of_forall_ne ?_⟩
      rintro ⟨i,x⟩ hi ⟨k,y⟩ hk ne (ex : b i = x) (ey : b k = y)
      subst x y
      have eq : i = k := inj (((B.exactList _ _).mp hi).trans ((B.exactList _ _).mp hk).symm)
      exact ne (by rw [eq])
    · rintro i k e x y bad rfl rfl
      exact bad (edges i k e)

theorem seed_iff (B : Buckets dest) :
    (∃ b, Clauses r B b) ↔ ∃ d, Valid r (fun i j => ∃ t, dest i t = j) d := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_, (clauses_iff B b).mp h⟩
  · rintro ⟨d,h⟩
    choose b hb using h.1
    refine ⟨b, (clauses_iff B b).mpr ?_⟩
    rwa [show (fun i => dest i (b i)) = d from funext hb]

/-- One satisfiable choice of bits suffices, even if the flags have
several satisfying extensions or a singleton has two identical entries. -/
theorem binary_plan [PartialOrder I] [Finite I] {n : ℕ}
    {slots : I → Bool → Fin n} (B : Buckets slots)
    (gen : ∀ i j, i < j ↔ Relation.TransGen r i j) (b : I → Bool) (seed : Clauses r B b) :
    let d := fun i => slots i (b i)
    let a := fun i => slots i (!b i)
    (∃! w : PosetArgs.Routing.Plan I n,
      PosetArgs.Routing.Legal (fun i j => ∃ t, slots i t = j) w) ↔
      ∀ T, Sink (Forces r d a) T → ¬ Free r d a T := by
  apply plan_sink_iff gen ((clauses_iff B b).mp seed) (fun i => ⟨!b i, rfl⟩)
  rintro i _ ⟨t, rfl⟩
  cases b i <;> cases t <;> simp

section Implication
variable {L : Type u}

/-- The output specification of an SCC routine with components in topological order. -/
structure Ranking (E : L → L → Prop) where
  rank : L → ℕ
  step : ∀ i j, E i j → rank i ≤ rank j
  same : ∀ i j, rank i = rank j ↔ Relation.ReflTransGen E i j ∧ Relation.ReflTransGen E j i

theorem satisfiable_iff {E : L → L → Prop} (C : Ranking E) (neg : L → L)
    (inv : Function.Involutive neg) (dual : ∀ x y, E x y → E (neg y) (neg x)) :
    (∃ v : L → Prop, (∀ x, v (neg x) ↔ ¬ v x) ∧ ∀ x y, E x y → v x → v y) ↔
      ∀ x, C.rank x ≠ C.rank (neg x) := by
  constructor
  · rintro ⟨v, flip, step⟩ x eq
    have path (i j : L) (p : Relation.ReflTransGen E i j) (h : v i) : v j := by
      induction p with
      | refl => exact h
      | tail _ e ih => exact step _ _ e ih
    obtain ⟨p,q⟩ := (C.same _ _).mp eq
    have no : ¬ v x := fun h => (flip x).mp (path _ _ p h) h
    exact no (path _ _ q ((flip x).mpr no))
  · intro ok
    refine ⟨fun x => C.rank (neg x) < C.rank x, ?_, ?_⟩
    · intro x
      simp only [inv x]
      have := ok x
      omega
    · intro x y e hx
      exact lt_of_le_of_lt (C.step _ _ (dual _ _ e)) (lt_of_lt_of_le hx (C.step _ _ e))
end Implication

/-- Bound the two graph sizes in terms of input counts. There are two
literal incidences per atom, three guard clauses per incidence and
at most four forbidden pairs per edge. Each clause gives two arcs. -/
theorem graph_budget (m n e guards forbidden probes : ℕ)
    (hg : guards ≤ 3 * (2*m)) (hf : forbidden ≤ 4*e) (hp : probes ≤ m + 2*e) :
    (2 * (m + 2*m) + 2 * (guards + forbidden)) + (m + probes) + n ≤
      20*m + 10*e + n := by omega

end Datra.Topology.Exchange

namespace Datra.Topology.Exchange
universe u v
variable {I : Type u} {J : Type v} {dest : I → Bool → J}

theorem incidences [Fintype I] [Fintype J] (B : Buckets dest) :
    ∑ j, (B.atSlot j).length = 2 * Fintype.card I := by
  classical
  let f : I × Bool → J := fun l => dest l.1 l.2
  have one (j : J) : (B.atSlot j).length =
      ∑ _l ∈ Finset.univ.filter (fun l => f l = j), (1 : ℕ) := by
    have same : (B.atSlot j).toFinset = Finset.univ.filter (fun l => f l = j) := by
      ext l
      simp [B.exactList, f]
    rw [← List.toFinset_card_of_nodup (B.once j), same]
    simp
  simp_rw [one]
  rw [Finset.sum_fiberwise Finset.univ f (fun _ => (1 : ℕ))]
  simp [Nat.mul_comm]

variable [LinearOrder J]

def forbiddenPairs (dest : I → Bool → J) (edges : List (I × I)) :=
  edges.flatMap fun e =>
    [(false,false),(false,true),(true,false),(true,true)].filter
      (fun p => decide (¬ dest e.1 p.1 < dest e.2 p.2))

theorem forbidden_length (edges : List (I × I)) :
    (forbiddenPairs dest edges).length ≤ 4 * edges.length := by
  unfold forbiddenPairs
  rw [List.length_flatMap, Nat.mul_comm]
  apply le_trans (List.sum_le_card_nsmul _ 4 ?_)
  · simp
  · intro k hk
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
    exact List.length_filter_le _ _

/-- Total vertices, arc capacity and slot table for the two passes.
The bound applies to the actual bucket, edge and proposal lists. -/
theorem capacity [Fintype I] [Fintype J] (B : Buckets dest)
    (xs : List I) (hx : xs.length = Fintype.card I)
    (edges : List (I × I)) (owner : J → Option I) (a : I → J) :
    let t := ∑ j, (B.atSlot j).length
    let seed := 2 * (xs.length + t) + 2 * (3 * t + (forbiddenPairs dest edges).length)
    let exchange := xs.length + (probes xs edges owner a).length
    seed + exchange + Fintype.card J ≤ 20 * xs.length + 10 * edges.length + Fintype.card J := by
  dsimp only
  rw [incidences, ← hx]
  exact graph_budget _ _ _ _ _ _ le_rfl (forbidden_length _) (probes_length _ _ _)

/-- A linear graph primitive and a linear charge for table operations
give a linear bound on the sum, including rejection. -/
theorem linear_work {m n e size graph tables k : ℕ}
    (hs : size ≤ 20*m + 10*e + n)
    (hg : graph ≤ k * (1 + size)) (ht : tables ≤ k * (1 + m + n + e)) :
    graph + tables ≤ 21 * k * (1 + m + n + e) := by
  refine le_trans (Nat.add_le_add hg ht) ?_
  rw [← Nat.mul_add, mul_comm 21 k, mul_assoc]
  exact Nat.mul_le_mul_left k (by omega)

end Datra.Topology.Exchange
