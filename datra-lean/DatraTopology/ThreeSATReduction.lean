import DatraTopology.ThreeSATCorrect

/-! # The finite ordered output of the reduction

The rows, seed and edges are indexed tables. Row and edge indices consist
of fixed tags and bounded integer coordinates. Only a read edge inspects
the formula, at its own occurrence.
-/

namespace Datra.Topology.Exchange.ThreeSAT

open Atom Slot Key PosetArgs
variable {v c : ℕ} (F : Formula v c)

def row (i : Atom v c) := (choices i).map encode

def matchesAt (i : Atom v c) (j : Fin (width v c)) := j ∈ row i

def known (i : Atom v c) : Fin (width v c) := encode (seed i)

inductive Wire (v c : ℕ) where
  | read (o : Occ c)
  | before (i : Key v c)
  | other (j : Fin c)
  | help (i : Key v c)
  deriving Fintype, DecidableEq

def wire : Wire v c → Atom v c × Atom v c
  | .read o => (main (.occ o), main (.signal (F.var o) (F.sign o)))
  | .before i => (main i, gate true)
  | .other j => (second j, gate true)
  | .help i => (helper i, gate false)

theorem wire_iff (i j : Atom v c) : Edge F i j ↔ ∃ w, wire F w = (i,j) := by
  constructor
  · intro h
    cases h with
    | read o => exact ⟨.read o, rfl⟩
    | before k => exact ⟨.before k, rfl⟩
    | other k => exact ⟨.other k, rfl⟩
    | help k => exact ⟨.help k, rfl⟩
  · rintro ⟨w,e⟩
    cases w <;> simp [wire] at e <;> obtain ⟨rfl,rfl⟩ := e <;> constructor

theorem wire_inj : Function.Injective (wire F) := by
  intro i j
  cases i <;> cases j <;> simp [wire]
  tauto

def level : Atom v c → ℕ
  | main (.occ _) => 0
  | gate _ => 2
  | _ => 1

theorem levels (i : Atom v c) : level i ≤ 2 := by
  rcases i with i|j|i|s
  · cases i <;> simp [level]
  all_goals simp [level]

theorem rises {i j : Atom v c} (path : Relation.TransGen (Edge F) i j) :
    level i < level j := by
  have one (a b) (e : Edge F a b) : level a < level b := by
    cases e with
    | before k => cases k <;> simp [level]
    | _ => simp [level]
  induction path with
  | single e => exact one _ _ e
  | tail _ e ih => exact lt_trans ih (one _ _ e)

theorem height {i j k l : Atom v c}
    (a : Relation.TransGen (Edge F) i j) (b : Relation.TransGen (Edge F) j k)
    (d : Relation.TransGen (Edge F) k l) : False := by
  have := levels l
  have hi := rises F a
  have hj := rises F b
  have hk := rises F d
  omega

def prerequisites : PartialOrder (Atom v c) := by
  letI : IsStrictOrder (Atom v c) (Relation.TransGen (Edge F)) :=
    { irrefl := fun i h => lt_irrefl _ (rises F h)
      trans := fun _ _ _ => Relation.TransGen.trans }
  exact partialOrderOfSO (Relation.TransGen (Edge F))

theorem row_size (i : Atom v c) : (row i).length ≤ 3 := by
  rcases i with i|j|i|s
  · cases i <;> simp [row, choices]
  all_goals simp [row, choices]

theorem row_distinct (i : Atom v c) : (row i).Nodup := by
  apply List.Nodup.map encode_inj
  rcases i with i|j|i|s
  · cases i <;> simp [choices]
  all_goals simp [choices]

/-- The inverse incidence lists bound contention independently of
the number of occurrences of a variable. -/
def users : Slot v c → List (Atom v c)
  | own i => [main i, helper i]
  | aux j => [main (.clause j), second j]
  | limit _ => [gate false, gate true]
  | port (j,k) => [main (.occ (j,k)), if k = 0 then main (.clause j) else second j]
  | bit x _ => [main (.signal x false), main (.signal x true)]
  | escape o => [main (.occ o)]
  | spare i => [helper i]

theorem user_of_allowed (i : Atom v c) (s : Slot v c) (h : Allowed i s) : i ∈ users s := by
  rcases i with (o|⟨x,b⟩|j)|j|k|b
  · rcases o with ⟨j,k⟩
    simp [Allowed, choices] at h
    rcases h with rfl|rfl|rfl <;> simp [users]
  · simp [Allowed, choices] at h
    rcases h with rfl|rfl|rfl <;> cases b <;> simp [users]
  · simp [Allowed, choices] at h
    rcases h with rfl|rfl|rfl <;> simp [users]
  · simp [Allowed, choices] at h
    rcases h with rfl|rfl|rfl <;> simp [users]
  · simp [Allowed, choices] at h
    rcases h with rfl|rfl <;> simp [users]
  · simp [Allowed, choices] at h
    rcases h with rfl|rfl <;> cases b <;> simp [users]

theorem slot_degree (j : Fin (width v c)) :
    ∃ xs : List (Atom v c), xs.length ≤ 2 ∧ ∀ i, matchesAt i j → i ∈ xs := by
  by_cases used : ∃ i : Atom v c, matchesAt i j
  · obtain ⟨i,hi⟩ := used
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hi
    refine ⟨users s, ?_, ?_⟩
    · cases s <;> simp [users]
    · intro k hk
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp hk
      rw [← encode_inj eq]
      exact user_of_allowed _ _ ht
  · exact ⟨[], by simp, fun i hi => (used ⟨i,hi⟩).elim⟩

theorem key_count : Fintype.card (Key v c) = keys v c := by
  rw [Fintype.card_congr (Key.proxyTypeEquiv v c).symm]
  simp [Occ, keys]; ring

theorem atom_count : Fintype.card (Atom v c) = 4*v + 9*c + 2 := by
  rw [Fintype.card_congr (Atom.proxyTypeEquiv v c).symm]
  simp [key_count, keys]; ring

theorem wire_count : Fintype.card (Wire v c) = 4*v + 12*c := by
  rw [Fintype.card_congr (Wire.proxyTypeEquiv v c).symm]
  simp [key_count, keys, Occ]; ring

theorem slot_count : Fintype.card (Slot v c) = width v c := by
  rw [Fintype.card_congr (Slot.proxyTypeEquiv v c).symm]
  simp [key_count, Occ, width]; ring

theorem width_eq : width v c = 6*v + 15*c + 2 := by unfold width keys; ring

/-- One cell per candidate, seed entry and edge endpoint. -/
def cells (v c : ℕ) : ℕ :=
  (∑ i : Atom v c, (row i).length) + Fintype.card (Atom v c) + 2 * Fintype.card (Wire v c)

theorem linear_size : cells v c ≤ 24*v + 60*c + 8 := by
  have h : (∑ i : Atom v c, (row i).length) ≤ ∑ _ : Atom v c, 3 :=
    Finset.sum_le_sum fun i _ => row_size i
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, atom_count] at h
  unfold cells
  rw [atom_count, wire_count]
  omega

/-- Direct table generation, counting one row dispatch per atom, one
edge dispatch per wire, two formula field reads per occurrence and the
writes to the output cells. Arithmetic on indices is unit cost. -/
def tabulation (v c : ℕ) :=
  Fintype.card (Atom v c) + Fintype.card (Wire v c) + 2 * Fintype.card (Occ c) + cells v c

theorem linear_tabulation : tabulation v c ≤ 32*v + 87*c + 10 := by
  have h := linear_size (v := v) (c := c)
  simp only [tabulation, atom_count, wire_count, Occ, Fintype.card_prod, Fintype.card_fin]
  omega

theorem indexed_iff (d : Atom v c → Slot v c) :
    Valid (Edge F) matchesAt (encode ∘ d) ↔ Placement F d := by
  unfold Placement
  rw [valid_iff, valid_iff]
  have mem (i : Atom v c) : matchesAt i ((encode ∘ d) i) ↔ Allowed i (d i) := by
    simp [matchesAt, row, Allowed, encode_inj.eq_iff]
  simp_rw [mem]
  have same : Function.Injective (encode ∘ d) ↔ Function.Injective d :=
    ⟨fun h _ _ eq => h (congrArg encode eq), encode_inj.comp⟩
  rw [same]
  rfl

theorem known_valid : Valid (Edge F) matchesAt known :=
  (indexed_iff F seed).mpr (seed_valid F)

theorem indexed_second_iff :
    (∃ g, Valid (Edge F) matchesAt g ∧ g ≠ known) ↔ Satisfiable F := by
  rw [← second_iff F]
  constructor
  · rintro ⟨g,h,ne⟩
    have pre (i) : ∃ s, encode s = g i := by
      obtain ⟨s,_,hs⟩ := List.mem_map.mp (h.1 i)
      exact ⟨s,hs⟩
    choose d hd using pre
    have eq : encode ∘ d = g := funext hd
    exact ⟨d, (indexed_iff F d).mp (eq.symm ▸ h), fun e =>
      ne (eq.symm.trans (congrArg (fun f => encode ∘ f) e))⟩
  · rintro ⟨d,h,ne⟩
    exact ⟨_, (indexed_iff F d).mpr h, fun e => ne (encode_inj.comp_left e)⟩

/-- The formula determines the order. The supplied embedding induces a
unique linear extension, and a different legal plan exists exactly for SAT. -/
theorem reduction :
    letI := prerequisites F
    ∃ o, Routing.Legal matchesAt ((known, o) : Routing.Plan (Atom v c) (width v c)) ∧
      ((∃ w : Routing.Plan (Atom v c) (width v c),
        Routing.Legal matchesAt w ∧ w ≠ (known,o)) ↔ Satisfiable F) := by
  letI := prerequisites F
  have gen : ∀ i j, i < j ↔ Relation.TransGen (Edge F) i j := fun _ _ => Iff.rfl
  obtain ⟨o,ho,_⟩ := (valid_plan_iff gen).mp (known_valid F)
  refine ⟨o, ho, ?_⟩
  rw [← indexed_second_iff F]
  have many {α : Type} (P : α → Prop) (x : α) (hx : P x) :
      (∃ y, P y ∧ y ≠ x) ↔ ¬ ∃! y, P y := by
    constructor
    · rintro ⟨y,hy,ne⟩ uniq
      exact ne (uniq.unique hy hx)
    · intro h
      by_contra no
      exact h ⟨x, hx, fun y hy => by_contra fun ne => no ⟨y,hy,ne⟩⟩
  rw [many _ _ ho, many _ _ (known_valid F), plan_unique_iff gen]

/-- A solver sees only indexed rows, edge endpoints and the supplied
placement. There is no formula parameter in its decision problem. -/
structure Tables (I W : Type) (n : ℕ) where
  candidates : I → List (Fin n)
  endpoints : W → I × I
  given : I → Fin n

namespace Tables
variable {I W : Type} {n : ℕ} (T : Tables I W n)

def Fits (d : I → Fin n) :=
  (∀ i, d i ∈ T.candidates i) ∧ Function.Injective d ∧
    ∀ w, d (T.endpoints w).1 < d (T.endpoints w).2

def HasSecond := ∃ d, T.Fits d ∧ d ≠ T.given

end Tables

def compile : Tables (Atom v c) (Wire v c) (width v c) :=
  ⟨row, wire F, known⟩

theorem table_iff (d : Atom v c → Fin (width v c)) :
    (compile F).Fits d ↔ Valid (Edge F) matchesAt d := by
  rw [valid_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro lt i j e
    obtain ⟨w,hw⟩ := (wire_iff F i j).mp e
    simpa only [compile, hw] using lt w
  · intro lt w
    exact lt _ _ ((wire_iff F _ _).mpr ⟨w,rfl⟩)

/-- The promise and the decision equivalence for the actual output tables. -/
theorem compile_correct :
    (compile F).Fits (compile F).given ∧
    ((compile F).HasSecond ↔ Satisfiable F) := by
  refine ⟨(table_iff F _).mpr (known_valid F), ?_⟩
  unfold Tables.HasSecond
  simp_rw [table_iff]
  exact indexed_second_iff F

section Tests

-- Repetition within a clause must not identify its three occurrence slots.
example : (compile (⟨fun _ => 0, fun _ => true⟩ : Formula 1 1)).HasSecond := by
  apply (compile_correct _).2.mpr
  exact ⟨fun _ => true, fun _ => ⟨0,rfl⟩⟩

-- Two clauses forcing opposite signs still admit the given filling.
example (G : Formula 1 2) (pos : ∀ k, G.sign (0,k) = true)
    (neg : ∀ k, G.sign (1,k) = false) :
    (compile G).Fits (compile G).given ∧ ¬ (compile G).HasSecond := by
  refine ⟨(compile_correct G).1, ?_⟩
  rw [(compile_correct G).2]
  rintro ⟨b,h⟩
  obtain ⟨i,hi⟩ := h 0
  obtain ⟨j,hj⟩ := h 1
  rw [pos, Subsingleton.elim (G.var (0,i)) (G.var (1,j)), hj, neg] at hi
  contradiction

-- Even with no variables or clauses the two gate orders are distinct.
example (G : Formula 0 0) : (compile G).HasSecond := by
  exact (compile_correct G).2.mpr ⟨fun _ => true, fun j => Fin.elim0 j⟩

end Tests

end Datra.Topology.Exchange.ThreeSAT
