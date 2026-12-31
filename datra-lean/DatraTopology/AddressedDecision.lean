import DatraTopology.AddressedExchange
import DatraTopology.AddressTree

/-! # The binary classifier with concrete memory

The only external data are the ordered candidate rows and the list
of generating edges. All internal indexed operations use the selected
memory representation.
-/

namespace Datra.Topology.Exchange.Addressed
open DFS Imp Binary PosetArgs

variable {m n : ℕ}

def enumeration (m : ℕ) : ListsAll (List.finRange m) :=
  ⟨List.nodup_finRange _,List.mem_finRange⟩

def clauses (M : Memory) (es : List (Fin m × Fin m)) (dest : Fin m → Bool → Fin n) :=
  let key := fun l : Pick (Fin m) => dest l.1 l.2
  let t := Table.bucket M (direct n) key (both (List.finRange m))
  (List.finRange n).flatMap (fun j => guards none (t.get j)) ++ es.flatMap (forbid dest)

theorem clauses_eq (M : Memory) (es : List (Fin m × Fin m)) (dest : Fin m → Bool → Fin n) :
    clauses M es dest = constraints (buckets (enumeration m) dest) (List.finRange n) es := by
  simp only [clauses,Table.bucket_eq,constraints,buckets]

def seed (M : Memory) (ps : Pairs (Fin m)) : Option (Fin m → Bool) :=
  let vs := literals (List.finRange m)
  let rank := (components M (literalLayout m) vs (arcs ps)).1
  if consistent vs rank.get then some (bits rank.get) else none

theorem seed_eq (M : Memory) (ps : Pairs (Fin m)) :
    seed M ps = solve (literals (List.finRange m)) ps := by
  dsimp only [seed]
  rw [(components_spec M (literalLayout m) (literals_all (enumeration m)) (arcs ps)).1]
  rfl

def decideTwo (M : Memory) (es : List (Fin m × Fin m)) (dest : Fin m → Bool → Fin n) : Answer :=
  match seed M (clauses M es dest) with
  | none => .zero
  | some b =>
    if unique M (direct m) (List.finRange m) (List.finRange n) es
      (fun i => dest i (b i)) (fun i => dest i (!b i)) then .one else .many

theorem decideTwo_eq (M : Memory) (es : List (Fin m × Fin m)) (dest : Fin m → Bool → Fin n) :
    decideTwo M es dest = decideBits (enumeration m) (List.finRange n) es dest := by
  unfold decideTwo decideBits
  rw [seed_eq,clauses_eq]
  cases solve (literals (List.finRange m)) (constraints (buckets (enumeration m) dest) (List.finRange n) es)
  · rfl
  · dsimp only
    rw [unique_eq _ _ (enumeration m)]

def classify (M : Memory) (rows : Table M (direct m) (List (Fin n)))
    (es : List (Fin m × Fin m)) : Answer :=
  if h : nonemptyRows (List.finRange m) rows.get then
    decideTwo M es (two (enumeration m) rows.get h)
  else .zero

theorem classify_eq (M : Memory) (rows : Table M (direct m) (List (Fin n)))
    (es : List (Fin m × Fin m)) :
    classify M rows es =
      Binary.classify (enumeration m) (List.finRange n) es rows.get := by
  unfold classify Binary.classify
  split
  · exact decideTwo_eq _ _ _
  · rfl

/-- A sequential input stream can initialize the cells in any order.
When the same key occurs twice the first entry wins. -/
def load (M : Memory) (m : ℕ) (stream : List (Fin m × List (Fin n))) :=
  stream.foldr (fun e t => t.set e.1 e.2)
    (Table.fill M (direct m) ([] : List (Fin n)))

theorem load_eq (M : Memory) (stream : List (Fin m × List (Fin n)))
    (rows : Fin m → List (Fin n)) (agree : ∀ e ∈ stream, e.2 = rows e.1)
    (complete : ∀ i, (i,rows i) ∈ stream) : (load M m stream).get = rows := by
  funext i
  have m' := complete i
  clear complete
  induction stream with
  | nil => simp at m'
  | cons e es ih =>
    change ((load M m es).set e.1 e.2).get i = _
    rw [Table.get_set]
    by_cases eq : i = e.1
    · subst i; rw [Function.update_self]; exact agree _ List.mem_cons_self
    · rw [Function.update_of_ne eq]
      exact ih (fun _ h => agree _ (List.mem_cons_of_mem _ h))
        ((List.mem_cons.mp m').resolve_left (fun h => eq (congrArg Prod.fst h)))

/-- Dense input needs no conversion for the vector implementation. -/
def arrayDecision (rows : Vector (List (Fin n)) m) (es : List (Fin m × Fin m)) :=
  classify arrays (m := m) (n := n) ⟨rows⟩ es

def treeDecision (m : ℕ) (stream : List (Fin m × List (Fin n))) (es : List (Fin m × Fin m)) :=
  classify trees (load trees m stream) es

theorem array_eq (rows : Vector (List (Fin n)) m) (es : List (Fin m × Fin m)) :
    arrayDecision rows es =
      Binary.classify (enumeration m) (List.finRange n) es rows.get :=
  classify_eq arrays (m := m) (n := n) ⟨rows⟩ es

theorem backends_agree (rows : Vector (List (Fin n)) m)
    (stream : List (Fin m × List (Fin n))) (es : List (Fin m × Fin m))
    (agree : ∀ e ∈ stream, e.2 = rows.get e.1)
    (complete : ∀ i, (i,rows.get i) ∈ stream) :
    treeDecision m stream es = arrayDecision rows es := by
  rw [treeDecision,classify_eq,load_eq _ _ _ agree complete,array_eq]

theorem correct {r : Fin m → Fin m → Prop} {es : List (Fin m × Fin m)}
    (listed : ∀ i j, r i j ↔ (i,j) ∈ es) (rows : Vector (List (Fin n)) m)
    (bound : ∀ i, (rows.get i).length ≤ 2) :
    Spec (Valid r (fun i j => j ∈ rows.get i)) (arrayDecision rows es) := by
  rw [array_eq]
  exact Binary.correct (enumeration m) (enumeration n) listed _ bound

/-- The order on source identifiers is generated by the supplied edges.
The numerical order on identifiers is used only for addressing. -/
theorem plan_spec (order : PartialOrder (Fin m)) {r : Fin m → Fin m → Prop}
    {es : List (Fin m × Fin m)} (listed : ∀ i j, r i j ↔ (i,j) ∈ es)
    (gen : ∀ i j, order.lt i j ↔ Relation.TransGen r i j)
    (rows : Vector (List (Fin n)) m) (bound : ∀ i, (rows.get i).length ≤ 2) :
    letI := order
    Spec (fun w : Routing.Plan (Fin m) n => Routing.Legal (fun i j => j ∈ rows.get i) w)
      (arrayDecision rows es) := by
  letI := order
  rw [array_eq]
  exact Binary.plans (enumeration m) (enumeration n) listed gen rows.get bound

end Datra.Topology.Exchange.Addressed
