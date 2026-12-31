import DatraTopology.AddressedDFS

/-! # Concrete storage for the exchange test

The collision pass allocates one representative table. On a new slot
the table may contain arbitrary earlier occupants. Every cell looked up
has been overwritten in the current group.
-/

namespace Datra.Topology.Exchange.Addressed
open DFS
variable {M : Memory} {m n : ℕ} {V : Type} [DecidableEq V]

abbrev Scratch (M : Memory) (m : ℕ) (V : Type) :=
  Table M (direct (m+1)) (Option V)

def cell (m k : ℕ) : Fin (m+1) := ⟨min k m, by omega⟩

omit [DecidableEq V] in
theorem stored_here (t : Scratch M m V) (r : V → ℕ) (bound : ∀ i, r i ≤ m) (xs : List V) :
    ∀ i ∈ xs, (t.store (fun x => cell m (r x)) xs).get (cell m (r i)) =
      storeKey r xs (fun _ => none) (r i) := by
  rw [Table.store_eq]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro i hi
    have same : cell m (r i) = cell m (r x) ↔ r i = r x := by
      simp [cell, Fin.ext_iff, min_eq_left (bound i), min_eq_left (bound x)]
    by_cases eq : r i = r x
    · simp [storeKey,eq]
    · have m' := (List.mem_cons.mp hi).resolve_left (fun e => eq (congrArg r e))
      simpa [storeKey,eq,mt same.mp eq] using ih i m'

def conflicts (r : V → ℕ) (rows : Fin n → List V) :
    List (Fin n) → Scratch M m V → List ℕ
  | [], _ => []
  | j::js, t =>
    let xs := rows j
    let next := t.store (fun x => cell m (r x)) xs
    let bad := (xs.filter fun x => decide (next.get (cell m (r x)) ≠ some x)).map r
    bad ++ conflicts r rows js next

theorem conflicts_eq (r : V → ℕ) (bound : ∀ i, r i ≤ m) (rows : Fin n → List V)
    (js : List (Fin n)) (t : Scratch M m V) :
    conflicts r rows js t = js.flatMap (fun j => duplicates r (rows j)) := by
  induction js generalizing t with
  | nil => rfl
  | cons j js ih =>
    rw [conflicts, List.flatMap_cons, ih]
    congr 1
    unfold duplicates
    apply congrArg (List.map r)
    apply List.filter_congr
    intro i hi
    rw [stored_here t r bound (rows j) i hi]

/-- Flags are indexed by component number. The test in this definition
makes the storage operation total even for unrelated lists of naturals. -/
def flagTable (M : Memory) (m : ℕ) (bad : List ℕ) :=
  bad.foldr (fun k (t : Table M (direct (m+1)) (Option ℕ)) =>
    if h : k ≤ m then t.set ⟨k,by omega⟩ (some k) else t) (Table.fill M _ none)

theorem flagTable_eq (M : Memory) (m : ℕ) (bad : List ℕ) (k : ℕ) (hk : k ≤ m) :
    (flagTable M m bad).get (cell m k) = storeKey id bad (fun _ => none) k := by
  induction bad with
  | nil => exact congrFun (Table.get_fill _ _ _) _
  | cons j js ih =>
    unfold flagTable
    rw [List.foldr_cons]
    by_cases h : j ≤ m
    · rw [dif_pos h, Table.get_set]
      by_cases eq : k = j
      · subst j
        rw [show cell m k = (⟨k,by omega⟩ : Fin (m+1)) from Fin.ext (min_eq_left hk)]
        simp [storeKey]
      · have ne : cell m k ≠ (⟨j, by omega⟩ : Fin (m+1)) := by
          simp [cell,Fin.ext_iff,min_eq_left hk,eq]
        simpa [flagTable,storeKey,ne,eq] using ih
    · rw [dif_neg h]
      simpa [flagTable,storeKey,show k ≠ j by omega] using ih

def edges (M : Memory) (xs : List V) (es : List (V × V)) (d a : V → Fin n) :=
  let owner := (Table.fill M (direct n) (none : Option V)).store d xs
  (xs.filterMap fun i => (owner.get (a i)).bind fun j =>
    if i = j then none else some (i,j)) ++ es.filter (fun e => decide (¬ a e.1 < d e.2)) ++
      (es.filter (fun e => decide (¬ d e.1 < a e.2))).map Prod.swap

theorem edges_eq (M : Memory) (xs : List V) (es : List (V × V)) (d a : V → Fin n) :
    edges M xs es d a = Move.arrows xs es d a := by
  simp only [edges,Table.store_eq,Table.get_fill,Move.arrows,Move.displace]

def marks (M : Memory) (r : V → ℕ) (xs : List V) (js : List (Fin n))
    (es graph : List (V × V)) (d a : V → Fin n) :=
  let rows := Table.bucket M (direct n) a xs
  let tmp : Scratch M xs.length V := Table.fill M _ none
  ((graph.filter fun e => decide (r e.1 ≠ r e.2)).map fun e => r e.1) ++
  ((xs.filter fun i => decide (a i = d i)).map r) ++
  ((es.filter fun e => decide (r e.1 = r e.2 ∧ ¬ a e.1 < a e.2)).map fun e => r e.1) ++
  conflicts r rows.get js tmp

theorem marks_eq (M : Memory) (r : V → ℕ) (xs : List V) (js : List (Fin n))
    (es graph : List (V × V)) (d a : V → Fin n) (bound : ∀ i, r i ≤ xs.length) :
    marks M r xs js es graph d a = Move.flags r xs js es graph d a := by
  simp only [marks,Table.bucket_eq,conflicts_eq _ bound,Move.flags,collisions]

def unique (M : Memory) (p : Layout V) (xs : List V) (js : List (Fin n))
    (es : List (V × V)) (d a : V → Fin n) : Bool :=
  let graph := edges M xs es d a
  let ranks := (components M p xs graph).1
  let size := xs.length
  let bad := flagTable M size (marks M ranks.get xs js es graph d a)
  xs.all fun i => (bad.get (cell size (ranks.get i))).isSome

theorem unique_eq [Fintype V] (M : Memory) (p : Layout V) {xs : List V} (all : ListsAll xs)
    (js : List (Fin n)) (es : List (V × V)) (d a : V → Fin n) :
    unique M p xs js es d a = Move.unique xs js es d a := by
  let g := Move.arrows xs es d a
  have he := (components_spec M p all g).1
  have bound := rank_bound all g
  dsimp only [unique]
  rw [edges_eq,he,marks_eq _ _ _ _ _ _ _ _ bound]
  dsimp only [Move.unique]
  congr 1
  funext i
  rw [flagTable_eq _ _ _ _ (bound i)]
  rfl

end Datra.Topology.Exchange.Addressed
