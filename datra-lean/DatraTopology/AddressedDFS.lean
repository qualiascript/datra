import DatraTopology.Addressed

/-! # Refining both passes to addressed storage

Count the mark test on every root, and one mark write and one adjacency
lookup on discovery. Neither pass scans the whole table at a new root.
-/

namespace Datra.Topology.Exchange.Addressed
open DFS
variable {V : Type} {M : Memory} {p : Layout V}

def adjacency (M : Memory) (p : Layout V) (es : List (V × V)) :=
  es.foldr (fun e t => Table.push t e.1 e.2) (Table.fill M p [])

theorem adjacency_eq [DecidableEq V] (M : Memory) (p : Layout V) (es : List (V × V)) :
    (adjacency M p es).get = build es := by
  induction es with
  | nil => exact Table.get_fill _ _ _
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    change ((adjacency M p es).push x y).get = _
    rw [build_cons,Table.push,Table.get_set,ih]

structure Visit (M : Memory) (p : Layout V) where
  marks : Table M p Bool
  exits : List V
  accesses : ℕ

def visit (a : Table M p (List V)) :
    ℕ → Table M p Bool → List V → List V → Visit M p
  | 0, z, _, acc => ⟨z,acc,0⟩
  | _+1, z, [], acc => ⟨z,acc,0⟩
  | n+1, z, x::xs, acc =>
    if z.get x then
      let rest := visit a n z xs acc
      {rest with accesses := rest.accesses + 1}
    else
      let child := visit a n (z.set x true) (a.get x) acc
      let rest := visit a n child.marks xs (x::child.exits)
      {rest with accesses := child.accesses + rest.accesses + 3}

def sweep (b : Table M p (List V)) (fuel : ℕ) :
    Table M p Bool → List V → List (List V) × ℕ
  | _, [] => ([],0)
  | z, x::xs =>
    if z.get x then
      let rest := sweep b fuel z xs
      (rest.1,rest.2+1)
    else
      let block := visit b fuel z [x] []
      let rest := sweep b fuel block.marks xs
      (block.exits::rest.1,block.accesses+rest.2+1)

variable [DecidableEq V] {S T : Set V} {xs ys : List V} {t : ℕ}

theorem visit_spec (a : Table M p (List V)) (h : Walk a.get S xs T ys t)
    {fuel : ℕ} (enough : t ≤ fuel) {z : Table M p Bool} (hm : Marks z.get S) (acc : List V) :
    let out := visit a fuel z xs acc
    Marks out.marks.get T ∧ out.exits = ys ++ acc ∧ out.accesses ≤ 2*t := by
  induction h generalizing fuel z acc with
  | nil =>
    cases fuel <;> simp [visit,hm]
  | @skip S x xs T ys t old tail ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      obtain ⟨m,e,b⟩ := ih (fuel := n) (by omega) hm acc
      simp only [visit,if_pos ((hm x).mpr old)]
      exact ⟨m,e,by omega⟩
  | @visit S x xs U cs l T ts q fresh child tail left right =>
    cases fuel with
    | zero => omega
    | succ n =>
      have up : Marks (z.set x true).get (insert x S) := by
        rw [Table.get_set]
        intro y
        by_cases eq : y = x
        · subst y; simp
        · simp [eq,hm y]
      obtain ⟨m,e,b⟩ := left (fuel := n) (by omega) up acc
      obtain ⟨m',e',b'⟩ := right (fuel := n) (by omega) m (x::(visit a n (z.set x true) (a.get x) acc).exits)
      simp only [visit,if_neg (fun h => fresh ((hm x).mp h))]
      exact ⟨m',by rw [e',e,List.append_assoc,List.cons_append],by omega⟩

theorem sweep_spec (b : Table M p (List V)) {bs : List (List V)} (h : Sweep b.get S xs bs t)
    {fuel : ℕ} (enough : t ≤ fuel) {z : Table M p Bool} (hm : Marks z.get S) :
    (sweep b fuel z xs).1 = bs ∧ (sweep b fuel z xs).2 ≤ 2*t := by
  induction h generalizing z with
  | nil => exact ⟨rfl,le_rfl⟩
  | skip old tail ih =>
    obtain ⟨e,bnd⟩ := ih (by omega) hm
    simp only [sweep,if_pos ((hm _).mpr old)]
    exact ⟨e,by omega⟩
  | start fresh tree tail ih =>
    obtain ⟨m,e,bnd⟩ := visit_spec b tree (fuel := fuel) (by omega) hm []
    obtain ⟨e',bnd'⟩ := ih (by omega) m
    rw [List.append_nil] at e
    simp only [sweep,if_neg (fun h => fresh ((hm _).mp h))]
    exact ⟨by rw [e,e'],by omega⟩

def stamp (k : ℕ) (cs : List V) (r : Table M p ℕ) :=
  cs.foldr (fun x t => t.set x k) r

theorem stamp_eq (k : ℕ) (cs : List V) (r : Table M p ℕ) :
    (stamp k cs r).get = paint k cs r.get := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    change ((stamp k cs r).set i k).get = _
    rw [Table.get_set,ih]
    rfl

def number (M : Memory) (p : Layout V) : List (List V) → ℕ → Table M p ℕ
  | [], _ => Table.fill M p 0
  | cs::rest, k => stamp k cs (number M p rest (k+1))

theorem number_eq (M : Memory) (p : Layout V) (bs : List (List V)) (k : ℕ) :
    (number M p bs k).get = label bs k := by
  induction bs generalizing k with
  | nil => exact Table.get_fill _ _ _
  | cons cs bs ih => rw [number,stamp_eq,ih,label]

/-- Five initializations (two adjacency tables, two mark vectors and
one rank table), two read/write pairs per arrow and one write per label. -/
def components (M : Memory) (p : Layout V) (vs : List V) (es : List (V × V)) :
    Table M p ℕ × ℕ :=
  let fuel := 3*vs.length + es.length
  let forward := adjacency M p es
  let backward := adjacency M p (es.map Prod.swap)
  let first := visit forward fuel (Table.fill M p false) vs []
  let second := sweep backward fuel (Table.fill M p false) first.exits
  (number M p second.1 0,
   5*p.size + 4*es.length + first.accesses + second.2 + vs.length)

theorem components_spec [Fintype V] (M : Memory) (p : Layout V) {vs : List V}
    (hv : ListsAll vs) (es : List (V × V)) :
    (components M p vs es).1.get = componentNo vs es ∧
    (components M p vs es).2 ≤ 5*p.size + 11*vs.length + 8*es.length := by
  obtain ⟨_,run⟩ := executes hv es
  obtain ⟨U,exits,l,q,h,k,_⟩ := run.trace
  obtain ⟨hl,hq,_⟩ := budgets hv h k
  have empty : Marks (Table.fill M p false).get ∅ := by simp [Marks]
  rw [← adjacency_eq M p] at h
  rw [← adjacency_eq M p (es.map Prod.swap)] at k
  let fuel := 3*vs.length + es.length
  obtain ⟨_,e,b⟩ := visit_spec _ h (fuel := fuel) (by unfold fuel; omega) empty []
  obtain ⟨e',b'⟩ := sweep_spec _ k (fuel := fuel) hq empty
  rw [List.append_nil] at e
  dsimp only [components]
  unfold fuel at *
  rw [e,e',number_eq]
  exact ⟨rfl,by omega⟩

end Datra.Topology.Exchange.Addressed
