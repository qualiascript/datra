import DatraTopology.Components

/-! # Strong components on explicit directed multigraphs

A pair of indexed tables is built from the input edge list. Parallel arcs
are retained and charged. Fuel is a bound on call depth, never a loop over
the entire graph at a new root.
-/

namespace Datra.Topology.Exchange.DFS
universe u
variable {V : Type u} [DecidableEq V]

/-- Materialize the old row at insertion time. Keeping a row update
under a partially applied function would recompute the old row on reads. -/
structure Rows (K : Type*) (A : Type*) where
  get : K → List A
  entries : ℕ

@[noinline] def Rows.push {K A : Type*} [DecidableEq K] (r : Rows K A) (k : K) (x : A) :
    Rows K A :=
  ⟨Function.update r.get k (x :: r.get k), r.entries + 1⟩

def index (es : List (V × V)) : Rows V V :=
  es.foldr (fun e r => r.push e.1 e.2) ⟨fun _ => [],0⟩

def build (es : List (V × V)) : V → List V := (index es).get

@[simp] theorem build_nil : build ([] : List (V × V)) = (fun _ => []) := rfl

theorem build_cons (x y : V) (es : List (V × V)) :
    build ((x,y)::es) = Function.update (build es) x (y::build es x) := rfl

theorem build_iff (es : List (V × V)) (x y : V) :
    Arc (build es) x y ↔ (x,y) ∈ es := by
  unfold Arc
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨i,j⟩
    by_cases h : x = i
    · subst i; simp [build_cons,ih]
    · simp [build_cons,h,ih]

theorem transpose (es : List (V × V)) :
    Rev (build es) (build (es.map Prod.swap)) := by
  intro x y
  rw [build_iff,build_iff,List.mem_map]
  constructor
  · rintro ⟨⟨i,j⟩,m,e⟩
    simp only [Prod.swap_prod_mk,Prod.mk.injEq] at e
    exact e.1 ▸ e.2 ▸ m
  · exact fun m => ⟨_,m,rfl⟩

def mass [Fintype V] (a : V → List V) := ∑ i, (a i).length

theorem build_mass [Fintype V] (es : List (V × V)) : mass (build es) = es.length := by
  induction es with
  | nil => simp [mass]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    have add (i : V) : (build ((x,y)::es) i).length =
        (build es i).length + if i = x then 1 else 0 := by
      by_cases eq : i = x <;> simp [build_cons,eq]
    unfold mass at *
    simp_rw [add]
    rw [Finset.sum_add_distrib, ih]
    simp

theorem weight [Fintype V] (a : V → List V) {ys : List V} (nd : ys.Nodup) :
    (ys.map fun x => (a x).length + 1).sum ≤ mass a + Fintype.card V := by
  rw [← List.sum_toFinset _ nd]
  apply le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ ys.toFinset))
  simp [mass,Finset.sum_add_distrib]

/-- The complete program, including both adjacency lists. -/
def decompose (vs : List V) (es : List (V × V)) : List (List V) :=
  let fuel := 3 * vs.length + es.length
  let empty := fun _ : V => false
  let forward := index es
  let backward := index (es.map Prod.swap)
  let exits := (search forward.get fuel empty vs []).2
  groups backward.get fuel empty exits

def componentNo (vs : List V) (es : List (V × V)) := label (decompose vs es) 0

/-- Two empty tables and two mark vectors, three edge-list passes
(reverse pairs and build twice), search ticks, block headers and labels. -/
def work (n m p q : ℕ) (bs : List (List V)) :=
  4*n + 3*m + p + q + bs.length + bs.flatten.length

structure Execution (vs : List V) (es : List (V × V)) (cost : ℕ) : Prop where
  trace : ∃ S exits p q,
    Walk (build es) ∅ vs S exits p ∧
    Sweep (build (es.map Prod.swap)) ∅ exits (decompose vs es) q ∧
    cost = work vs.length es.length p q (decompose vs es)

def ListsAll (vs : List V) := vs.Nodup ∧ ∀ x, x ∈ vs

variable [Fintype V] {vs : List V} {es : List (V × V)}

theorem ListsAll.length (hv : ListsAll vs) : vs.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup hv.1,
    show vs.toFinset = Finset.univ from Finset.eq_univ_of_forall (fun x => by simp [hv.2])]
  rfl

theorem length_bound {l : List V} (nd : l.Nodup) (hv : ListsAll vs) :
    l.length ≤ vs.length := by
  rw [hv.length, ← List.toFinset_card_of_nodup nd]
  exact Finset.card_le_univ _

theorem budgets {S exits p q bs} (hv : ListsAll vs)
    (h : Walk (build es) ∅ vs S exits p)
    (k : Sweep (build (es.map Prod.swap)) ∅ exits bs q) :
    p ≤ 2*vs.length + es.length ∧ q ≤ 3*vs.length + es.length ∧
    work vs.length es.length p q bs ≤ 11*vs.length + 5*es.length := by
  have w := weight (build es) h.nodup
  have z := weight (build (es.map Prod.swap)) k.nodup
  rw [build_mass, ← hv.length] at w
  rw [build_mass, List.length_map, ← hv.length] at z
  have := length_bound h.nodup hv
  have := length_bound k.nodup hv
  have := k.blocks
  have := h.cost
  have := k.cost
  unfold work
  omega

theorem executes (hv : ListsAll vs) (edges : List (V × V)) :
    ∃ cost, Execution vs edges cost := by
  obtain ⟨S,exits,p,h⟩ := walk_exists (build edges) ∅ vs
  obtain ⟨bs,q,k⟩ := sweep_exists (build (edges.map Prod.swap)) ∅ exits
  have bd := budgets hv h k
  let fuel := 3 * vs.length + edges.length
  have empty : Marks (fun _ : V => false) ∅ := by simp [Marks]
  obtain ⟨m,_,run⟩ := h.exec (fuel := fuel) (by unfold fuel; omega) empty []
  have eq : decompose vs edges = bs := by
    dsimp only [decompose]
    unfold fuel build at run
    rw [run,List.append_nil]
    exact k.exec bd.2.1 empty
  refine ⟨_,⟨S,exits,p,q,h,?_,rfl⟩⟩
  rw [eq]
  exact k

theorem linear {c} (hv : ListsAll vs) (h : Execution vs es c) :
    c ≤ 11 * vs.length + 5 * es.length := by
  obtain ⟨S,exits,p,q,w,s,rfl⟩ := h.trace
  exact (budgets hv w s).2.2

omit [Fintype V] in
theorem correct {c} (hv : ListsAll vs) (h : Execution vs es c) :
    let r := componentNo vs es
    (∀ i j, Arc (build es) i j → r i ≤ r j) ∧
    (∀ i j, r i = r j ↔ Path (build es) i j ∧ Path (build es) j i) := by
  obtain ⟨S,exits,p,q,w,s,_⟩ := h.trace
  let R := ranks s (transpose es) (ready_first hv.2 w)
  exact ⟨R.step,R.same⟩

def ranking {E : V → V → Prop} (hv : ListsAll vs)
    (listed : ∀ i j, E i j ↔ (i,j) ∈ es) : Ranking E := by
  have good := correct hv (executes hv es).choose_spec
  have eq : E = Arc (build es) := by
    funext i j
    exact propext ((listed i j).trans (build_iff es i j).symm)
  exact { rank := componentNo vs es
          step := by rw [eq]; exact good.1
          same := by rw [eq]; exact good.2 }

end Datra.Topology.Exchange.DFS

namespace Datra.Topology.Exchange.DFS
universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

theorem rank_bound {vs : List V} (hv : ListsAll vs) (es : List (V × V)) (x : V) :
    componentNo vs es x ≤ vs.length := by
  obtain ⟨_,run⟩ := executes hv es
  obtain ⟨_,_,_,_,w,s,_⟩ := run.trace
  have bound := label_bound (decompose vs es) 0 x
  rw [zero_add] at bound
  exact bound.trans (s.blocks.trans (length_bound w.nodup hv))

end Datra.Topology.Exchange.DFS
