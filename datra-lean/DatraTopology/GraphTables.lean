import DatraTopology.Kosaraju

/-! # Indexed buckets and repeated keys

To detect repeated keys, store one representative for each key, then flag
any entry different from its representative. Scratch cells for other keys
are never read, so successive buckets can reuse a single table.
-/

namespace Datra.Topology.Exchange.DFS
universe u v
variable {I : Type u} {J : Type v} [DecidableEq J]

def scatter (f : I → J) (xs : List I) : J → List I :=
  (xs.foldr (fun x (t : Rows J I) => t.push (f x) x) ⟨fun _ => [],0⟩).get

theorem scatter_cons (f : I → J) (x : I) (xs : List I) :
    scatter f (x::xs) = Function.update (scatter f xs) (f x) (x::scatter f xs (f x)) := rfl

theorem scatter_eq (f : I → J) (xs : List I) (j : J) :
    scatter f xs j = xs.filter (fun x => decide (f x = j)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : f x = j
    · subst j; simp [scatter_cons,ih]
    · simp [scatter_cons,eq,Ne.symm eq,ih]

theorem scatter_mem (f : I → J) (xs : List I) (j : J) (i : I) :
    i ∈ scatter f xs j ↔ i ∈ xs ∧ f i = j := by simp [scatter_eq]

theorem scatter_size [Fintype J] (f : I → J) (xs : List I) :
    ∑ j, (scatter f xs j).length = xs.length := by
  induction xs with
  | nil => simp [scatter]
  | cons x xs ih =>
    have add (j) : (scatter f (x::xs) j).length =
        (scatter f xs j).length + if j = f x then 1 else 0 := by
      by_cases eq : j = f x <;> simp [scatter_cons,eq]
    simp_rw [add]
    rw [Finset.sum_add_distrib,ih]
    simp

def storeKey (f : I → J) (xs : List I) (init : J → Option I := fun _ => none) :=
  xs.foldr (fun i t => Function.update t (f i) (some i)) init

theorem representative (f : I → J) (xs : List I) (init : J → Option I)
    (i : I) (hi : i ∈ xs) :
    ∃ y ∈ xs, f y = f i ∧ storeKey f xs init (f i) = some y := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases eq : f i = f x
    · exact ⟨x,List.mem_cons_self,eq.symm,by simp [storeKey,eq]⟩
    · obtain ⟨y,m,e,r⟩ := ih ((List.mem_cons.mp hi).resolve_left
        (fun h => eq (congrArg f h)))
      exact ⟨y,List.mem_cons_of_mem _ m,e,by simpa [storeKey,eq] using r⟩

theorem stored (f : I → J) (xs : List I) (j : J) (i : I) :
    storeKey f xs (fun _ => none) j = some i → i ∈ xs ∧ f i = j := by
  induction xs with
  | nil => simp [storeKey]
  | cons x xs ih =>
    by_cases eq : j = f x
    · subst j; simp [storeKey]; grind
    · intro h
      obtain ⟨m,e⟩ := ih (by simpa [storeKey,eq] using h)
      exact ⟨List.mem_cons_of_mem _ m,e⟩

variable [DecidableEq I]

def duplicates (f : I → J) (xs : List I) (init : J → Option I := fun _ => none) :=
  let rep := storeKey f xs init
  (xs.filter (fun i => decide (rep (f i) ≠ some i))).map f

theorem duplicates_iff (f : I → J) (xs : List I) (init : J → Option I) (j : J) :
    j ∈ duplicates f xs init ↔ ∃ x ∈ xs, ∃ y ∈ xs, f x = j ∧ f y = j ∧ x ≠ y := by
  simp only [duplicates, List.mem_map, List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨m,ne⟩,rfl⟩
    obtain ⟨y,n,e,r⟩ := representative f xs init x m
    exact ⟨x,m,y,n,rfl,e,fun eq => ne (eq.symm ▸ r)⟩
  · rintro ⟨x,m,y,n,rfl,e,ne⟩
    by_cases eq : storeKey f xs init (f x) = some x
    · exact ⟨y,⟨n,by rw [e,eq]; simp [ne]⟩,e⟩
    · exact ⟨x,⟨m,eq⟩,rfl⟩

def collisions (f : I → ℕ) (a : I → J) (xs : List I) (js : List J) :=
  let table := scatter a xs
  js.flatMap fun j => duplicates f (table j)

theorem collisions_iff (f : I → ℕ) (a : I → J) {xs : List I} {js : List J}
    (all : ListsAll xs) (slots : ListsAll js) (k : ℕ) :
    k ∈ collisions f a xs js ↔ ∃ i j, f i = k ∧ f j = k ∧ i ≠ j ∧ a i = a j := by
  simp only [collisions,List.mem_flatMap,duplicates_iff,scatter_mem]
  constructor
  · rintro ⟨s,_,i,⟨_,e⟩,j,⟨_,g⟩,p,q,ne⟩
    exact ⟨i,j,p,q,ne,e.trans g.symm⟩
  · rintro ⟨i,j,p,q,ne,e⟩
    exact ⟨a j,slots.2 _,i,⟨all.2 _,e⟩,j,⟨all.2 _,rfl⟩,p,q,ne⟩

theorem collisions_size [Fintype J] (f : I → ℕ) (a : I → J) (xs : List I)
    {js : List J} (slots : ListsAll js) :
    (collisions f a xs js).length ≤ xs.length := by
  dsimp only [collisions]
  rw [List.length_flatMap, ← List.sum_toFinset _ slots.1,
    show js.toFinset = Finset.univ from Finset.eq_univ_of_forall (fun j => by simp [slots.2])]
  refine le_trans ?_ (scatter_size a xs).le
  apply Finset.sum_le_sum
  intro i _
  simp only [duplicates,List.length_map]
  exact List.length_filter_le _ _

end Datra.Topology.Exchange.DFS
