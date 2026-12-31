import DatraTopology.BinaryFilling

/-!
# Costed depth first search

A call scans a list of roots. Its output lists newly marked vertices in
decreasing exit order. The append in the trace specifies an output order,
realized by cons onto an accumulator in the program below. A tick examines
a root or emits a vertex on return. Marks are indexed RAM cells.
-/

namespace Datra.Topology.Exchange.DFS
universe u
variable {V : Type u}

abbrev Arc (a : V → List V) (x y : V) := y ∈ a x
abbrev Path (a : V → List V) := Relation.ReflTransGen (Arc a)

inductive Walk (a : V → List V) :
    Set V → List V → Set V → List V → ℕ → Prop where
  | nil (S) : Walk a S [] S [] 0
  | skip {S x xs T ys t} (old : x ∈ S) (tail : Walk a S xs T ys t) :
      Walk a S (x::xs) T ys (t+1)
  | visit {S x xs U cs p T ts q} (fresh : x ∉ S)
      (child : Walk a (insert x S) (a x) U cs p) (tail : Walk a U xs T ts q) :
      Walk a S (x::xs) T (ts ++ x::cs) (p+q+2)

variable {a : V → List V} {S T : Set V} {xs ys : List V} {t : ℕ}

theorem Walk.grows (h : Walk a S xs T ys t) : S ⊆ T := by
  induction h with
  | nil => exact Set.Subset.rfl
  | skip _ _ ih => exact ih
  | visit _ _ _ left right => exact (Set.subset_insert _ _).trans (left.trans right)

theorem Walk.cover (h : Walk a S xs T ys t) : ∀ x ∈ xs, x ∈ T := by
  induction h with
  | nil => simp
  | skip old tail ih => exact List.forall_mem_cons.mpr ⟨tail.grows old, ih⟩
  | visit _ child tail _ ih =>
    exact List.forall_mem_cons.mpr ⟨tail.grows (child.grows (Set.mem_insert _ _)),ih⟩

theorem Walk.added (h : Walk a S xs T ys t) (z : V) :
    z ∈ ys ↔ z ∈ T ∧ z ∉ S := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | @visit S x xs U cs p T ts q fresh child tail left right =>
    have gx := child.grows (Set.mem_insert x S)
    have sub : S ⊆ U := (Set.subset_insert x S).trans child.grows
    rw [List.mem_append,List.mem_cons,left,right,Set.mem_insert_iff]
    by_cases e : z = x
    · subst z; simp [fresh, tail.grows gx]
    · have := @sub z
      have step : z ∈ U → z ∈ T := fun m => tail.grows m
      grind

theorem Walk.nodup (h : Walk a S xs T ys t) : ys.Nodup := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | @visit S x xs U cs p T ts q fresh child tail left right =>
    refine List.nodup_append.mpr ⟨right, List.nodup_cons.mpr ⟨?_,left⟩,?_⟩
    · exact fun m => ((child.added _).mp m).2 (Set.mem_insert _ _)
    · intro y hy z hz eq
      subst z
      apply ((tail.added _).mp hy).2
      rcases List.mem_cons.mp hz with rfl|hz
      · exact child.grows (Set.mem_insert _ _)
      · exact ((child.added _).mp hz).1

/-- Newly marked vertices have had all their outgoing edges examined. -/
theorem Walk.closed (h : Walk a S xs T ys t) :
    ∀ x ∈ T, x ∉ S → ∀ y, Arc a x y → y ∈ T := by
  induction h with
  | nil => exact fun _ hx no => (no hx).elim
  | skip _ _ ih => exact ih
  | @visit S x xs U cs p T ts q fresh child tail left right =>
    intro z hz no y e
    by_cases m : z ∈ U
    · apply tail.grows
      by_cases eq : z = x
      · subst z; exact child.cover y e
      · exact left z m (by simp [eq,no]) y e
    · exact right z hz m y e

theorem Walk.origin (h : Walk a S xs T ys t) :
    ∀ z ∈ ys, ∃ x ∈ xs, Path a x z := by
  induction h with
  | nil => simp
  | skip _ _ ih =>
    intro z hz
    obtain ⟨x,hx,p⟩ := ih z hz
    exact ⟨x,List.mem_cons_of_mem _ hx,p⟩
  | @visit S x xs U cs p T ts q fresh child tail left right =>
    intro z hz
    rcases List.mem_append.mp hz with ht|hc
    · obtain ⟨y,hy,path⟩ := right z ht
      exact ⟨y,List.mem_cons_of_mem _ hy,path⟩
    · refine ⟨x,List.mem_cons_self,?_⟩
      rcases List.mem_cons.mp hc with rfl|hc
      · exact .refl
      · obtain ⟨y,hy,path⟩ := left z hc
        exact .head hy path

theorem walk_exists [Finite V] (a : V → List V) (S : Set V) (xs : List V) :
    ∃ T ys t, Walk a S xs T ys t := by
  cases xs with
  | nil => exact ⟨_,_,_,.nil _⟩
  | cons x xs =>
    by_cases old : x ∈ S
    · obtain ⟨T,ys,t,h⟩ := walk_exists a S xs
      exact ⟨_,_,_,.skip old h⟩
    · have lt : (insert x S : Set V)ᶜ.ncard < Sᶜ.ncard :=
        Set.ncard_lt_ncard ⟨Set.compl_subset_compl.mpr (Set.subset_insert _ _),
          fun sub => sub (show x ∈ Sᶜ from old) (Set.mem_insert _ _)⟩
      obtain ⟨U,cs,p,h⟩ := walk_exists a (insert x S) (a x)
      have dec := lt_of_le_of_lt (Set.ncard_le_ncard (Set.compl_subset_compl.mpr h.grows)) lt
      obtain ⟨T,ts,q,k⟩ := walk_exists a U xs
      exact ⟨_,_,_,.visit old h k⟩
termination_by (Sᶜ.ncard, xs.length)
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem Walk.cost (h : Walk a S xs T ys t) :
    t = xs.length + (ys.map fun x => (a x).length + 1).sum := by
  induction h with
  | nil => simp
  | skip _ _ ih => simp only [List.length_cons]; omega
  | visit _ _ _ left right =>
    simp only [List.length_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

/-- First root of the list not already marked by a later pass. -/
inductive First (P : Set V) : List V → V → Prop where
  | here {x xs} (fresh : x ∉ P) : First P (x::xs) x
  | next {x y xs} (old : x ∈ P) (h : First P xs y) : First P (x::xs) y

theorem First.mem {P : Set V} {x : V} (h : First P xs x) : x ∈ xs ∧ x ∉ P := by
  induction h with
  | here fresh => exact ⟨List.mem_cons_self,fresh⟩
  | next _ _ ih => exact ⟨List.mem_cons_of_mem _ ih.1,ih.2⟩

theorem First.append {P : Set V} {x : V} (h : First P (xs ++ ys) x) :
    First P xs x ∨ ((∀ z ∈ xs, z ∈ P) ∧ First P ys x) := by
  induction xs with
  | nil => exact .inr ⟨by simp,h⟩
  | cons z zs ih =>
    rw [List.cons_append] at h
    cases h with
    | here fresh => exact .inl (.here fresh)
    | next old rest =>
      rcases ih rest with left | ⟨seen,right⟩
      · exact .inl (.next old left)
      · exact .inr ⟨List.forall_mem_cons.mpr ⟨old,seen⟩,right⟩

/-- Along a path avoiding the incoming marks, the search cannot leave
its final marks after entering them. -/
theorem Walk.stays (h : Walk a S xs T ys t) {y x : V} (p : Path a y x)
    (avoid : ∀ z, Path a y z → Path a z x → z ∉ S) (hy : y ∈ T) : x ∈ T := by
  induction p with
  | refl => exact hy
  | tail q e ih =>
    exact h.closed _ (ih (fun z r s => avoid z r (.tail s e))) (avoid _ q (.single e)) _ e

/-- Exit-order lemma. Any path ending at the first remaining exit
and avoiding both sets of marks can be followed back to its start. -/
theorem Walk.pivot (h : Walk a S xs T ys t) (P : Set V) {x y : V}
    (first : First P ys x) (hy : y ∈ ys) (p : Path a y x)
    (avoid : ∀ z, Path a y z → Path a z x → z ∉ S ∧ z ∉ P) : Path a x y := by
  induction h with
  | nil => cases first
  | skip _ _ ih => exact ih first hy avoid
  | @visit S i is U cs m T ts n fresh child tail left right =>
    rcases first.append with ft|⟨seen,fc⟩
    · have safe (z) (yz : Path a y z) (zx : Path a z x) : z ∉ U ∧ z ∉ P := by
        refine ⟨fun hz => ?_, (avoid z yz zx).2⟩
        have no : x ∉ U := ((tail.added _).mp ft.mem.1).2
        have tree := Walk.visit fresh child (Walk.nil U)
        exact no (tree.stays zx (fun w zw wx => (avoid w (yz.trans zw) wx).1) hz)
      exact right ft ((tail.added _).mpr
        ⟨((Walk.visit fresh child tail).added y |>.mp hy).1,(safe y .refl p).1⟩) safe
    · have hc : y ∈ i::cs := (List.mem_append.mp hy).resolve_left
        (fun ht => (avoid y .refl p).2 (seen y ht))
      cases fc with
      | here =>
        rcases List.mem_cons.mp hc with rfl|m
        · exact .refl
        · obtain ⟨z,hz,q⟩ := child.origin y m
          exact .head hz q
      | next old f =>
        have safe (z) (yz : Path a y z) (zx : Path a z x) : z ∉ insert i S ∧ z ∉ P := by
          obtain ⟨ns,np⟩ := avoid z yz zx
          exact ⟨by simp [show z ≠ i from fun e => np (e.symm ▸ old),ns],np⟩
        exact left f ((List.mem_cons.mp hc).resolve_left
          (fun e => (avoid y .refl p).2 (e.symm ▸ old))) safe

end Datra.Topology.Exchange.DFS

namespace Datra.Topology.Exchange.DFS
universe u
variable {V : Type u} [DecidableEq V]

def Marks (m : V → Bool) (S : Set V) := ∀ x, m x = true ↔ x ∈ S

/-- Indexed boolean marks, a stack of pending calls, and an exit accumulator.
Fuel limits recursion depth. No timeout occurs at the bound below. -/
def search (a : V → List V) : ℕ → (V → Bool) → List V → List V → (V → Bool) × List V
  | 0, m, _, acc => (m, acc)
  | _+1, m, [], acc => (m, acc)
  | n+1, m, x::xs, acc =>
    if m x then search a n m xs acc else
      let (m', cs) := search a n (Function.update m x true) (a x) acc
      search a n m' xs (x::cs)

variable {a : V → List V} {S T : Set V} {xs ys : List V} {t : ℕ}

theorem Walk.exec (h : Walk a S xs T ys t) {fuel : ℕ} (enough : t ≤ fuel)
    {m : V → Bool} (hm : Marks m S) (acc : List V) :
    ∃ m', Marks m' T ∧ search a fuel m xs acc = (m', ys ++ acc) := by
  induction h generalizing fuel m acc with
  | nil => exact ⟨m,hm,by cases fuel <;> rfl⟩
  | @skip S x xs T ys t old tail ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      rw [search, if_pos ((hm x).mpr old)]
      exact ih (by omega) hm acc
  | @visit S x xs U cs p T ts q fresh child tail left right =>
    cases fuel with
    | zero => omega
    | succ n =>
      have up : Marks (Function.update m x true) (insert x S) := by
        intro y
        by_cases eq : y = x
        · subst y; simp
        · simp [eq, hm y]
      obtain ⟨f,hf,ef⟩ := left (fuel := n) (by omega) up acc
      obtain ⟨g,hg,eg⟩ := right (fuel := n) (by omega) hf (x :: (cs ++ acc))
      refine ⟨g,hg,?_⟩
      rw [search, if_neg (fun e => fresh ((hm x).mp e)), ef]
      simpa only [List.append_assoc,List.cons_append] using eg

end Datra.Topology.Exchange.DFS
