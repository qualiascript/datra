import DatraTopology.GraphTables

/-! # The forcing graph and the test on its sink components -/

namespace Datra.Topology.Exchange.Move
open DFS
universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [LinearOrder J]
    {r : I → I → Prop} {M : I → J → Prop} {d a : I → J}
    {xs : List I} {js : List J} {es : List (I × I)}

def displace (xs : List I) (d a : I → J) :=
  let owner := storeKey d xs
  xs.filterMap fun i => (owner (a i)).bind fun j => if i = j then none else some (i,j)

theorem displace_iff (all : ListsAll xs) (inj : Function.Injective d) (a : I → J) (i j : I) :
    (i,j) ∈ displace xs d a ↔ i ≠ j ∧ a i = d j := by
  simp only [displace,List.mem_filterMap]
  constructor
  · rintro ⟨x,_,h⟩
    cases eq : storeKey d xs (fun _ => none) (a x) with
    | none => simp [eq] at h
    | some y =>
      have dest := (stored d xs (a x) y eq).2
      by_cases ne : x = y
      · subst y; simp [eq] at h
      · simp [eq,ne] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨ne,dest.symm⟩
  · rintro ⟨ne,e⟩
    obtain ⟨y,_,ey,hy⟩ := representative d xs (fun _ => none) j (all.2 j)
    obtain rfl := inj ey
    exact ⟨i,all.2 _,by simp [e,hy,ne]⟩

def arrows (xs : List I) (es : List (I × I)) (d a : I → J) :=
  displace xs d a ++ es.filter (fun e => decide (¬ a e.1 < d e.2)) ++
    (es.filter (fun e => decide (¬ d e.1 < a e.2))).map Prod.swap

theorem arrows_size (xs : List I) (es : List (I × I)) (d a : I → J) :
    (arrows xs es d a).length ≤ xs.length + 2 * es.length := by
  have h : (displace xs d a).length ≤ xs.length := List.length_filterMap_le _ _
  have := List.length_filter_le (fun e : I × I => decide (¬ a e.1 < d e.2)) es
  have := List.length_filter_le (fun e : I × I => decide (¬ d e.1 < a e.2)) es
  simp only [arrows,List.length_append,List.length_map]
  omega

theorem arrows_iff (all : ListsAll xs) (listed : ∀ i j, r i j ↔ (i,j) ∈ es)
    (inj : Function.Injective d) (a : I → J) (i j : I) :
    Forces r d a i j ↔ (i,j) ∈ arrows xs es d a := by
  have rev (l : List (I × I)) : (i,j) ∈ l.map Prod.swap ↔ (j,i) ∈ l := by
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,m,e⟩ := List.mem_map.mp h
      simp only [Prod.swap_prod_mk,Prod.mk.injEq] at e
      exact e.1 ▸ e.2 ▸ m
    · exact fun m => List.mem_map.mpr ⟨_,m,rfl⟩
  simp only [Forces,PairOK,arrows,List.mem_append,displace_iff all inj,rev,
    List.mem_filter,decide_eq_true_eq,← listed]
  tauto

/-- The four reasons for marking a component: an outgoing arc, a pinned
atom, an internal order violation, or two proposals for the same slot. -/
def flags (f : I → ℕ) (xs : List I) (js : List J) (es graph : List (I × I)) (d a : I → J) :=
  ((graph.filter fun e => decide (f e.1 ≠ f e.2)).map fun e => f e.1) ++
  ((xs.filter fun i => decide (a i = d i)).map f) ++
  ((es.filter fun e => decide (f e.1 = f e.2 ∧ ¬ a e.1 < a e.2)).map fun e => f e.1) ++
  collisions f a xs js

def fiber (f : I → ℕ) (k : ℕ) : Set I := {i | f i = k}

theorem unmarked (f : I → ℕ) (all : ListsAll xs) (slots : ListsAll js)
    (listed : ∀ i j, r i j ↔ (i,j) ∈ es) {graph : List (I × I)}
    (edges : ∀ i j, Forces r d a i j ↔ (i,j) ∈ graph) (k : ℕ) :
    k ∉ flags f xs js es graph d a ↔
    ClosedUnder (Forces r d a) (fiber f k) ∧ Free r d a (fiber f k) := by
  simp only [flags,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,
    collisions_iff f a all slots,not_or]
  constructor
  · rintro ⟨⟨⟨out,pin⟩,order⟩,col⟩
    have lt (i j) (p : f i = k) (q : f j = k) (e : r i j) : a i < a j := by
      by_contra bad
      exact order ⟨(i,j),⟨(listed i j).mp e,p.trans q.symm,bad⟩,p⟩
    refine ⟨fun i hi j e => ?_, fun i hi eq => pin ⟨i,⟨all.2 i,eq⟩,hi⟩, ?_⟩
    · change f i = k at hi
      change f j = k
      by_contra ne
      exact out ⟨(i,j),⟨(edges i j).mp e,fun eq => ne (eq.symm.trans hi)⟩,hi⟩
    · exact fun i hi j hj => ⟨fun ne eq => col ⟨i,j,hi,hj,ne,eq⟩,lt i j hi hj,lt j i hj hi⟩
  · rintro ⟨cl,pin,pairs⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rintro ⟨⟨i,j⟩,⟨e,ne⟩,hi⟩
      exact ne (hi.trans (show f j = k from cl i hi j ((edges i j).mpr e)).symm)
    · rintro ⟨i,⟨_,eq⟩,hi⟩
      exact pin i hi eq
    · rintro ⟨⟨i,j⟩,⟨e,eq,bad⟩,hi⟩
      exact bad ((pairs i hi j (eq.symm.trans hi)).2.1 ((listed i j).mpr e))
    · rintro ⟨i,j,hi,hj,ne,eq⟩
      exact (pairs i hi j hj).1 ne eq

omit [DecidableEq I] in
theorem fiber_iff {E : I → I → Prop} (R : Ranking E) :
    (∀ T, Sink E T → ¬ Free r d a T) ↔
    ∀ x, ¬ (ClosedUnder E (fiber R.rank (R.rank x)) ∧ Free r d a (fiber R.rank (R.rank x))) := by
  constructor
  · rintro h x ⟨cl,free⟩
    exact h (fiber R.rank (R.rank x)) ⟨⟨x,rfl⟩,cl,fun i hi j hj =>
      ((R.same i j).mp (Eq.trans hi (Eq.symm hj))).1⟩ free
  · intro h T sink free
    obtain ⟨x,hx⟩ := sink.1
    have eq : T = fiber R.rank (R.rank x) := by
      ext i
      constructor
      · exact fun hi => (R.same i x).mpr ⟨sink.2.2 i hi x hx,sink.2.2 x hx i hi⟩
      · intro hi
        have path := ((R.same i x).mp hi).2
        clear hi
        induction path with
        | refl => exact hx
        | tail _ e ih => exact sink.2.1 _ ih _ e
    exact h x (eq ▸ (show ClosedUnder E T ∧ Free r d a T from ⟨sink.2.1,free⟩))

def unique (xs : List I) (js : List J) (es : List (I × I)) (d a : I → J) : Bool :=
  let graph := arrows xs es d a
  let blocks := decompose xs graph
  let f := label blocks 0
  let bad := storeKey id (flags f xs js es graph d a)
  xs.all fun i => (bad (f i)).isSome

theorem unique_iff [Fintype I] (all : ListsAll xs) (slots : ListsAll js)
    (listed : ∀ i j, r i j ↔ (i,j) ∈ es) (hd : Valid r M d) (ha : ∀ i, M i (a i))
    (cover : ∀ i x, M i x → x = d i ∨ x = a i) :
    unique xs js es d a = true ↔ ∃! g, Valid r M g := by
  have edges := arrows_iff all listed (valid_iff.mp hd).2.1 a
  let R := ranking all edges
  have mark (l : List ℕ) (k : ℕ) : (storeKey id l (fun _ => none) k).isSome = true ↔ k ∈ l := by
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨i,h⟩
      obtain ⟨m,e⟩ := stored id l k i h
      exact (show i = k from e) ▸ m
    · intro h
      obtain ⟨y,_,_,e⟩ := representative id l (fun _ => none) k h
      exact ⟨y,e⟩
  rw [binary_unique_iff hd ha cover,fiber_iff R]
  simp only [unique,List.all_eq_true,mark,all.2,true_implies]
  exact forall_congr' fun i => not_not.symm.trans (not_iff_not.mpr
    (unmarked R.rank all slots listed edges (R.rank i)))

end Datra.Topology.Exchange.Move

namespace Datra.Topology.Exchange.Move
open DFS
universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [LinearOrder J] [Fintype J]

theorem flags_size (f : I → ℕ) (xs : List I) {js : List J} (slots : ListsAll js)
    (es graph : List (I × I)) (d a : I → J) :
    (flags f xs js es graph d a).length ≤ graph.length + 2 * xs.length + es.length := by
  have := collisions_size f a xs slots
  have := List.length_filter_le (fun e : I × I => decide (f e.1 ≠ f e.2)) graph
  have := List.length_filter_le (fun i => decide (a i = d i)) xs
  have := List.length_filter_le (fun e : I × I => decide (f e.1 = f e.2 ∧ ¬ a e.1 < a e.2)) es
  simp only [flags,List.length_append,List.length_map]
  omega

end Datra.Topology.Exchange.Move
