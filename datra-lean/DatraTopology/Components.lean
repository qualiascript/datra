import DatraTopology.DepthFirst

/-!
# The transpose pass of Kosaraju's algorithm

Each new root supplies a block. Earlier blocks are closed under predecessors.
Ranks are written by a single traversal of these disjoint blocks.
-/

namespace Datra.Topology.Exchange.DFS
universe u
variable {V : Type u}

/-- Reverse searches are launched only at previously unmarked roots. -/
inductive Sweep (b : V → List V) :
    Set V → List V → List (List V) → ℕ → Prop where
  | nil (S) : Sweep b S [] [] 0
  | skip {S x xs bs t} (old : x ∈ S) (tail : Sweep b S xs bs t) :
      Sweep b S (x::xs) bs (t+1)
  | start {S x xs U cs bs p q} (fresh : x ∉ S)
      (tree : Walk b S [x] U cs p) (tail : Sweep b U xs bs q) :
      Sweep b S (x::xs) (cs::bs) (p+q+1)

variable {a b : V → List V} {S : Set V} {xs : List V} {bs : List (List V)} {t : ℕ}

theorem sweep_exists [Finite V] (b : V → List V) (S : Set V) (xs : List V) :
    ∃ bs t, Sweep b S xs bs t := by
  induction xs generalizing S with
  | nil => exact ⟨_,_,.nil S⟩
  | cons x xs ih =>
    by_cases old : x ∈ S
    · obtain ⟨bs,t,h⟩ := ih S
      exact ⟨_,_,.skip old h⟩
    · obtain ⟨U,cs,p,tree⟩ := walk_exists b S [x]
      obtain ⟨bs,q,tail⟩ := ih U
      exact ⟨_,_,.start old tree tail⟩

theorem Sweep.fresh (h : Sweep b S xs bs t) : ∀ x ∈ bs.flatten, x ∉ S := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | start _ tree _ ih =>
    intro x hx
    rw [List.flatten_cons] at hx
    rcases List.mem_append.mp hx with m|m
    · exact ((tree.added x).mp m).2
    · exact fun old => ih x m (tree.grows old)

theorem Sweep.nodup (h : Sweep b S xs bs t) : bs.flatten.Nodup := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | start _ tree tail ih =>
    rw [List.flatten_cons, List.nodup_append]
    refine ⟨tree.nodup,ih,?_⟩
    rintro x m _ n rfl
    exact tail.fresh x n ((tree.added _).mp m).1

theorem Sweep.cost (h : Sweep b S xs bs t) :
    t = xs.length + bs.length + (bs.flatten.map fun x => (b x).length + 1).sum := by
  induction h with
  | nil => simp
  | skip _ _ ih => simp only [List.length_cons]; omega
  | start _ tree tail ih =>
    have eq := tree.cost
    simp only [List.length_cons,List.length_nil] at eq
    simp only [List.length_cons,List.flatten_cons,List.map_append,List.sum_append]
    omega

theorem Sweep.blocks (h : Sweep b S xs bs t) : bs.length ≤ xs.length := by
  induction h with
  | nil => simp
  | skip _ _ ih => simp; omega
  | start _ _ _ ih => simpa using ih

def Back (a : V → List V) (S : Set V) :=
  ∀ ⦃x y⦄, Path a x y → y ∈ S → x ∈ S

/-- The invariant is stable under skipping any already removed prefix. -/
def Ready (a : V → List V) (S : Set V) (xs : List V) :=
  Back a S ∧ (∀ x, x ∉ S → x ∈ xs) ∧
    ∀ P, S ⊆ P → Back a P → ∀ x, First P xs x → ∀ y, y ∉ P → Path a y x → Path a x y

theorem ready_first {roots : List V} (all : ∀ x, x ∈ roots)
    (h : Walk a ∅ roots S xs t) : Ready a ∅ xs := by
  have every (x) : x ∈ xs := (h.added x).mpr ⟨h.cover _ (all _),by simp⟩
  refine ⟨fun _ _ _ hy => hy.elim, fun x _ => every x, ?_⟩
  intro P _ back x first y fresh p
  exact h.pivot P first (every y) p fun _ yz _ => ⟨by simp,fun m => fresh (back yz m)⟩

def Rev (a b : V → List V) := ∀ x y, Arc b x y ↔ Arc a y x

theorem reverse_path (rev : Rev a b) {x y} (p : Path b x y) : Path a y x :=
  p.swap.mono (fun i j h => (rev j i).mp h)

theorem reverse_closed (rev : Rev a b) {x U cs p} (back : Back a S)
    (tree : Walk b S [x] U cs p) : Back a U := by
  intro i j path
  induction path with
  | refl => exact id
  | @tail j k _ e ih =>
    intro hk
    apply ih
    by_cases old : k ∈ S
    · exact tree.grows (back (.single e) old)
    · exact tree.closed k hk old j ((rev k j).mpr e)

theorem component (rev : Rev a b) {x U cs p} (ok : Ready a S (x::xs))
    (fresh : x ∉ S) (tree : Walk b S [x] U cs p) :
    (∀ i ∈ cs, ∀ j ∈ cs, Path a i j) ∧ Ready a U xs := by
  have toRoot (y) (hy : y ∈ cs) : Path a y x := by
    obtain ⟨z,hz,p⟩ := tree.origin y hy
    rw [List.mem_singleton.mp hz] at p
    exact reverse_path rev p
  have root := tree.cover x List.mem_cons_self
  refine ⟨fun i hi j hj => (toRoot i hi).trans
    (ok.2.2 S Set.Subset.rfl ok.1 x (.here fresh) j ((tree.added j).mp hj).2 (toRoot j hj)),
    reverse_closed rev ok.1 tree, ?_, ?_⟩
  · intro y hy
    exact (List.mem_cons.mp (ok.2.1 y (fun h => hy (tree.grows h)))).resolve_left
      (fun e => hy (e.symm ▸ root))
  · intro P sub back y f
    exact ok.2.2 P (tree.grows.trans sub) back y (.next (sub root) f)

variable [DecidableEq V]

/-- Each list element accounts for one rank write. -/
def paint (k : ℕ) (cs : List V) (r : V → ℕ) : V → ℕ :=
  cs.foldr (fun x f => Function.update f x k) r

theorem paint_eq (k : ℕ) (cs : List V) (r : V → ℕ) (x : V) :
    paint k cs r x = if x ∈ cs then k else r x := by
  induction cs with
  | nil => simp [paint]
  | cons i cs ih =>
    change Function.update (paint k cs r) i k x = _
    by_cases e : x = i
    · subst x; simp
    · simp [e,ih]

def label : List (List V) → ℕ → V → ℕ
  | [], _ => fun _ => 0
  | cs::rest, k => paint k cs (label rest (k+1))

def Ordered (a : V → List V) (S : Set V) (k : ℕ) (r : V → ℕ) :=
  (∀ x, x ∉ S → k ≤ r x) ∧
  ∀ x, x ∉ S → ∀ y, y ∉ S →
    (Path a x y → r x ≤ r y) ∧ (r x = r y → Path a x y)

theorem Sweep.ordered (h : Sweep b S xs bs t) (rev : Rev a b) (ok : Ready a S xs)
    (k : ℕ) : Ordered a S k (label bs k) := by
  induction h generalizing k with
  | nil =>
    have no (x) (hx : x ∉ _) := ok.2.1 x hx
    exact ⟨fun x hx => (List.not_mem_nil (no x hx)).elim,
      fun x hx => (List.not_mem_nil (no x hx)).elim⟩
  | skip old tail ih =>
    refine ih ⟨ok.1,fun x hx => (List.mem_cons.mp (ok.2.1 x hx)).resolve_left
      (fun e => hx (e.symm ▸ old)),?_⟩ k
    intro P sub back x first
    exact ok.2.2 P sub back x (.next (sub old) first)
  | @start S x xs U cs bs p q fresh tree tail ih =>
    obtain ⟨conn,next⟩ := component rev ok fresh tree
    obtain ⟨bound,rest⟩ := ih next (k+1)
    have mem (i) (hi : i ∉ S) : i ∈ cs ↔ i ∈ U := by simp [tree.added, hi]
    constructor
    · intro i hi
      classical
      simp only [label, paint_eq, mem i hi]
      split
      · exact le_rfl
      · exact le_trans (Nat.le_succ _) (bound i ‹_›)
    · intro i hi j hj
      classical
      simp only [label, paint_eq, mem i hi, mem j hj]
      by_cases ui : i ∈ U <;> by_cases uj : j ∈ U <;> simp only [ui,uj,↓reduceIte]
      · exact ⟨fun _ => le_rfl, fun _ => conn i ((mem i hi).mpr ui) j ((mem j hj).mpr uj)⟩
      · have := bound j uj
        exact ⟨fun _ => by omega,fun e => by omega⟩
      · have := bound i ui
        exact ⟨fun path => (ui (next.1 path uj)).elim,fun e => by omega⟩
      · exact rest i ui j uj

def ranks (h : Sweep b ∅ xs bs t) (rev : Rev a b) (ok : Ready a ∅ xs) : Ranking (Arc a) :=
  let o := (h.ordered rev ok 0).2
  { rank := label bs 0
    step := fun i j e => (o i (by simp) j (by simp)).1 (.single e)
    same := fun i j => ⟨fun eq => ⟨(o i (by simp) j (by simp)).2 eq,
        (o j (by simp) i (by simp)).2 eq.symm⟩, fun p =>
          le_antisymm ((o i (by simp) j (by simp)).1 p.1) ((o j (by simp) i (by simp)).1 p.2)⟩ }

end Datra.Topology.Exchange.DFS

namespace Datra.Topology.Exchange.DFS
universe u
variable {V : Type u} [DecidableEq V]

/-- The second pass uses a fresh exit accumulator per root. -/
def groups (b : V → List V) (fuel : ℕ) : (V → Bool) → List V → List (List V)
  | _, [] => []
  | m, x::xs =>
    if m x then groups b fuel m xs else
      let (m',cs) := search b fuel m [x] []
      cs :: groups b fuel m' xs

theorem Sweep.exec {b : V → List V} {S : Set V} {xs : List V} {bs : List (List V)} {t : ℕ}
    (h : Sweep b S xs bs t) {fuel : ℕ} (enough : t ≤ fuel)
    {m : V → Bool} (hm : Marks m S) : groups b fuel m xs = bs := by
  induction h generalizing m with
  | nil => rfl
  | skip old tail ih =>
    rw [groups, if_pos ((hm _).mpr old)]
    exact ih (by omega) hm
  | start fresh tree tail ih =>
    obtain ⟨m',h',e⟩ := tree.exec (fuel := fuel) (by omega) hm []
    rw [List.append_nil] at e
    rw [groups, if_neg (fun h => fresh ((hm _).mp h)),e]
    exact congrArg (List.cons _) (ih (by omega) h')

end Datra.Topology.Exchange.DFS

namespace Datra.Topology.Exchange.DFS
universe u
variable {V : Type u} [DecidableEq V]

/-- Ranks need at most one indexed cell per vertex. -/
theorem label_bound (bs : List (List V)) (k : ℕ) (x : V) :
    label bs k x ≤ k + bs.length := by
  induction bs generalizing k with
  | nil => simp [label]
  | cons cs bs ih =>
    rw [label,paint_eq,List.length_cons]
    have := ih (k+1)
    split <;> omega

end Datra.Topology.Exchange.DFS
