import DatraTopology.Kosaraju

/-! # Compiling the binary placement constraints to implications -/

namespace Datra.Topology.Exchange.Imp
open DFS
universe u v
variable {I : Type u} {J : Type v}
abbrev Pick (I : Type u) := I × Bool
abbrev Lit (I : Type u) := (I ⊕ Pick I) × Bool
abbrev Pairs (I : Type u) := List (Lit I × Lit I)
def neg (l : Lit I) : Lit I := (l.1,!l.2)
def choice (l : Pick I) : Lit I := (.inl l.1,l.2)
def flag (l : Pick I) : Lit I := (.inr l,true)
def Holds (b : I → Bool) (f : Pick I → Prop) : Lit I → Prop
  | (.inl i,s) => b i = s
  | (.inr l,true) => f l
  | (.inr l,false) => ¬ f l

theorem invol : Function.Involutive (neg (I := I)) := by rintro ⟨i,s⟩; simp [neg]

theorem flip (b : I → Bool) (f : Pick I → Prop) (x : Lit I) :
    Holds b f (neg x) ↔ ¬ Holds b f x := by
  rcases x with ⟨i|l,s⟩
  · cases s <;> cases e : b i <;> simp [Holds, neg, e]
  · cases s <;> simp [Holds,neg]

def Entails (v : Lit I → Prop) (es : Pairs I) :=
  ∀ e ∈ es, v e.1 → v e.2

def guards : Option (Pick I) → List (Pick I) → Pairs I
  | _, [] => []
  | prev, l::ls =>
    (choice l, flag l) :: (match prev with
      | none => []
      | some r => [(flag r,flag l),(flag r,neg (choice l))]) ++ guards (some l) ls

def Seen (f : Pick I → Prop) : Option (Pick I) → Prop
  | none => False
  | some l => f l

def Check (b : I → Bool) (f : Pick I → Prop) (p : Prop) : List (Pick I) → Prop
  | [] => True
  | l::ls => (b l.1 = l.2 → f l) ∧ (p → f l) ∧ (p → ¬ b l.1 = l.2) ∧ Check b f (f l) ls

theorem guards_spec (b : I → Bool) (f : Pick I → Prop) (prev : Option (Pick I))
    (ls : List (Pick I)) :
    Entails (Holds b f) (guards prev ls) ↔ Check b f (Seen f prev) ls := by
  induction ls generalizing prev with
  | nil => simp [guards,Entails,Check]
  | cons l ls ih =>
    have tail := ih (some l)
    unfold Entails at *
    cases prev <;>
      simp only [guards,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,
        false_implies, implies_true, and_true,tail,Check,Seen,flip]
    all_goals simp [Holds,choice,flag,and_assoc]

theorem check_congr {f g : Pick I → Prop} {b : I → Bool} {p : Prop} {ls : List (Pick I)}
    (h : Check b f p ls) (same : ∀ i ∈ ls, f i = g i) : Check b g p ls := by
  induction ls generalizing p with
  | nil => trivial
  | cons l ls ih =>
    rw [Check] at h ⊢
    rw [← same l List.mem_cons_self]
    exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2 fun i m => same i (List.mem_cons_of_mem _ m)⟩

theorem check_iff (b : I → Bool) (p : Prop) (ls : List (Pick I)) (nd : ls.Nodup) :
    (∃ f, Check b f p ls) ↔ Guard (fun l => b l.1 = l.2) p ls := by
  classical
  induction ls generalizing p with
  | nil => simp [Check,Guard]
  | cons l ls ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [Check,Guard]
    constructor
    · rintro ⟨f,a,b',c,d⟩
      exact ⟨f l,a,b',c,(ih _ nd).mp ⟨f,d⟩⟩
    · rintro ⟨z,a,b',c,d⟩
      obtain ⟨f,hf⟩ := (ih _ nd).mpr d
      refine ⟨Function.update f l z,?_⟩
      rw [Function.update_self]
      exact ⟨a,b',c,check_congr hf fun i hi =>
        (Function.update_of_ne (show i ≠ l from fun e => fresh (e ▸ hi)) _ _).symm⟩

theorem guards_size (prev : Option (Pick I)) (ls : List (Pick I)) :
    (guards prev ls).length ≤ 3*ls.length := by
  induction ls generalizing prev with
  | nil => simp [guards]
  | cons x xs ih =>
    have := ih (some x)
    cases prev <;> simp [guards] <;> omega

variable [LinearOrder J] {dest : I → Bool → J} {r : I → I → Prop}

def forbid (dest : I → Bool → J) (e : I × I) : Pairs I :=
  ([(false,false),(false,true),(true,false),(true,true)].filter
    (fun p => decide (¬ dest e.1 p.1 < dest e.2 p.2))).map
      fun p => (choice (e.1,p.1),neg (choice (e.2,p.2)))

theorem forbid_spec (b : I → Bool) (f : Pick I → Prop) (i k : I) :
    Entails (Holds b f) (forbid dest (i,k)) ↔
      ∀ x y, ¬ dest i x < dest k y → b i = x → b k ≠ y := by
  constructor
  · intro h x y bad e
    have m : (x,y) ∈ [(false,false),(false,true),(true,false),(true,true)] := by
      cases x <;> cases y <;> simp
    have inp := h _ (List.mem_map.mpr ⟨(x,y),
      List.mem_filter.mpr ⟨m,decide_eq_true bad⟩,rfl⟩) e
    exact (flip b f (choice (k,y))).mp inp
  · intro h e he
    obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp he
    exact fun eq => (flip b f (choice (k,y))).mpr
      (h x y (of_decide_eq_true (List.mem_filter.mp m).2) eq)

def constraints (B : Buckets dest) (js : List J) (es : List (I × I)) :=
  js.flatMap (fun j => guards none (B.atSlot j)) ++ es.flatMap (forbid dest)

theorem entails_flat {A : Type v} (v : Lit I → Prop) (xs : List A) (g : A → Pairs I) :
    Entails v (xs.flatMap g) ↔ ∀ x ∈ xs, Entails v (g x) := by
  constructor
  · exact fun h x m e n => h e (List.mem_flatMap.mpr ⟨x,m,n⟩)
  · intro h e m
    obtain ⟨x,m,n⟩ := List.mem_flatMap.mp m
    exact h x m e n

theorem constraints_spec (B : Buckets dest) {js : List J} {es : List (I × I)}
    (all : ∀ j, j ∈ js) (listed : ∀ i j, r i j ↔ (i,j) ∈ es) (b : I → Bool) :
    (∃ f, Entails (Holds b f) (constraints B js es)) ↔ Clauses r B b := by
  have split (v : Lit I → Prop) (l k : Pairs I) :
      Entails v (l++k) ↔ Entails v l ∧ Entails v k := List.forall_mem_append
  simp only [constraints,split,entails_flat]
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨fun j => (check_iff b _ _ (B.once j)).mp
      ⟨f,(guards_spec _ _ _ _).mp (g j (all j))⟩,?_⟩
    exact fun i k e => (forbid_spec _ f i k).mp (h (i,k) ((listed i k).mp e))
  · rintro ⟨g,h⟩
    choose f hf using fun j => (check_iff b _ _ (B.once j)).mpr (g j)
    let flags (l : Pick I) := f (dest l.1 l.2) l
    refine ⟨flags,fun j _ => (guards_spec _ _ _ _).mpr ?_,?_⟩
    · exact check_congr (hf j) fun l hl => by unfold flags; rw [(B.exactList _ _).mp hl]
    · rintro ⟨i,k⟩ m
      exact (forbid_spec _ _ _ _).mpr (h i k ((listed _ _).mpr m))

end Datra.Topology.Exchange.Imp

namespace Datra.Topology.Exchange.Imp
open DFS
universe u v
variable {I : Type u} {J : Type v}

def arcs (ps : Pairs I) : Pairs I := ps ++ ps.map (fun e => (neg e.2,neg e.1))

def Arrow (ps : Pairs I) (x y : Lit I) := (x,y) ∈ arcs ps

theorem dual (ps : Pairs I) (x y : Lit I) (h : Arrow ps x y) :
    Arrow ps (neg y) (neg x) := by
  rcases List.mem_append.mp h with m|m
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(x,y),m,rfl⟩)
  · obtain ⟨⟨i,j⟩,m,e⟩ := List.mem_map.mp m
    simp only [Prod.mk.injEq] at e
    rw [← e.1,← e.2,invol _,invol _]
    exact List.mem_append_left _ m

theorem sound (ps : Pairs I) {v : Lit I → Prop} (co : ∀ x, v (neg x) ↔ ¬ v x)
    (good : Entails v ps) : ∀ x y, Arrow ps x y → v x → v y := by
  intro x y edge
  rcases List.mem_append.mp edge with h|h
  · exact good (x,y) h
  · obtain ⟨⟨i,j⟩,m,e⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at e
    rw [← e.1,← e.2,co,co]
    exact mt (good (i,j) m)

def bits (r : Lit I → ℕ) (i : I) :=
  decide (r (choice (i,false)) < r (choice (i,true)))

def consistent (vs : List (Lit I)) (r : Lit I → ℕ) :=
  vs.all fun x => decide (r x ≠ r (neg x))

theorem extract {ps : Pairs I} (R : Ranking (Arrow ps))
    (ok : ∀ x, R.rank x ≠ R.rank (neg x)) :
    ∃ f, Entails (Holds (bits R.rank) f) ps := by
  let v (x : Lit I) := R.rank (neg x) < R.rank x
  have co (x) : v (neg x) ↔ ¬ v x := by
    unfold v
    rw [invol x]
    have := ok x
    omega
  let flags (l : Pick I) := v (flag l)
  have eq : Holds (bits R.rank) flags = v := by
    funext x
    apply propext
    rcases x with ⟨i|l,s⟩
    · cases s
      · change (bits R.rank i = false) ↔ v (neg (choice (i,true)))
        rw [co, Bool.eq_false_iff]
        exact not_congr (decide_eq_true_iff)
      · exact decide_eq_true_iff
    · cases s
      · exact (co (flag l)).symm
      · rfl
  refine ⟨flags,?_⟩
  rw [eq]
  intro e m h
  have a : Arrow ps e.1 e.2 := List.mem_append_left _ m
  exact lt_of_le_of_lt (R.step _ _ (dual ps _ _ a)) (lt_of_lt_of_le h (R.step _ _ a))

variable [DecidableEq I] [Fintype I]
def solve (vs : List (Lit I)) (ps : Pairs I) : Option (I → Bool) :=
  let blocks := decompose vs (arcs ps)
  let r := label blocks 0
  if consistent vs r then some (bits r) else none

theorem solve_spec {vs : List (Lit I)} (all : ListsAll vs) (ps : Pairs I) :
    match solve vs ps with
    | none => ¬ ∃ b f, Entails (Holds b f) ps
    | some b => ∃ f, Entails (Holds b f) ps := by
  let R : Ranking (Arrow ps) := ranking (es := arcs ps) all (fun _ _ => Iff.rfl)
  have iff : consistent vs R.rank = true ↔ ∀ x, R.rank x ≠ R.rank (neg x) := by
    simp [consistent, List.all_eq_true, all.2]
  unfold solve
  dsimp only
  by_cases ok : consistent vs (label (decompose vs (arcs ps)) 0) = true
  · rw [if_pos ok]
    exact extract R (iff.mp ok)
  · rw [if_neg ok]
    rintro ⟨b,f,h⟩
    apply ok
    exact iff.mpr ((satisfiable_iff R neg invol (dual ps)).mp
      ⟨Holds b f,flip b f,sound ps (flip _ _) h⟩)

variable [LinearOrder J] {dest : I → Bool → J} {r : I → I → Prop}

theorem seed_spec (B : Buckets dest) {js : List J} {es : List (I × I)}
    (all : ∀ j, j ∈ js) (listed : ∀ i j, r i j ↔ (i,j) ∈ es)
    {vs : List (Lit I)} (every : ListsAll vs) :
    match solve vs (constraints B js es) with
    | none => ¬ ∃ d, Valid r (fun i j => ∃ t, dest i t = j) d
    | some b => Clauses r B b := by
  have h := solve_spec every (constraints B js es)
  cases eq : solve vs (constraints B js es) with
  | none =>
    rw [eq] at h
    rw [← seed_iff B]
    exact fun ⟨b,hb⟩ => h ⟨b,(constraints_spec B all listed b).mpr hb⟩
  | some b =>
    rw [eq] at h
    exact (constraints_spec B all listed b).mp h

omit [DecidableEq I] in
theorem lit_count {vs : List (Lit I)} (every : ListsAll vs) :
    vs.length = 6 * Fintype.card I := by
  classical
  rw [every.length]
  simp [Lit, Pick]
  ring

omit [DecidableEq I] in
theorem arc_count [Fintype J] (B : Buckets dest) {js : List J} (all : ListsAll js)
    (es : List (I × I)) :
    (arcs (constraints B js es)).length ≤ 12*Fintype.card I + 8*es.length := by
  classical
  have ga : (js.flatMap (fun j => guards none (B.atSlot j))).length ≤ 3 * (2 * Fintype.card I) := by
    rw [List.length_flatMap, ← List.sum_toFinset _ all.1,
      show js.toFinset = Finset.univ from Finset.eq_univ_of_forall (fun j => by simp [all.2]),
      ← incidences B, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => guards_size _ _
  have fa : (es.flatMap (forbid dest)).length ≤ 4 * es.length := by
    have h := forbidden_length (dest := dest) es
    unfold forbiddenPairs at h
    simp only [List.length_flatMap,forbid,List.length_map] at h ⊢
    exact h
  simp only [arcs, constraints, List.length_append,List.length_map]
  omega

end Datra.Topology.Exchange.Imp
