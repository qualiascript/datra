import DatraTopology.ZoneFilling

/-!
# Simultaneous changes of destination

The prerequisite graph need not decompose into independent blocks.
Fix a legal placement d and propose one candidate a per occurrence.
A move may force another move, or two moves may be incompatible.
-/

namespace Datra.Topology.Exchange

universe u v
variable {I : Type u} {J : Type v}

def ClosedUnder (E : I → I → Prop) (S : Set I) :=
  ∀ i ∈ S, ∀ j, E i j → j ∈ S

def Sink (E : I → I → Prop) (S : Set I) :=
  S.Nonempty ∧ ClosedUnder E S ∧
    ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen E i j

theorem sink_subset [Finite I] {E : I → I → Prop} {S : Set I}
    (ne : S.Nonempty) (cl : ClosedUnder E S) :
    ∃ T ⊆ S, Sink E T := by
  let family : Set (Set I) := {T | T ⊆ S ∧ T.Nonempty ∧ ClosedUnder E T}
  obtain ⟨T, ⟨sub, nt, ct⟩, minimal⟩ :=
    (Set.toFinite family).exists_minimal ⟨S, Set.Subset.rfl, ne, cl⟩
  refine ⟨T, sub, nt, ct, ?_⟩
  intro i hi j hj
  let R : Set I := {k | Relation.ReflTransGen E i k}
  have sr : R ⊆ T := by
    intro k path
    change Relation.ReflTransGen E i k at path
    induction path with
    | refl => exact hi
    | tail _ edge ih => exact ct _ ih _ edge
  have member : R ∈ family :=
    ⟨sr.trans sub, ⟨i, .refl⟩, fun _ h _ e => Relation.ReflTransGen.tail h e⟩
  exact (show T ⊆ R from minimal member sr) hj

variable [LinearOrder J] {r : I → I → Prop} {M : I → J → Prop} {d a : I → J}

def PairOK (r : I → I → Prop) (i : I) (x : J) (j : I) (y : J) :=
  (i ≠ j → x ≠ y) ∧ (r i j → x < y) ∧ (r j i → y < x)

theorem PairOK.swap {i j : I} {x y : J} (h : PairOK r i x j y) : PairOK r j y i x :=
  ⟨fun ne => (h.1 ne.symm).symm, h.2.2, h.2.1⟩

def Valid (r : I → I → Prop) (M : I → J → Prop) (d : I → J) :=
  (∀ i, M i (d i)) ∧ ∀ i j, PairOK r i (d i) j (d j)

theorem valid_iff : Valid r M d ↔
    (∀ i, M i (d i)) ∧ Function.Injective d ∧ ∀ i j, r i j → d i < d j := by
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, fun i j => (h i j).2.1⟩, ?_⟩
  · exact fun i j eq => by_contra fun ne => (h i j).1 ne eq
  · exact fun ⟨inj, lt⟩ i j => ⟨fun ne => inj.ne ne, lt i j, lt j i⟩

def Forces (r : I → I → Prop) (d a : I → J) (i j : I) :=
  ¬ PairOK r i (a i) j (d j)

def Free (r : I → I → Prop) (d a : I → J) (S : Set I) :=
  (∀ i ∈ S, a i ≠ d i) ∧ ∀ i ∈ S, ∀ j ∈ S, PairOK r i (a i) j (a j)

open scoped Classical in
noncomputable def changeOn (d a : I → J) (S : Set I) (i : I) :=
  if i ∈ S then a i else d i

theorem change_iff (hd : Valid r M d) (ha : ∀ i, M i (a i)) (S : Set I) :
    Valid r M (changeOn d a S) ∧ (∀ i ∈ S, changeOn d a S i ≠ d i) ↔
      ClosedUnder (Forces r d a) S ∧ Free r d a S := by
  classical
  constructor
  · rintro ⟨⟨_, pairs⟩, diff⟩
    refine ⟨?_, fun i hi => by simpa [changeOn, hi] using diff i hi, ?_⟩
    · intro i hi j e
      by_contra hj
      exact e (by simpa [changeOn, hi, hj] using pairs i j)
    · intro i hi j hj
      simpa [changeOn, hi, hj] using pairs i j
  · rintro ⟨cl, diff, pairs⟩
    have cross (i j : I) (hi : i ∈ S) (hj : j ∉ S) : PairOK r i (a i) j (d j) :=
      by_contra fun e => hj (cl i hi j e)
    refine ⟨⟨?_, ?_⟩, fun i hi => by simpa [changeOn, hi] using diff i hi⟩
    · intro i
      unfold changeOn
      split
      · exact ha i
      · exact hd.1 i
    · intro i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [changeOn, hi, hj, ↓reduceIte]
      · exact pairs i hi j hj
      · exact cross i j hi hj
      · exact (cross j i hj hi).swap
      · exact hd.2 i j

theorem differences {g : I → J} (hd : Valid r M d) (ha : ∀ i, M i (a i))
    (hg : Valid r M g) (cols : ∀ i, g i = d i ∨ g i = a i) :
    ClosedUnder (Forces r d a) {i | g i ≠ d i} ∧ Free r d a {i | g i ≠ d i} := by
  classical
  let S : Set I := {i | g i ≠ d i}
  have eq : changeOn d a S = g := by
    funext i
    by_cases h : g i = d i
    · simp [changeOn, S, h]
    · simpa [changeOn, S, h] using ((cols i).resolve_left h).symm
  exact (change_iff hd ha S).mp (by rw [eq]; exact ⟨hg, fun _ h => h⟩)

/-- Exact test for an individual forced destination. One search suffices for a
specified atom. The global uniqueness test below avoids repeating it. -/
theorem forced_at_iff (hd : Valid r M d) (ha : ∀ i, M i (a i))
    (cover : ∀ i x, M i x → x = d i ∨ x = a i) (i : I) :
    (∀ g, Valid r M g → g i = d i) ↔
      ¬ Free r d a {j | Relation.ReflTransGen (Forces r d a) i j} := by
  let S := {j | Relation.ReflTransGen (Forces r d a) i j}
  constructor
  · intro forced free
    have cl : ClosedUnder (Forces r d a) S :=
      fun _ path _ e => Relation.ReflTransGen.tail path e
    have ok := (change_iff hd ha S).mpr ⟨cl, free⟩
    exact ok.2 i Relation.ReflTransGen.refl (forced _ ok.1)
  · intro blocked g hg
    by_contra ne
    have h := differences hd ha hg (fun j => cover j _ (hg.1 j))
    have sub : S ⊆ {j | g j ≠ d j} := by
      intro j path
      change Relation.ReflTransGen (Forces r d a) i j at path
      induction path with
      | refl => exact ne
      | tail _ e ih => exact h.1 _ ih _ e
    exact blocked ⟨fun j hj => h.2.1 j (sub hj),
      fun j hj k hk => h.2.2 j (sub hj) k (sub hk)⟩

/-- A competitor assembled from the two columns exists exactly when one
terminal component can move on its own. -/
theorem sink_iff [Finite I] (hd : Valid r M d) (ha : ∀ i, M i (a i)) :
    (∃ g, Valid r M g ∧ g ≠ d ∧ ∀ i, g i = d i ∨ g i = a i) ↔
      ∃ T, Sink (Forces r d a) T ∧ Free r d a T := by
  classical
  constructor
  · rintro ⟨g, hg, ne, cols⟩
    let S : Set I := {i | g i ≠ d i}
    have ns : S.Nonempty := by
      by_contra h
      exact ne (funext fun i => by_contra fun e => h ⟨i, e⟩)
    have ok := differences hd ha hg cols
    obtain ⟨T, sub, sink⟩ := sink_subset ns ok.1
    exact ⟨T, sink, fun i hi => ok.2.1 i (sub hi),
      fun i hi j hj => ok.2.2 i (sub hi) j (sub hj)⟩
  · rintro ⟨T, sink, free⟩
    obtain ⟨i, hi⟩ := sink.1
    have ok := (change_iff hd ha T).mpr ⟨sink.2.1, free⟩
    refine ⟨_, ok.1, fun e => ok.2 i hi (congrFun e i), ?_⟩
    intro j
    unfold changeOn
    split <;> simp

theorem arbitrary_iff [Finite I] (hd : Valid r M d) :
    (∃ g, Valid r M g ∧ g ≠ d) ↔
      ∃ a, (∀ i, M i (a i)) ∧ ∃ T, Sink (Forces r d a) T ∧ Free r d a T := by
  constructor
  · rintro ⟨g, hg, ne⟩
    exact ⟨g, hg.1, (sink_iff hd hg.1).mp ⟨g, hg, ne, fun _ => Or.inr rfl⟩⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨g, hg, ne, _⟩ := (sink_iff hd ha).mpr h
    exact ⟨g, hg, ne⟩

theorem binary_unique_iff [Finite I] (hd : Valid r M d) (ha : ∀ i, M i (a i))
    (cover : ∀ i x, M i x → x = d i ∨ x = a i) :
    (∃! g, Valid r M g) ↔ ∀ T, Sink (Forces r d a) T → ¬ Free r d a T := by
  constructor
  · intro unique T sink free
    obtain ⟨g, hg, ne, _⟩ := (sink_iff hd ha).mpr ⟨T, sink, free⟩
    exact ne (unique.unique hg hd)
  · intro blocked
    refine ⟨d, hd, fun g hg => ?_⟩
    by_contra ne
    obtain ⟨T, sink, free⟩ := (sink_iff hd ha).mp
      ⟨g, hg, ne, fun i => cover i _ (hg.1 i)⟩
    exact blocked T sink free

end Datra.Topology.Exchange

namespace Datra.Topology.Exchange
open PosetArgs
universe u v
variable {I : Type u} {J : Type v} {n : ℕ}

section Plans
variable [PartialOrder I] {r : I → I → Prop} {M : I → Fin n → Prop}
    (gen : ∀ i j, i < j ↔ Relation.TransGen r i j)
include gen

theorem valid_plan_iff {d : I → Fin n} :
    Valid r M d ↔ ∃! o, Routing.Legal M (d, o) := by
  rw [valid_iff]
  have mono : (∀ i j, r i j → d i < d j) ↔ StrictMono d := by
    constructor
    · intro edges i j lt
      have path := (gen i j).mp lt
      clear lt
      induction path with
      | single e => exact edges _ _ e
      | tail _ e ih => exact lt_trans ih (edges _ _ e)
    · exact fun h i j e => h ((gen i j).mpr (.single e))
  rw [mono, ← unique_order_iff]
  constructor
  · rintro ⟨fit, o, emb, only⟩
    exact ⟨o, ⟨fit, emb⟩, fun q h => only q h.2⟩
  · rintro ⟨o, ⟨fit, emb⟩, only⟩
    exact ⟨fit, o, emb, fun q h => only q ⟨fit, h⟩⟩

theorem plan_unique_iff :
    (∃! w : Routing.Plan I n, Routing.Legal M w) ↔ ∃! d, Valid r M d := by
  have forget {w : Routing.Plan I n} (hw : Routing.Legal M w) : Valid r M w.1 := by
    refine (valid_plan_iff gen).mpr ⟨w.2, hw, fun o h => ?_⟩
    apply Subtype.ext
    apply Signature.Argumentative.Order.ext
    exact funext fun i => funext fun j => propext ((h.2 i j).trans (hw.2 i j).symm)
  constructor
  · rintro ⟨w, hw, only⟩
    refine ⟨w.1, forget hw, fun d hd => ?_⟩
    obtain ⟨o, ho, _⟩ := (valid_plan_iff gen).mp hd
    exact congrArg Prod.fst (only (d,o) ho)
  · rintro ⟨d, hd, only⟩
    obtain ⟨o, ho, uniq⟩ := (valid_plan_iff gen).mp hd
    refine ⟨(d,o), ho, ?_⟩
    rintro ⟨g,q⟩ hg
    have e : g = d := only g (forget hg)
    subst g
    exact Prod.ext rfl (uniq q hg)

theorem plan_sink_iff [Finite I] {d a : I → Fin n}
    (hd : Valid r M d) (ha : ∀ i, M i (a i))
    (cover : ∀ i x, M i x → x = d i ∨ x = a i) :
    (∃! w : Routing.Plan I n, Routing.Legal M w) ↔
      ∀ T, Sink (Forces r d a) T → ¬ Free r d a T :=
  (plan_unique_iff gen).trans (binary_unique_iff hd ha cover)
end Plans

section Sparsity
variable [LinearOrder J] {r : I → I → Prop} {d a : I → J}

/-- One owner lookup per proposal, plus both orientations of each edge.
Filtering can only shorten this list. -/
def probes (xs : List I) (edges : List (I × I)) (owner : J → Option I) (a : I → J) :=
  xs.filterMap (fun i => (owner (a i)).map (i, ·)) ++ edges ++ edges.map Prod.swap

omit [LinearOrder J] in
theorem probes_length (xs : List I) (edges : List (I × I)) (owner : J → Option I) :
    (probes xs edges owner a).length ≤ xs.length + 2 * edges.length := by
  unfold probes
  rw [List.length_append, List.length_append, List.length_map]
  have h := List.length_filterMap_le (f := fun i => (owner (a i)).map (i, ·)) xs
  omega

theorem probes_exact (xs : List I) (edges : List (I × I)) (owner : J → Option I)
    (all : ∀ i, i ∈ xs) (listed : ∀ i j, r i j ↔ (i,j) ∈ edges)
    (lookup : ∀ i, owner (d i) = some i) (i j : I) :
    Forces r d a i j ↔ (i,j) ∈ probes xs edges owner a ∧ ¬ PairOK r i (a i) j (d j) := by
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  unfold probes
  by_cases e : r i j
  · exact List.mem_append_left _ (List.mem_append_right _ ((listed i j).mp e))
  by_cases f : r j i
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(j,i), (listed j i).mp f, rfl⟩)
  have eq : a i = d j := by
    by_contra ne
    exact h ⟨fun _ => ne, fun t => (e t).elim, fun t => (f t).elim⟩
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_filterMap.mpr ⟨i, all i, by simp [eq, lookup]⟩))
end Sparsity

/-- Both columns are injections. Each endpoint choice has order support.
The second column violates the sole edge 0 → 2, and no mixture works. -/
theorem four_cycle :
    let d : Fin 4 → ℕ := ![0,1,3,2]
    let a : Fin 4 → ℕ := ![2,0,1,3]
    let r := fun i j : Fin 4 => i = 0 ∧ j = 2
    let M := fun i x => x = d i ∨ x = a i
    Function.Injective a ∧ a 0 < d 2 ∧ d 0 < a 2 ∧
      (∀ i, a i ≠ d i) ∧ (∃! g, Valid r M g) := by
  intro d a r M
  have ia : Function.Injective a := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨ia, by decide, by decide, fun i => ?_, d, ?_, ?_⟩
  · fin_cases i <;> decide
  · apply valid_iff.mpr
    refine ⟨fun i => Or.inl rfl, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · rintro i j ⟨rfl,rfl⟩
      decide
  · intro g h
    obtain ⟨fit, inj, edge⟩ := valid_iff.mp h
    have h0 : g 0 = 0 ∨ g 0 = 2 := fit 0
    have h1 : g 1 = 1 ∨ g 1 = 0 := fit 1
    have h2 : g 2 = 3 ∨ g 2 = 1 := fit 2
    have h3 : g 3 = 2 ∨ g 3 = 3 := fit 3
    have e := edge 0 2 ⟨rfl, rfl⟩
    have n01 := inj.ne (show (0 : Fin 4) ≠ 1 by decide)
    have n12 := inj.ne (show (1 : Fin 4) ≠ 2 by decide)
    have n23 := inj.ne (show (2 : Fin 4) ≠ 3 by decide)
    have n30 := inj.ne (show (3 : Fin 4) ≠ 0 by decide)
    funext i
    fin_cases i
    · change g 0 = 0
      omega
    · change g 1 = 1
      omega
    · change g 2 = 3
      omega
    · change g 3 = 2
      omega

end Datra.Topology.Exchange
