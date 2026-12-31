import DatraTopology.SymmetryZones
import DatraTopology.WrittenOrder

/-!
# Competing destinations in a symmetry zone

An occurrence may have arbitrarily many candidate slots. We work with
bindings of distinguishable occurrences and allow unused slots. Uniqueness
is tested only on the active occurrences.
-/

namespace Datra.Topology.Competing

open Finset

universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [DecidableEq J]
variable {X : Finset I} {M : I → Finset J} {f : I → J}

def Fits (X : Finset I) (M : I → Finset J) (f : I → J) :=
  (∀ i ∈ X, f i ∈ M i) ∧ Set.InjOn f X

def Sole (X : Finset I) (M : I → Finset J) (f : I → J) :=
  Fits X M f ∧ ∀ g, Fits X M g → ∀ i ∈ X, g i = f i

/-- Follow a different candidate at every occurrence. Either one reaches
a spare slot or the alternatives permute a nonempty subset of the owners. -/
private theorem exchange (unique : Sole X M f) (ne : X.Nonempty)
    (b : I → J) (other : ∀ i ∈ X, b i ∈ M i ∧ b i ≠ f i) : False := by
  classical
  have used : X.image b ⊆ X.image f := by
    apply image_subset_iff.mpr
    intro i hi
    by_contra spare
    have fit : Fits X M (Function.update f i (b i)) := by
      constructor
      · intro k hk
        by_cases e : k = i
        · subst k; simpa using (other i hi).1
        · rw [Function.update_of_ne e]; exact unique.1.1 k hk
      · intro j hj k hk eq
        by_cases a : j = i <;> by_cases c : k = i
        · exact a.trans c.symm
        · subst j
          rw [Function.update_self, Function.update_of_ne c] at eq
          exact (spare (mem_image.mpr ⟨k, hk, eq.symm⟩)).elim
        · subst k
          rw [Function.update_self, Function.update_of_ne a] at eq
          exact (spare (mem_image.mpr ⟨j, hj, eq⟩)).elim
        · rw [Function.update_of_ne a, Function.update_of_ne c] at eq
          exact unique.1.2 hj hk eq
    exact (other i hi).2 (by simpa using unique.2 _ fit i hi)
  let closed := X.powerset.filter fun Z => Z.Nonempty ∧ Z.image b ⊆ Z.image f
  have hx : X ∈ closed := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ne, used⟩
  obtain ⟨Z, hz, minimal⟩ := exists_min_image closed Finset.card ⟨X, hx⟩
  obtain ⟨sub, nz, maps⟩ := mem_filter.mp hz
  have zx : Z ⊆ X := mem_powerset.mp sub
  let W := Z.filter fun i => f i ∈ Z.image b
  have onto : Z.image b ⊆ W.image f := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (maps hj)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hj⟩, rfl⟩
  have nw : W.Nonempty := by
    obtain ⟨i, hi⟩ := nz
    obtain ⟨j, hj, _⟩ := mem_image.mp (onto (mem_image_of_mem b hi))
    exact ⟨j, hj⟩
  have wz : W ⊆ Z := filter_subset _ _
  have hw : W ∈ closed := mem_filter.mpr ⟨mem_powerset.mpr (wz.trans zx), nw,
    (show W.image b ⊆ Z.image b from image_mono b wz).trans onto⟩
  have inj : Set.InjOn b Z := by
    apply card_image_iff.mp
    have reverse : W.image f ⊆ Z.image b :=
      image_subset_iff.mpr fun _ hi => (mem_filter.mp hi).2
    have card := card_le_card reverse
    rw [card_image_of_injOn (unique.1.2.mono (show (W : Set I) ⊆ X from wz.trans zx))] at card
    exact le_antisymm card_image_le ((minimal W hw).trans card)
  let g i := if i ∈ Z then b i else f i
  have outside (i j : I) (hi : i ∈ Z) (hj : j ∈ X) (e : b i = f j) : j ∈ Z := by
    obtain ⟨k, hk, eq⟩ := mem_image.mp (maps (mem_image_of_mem b hi))
    exact (unique.1.2 (zx hk) hj (eq.trans e)) ▸ hk
  have fit : Fits X M g := by
    constructor
    · intro i hi
      dsimp [g]; split
      · exact (other i hi).1
      · exact unique.1.1 i hi
    · intro i hi j hj eq
      dsimp [g] at eq
      split at eq <;> split at eq
      · exact inj ‹i ∈ Z› ‹j ∈ Z› eq
      · exact (‹j ∉ Z› (outside i j ‹i ∈ Z› hj eq)).elim
      · exact (‹i ∉ Z› (outside j i ‹j ∈ Z› hi eq.symm)).elim
      · exact unique.1.2 hi hj eq
  obtain ⟨i, hi⟩ := nz
  exact (other i (zx hi)).2 (by simpa [g, hi] using unique.2 g fit i (zx hi))

theorem forced_exists (unique : Sole X M f) (ne : X.Nonempty) :
    ∃ i ∈ X, M i = {f i} := by
  by_contra! no
  have alt (i) : ∃ j, i ∈ X → j ∈ M i ∧ j ≠ f i := by
    by_cases hi : i ∈ X
    · by_contra! bad
      exact no i hi (eq_singleton_iff_unique_mem.mpr
        ⟨unique.1.1 i hi, fun j hj => (bad j).2 hj⟩)
    · exact ⟨f i, fun h => (hi h).elim⟩
  choose b hb using alt
  exact exchange unique ne b hb

def remove (M : I → Finset J) (j : J) := fun i => (M i).erase j

theorem forced_iff {i : I} {j : J} (hi : i ∈ X) (one : M i = {j}) :
    Sole X M f ↔ f i = j ∧ Sole (X.erase i) (remove M j) f := by
  have must {g} (h : Fits X M g) : g i = j := mem_singleton.mp (one ▸ h.1 i hi : g i ∈ ({j} : Finset J))
  have drop {g} (h : Fits X M g) : Fits (X.erase i) (remove M j) g := by
    refine ⟨?_, h.2.mono (show (↑(X.erase i) : Set I) ⊆ X from erase_subset _ _)⟩
    intro k hk
    obtain ⟨ne, mem⟩ := mem_erase.mp hk
    exact mem_erase.mpr ⟨fun eq => ne (h.2 mem hi (eq.trans (must h).symm)), h.1 k mem⟩
  have put {g} (e : g i = j) (h : Fits (X.erase i) (remove M j) g) : Fits X M g := by
    constructor
    · intro k hk
      by_cases he : k = i
      · subst k; simp [one, e]
      · exact (mem_erase.mp (h.1 k (mem_erase.mpr ⟨he, hk⟩))).2
    · intro k hk l hl eq
      by_cases a : k = i <;> by_cases b : l = i
      · exact a.trans b.symm
      · subst k
        exact ((mem_erase.mp (h.1 l (mem_erase.mpr ⟨b, hl⟩))).1 (eq.symm.trans e)).elim
      · subst l
        exact ((mem_erase.mp (h.1 k (mem_erase.mpr ⟨a, hk⟩))).1 (eq.trans e)).elim
      · exact h.2 (mem_erase.mpr ⟨a, hk⟩) (mem_erase.mpr ⟨b, hl⟩) eq
  constructor
  · intro u
    refine ⟨must u.1, drop u.1, ?_⟩
    intro g hg k hk
    have rest : Fits (X.erase i) (remove M j) (Function.update g i j) := by
      constructor
      · intro l hl
        rw [Function.update_of_ne (mem_erase.mp hl).1]; exact hg.1 l hl
      · intro l hl t ht eq
        rw [Function.update_of_ne (mem_erase.mp hl).1, Function.update_of_ne (mem_erase.mp ht).1] at eq
        exact hg.2 hl ht eq
    have eq := u.2 _ (put (Function.update_self _ _ _) rest) k (mem_erase.mp hk).2
    rwa [Function.update_of_ne (mem_erase.mp hk).1] at eq
  · rintro ⟨e, u⟩
    refine ⟨put e u.1, ?_⟩
    intro g hg k hk
    by_cases a : k = i
    · subst k; exact (must hg).trans e.symm
    · exact u.2 g (drop hg) k (mem_erase.mpr ⟨a, hk⟩)

section Worklist

variable (E : I → J → Bool) (U : Finset I) (V : Finset J)
variable {Y : Finset J}

/-- Adjacency restricted to the free slots, and the original reverse index. -/
def live (Y : Finset J) (i : I) : Finset J := Y.filter fun j => E i j
def neighbors (j : J) : Finset I := U.filter fun i => E i j

def ready (X : Finset I) (Y : Finset J) : Finset I :=
  X.filter fun i => (live E Y i).card = 1

omit [DecidableEq I] in
theorem live_erase (Y : Finset J) (j : J) :
    live E (Y.erase j) = remove (live E Y) j := by
  funext i
  ext k
  simp [live, remove, and_assoc]

/-- The ready list needs refreshing only at the neighbors of the deleted
slot. With a linked worklist this costs one reverse-list traversal. -/
theorem refresh {i : I} {j : J} (sub : X ⊆ U) (one : live E Y i = {j}) :
    ready E (X.erase i) (Y.erase j) =
      (ready E X Y \ neighbors E U j) ∪
      (neighbors E U j).filter (fun k => k ∈ X.erase i ∧ (live E (Y.erase j) k).card = 1) := by
  ext k
  by_cases hit : k ∈ neighbors E U j
  · simp [ready, hit]
  · have unmodified (hk : k ∈ X) : live E (Y.erase j) k = live E Y k := by
      rw [live_erase]
      apply erase_eq_of_notMem
      exact fun h => hit (mem_filter.mpr ⟨sub hk, (mem_filter.mp h).2⟩)
    by_cases hk : k ∈ X
    · have ne : k ≠ i := by
        rintro rfl
        have h : j ∈ live E Y k := by simp [one]
        exact hit (mem_filter.mpr ⟨sub hk, (mem_filter.mp h).2⟩)
      simp [ready, hit, hk, ne, unmodified hk]
    · simp [ready, hit, hk]

/-- Resource semantics of the queue algorithm. One step removes one forced
pair, scanning that original forward list and that original reverse list.
The order of pops is arbitrary. A stuck residual graph has no unique answer. -/
inductive Peel : Finset I → Finset J → Option (List (I × J)) → ℕ → Prop
  | done (Y) : Peel ∅ Y (some []) 1
  | stuck {X Y} (ne : X.Nonempty) (empty : ready E X Y = ∅) : Peel X Y none 1
  | take {X Y i j out cost} (hi : i ∈ X) (one : live E Y i = {j})
      (tail : Peel (X.erase i) (Y.erase j) out cost) :
      Peel X Y (out.map ((i,j) :: ·))
        (cost + 1 + (live E V i).card + (neighbors E U j).card)

theorem terminates (X : Finset I) (Y : Finset J) :
    ∃ out cost, Peel E U V X Y out cost := by
  induction X using Finset.strongInductionOn generalizing Y with
  | _ X ih =>
    by_cases ne : X.Nonempty
    · by_cases any : (ready E X Y).Nonempty
      · obtain ⟨i, hi⟩ := any
        obtain ⟨mem, card⟩ := mem_filter.mp hi
        obtain ⟨j, one⟩ := card_eq_one.mp card
        obtain ⟨out, cost, tail⟩ := ih _ (erase_ssubset mem) (Y.erase j)
        exact ⟨_, _, .take mem one tail⟩
      · exact ⟨_, _, .stuck ne (not_nonempty_iff_eq_empty.mp any)⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨_, _, .done Y⟩

variable {E U V} {out : Option (List (I × J))} {cost : ℕ}

theorem output_graph (t : Peel E U V X Y out cost) (base : I → J) {ps : List (I × J)}
    (ok : out = some ps) : ∃ g : I → J, ∀ i j, (i,j) ∈ ps ↔ i ∈ X ∧ g i = j := by
  induction t generalizing ps with
  | done => cases ok; exact ⟨base, by simp⟩
  | stuck => contradiction
  | @take X Y i j out cost hi one tail ih =>
    obtain ⟨rest, h, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨g, graph⟩ := ih h
    refine ⟨Function.update g i j, fun k l => ?_⟩
    by_cases eq : k = i
    · subst k; simp [graph, hi, eq_comm]
    · simp [graph, eq]

/-- Each run succeeds precisely for a unique matching and returns its graph. -/
theorem peel_iff (t : Peel E U V X Y out cost) (f : I → J) :
    Sole X (live E Y) f ↔
      ∃ pairs, out = some pairs ∧ ∀ i j, (i,j) ∈ pairs ↔ i ∈ X ∧ f i = j := by
  induction t with
  | done Y => simp [Sole, Fits, Set.InjOn]
  | @stuck X Y ne empty =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    intro sole
    obtain ⟨i, hi, one⟩ := forced_exists sole ne
    have mem : i ∈ ready E X Y := mem_filter.mpr ⟨hi, by rw [one, card_singleton]⟩
    simp [empty] at mem
  | @take X Y i j out cost hi one tail ih =>
    rw [forced_iff hi one, ← live_erase, ih]
    constructor
    · rintro ⟨eq, pairs, rfl, spec⟩
      refine ⟨_, rfl, fun k l => ?_⟩
      by_cases h : k = i
      · subst k; simp [spec, hi, eq, eq_comm]
      · simp [spec, h]
    · rintro ⟨pairs, h, spec⟩
      obtain ⟨rest, rfl, rfl⟩ := Option.map_eq_some_iff.mp h
      have eq := ((spec i j).mp List.mem_cons_self).2
      refine ⟨eq, rest, rfl, fun k l => ?_⟩
      by_cases h : k = i
      · subst k
        obtain ⟨g, graph⟩ := output_graph tail f rfl
        simp [graph]
      · simpa [h] using spec k l

theorem success_iff [Nonempty J] (t : Peel E U V X Y out cost) :
    out.isSome ↔ ∃ f, Sole X (live E Y) f := by
  constructor
  · intro ok
    obtain ⟨ps, h⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨f, graph⟩ := output_graph t (fun _ => Classical.arbitrary J) h
    exact ⟨f, (peel_iff t f).mpr ⟨ps, h, graph⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨ps, h, _⟩ := (peel_iff t f).mp hf
    simp [h]

/-- Original adjacency-list lengths are potentials. Each is charged once. -/
theorem peel_cost (t : Peel E U V X Y out cost) :
    cost ≤ 1 + X.card + (∑ i ∈ X, (live E V i).card) + ∑ j ∈ Y, (neighbors E U j).card := by
  induction t with
  | done => simp
  | stuck => omega
  | @take X Y i j out cost hi one tail ih =>
    have hj : j ∈ Y := (mem_filter.mp (show j ∈ live E Y i by simp [one])).1
    have a := sum_erase_add X (fun k => (live E V k).card) hi
    have b := sum_erase_add Y (fun l => (neighbors E U l).card) hj
    dsimp only at a b
    rw [card_erase_of_mem hi] at ih
    have pos := card_pos.mpr ⟨i, hi⟩
    omega

def incidences (E : I → J → Bool) (U : Finset I) (V : Finset J) :=
  ∑ i ∈ U, (live E V i).card

theorem fallback_bound (t : Peel E U V U V out cost) :
    cost ≤ 1 + U.card + 2 * incidences E U V := by
  have same : incidences E U V = ∑ j ∈ V, (neighbors E U j).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := V) (fun i j => E i j = true)
  have h := peel_cost t
  rw [← same] at h
  unfold incidences at *
  omega

end Worklist
section Blocks

variable {Z : Finset I}

omit [DecidableEq I] [DecidableEq J] in
private theorem fits_agree {g : I → J} (fit : Fits X M f)
    (e : ∀ i ∈ X, g i = f i) : Fits X M g := by
  constructor
  · intro i hi; rw [e i hi]; exact fit.1 i hi
  · intro i hi j hj eq
    rw [e i hi, e j hj] at eq
    exact fit.2 hi hj eq

omit [DecidableEq J] in
private theorem fits_blocks (sep : ∀ i ∈ X, ∀ k ∈ Z, Disjoint (M i) (M k)) :
    Fits (X ∪ Z) M f ↔ Fits X M f ∧ Fits Z M f := by
  constructor
  · intro h
    have sub {B : Finset I} (le : B ⊆ X ∪ Z) : Fits B M f :=
      ⟨fun _ a => h.1 _ (le a), h.2.mono le⟩
    exact ⟨sub Finset.subset_union_left, sub Finset.subset_union_right⟩
  · rintro ⟨a, b⟩
    constructor
    · intro i hi
      exact (Finset.mem_union.mp hi).elim (a.1 i) (b.1 i)
    · intro i hi k hk eq
      rcases Finset.mem_union.mp hi with l | l <;> rcases Finset.mem_union.mp hk with r | r
      · exact a.2 l r eq
      · exact (Finset.disjoint_left.mp (sep i l k r) (a.1 i l) (eq.symm ▸ b.1 k r)).elim
      · exact (Finset.disjoint_left.mp (sep k r i l) (a.1 k r) (eq ▸ b.1 i l)).elim
      · exact b.2 l r eq

omit [DecidableEq J] in
private theorem sole_left (dis : Disjoint X Z)
    (sep : ∀ i ∈ X, ∀ k ∈ Z, Disjoint (M i) (M k)) (u : Sole (X ∪ Z) M f) :
    Sole X M f := by
  obtain ⟨a, b⟩ := (fits_blocks sep).mp u.1
  refine ⟨a, ?_⟩
  intro g hg i hi
  let w := fun k => if k ∈ X then g k else f k
  have hw : Fits (X ∪ Z) M w := (fits_blocks sep).mpr
    ⟨fits_agree hg (fun _ hk => if_pos hk),
      fits_agree b (fun _ hk => if_neg (fun hit => Finset.disjoint_left.mp dis hit hk))⟩
  simpa [w, hi] using u.2 w hw i (Finset.mem_union_left _ hi)

omit [DecidableEq J] in
/-- Uniqueness of the pooled binding factors over disjoint input blocks
with disjoint destination sets. The written test remains global. -/
theorem isolated_iff (dis : Disjoint X Z)
    (sep : ∀ i ∈ X, ∀ k ∈ Z, Disjoint (M i) (M k)) :
    Sole (X ∪ Z) M f ↔ Sole X M f ∧ Sole Z M f := by
  constructor
  · intro u
    exact ⟨sole_left dis sep u, sole_left dis.symm (fun i hi k hk => (sep k hk i hi).symm)
      (by rwa [Finset.union_comm])⟩
  · rintro ⟨a,b⟩
    refine ⟨(fits_blocks sep).mpr ⟨a.1, b.1⟩, ?_⟩
    intro g hg i hi
    obtain ⟨l, r⟩ := (fits_blocks sep).mp hg
    exact (Finset.mem_union.mp hi).elim (a.2 g l i) (b.2 g r i)

end Blocks
end Datra.Topology.Competing
