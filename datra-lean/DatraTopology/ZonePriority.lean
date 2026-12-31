import DatraTopology.Competing
import DatraTopology.FillingLowerBound

/-!
# Written priority on a block of competing destinations

The slot order may be any permutation of a symmetry zone. Named
reservations are fixed. Tests consume one distinguishable occurrence and
have neither side effects nor hard errors. Rows may permute the same input.
-/

namespace Datra.Topology.Competing

open Signature.Matching

universe u v
variable {I : Type u} {J : Type v}
variable (E : I → J → Bool)

def slots (ys : List J) : Row I :=
  ys.map fun j => ⟨fun i => E i j, none⟩

/-- Count slot visits in the flat written scan. -/
def walk : List J → List I → ℕ × Option (List (Option I))
  | [], [] => (1, some [])
  | [], _ :: _ => (1, none)
  | _ :: ys, [] =>
    let r := walk ys []
    (r.1 + 1, r.2.map (none :: ·))
  | j :: ys, i :: xs =>
    if E i j then
      let r := walk ys xs
      (r.1 + 1, r.2.map (some i :: ·))
    else
      let r := walk ys (i :: xs)
      (r.1 + 1, r.2.map (none :: ·))

theorem walk_spec (ys : List J) (xs : List I) :
    walk E ys xs = (ys.length + 1, scan (slots E ys) xs) := by
  induction ys generalizing xs with
  | nil => cases xs <;> rfl
  | cons j ys ih =>
    cases xs with
    | nil => simp [walk, slots, scan, ih]
    | cons i xs => cases e : E i j <;> simp [walk, slots, scan, ih, e]

/-- Read off the destination of each occurrence in a written run. -/
def Follows (f : I → J) : List J → List I → Prop
  | [], xs => xs = []
  | _ :: _, [] => True
  | j :: ys, i :: xs =>
    if E i j then f i = j ∧ Follows f ys xs else Follows f ys (i :: xs)

variable [DecidableEq I] [DecidableEq J]
variable {xs : List I} {ys : List J} {f : I → J}

omit [DecidableEq I] [DecidableEq J] in
theorem follows_congr {g : I → J} (h : ∀ i ∈ xs, f i = g i) :
    Follows E f ys xs ↔ Follows E g ys xs := by
  induction ys generalizing xs with
  | nil => rfl
  | cons j ys ih =>
    cases xs with
    | nil => simp [Follows]
    | cons i xs =>
      simp only [Follows]
      split
      · rw [h i List.mem_cons_self, ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
      · exact ih h

omit [DecidableEq J] in
theorem written_exists [Nonempty J] (nd : xs.Nodup) (ys : List J) :
    (scan (slots E ys) xs).isSome ↔ ∃ f, Follows E f ys xs := by
  induction ys generalizing xs with
  | nil =>
    cases xs <;> simp [Follows, slots, scan]
  | cons j ys ih =>
    cases xs with
    | nil =>
      have empty : ∀ l : List J, (scan (slots E l) []).isSome := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ h => simpa [slots, scan] using h
      simp [Follows, empty]
    | cons i xs =>
      change (scan (⟨fun k => E k j, none⟩ :: slots E ys) (i :: xs)).isSome ↔ _
      cases h : E i j with
      | false => simpa [scan, Follows, h] using ih nd
      | true =>
        simp only [scan, Follows, h, if_true, Option.isSome_map]
        rw [ih (xs := xs) nd.tail]
        constructor
        · rintro ⟨f, hf⟩
          refine ⟨Function.update f i j, Function.update_self _ _ _, ?_⟩
          apply (follows_congr E (f := f) _).mp hf
          intro k hk
          exact (Function.update_of_ne (show k ≠ i from fun e =>
            (List.nodup_cons.mp nd).1 (e ▸ hk)) j f).symm
        · exact fun ⟨g, _, hg⟩ => ⟨g, hg⟩

theorem follows_fits (dx : xs.Nodup) (dy : ys.Nodup) (h : Follows E f ys xs) :
    Fits xs.toFinset (live E ys.toFinset) f := by
  induction ys generalizing xs with
  | nil =>
    simp [Follows] at h
    subst xs; simp [Fits, Set.InjOn]
  | cons j ys ih =>
    cases xs with
    | nil => simp [Fits, Set.InjOn]
    | cons i xs =>
      have tail := dy.tail
      by_cases e : E i j = true
      · simp only [Follows, e, if_true] at h
        obtain ⟨eq, hf⟩ := h
        have fit := ih dx.tail tail hf
        have ne (k) (hk : k ∈ xs.toFinset) : f k ≠ j := by
          have mem := (Finset.mem_filter.mp (fit.1 k hk)).1
          exact fun a => (List.nodup_cons.mp dy).1 (a ▸ List.mem_toFinset.mp mem)
        rw [List.toFinset_cons]
        constructor
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | m
          · simp [live, eq, e]
          · obtain ⟨mem, ok⟩ := Finset.mem_filter.mp (fit.1 k m)
            exact Finset.mem_filter.mpr ⟨by simp [mem], ok⟩
        · intro k hk l hl same
          rcases Finset.mem_insert.mp hk with rfl | mk <;>
            rcases Finset.mem_insert.mp hl with rfl | ml
          · rfl
          · exact (ne l ml (same.symm.trans eq)).elim
          · exact (ne k mk (same.trans eq)).elim
          · exact fit.2 mk ml same
      · simp only [Follows, if_neg e] at h
        have fit := ih dx tail h
        refine ⟨fun k hk => ?_, fit.2⟩
        obtain ⟨mem, ok⟩ := Finset.mem_filter.mp (fit.1 k hk)
        exact Finset.mem_filter.mpr ⟨by simp [mem], ok⟩

/-- Place each selected slot first in token order. All spare slots trail it.
Every compatible injection is therefore a possible scan, for every input row. -/
theorem permuted_iff (dx : xs.Nodup) (dy : ys.Nodup) :
    (∃ zs, ys.Perm zs ∧ Follows E f zs xs) ↔ Fits xs.toFinset (live E ys.toFinset) f := by
  constructor
  · rintro ⟨zs, perm, h⟩
    have same : ys.toFinset = zs.toFinset := by ext; simp [perm.mem_iff]
    rw [same]
    exact follows_fits E dx (perm.nodup_iff.mp dy) h
  · intro fit
    induction xs generalizing ys with
    | nil =>
      refine ⟨ys, .refl _, ?_⟩
      cases ys <;> simp [Follows]
    | cons i xs ih =>
      rw [List.toFinset_cons] at fit
      obtain ⟨mem, hits⟩ := Finset.mem_filter.mp (fit.1 i (Finset.mem_insert_self _ _))
      have present := List.mem_toFinset.mp mem
      have small : Fits xs.toFinset (live E (ys.erase (f i)).toFinset) f := by
        refine ⟨fun k hk => ?_, fit.2.mono (show (xs.toFinset : Set I) ⊆
          (↑(insert i xs.toFinset) : Set I) from Finset.subset_insert _ _)⟩
        obtain ⟨m, hit⟩ := Finset.mem_filter.mp (fit.1 k (Finset.mem_insert_of_mem hk))
        have ne : f k ≠ f i := fun eq => (List.nodup_cons.mp dx).1
          ((fit.2 (Finset.mem_insert_of_mem hk) (Finset.mem_insert_self _ _) eq) ▸ List.mem_toFinset.mp hk)
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
          ((List.mem_erase_of_ne ne).mpr (List.mem_toFinset.mp m)), hit⟩
      obtain ⟨zs, perm, run⟩ := ih dx.tail (dy.erase _) small
      exact ⟨f i :: zs, (List.perm_cons_erase present).trans (perm.cons _),
        by simp [Follows, hits, run]⟩

/-- One successful written row discharges the every-row guard, even if all
permutations of the same occurrences are presented as input rows. -/
theorem covered [Nonempty J] (dx : xs.Nodup) (dy : ys.Nodup)
    (ok : (scan (slots E ys) xs).isSome) {us : List I} (perm : xs.Perm us) :
    ∃ zs, ys.Perm zs ∧ (scan (slots E zs) us).isSome := by
  obtain ⟨g, run⟩ := (written_exists E dx ys).mp ok
  have fit := follows_fits E dx dy run
  have same : xs.toFinset = us.toFinset := by ext; simp [perm.mem_iff]
  rw [same] at fit
  have du := perm.nodup_iff.mp dx
  obtain ⟨zs, p, h⟩ := (permuted_iff E du dy).mpr fit
  exact ⟨zs, p, (written_exists E du zs).mpr ⟨g, h⟩⟩

/-- The reference answer with a single written row and arbitrary slot orders.
The fallback compares destinations only on the supplied occurrences. -/
def Preferred (ys : List J) (xs : List I) (f : I → J) : Prop :=
  Follows E f ys xs ∨ (scan (slots E ys) xs = none ∧
    (∃ zs, ys.Perm zs ∧ Follows E f zs xs) ∧
    ∀ g, (∃ zs, ys.Perm zs ∧ Follows E g zs xs) → ∀ i ∈ xs, g i = f i)

variable {out : Option (List (I × J))} {cost : ℕ}

/-- A successful written scan takes precedence. On a miss the worklist
supplies exactly the unique fallback binding, if one exists. -/
theorem priority_iff (dx : xs.Nodup) (dy : ys.Nodup)
    (peel : Peel E xs.toFinset ys.toFinset xs.toFinset ys.toFinset out cost) :
    Preferred E ys xs f ↔ Follows E f ys xs ∨ ((walk E ys xs).2 = none ∧
      ∃ ps, out = some ps ∧ ∀ i j, (i,j) ∈ ps ↔ i ∈ xs.toFinset ∧ f i = j) := by
  rw [← peel_iff peel f]
  simp only [Preferred, walk_spec, Sole, permuted_iff E dx dy,
    List.mem_toFinset]

/-- Count slot visits, then only on a written miss charge setup (one per
source, slot and candidate) and the queue and adjacency visits. -/
def work (ys : List J) (xs : List I) (cost : ℕ) :=
  let r := walk E ys xs
  r.1 + if r.2.isSome then 0 else
    xs.length + ys.length + incidences E xs.toFinset ys.toFinset + cost

theorem priority_bound (peel : Peel E xs.toFinset ys.toFinset xs.toFinset ys.toFinset out cost) :
    work E ys xs cost ≤ 2 + 2*ys.length + 2*xs.length + 3*incidences E xs.toFinset ys.toFinset := by
  have h := fallback_bound peel
  have k := List.toFinset_card_le xs
  simp only [work, walk_spec]
  split <;> omega

theorem written_cost (ok : (scan (slots E ys) xs).isSome) :
    work E ys xs cost = ys.length + 1 := by
  simp [work, walk_spec, ok]

/-- Two perfect matchings, only one written winner. -/
theorem priority_is_not_uniqueness :
    let accept := fun (_ _ : Bool) => true
    let both := [false,true]
    (walk accept both both).2 = some [some false, some true] ∧
    Fits both.toFinset (live accept both.toFinset) id ∧
    Fits both.toFinset (live accept both.toFinset) Bool.not ∧
    ¬ Sole both.toFinset (live accept both.toFinset) id := by
  dsimp only
  have fit : Fits [false,true].toFinset (live (fun (_ _ : Bool) => true)
      [false,true].toFinset) Bool.not :=
    ⟨by simp [live], (show Function.Injective Bool.not by decide).injOn⟩
  refine ⟨rfl, ⟨by simp [live], Function.injective_id.injOn⟩, fit, ?_⟩
  exact fun h => Bool.noConfusion (h.2 _ fit false (by simp))

omit [DecidableEq I] [DecidableEq J] in
theorem written_unique {g : I → J} (a : Follows E f ys xs) (b : Follows E g ys xs) :
    ∀ i ∈ xs, g i = f i := by
  induction ys generalizing xs with
  | nil => simp [Follows] at a; simp [a]
  | cons j ys ih =>
    cases xs with
    | nil => simp
    | cons i xs =>
      simp only [Follows] at a b
      split at a <;> rename_i test
      · rw [if_pos test] at b
        exact List.forall_mem_cons.mpr ⟨b.1.trans a.1.symm, ih a.2 b.2⟩
      · rw [if_neg test] at b
        exact ih a b

private theorem singleton_list {α : Type*} {l : List α} (nd : l.Nodup) (a : α) :
    l = [a] ↔ a ∈ l ∧ ∀ b ∈ l, b = a := by
  constructor
  · rintro rfl; simp
  · rintro ⟨mem, uniq⟩
    cases l with
    | nil => contradiction
    | cons b t =>
      obtain rfl := uniq b List.mem_cons_self
      cases t with
      | nil => rfl
      | cons c cs =>
        have e := uniq c (by simp)
        subst c
        simp at nd

/-- Link the fast decision to the existing deduplicated Search.pick. The
pool lists all successful bindings. All rows have that same pool by
permuted_iff, so the guard is exactly nonemptiness of the pool. -/
theorem search_iff [Nonempty J] (dx : xs.Nodup) (dy : ys.Nodup) (all : ∀ i, i ∈ xs)
    (W L : List (I → J)) (nw : W.Nodup) (nl : L.Nodup)
    (hw : ∀ g, g ∈ W ↔ Follows E g ys xs)
    (hl : ∀ g, g ∈ L ↔ ∃ zs, ys.Perm zs ∧ Follows E g zs xs) :
    (Search.routes (!L.isEmpty) W L).pick = some f ↔ Preferred E ys xs f := by
  have written : W = [f] ↔ Follows E f ys xs := by
    rw [singleton_list nw, hw]
    exact ⟨And.left, fun hf => ⟨hf, fun g hg =>
      funext fun i => written_unique E hf ((hw g).mp hg) i (all i)⟩⟩
  have miss : W = [] ↔ scan (slots E ys) xs = none := by
    rw [← Option.not_isSome_iff_eq_none, written_exists E dx]
    simp only [← hw]
    cases W <;> simp
  have fallback : L = [f] ↔ Sole xs.toFinset (live E ys.toFinset) f := by
    rw [singleton_list nl, hl, permuted_iff E dx dy]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h g hg i _
      rw [h g ((hl g).mpr ((permuted_iff E dx dy).mpr hg))]
    · intro h g hg
      exact funext fun i => h g ((permuted_iff E dx dy).mp ((hl g).mp hg)) i
        (List.mem_toFinset.mpr (all i))
  have ref : Preferred E ys xs f ↔ W = [f] ∨ (W = [] ∧ L = [f]) := by
    rw [written, miss, fallback]
    simp only [Preferred, Sole, permuted_iff E dx dy, List.mem_toFinset]
  rw [ref]
  by_cases empty : L = []
  · have impossible : W ≠ [f] := by
      intro e
      have m := (hl f).mpr ⟨ys, .refl _, written.mp e⟩
      simp [empty] at m
    simp [empty, Search.pick, impossible]
  · have guard : (!L.isEmpty) = true := by simp [empty]
    rw [guard, pick_iff]
    simp

section Plans
open PosetArgs PosetArgs.Routing

omit [DecidableEq I] in
/-- Bridge to the original unique-restructuring specification. If the
source is a whole symmetry zone, any injection determines an admissible
source order. This is independent of the written preference. -/
theorem single_zone_iff [PartialOrder I] [Fintype I] {n : ℕ}
    (zone : Zone (⊥ : LowerSet I) ⊤) (R : I → Fin n → Bool) :
    (∃! w : Plan I n, Legal (fun i j => R i j = true) w) ↔
      ∃ d, Sole Finset.univ (live R Finset.univ) d := by
  have order (d : I → Fin n) (fit : Fits Finset.univ (live R Finset.univ) d) :
      ∃! o, Embeds d o := by
    apply (unique_order_iff d).mpr
    refine ⟨fun i j e => fit.2 (Finset.mem_univ _) (Finset.mem_univ _) e, ?_⟩
    intro i j lt
    exact False.elim (show i ∈ (⊥ : LowerSet I) from zone.2 j ⟨trivial, id⟩ lt)
  have legal {d : I → Fin n} (fit : Fits Finset.univ (live R Finset.univ) d)
      {o} (emb : Embeds d o) : Legal (fun i j => R i j = true) (d,o) :=
    ⟨fun i => (Finset.mem_filter.mp (fit.1 i (Finset.mem_univ i))).2, emb⟩
  have fits {w : Plan I n} (h : Legal (fun i j => R i j = true) w) :
      Fits Finset.univ (live R Finset.univ) w.1 := by
    have uniq : ∃! o, Embeds w.1 o := by
      refine ⟨w.2, h.2, fun o e => ?_⟩
      apply Subtype.ext
      apply Signature.Argumentative.Order.ext
      exact funext fun i => funext fun j => propext ((e i j).trans (h.2 i j).symm)
    exact ⟨fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 i⟩,
      ((unique_order_iff _).mp uniq).1.injOn⟩
  constructor
  · rintro ⟨w, hw, only⟩
    refine ⟨w.1, fits hw, fun g hg i _ => ?_⟩
    obtain ⟨o, emb, _⟩ := order g hg
    exact congrArg (fun v : Plan I n => v.1 i) (only (g,o) (legal hg emb))
  · rintro ⟨d, fit, only⟩
    obtain ⟨o, emb, unique⟩ := order d fit
    refine ⟨(d,o), legal fit emb, ?_⟩
    rintro ⟨g,q⟩ h
    have e : g = d := funext fun i => only g (fits h) i (Finset.mem_univ i)
    subst g
    exact Prod.ext rfl (unique q h.2)

end Plans
end Datra.Topology.Competing
