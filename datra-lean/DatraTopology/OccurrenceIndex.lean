import DatraTopology.Addressed

/-! Index a fixed selection by the target of each source occurrence.
For a change to a target observation, check each reached target once.
For obligations depending on the source, return its entire inverse image. -/

namespace Datra.Topology.OccurrenceIndex

open Exchange Exchange.Addressed

variable {I J K : Type} {M : Memory} {p : Layout J}

/-- Build once for a fixed enumeration and tag map. The payload is the source
tag, so equal values at different positions remain distinguishable. -/
def build (memory : Memory) (layout : Layout J) (tag : I → J) (xs : List I) :=
  Table.bucket memory layout tag xs

def affected (index : Table M p (List I)) (changes : List J) : List I :=
  changes.flatMap index.get

def reached (index : Table M p (List I)) (changes : List J) : List J :=
  changes.filter fun j => !(index.get j).isEmpty

theorem reached_length (index : Table M p (List I)) (changes : List J) :
    (reached index changes).length ≤ changes.length :=
  List.length_filter_le _ _

section
variable [DecidableEq J] (memory : Memory) (layout : Layout J)
  (tag : I → J) (xs : List I) (changes : List J)

/-- Within a bucket even the original order and multiplicities survive. -/
theorem bucket (j : J) :
    (build memory layout tag xs).get j = xs.filter (fun i => decide (tag i = j)) := by
  rw [build, Table.bucket_eq, DFS.scatter_eq]

theorem mem_affected (i : I) :
    i ∈ affected (build memory layout tag xs) changes ↔ i ∈ xs ∧ tag i ∈ changes := by
  simp only [affected, build, Table.bucket_eq, List.mem_flatMap, DFS.scatter_mem]
  constructor
  · rintro ⟨j, hj, hi, rfl⟩
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨tag i, hj, hi, rfl⟩

theorem mem_reached (j : J) :
    j ∈ reached (build memory layout tag xs) changes ↔
      j ∈ changes ∧ ∃ i ∈ xs, tag i = j := by
  rw [reached, List.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [build, Table.bucket_eq]
  simp only [← DFS.scatter_mem tag xs j]
  cases DFS.scatter tag xs j <;> simp

/-- A cached selection composes by propagating the changed tags backwards.
Intermediate enumeration need only cover the outputs of the first stage. -/
theorem affected_comp [DecidableEq K] (target : Layout K) (next : J → K)
    (ys : List J) (covers : ∀ i ∈ xs, tag i ∈ ys) (delta : List K) (i : I) :
    i ∈ affected (build memory layout tag xs)
        (affected (build memory target next ys) delta) ↔
      i ∈ affected (build memory target (next ∘ tag) xs) delta := by
  rw [mem_affected, mem_affected, mem_affected]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, covers i h.1, h.2⟩⟩

/-- Only target-dependent facts may be shared across a bucket. The old
selection must be certified, and the change list must cover every change. -/
theorem recheck_iff {A : Type*} (expected : I → A) (old new : J → A)
    (valid : ∀ i ∈ xs, expected i = old (tag i))
    (unchanged : ∀ j ∉ changes, old j = new j) :
    (∀ j ∈ reached (build memory layout tag xs) changes, old j = new j) ↔
      ∀ i ∈ xs, expected i = new (tag i) := by
  constructor
  · intro agree i hi
    rw [valid i hi]
    by_cases h : tag i ∈ changes
    · exact agree _ ((mem_reached memory layout tag xs changes _).2 ⟨h, i, hi, rfl⟩)
    · exact unchanged _ h
  · intro agree j hj
    obtain ⟨_, i, hi, rfl⟩ := (mem_reached memory layout tag xs changes j).1 hj
    exact (valid i hi).symm.trans (agree i hi)

/-- With no information about the replacement values, every reached tag in
the change list is necessary. A single Boolean change separates any omission. -/
theorem necessary (tests : List J)
    (sufficient : ∀ old new : J → Bool,
      (∀ j ∉ changes, old j = new j) → (∀ j ∈ tests, old j = new j) →
      ∀ i ∈ xs, old (tag i) = new (tag i))
    (j : J) (hj : j ∈ reached (build memory layout tag xs) changes) : j ∈ tests := by
  obtain ⟨changed, i, hi, rfl⟩ := (mem_reached memory layout tag xs changes j).1 hj
  by_contra missing
  have different := sufficient (fun _ => false) (fun k => decide (k = tag i))
    (fun k h => by simp [show k ≠ tag i from fun e => h (e.symm ▸ changed)])
    (fun k h => by simp [show k ≠ tag i from fun e => missing (e ▸ h)])
    i hi
  simp at different

end

-- Both 0 and 2 reach tag 1. Changing the unused tag 2 adds no obligation.
private def sample := build arrays (direct 3) (fun i : Fin 3 => if i = 1 then 0 else 1) [0, 1, 2]

example : reached sample [1, 2] = [1] := by decide
example : affected sample [1, 2] = [0, 2] := by decide

end Datra.Topology.OccurrenceIndex
