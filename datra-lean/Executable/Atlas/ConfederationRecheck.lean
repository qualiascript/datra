import Executable.Atlas.ConfederationArrows
import DatraTopology.OccurrenceIndex

/-! Rechecking a proposed target for a fixed native arrow. The index decides
which obligations to produce. Equality of arbitrary Atlas witnesses remains
a proof obligation, even when two occurrences have the same rank. -/

namespace Datra.Executable.AtlasConfederation.NativeHom

open Datra.Topology.OccurrenceIndex Datra.Topology.Exchange.Addressed

variable {I J K L : Type} {f : Family I} {g : Family J} {h : Family K} {k : Family L}

/-- The target condition for the original component paths factors through
the reached part of the candidate's change list. -/
theorem recheck_target [DecidableEq J] (a : NativeHom f g) (candidate : Family J)
    (memory : Memory) (layout : Layout J) (xs : List I) (allTags : ∀ i, i ∈ xs)
    (delta : List J) (outside : ∀ j ∉ delta, g.component j = candidate.component j) :
    (∀ j ∈ reached (build memory layout a.index xs) delta,
      g.component j = candidate.component j) ↔
    ∀ i, (a.component i).target = candidate.component (a.index i) := by
  rw [recheck_iff memory layout a.index xs delta (fun i => (a.component i).target)
    g.component candidate.component (fun i _ => a.target i) outside]
  exact ⟨fun agree i => agree i (allTags i), fun agree i _ => agree i⟩

/-- Each side uses its own tag space. There is no need to rebuild an index
for the sum or to compare the two layouts. -/
theorem recheck_pair [DecidableEq J] [DecidableEq L] (a : NativeHom f g) (b : NativeHom h k)
    (first : Family J) (second : Family L) (memory : Memory)
    (left : Layout J) (right : Layout L) (xs : List I) (ys : List K)
    (allLeft : ∀ i, i ∈ xs) (allRight : ∀ i, i ∈ ys)
    (ds : List J) (es : List L)
    (unchangedLeft : ∀ j ∉ ds, g.component j = first.component j)
    (unchangedRight : ∀ j ∉ es, k.component j = second.component j) :
    ((∀ j ∈ reached (build memory left a.index xs) ds, g.component j = first.component j) ∧
     (∀ j ∈ reached (build memory right b.index ys) es, k.component j = second.component j)) ↔
    ∀ i, ((pair a b).component i).target = (merge first second).component ((pair a b).index i) := by
  rw [recheck_target a first memory left xs allLeft ds unchangedLeft,
      recheck_target b second memory right ys allRight es unchangedRight, pair_targets]
  simp only [a.target, b.target]

end Datra.Executable.AtlasConfederation.NativeHom
