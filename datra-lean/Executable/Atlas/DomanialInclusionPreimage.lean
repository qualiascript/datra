import Executable.Atlas.Elements

namespace Datra.Executable.DomanialInclusion

/-- Runtime object equality observes page and position, independently of the
raw occurrence's trace, payload and validity. -/
-- ALIGN: DOMINC-OBJECT-POSITION.
def sameObjectPosition {X : Atlas} (first second : Atlas.TransposalElementData X) : Bool :=
  first.source.page == second.source.page && first.source.position == second.source.position

theorem sameObjectPosition_iff {X : Atlas} (first second : Atlas.TransposalElementData X) :
    sameObjectPosition first second = true ↔
      first.source.page = second.source.page ∧ first.source.position = second.source.position := by
  simp [sameObjectPosition]

/-- Retain the complete selected source on every matching raw target, without
restricting the partial inverse to valid target occurrences. -/
-- ALIGN: DOMINC-OBJECT-PREIMAGE.
def constantObjectPreimage {X Y : Atlas} (source : Atlas.TransposalElementData X)
    (image target : Atlas.TransposalElementData Y) : Option (Atlas.TransposalElementData X) :=
  if sameObjectPosition target image then some source else none

-- ALIGN: DOMINC-OBJECT-PREIMAGE-AT.
theorem constantObjectPreimage_at {X Y : Atlas} (source : Atlas.TransposalElementData X)
    (image target : Atlas.TransposalElementData Y) (same : sameObjectPosition target image = true) :
    constantObjectPreimage source image target = some source := by
  simp [constantObjectPreimage, same]

theorem constantObjectPreimage_miss {X Y : Atlas} (source : Atlas.TransposalElementData X)
    (image target : Atlas.TransposalElementData Y) (different : sameObjectPosition target image = false) :
    constantObjectPreimage source image target = none := by
  simp [constantObjectPreimage, different]

theorem constantObjectPreimage_retains {X Y : Atlas} (source : Atlas.TransposalElementData X)
    (image target : Atlas.TransposalElementData Y) (result : Atlas.TransposalElementData X)
    (found : constantObjectPreimage source image target = some result) : result = source := by
  unfold constantObjectPreimage at found
  split at found
  · exact (Option.some.inj found).symm
  · cases found

/-- Embed a genuine normalized element by retaining its entire occurrence. -/
def rawObject {X : Atlas} (element : X.TransposalElement) : Atlas.TransposalElementData X :=
  ⟨element.val.val⟩

theorem sameObjectPosition_raw {X : Atlas} (first second : X.TransposalElement) :
    sameObjectPosition (rawObject first) (rawObject second) =
      Atlas.TransposalElement.equal first second := rfl

/-- The raw lookup agrees with the owning-element inverse on genuine inputs.
Its separately retained raw behavior also covers inputs outside this embedding. -/
theorem constantObjectPreimage_interpretation {X Y : Atlas} (source : X.TransposalElement)
    (image target : Y.TransposalElement) :
    constantObjectPreimage (rawObject source) (rawObject image) (rawObject target) =
      (if Atlas.TransposalElement.equal target image then some source else none).map rawObject := by
  unfold constantObjectPreimage
  rw [sameObjectPosition_raw]
  split <;> rfl

end Datra.Executable.DomanialInclusion
