import Executable.Atlas.Merge.InclusionObjects
import Executable.Atlas.TransposalLookup

namespace Datra.Executable.AtlasMerge
open Atlas

/-- A merge's common origin has no source. On every other page, lookup
in the left Atlas itself enforces the upper end of the left interval. -/
def leftOwnedPreimage (X Y : Atlas) (target : TransposalElementData (atlasMerge X Y)) :
    Option (OwnedTransposalElement X) :=
  if target.source.page = 0 then none
  else OwnedTransposalElement.indexed X (target.source.page - 1) target.source.position

/-- The right interval starts at the order type of the left component
on the corresponding page, including the padded part of the spine. -/
def rightOwnedPreimage (X Y : Atlas) (target : TransposalElementData (atlasMerge X Y)) :
    Option (OwnedTransposalElement Y) :=
  if target.source.page = 0 then none
  else
    let page := target.source.page - 1
    (Ordinal.subtractOrdinal (componentPage X page).chain.orderType target.source.position).bind
      (OwnedTransposalElement.indexed Y page)

-- ALIGN: MERGE-LEFT-OWNED-PREIMAGE.
theorem leftOwnedPreimage_agrees (X Y : Atlas) (target : (atlasMerge X Y).TransposalElement) :
    (leftOwnedPreimage X Y (TransposalElementData.ofElement target)).map OwnedTransposalElement.raw =
      (leftTransposalPreimage X Y target).map TransposalElementData.ofElement := by
  simp only [leftOwnedPreimage, leftTransposalPreimage, leftObjectPreimage, TransposalElementData.ofElement]
  split
  · rfl
  · exact OwnedTransposalElement.indexed_elementAt X _ _

-- ALIGN: MERGE-RIGHT-OWNED-PREIMAGE.
theorem rightOwnedPreimage_agrees (X Y : Atlas) (target : (atlasMerge X Y).TransposalElement) :
    (rightOwnedPreimage X Y (TransposalElementData.ofElement target)).map OwnedTransposalElement.raw =
      (rightTransposalPreimage X Y target).map TransposalElementData.ofElement := by
  simp only [rightOwnedPreimage, rightTransposalPreimage, rightObjectPreimage, TransposalElementData.ofElement]
  split
  · rfl
  · cases Ordinal.subtractOrdinal (componentPage X (target.val.val.page - 1)).chain.orderType
      target.val.val.position with
    | none => rfl
    | some position =>
      rw [Option.bind_some, Option.bind_some, OwnedTransposalElement.indexed_elementAt]

end Datra.Executable.AtlasMerge
