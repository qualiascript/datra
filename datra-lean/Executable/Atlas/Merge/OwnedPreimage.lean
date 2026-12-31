import Executable.Ordinal.Interval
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
    (Ordinal.intervalPreimage (componentPage X page).chain.orderType
      (componentPage Y page).chain.orderType target.source.position).bind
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
  · rw [Ordinal.intervalPreimage_eq]
    cases Ordinal.subtractOrdinal (componentPage X (target.val.val.page - 1)).chain.orderType
      target.val.val.position with
    | none => rfl
    | some position =>
      rw [Option.bind_some, Option.bind_some]
      split
      · rw [Option.bind_some, OwnedTransposalElement.indexed_elementAt]
      · rename_i miss
        have absent : Y.pages.elementAt (target.val.val.page - 1) position = none := by
          apply Option.not_isSome_iff_eq_none.mp
          rw [FolioData.elementAt_isSome]
          exact miss
        rw [absent]
        rfl

-- ALIGN: MERGE-LEFT-OWNING-INVERSE.
theorem leftOwnedPreimage_roundtrip (X Y : Atlas) (source : OwnedTransposalElement X)
    (image : TransposalElementData (atlasMerge X Y))
    (page : image.source.page = source.raw.source.page + 1)
    (position : image.source.position = source.raw.source.position) :
    (leftOwnedPreimage X Y image).map OwnedTransposalElement.raw = some source.raw := by
  simp only [leftOwnedPreimage, page, position, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, if_false, Nat.add_sub_cancel]
  exact OwnedTransposalElement.lookup_roundtrip _ source

-- ALIGN: MERGE-RIGHT-OWNING-INVERSE.
theorem rightOwnedPreimage_roundtrip (X Y : Atlas) (source : OwnedTransposalElement Y)
    (image : TransposalElementData (atlasMerge X Y))
    (page : image.source.page = source.raw.source.page + 1)
    (position : image.source.position =
      Ordinal.addOrdinals (componentPage X source.raw.source.page).chain.orderType
        source.raw.source.position) :
    (rightOwnedPreimage X Y image).map OwnedTransposalElement.raw = some source.raw := by
  have below : Ordinal.ordinalLT source.raw.source.position
      (componentPage Y source.raw.source.page).chain.orderType = true := by
    change Ordinal.ordinalLT source.toElement.val.val.position
      (Y.pages.pageAt source.toElement.val.val.page).chain.orderType = true
    rw [← Y.pages.elementAt_isSome, FolioData.elementAt_roundtrip]
    rfl
  simp only [rightOwnedPreimage, page, position, Nat.add_eq_zero_iff, Nat.one_ne_zero,
    and_false, if_false, Nat.add_sub_cancel]
  rw [page, Nat.add_sub_cancel, Ordinal.intervalRoundtrip _ _ _ below, Option.bind_some]
  exact OwnedTransposalElement.lookup_roundtrip _ source

end Datra.Executable.AtlasMerge
