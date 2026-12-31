import Executable.Atlas.Merge.InclusionData

namespace Datra.Executable.AtlasMerge

universe u
variable {Scope : Type u} {owner : Scope}

/-- The raw resolver recovers the original member, even when the page is
padded. Only the stored Atlas interpretation clamps the occurrence. -/
theorem leftElement_resolves (X Y : Atlas) (source : X.Element) :
    resolveCellAt X Y (source.val.page + 1) source.val.position = some (.left source) := by
  rw [← leftElement_page X Y source, ← leftElement_position X Y source,
    resolveCellAt_valid X Y (leftElement X Y source)]
  simp only [leftElement, FolioData.ValidElement.occurrence_ofOccurrence, resolveOccurrence_left,
    FolioData.ValidElement.ofOccurrence_occurrence]

theorem rightElement_resolves (X Y : Atlas) (source : Y.Element) :
    resolveCellAt X Y (source.val.page + 1)
      (Ordinal.addOrdinals (componentPage X source.val.page).chain.orderType source.val.position) =
        some (.right source) := by
  rw [← rightElement_page X Y source, ← rightElement_position X Y source,
    resolveCellAt_valid X Y (rightElement X Y source)]
  simp only [rightElement, FolioData.ValidElement.occurrence_ofOccurrence, resolveOccurrence_right,
    FolioData.ValidElement.ofOccurrence_occurrence]

-- ALIGN: MERGE-LEFT-INCLUDED-IMAGE.
theorem leftIncludedImage (X Y : Atlas) (source : X.Element) (target : PageElement owner)
    (page : target.page = source.val.page + 1) (position : target.position = source.val.position)
    (datum : X.cellData source.val.cell) :
    let image := (rawComponent .left X source target.cell).map datum
    resolvedContains X Y target image = true ∧ image = .left (X.originImageRank source datum) := by
  simp only [resolvedContains, page, position, leftElement_resolves]
  exact leftComponent_image X Y source target.cell datum

-- ALIGN: MERGE-RIGHT-INCLUDED-IMAGE.
theorem rightIncludedImage (X Y : Atlas) (source : Y.Element) (target : PageElement owner)
    (page : target.page = source.val.page + 1)
    (position : target.position =
      Ordinal.addOrdinals (componentPage X source.val.page).chain.orderType source.val.position)
    (datum : Y.cellData source.val.cell) :
    let image := (rawComponent .right Y source target.cell).map datum
    resolvedContains X Y target image = true ∧ image = .right (Y.originImageRank source datum) := by
  simp only [resolvedContains, page, position, rightElement_resolves]
  exact rightComponent_image X Y source target.cell datum

end Datra.Executable.AtlasMerge
