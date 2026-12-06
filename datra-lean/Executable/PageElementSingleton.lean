import Executable.PageElementLookup

namespace Datra.Executable.FolioData

variable {origin final : Page}

/-- Identify the complete native cell before hiding the final carrier. -/
-- ALIGN: PE-SINGLETON-PREFIX-CELL.
theorem singletonPrefixCell (pages : FolioData origin final) (valid : pages.Valid)
    (onePage : pages.length = 1) (value : final.Carrier) :
    (⟨final.Carrier, final.chain, value, pages.depth - 1⟩ : PageElementCell) =
      ⟨origin.Carrier, origin.chain, pages.originValue, 0⟩ := by
  have depth := (pages.length_eq_depth valid).symm.trans onePage
  cases pages with
  | origin count selected unique =>
      simp only [FolioData.depth, Nat.sub_self, FolioData.originValue, unique value]
  | snoc count previous next transition =>
      have := previous.depth_positive
      simp only [FolioData.depth] at depth
      omega

-- ALIGN: PE-SINGLETON-PREFIX-POSITION.
theorem singletonPrefixPosition (pages : FolioData origin final) (valid : pages.Valid)
    (onePage : pages.length = 1) (value : final.Carrier) :
    final.chain.position value = origin.chain.position pages.originValue :=
  congrArg (fun cell : PageElementCell => cell.chain.position cell.value)
    (pages.singletonPrefixCell valid onePage value)

/-- A native payload and its retained origin suffix identify the entire
normalized raw record; trace validity alone is not the payload premise. -/
-- ALIGN: PE-SINGLETON-PREFIX-NORMALIZATION.
theorem singletonPrefixNormalization {Scope : Type*} {owner : Scope}
    (pages : FolioData origin final) (valid : pages.Valid) (onePage : pages.length = 1)
    (value : final.Carrier) (source : PageElement owner)
    (cell : source.cell = ⟨final.Carrier, final.chain, value, pages.depth - 1⟩)
    (position : source.position = final.chain.position value)
    (suffix : Trace.traceSuffix source.trace [source.position] = true) :
    source.normalize 0 1 =
      ⟨0, origin.chain.position pages.originValue, [origin.chain.position pages.originValue],
        ⟨origin.Carrier, origin.chain, pages.originValue, 0⟩⟩ := by
  have nativeCell := pages.singletonPrefixCell valid onePage value
  have originPosition := position.trans (pages.singletonPrefixPosition valid onePage value)
  have trace := Trace.trimTraceToSuffix source.trace [source.position] suffix 1 (by simp)
  simp only [PageElement.normalize, Nat.min_zero, trace, cell, nativeCell, originPosition]

end Datra.Executable.FolioData

namespace Datra.Executable.PageElementIndexData

/-- Apply the payload law to the actual native index, before its selected
carrier is hidden. The original cached record is the normalized input. -/
-- ALIGN: PE-INDEX-SINGLETON-NORMALIZATION.
theorem toRaw_normalize_singleton {Scope : Type*} (owner : Scope)
    {origin current : Page} (selected : PageElementIndexData origin current)
    (onePage : selected.folioPrefix.data.length = 1) :
    (selected.toRaw owner).normalize 0 1 =
      ⟨0, origin.chain.position selected.folioPrefix.data.originValue,
        [origin.chain.position selected.folioPrefix.data.originValue],
        ⟨origin.Carrier, origin.chain, selected.folioPrefix.data.originValue, 0⟩⟩ := by
  have position := selected.folioPrefix.data.singletonPrefixPosition
    selected.folioPrefix.valid onePage selected.value
  apply selected.folioPrefix.data.singletonPrefixNormalization
    selected.folioPrefix.valid onePage selected.value (selected.toRaw owner) rfl rfl
  change Trace.traceSuffix selected.trace [current.chain.position selected.value] = true
  rw [position]
  exact selected.toRaw_origin_trace owner

end Datra.Executable.PageElementIndexData
