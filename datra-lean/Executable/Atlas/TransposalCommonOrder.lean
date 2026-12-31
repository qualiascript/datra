import Executable.PageElements

namespace Datra.Executable.Atlas.TransposalElement

-- ALIGN: ATLAS-TRANSPOSAL-COMMON-PAGE-ORDER.
theorem transposalOrderAt {Scope : Type*} {owner : Scope}
    (left right : PageElement owner) (page : Nat) (common : page = min left.page right.page)
    (p q : Ordinal) (first : left.positionAtPage page = some p)
    (second : right.positionAtPage page = some q) :
    PageElement.elementLT left right = Ordinal.ordinalLT p q := by
  simp only [PageElement.elementLT, ← common, first, second]

end Datra.Executable.Atlas.TransposalElement
