import Executable.Atlas.Merge.Inclusion
import Executable.Atlas.TransposalCommonOrder

namespace Datra.Executable.AtlasMerge

def memberTrace : PageCell → List Ordinal
  | .left xs | .right xs => xs

def shiftAt (X : Atlas) (page : Nat) : PageCell → Ordinal → Ordinal
  | .left _, p => p
  | .right _, p => Ordinal.addOrdinals (componentPage X page).chain.orderType p

theorem memberTrace_length (X Y : Atlas) (page : Nat) (cell : ValidPageCell X Y page) :
    (memberTrace cell.val).length = page + 1 := by
  obtain ⟨value, same⟩ := cell.property
  rw [← same]
  cases value <;> simp only [pageEncode, memberTrace, FolioData.traceAt_length]

private theorem tail_drop (xs : List Ordinal) (long : 1 < xs.length) (n : Nat) :
    xs.drop (n + 1) = (FolioData.previousTrace xs).drop n := by
  match xs with
  | [] | [_] => simp at long
  | _ :: _ :: _ => rfl

-- ALIGN: MERGE-PREFIX-POSITION-AT.
/-- Drop the same number of entries from both traces. A right position
uses the width on the page reached by that descent. -/
theorem mergePrefixPositionAt (X Y : Atlas) (page : Nat) (cell : ValidPageCell X Y page)
    (offset : Nat) (bound : offset ≤ page) :
    ∃ p, Trace.tracePosition offset (memberTrace cell.val) = some p ∧
      Trace.tracePosition offset ((prefixFolio X Y page).data.genuineTrace cell) =
        some (shiftAt X (page - offset) cell.val p) := by
  simp only [Trace.tracePosition_eq_drop]
  induction offset generalizing page with
  | zero =>
    have length := memberTrace_length X Y page cell
    refine ⟨cellPosition cell.val, ?_, ?_⟩
    · cases h : cell.val with
      | left xs | right xs =>
        rw [h] at length
        cases xs <;> simp_all [memberTrace, cellPosition]
    · rw [List.drop_zero, FolioData.genuineTrace_head]
      change some (pagePosition X Y page cell.val) = _
      cases cell.val <;> rfl
  | succ n ih =>
    cases page with
    | zero => omega
    | succ page =>
      have long : 1 < (memberTrace cell.val).length := by rw [memberTrace_length]; omega
      obtain ⟨p, input, output⟩ := ih page (previousValidCell X Y page cell) (by omega)
      refine ⟨p, ?_, ?_⟩
      · rw [tail_drop _ long]
        have same : memberTrace (previousValidCell X Y page cell).val =
            FolioData.previousTrace (memberTrace cell.val) := by
          change memberTrace (previousPageCell cell.val) = _
          cases cell.val <;> rfl
        rwa [← same]
      · rw [prefixFolio_trace_succ, List.drop_succ_cons, output, Nat.add_sub_add_right]
        change some (shiftAt X (page - n) (previousPageCell cell.val) p) = _
        cases cell.val <;> rfl

-- ALIGN: MERGE-LEFT-COMMON-POSITION.
theorem leftPositionAt (X Y : Atlas) (x : X.Element) (page : Nat) (bound : page ≤ x.val.page) :
    ∃ p, x.val.positionAtPage page = some p ∧
      (leftElement X Y x).val.positionAtPage (page + 1) = some p := by
  let cell : ValidPageCell X Y x.val.page := ⟨.left x.val.trace, by
    obtain ⟨_, a, rfl⟩ := x
    exact ⟨.inl a.value, rfl⟩⟩
  have selected := folio_cellLookup_all X Y x.val.page cell
  have found := FolioData.ValidElement.traceValid (atlasMerge X Y).pagination.folio.valid
    (leftElement X Y x)
  simp only [FolioData.traceValid, decide_eq_true_eq, leftElement_page, leftElement_position] at found
  have head : cellPosition cell.val = x.val.position :=
    FolioData.traceHead_of_head x.trace_head
  have same : pagePosition X Y x.val.page cell.val =
      x.val.position := head
  rw [same] at selected
  have trace : (leftElement X Y x).val.trace =
      (prefixFolio X Y x.val.page).data.genuineTrace cell := Option.some.inj (found.symm.trans selected)
  obtain ⟨p, original, image⟩ := mergePrefixPositionAt X Y x.val.page cell
    (x.val.page - page) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self bound] at image
  simp only [Trace.tracePosition_eq_drop] at original image
  simp only [PageElement.positionAtPage, leftElement_page, trace, Nat.add_sub_add_right]
  exact ⟨p, original, image⟩

-- ALIGN: MERGE-LEFT-ORDER-REFLECTION.
theorem leftOrder (X Y : Atlas) (x y : X.Element) :
    PageElement.elementLT x.val y.val =
      PageElement.elementLT (leftElement X Y x).val (leftElement X Y y).val := by
  let page := min x.val.page y.val.page
  obtain ⟨a, first, firstImage⟩ := leftPositionAt X Y x page (min_le_left _ _)
  obtain ⟨b, second, secondImage⟩ := leftPositionAt X Y y page (min_le_right _ _)
  have common : page + 1 = min (leftElement X Y x).val.page (leftElement X Y y).val.page := by
    rw [leftElement_page, leftElement_page]
    unfold page
    omega
  rw [Atlas.TransposalElement.transposalOrderAt _ _ page rfl _ _ first second,
      Atlas.TransposalElement.transposalOrderAt _ _ _ common _ _ firstImage secondImage]

-- ALIGN: MERGE-RIGHT-COMMON-POSITION.
theorem rightPositionAt (X Y : Atlas) (x : Y.Element) (page : Nat) (bound : page ≤ x.val.page) :
    ∃ p, x.val.positionAtPage page = some p ∧
      (rightElement X Y x).val.positionAtPage (page + 1) = some (Ordinal.addOrdinals (componentPage X page).chain.orderType p) := by
  let cell : ValidPageCell X Y x.val.page := ⟨.right x.val.trace, by
    obtain ⟨_, a, rfl⟩ := x
    exact ⟨.inr a.value, rfl⟩⟩
  have selected := folio_cellLookup_all X Y x.val.page cell
  have found := FolioData.ValidElement.traceValid (atlasMerge X Y).pagination.folio.valid
    (rightElement X Y x)
  simp only [FolioData.traceValid, decide_eq_true_eq, rightElement_page, rightElement_position] at found
  have head : cellPosition cell.val = x.val.position :=
    FolioData.traceHead_of_head x.trace_head
  have same : pagePosition X Y x.val.page cell.val =
      Ordinal.addOrdinals (componentPage X x.val.page).chain.orderType x.val.position :=
    congrArg (Ordinal.addOrdinals _) head
  rw [same] at selected
  have trace : (rightElement X Y x).val.trace =
      (prefixFolio X Y x.val.page).data.genuineTrace cell := Option.some.inj (found.symm.trans selected)
  obtain ⟨p, original, image⟩ := mergePrefixPositionAt X Y x.val.page cell
    (x.val.page - page) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self bound] at image
  simp only [Trace.tracePosition_eq_drop] at original image
  simp only [PageElement.positionAtPage, rightElement_page, trace, Nat.add_sub_add_right]
  exact ⟨p, original, image⟩

-- ALIGN: MERGE-RIGHT-ORDER-REFLECTION.
theorem rightOrder (X Y : Atlas) (x y : Y.Element) :
    PageElement.elementLT x.val y.val =
      PageElement.elementLT (rightElement X Y x).val (rightElement X Y y).val := by
  let page := min x.val.page y.val.page
  obtain ⟨a, first, firstImage⟩ := rightPositionAt X Y x page (min_le_left _ _)
  obtain ⟨b, second, secondImage⟩ := rightPositionAt X Y y page (min_le_right _ _)
  have common : page + 1 = min (rightElement X Y x).val.page (rightElement X Y y).val.page := by
    rw [rightElement_page, rightElement_page]
    unfold page
    omega
  rw [Atlas.TransposalElement.transposalOrderAt _ _ page rfl _ _ first second,
      Atlas.TransposalElement.transposalOrderAt _ _ _ common _ _ firstImage secondImage,
      Ordinal.ordinalAddRightComparison]

end Datra.Executable.AtlasMerge
