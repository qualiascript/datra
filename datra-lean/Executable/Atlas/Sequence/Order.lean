import Executable.Atlas.Sequence.Morphism
import Executable.Atlas.TransposalCommonOrder

namespace Datra.Executable.AtlasSequence

variable {count : Nat}

private theorem trace_position_shift (members : Fin count → Atlas) (i : Nat)
    (xs : List Ordinal) (offset page : Nat) (shape : xs.length = offset + page + 1) :
    ∃ p, (xs.drop offset).head? = some p ∧
      ((memberTrace members i xs).drop offset).head? = some (memberPosition (pageOrders members page) i p) := by
  induction offset generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at shape
    | cons x rest =>
      have size : rest.length = page := by simpa using shape
      exact ⟨x, rfl, by simp only [memberTrace, size, List.drop_zero, List.head?_cons]⟩
  | succ n ih =>
    cases xs with
    | nil => simp at shape
    | cons x rest =>
      simp only [List.length_cons] at shape
      rw [memberTrace]
      exact ih rest (by omega)

-- ALIGN: SEQUENCE-MEMBER-PREFIX-POSITION-AT.
theorem memberPrefixPositionAt (positive : 0 < count) (members : Fin count → Atlas)
    (page : Nat) (cell : ValidPageCell members page) (offset : Nat) (bound : offset ≤ page) :
    ∃ p, Trace.tracePosition offset cell.val.trace = some p ∧
      Trace.tracePosition offset ((nativePrefixFolio positive members page).data.genuineTrace cell) =
        some (memberPosition (pageOrders members (page - offset)) cell.val.member p) := by
  simp only [memberPrefixTrace, Trace.tracePosition_eq_drop]
  apply trace_position_shift
  obtain ⟨value, same⟩ := cell.property
  rw [← same]
  change ((members value.1).pages.traceAt page value.2).length = _
  rw [FolioData.traceAt_length]
  omega

-- ALIGN: SEQUENCE-MEMBER-COMMON-POSITION.
theorem memberPositionAt (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (x : (members i).Element) (page : Nat) (bound : page ≤ x.val.page) :
    ∃ p, x.val.positionAtPage page = some p ∧
      (memberElement positive members i x).val.positionAtPage (page + 1) =
        some (memberPosition (pageOrders members page) i.val p) := by
  rw [← rawMemberObject_indexed]
  simp only [PageElement.positionAtPage, rawMemberObject, Nat.add_sub_add_right]
  apply trace_position_shift
  rw [FolioData.ValidElement.trace_length]
  omega

-- ALIGN: SEQUENCE-MEMBER-ORDER-REFLECTION.
/-- Recover the exact common-page comparison for arbitrary depths,
including equal positions and both directions of strict comparison. -/
theorem memberOrder (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (x y : (members i).Element) :
    PageElement.elementLT x.val y.val =
      PageElement.elementLT (memberElement positive members i x).val (memberElement positive members i y).val := by
  let page := min x.val.page y.val.page
  obtain ⟨a, left, first⟩ := memberPositionAt positive members i x page (min_le_left _ _)
  obtain ⟨b, right, second⟩ := memberPositionAt positive members i y page (min_le_right _ _)
  have common : page + 1 = min (memberElement positive members i x).val.page
      (memberElement positive members i y).val.page := by
    rw [memberElement_page, memberElement_page]
    unfold page
    omega
  rw [Atlas.TransposalElement.transposalOrderAt _ _ page rfl _ _ left right,
      Atlas.TransposalElement.transposalOrderAt _ _ _ common _ _ first second, memberPosition_order]

-- ALIGN: SEQUENCE-MEMBER-NORMALIZED-IMAGE.
theorem memberNormalized (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (source : PageElement (members i).pages)
    (normal : source.normalize ((members i).pages.depth - 1) (members i).pages.depth = source)
    (target : PageElement (atlasSequence positive members).pages)
    (valid : (atlasSequence positive members).pages.traceValid target = true)
    (page : target.page = source.page + 1) :
    let depth := (atlasSequence positive members).pages.depth
    target.normalize (depth - 1) depth = target := by
  intro depth
  have height : depth = sequenceDepth members - 1 + 2 := prefixFolio_depth _ _ _
  have bound := memberDepth_bound members i
  have clamped := congrArg PageElement.page normal
  change min source.page ((members i).pages.depth - 1) = source.page at clamped
  have inside : target.page ≤ depth - 1 := by omega
  have shape := ((atlasSequence positive members).pages.traceValid_shape
    (atlasSequence positive members).pagination.folio.valid target valid).1
  have size : target.trace.length ≤ depth := by omega
  simp only [PageElement.normalize, Nat.min_eq_left inside, Trace.trimTrace_eq_drop, Int.toNat_natCast,
    Nat.sub_eq_zero_of_le size, List.drop_zero]

-- ALIGN: SEQUENCE-MEMBER-PRIMITIVE-ORDER.
theorem primitiveOrder (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (x y : (members i).TransposalElement) :
    PageElement.elementLT x.val.val y.val.val =
      PageElement.elementLT (normalizedObject (memberElement positive members i) x.val).val
        (normalizedObject (memberElement positive members i) y.val).val := by
  rw [normalizedObject, normalizedObject, x.property, y.property,
      memberElement_normalized positive members i x.val x.property,
      memberElement_normalized positive members i y.val y.property]
  exact memberOrder positive members i x.val y.val

end Datra.Executable.AtlasSequence
