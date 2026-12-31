import Executable.Atlas.Sequence.Transport
import Executable.Atlas.Presentation

namespace Datra.Executable.AtlasSequence

open CategoryTheory
universe u
variable {count : Nat} {Scope : Type u} {owner : Scope}

/-- The dependent member index carries the same owner as the sequence list. -/
def resolvedAt (members : Fin count → Atlas) (occurrence : PageElement owner) :
    SourceCell members → Prop
  | .origin => occurrence.page = 0
  | .member i source => source.val.page + 1 = occurrence.page ∧
      pagePosition members source.val.page ⟨i.val, source.val.trace⟩ = occurrence.position

theorem sourceCell_resolvedAt (members : Fin count → Atlas) (occurrence : PageElement owner)
    (selected : SourceCell members)
    (found : sourceCell members occurrence.page occurrence.position = some selected) :
    resolvedAt members occurrence selected := by
  cases pageEq : occurrence.page with
  | zero =>
    rw [pageEq, sourceCell, Option.some.injEq] at found
    rw [← found]
    exact pageEq
  | succ page =>
    rw [pageEq] at found
    have bound := sourceCell_present members page occurrence.position
    rw [found, Option.isSome_some] at bound
    obtain ⟨cell, lookup, position⟩ := (pageChain members page).positionSurjective occurrence.position bound.symm
    rw [sourceCell, lookup, Option.bind_some, withNativeCell_resolve, Option.some.injEq] at found
    obtain ⟨value, same⟩ := cell.property
    have encoded : encodedPageCell members page value = cell := Subtype.ext same
    rw [← found, ← encoded, resolvePageCell_encode]
    rw [pageChain_position, ← same] at position
    exact ⟨pageEq.symm, position⟩

theorem member_native (members : Fin count → Atlas) (i : Fin count) (x : (members i).Element) :
    PageCell.mk i.val x.val.trace ∈ Set.range (pageEncode members x.val.page) := by
  rcases x with ⟨_, occurrence, rfl⟩
  exact ⟨⟨i, occurrence.value⟩, rfl⟩

-- ALIGN: SEQUENCE-RESOLVED-TRANSPORT.
theorem resolvedTransport (positive : 0 < count) (members : Fin count → Atlas)
    {source target : PageElement owner} (arrow : PageElement.Arrow source target)
    (sourceValid : rawTraceValid positive members source) (targetValid : rawTraceValid positive members target)
    (fromCell toCell : SourceCell members)
    (sourceAt : resolvedAt members source fromCell) (targetAt : resolvedAt members target toCell) :
    Transport fromCell toCell := by
  have order : target.page ≤ source.page := arrow.precedes
  cases toCell with
  | origin => exact Transport.intoOrigin _
  | member j y =>
    simp only [resolvedAt] at targetAt
    cases fromCell with
    | origin => simp only [resolvedAt] at sourceAt; omega
    | member i x =>
      simp only [resolvedAt] at sourceAt
      have sourcePage : x.val.page = source.page - 1 := by omega
      have targetPage : y.val.page = target.page - 1 := by omega
      let a : ValidPageCell members (source.page - 1) :=
        ⟨⟨i.val, x.val.trace⟩, sourcePage ▸ member_native members i x⟩
      let b : ValidPageCell members (target.page - 1) :=
        ⟨⟨j.val, y.val.trace⟩, targetPage ▸ member_native members j y⟩
      have transported := arrow_nativeTransport positive members arrow sourceValid targetValid (by omega) a b
        (by simpa only [a, ← sourcePage] using sourceAt.2)
        (by simpa only [b, ← targetPage] using targetAt.2)
      simp only [a, b, nativeTransport, Bool.and_eq_true, beq_iff_eq] at transported
      obtain rfl := Fin.ext transported.1
      exact .member i ⟨by change y.val.page ≤ x.val.page; omega, transported.2⟩

abbrev rawContains {c : PageElementCell} (members : Fin count → Atlas)
    (occurrence : PageElement owner) (datum : Datum c) : Bool :=
  cellContains members occurrence.page occurrence.position datum

-- ALIGN: SEQUENCE-RAW-MEMBERSHIP-PRESERVED.
theorem rawContains_preserved {a b : PageElementCell} (positive : 0 < count) (members : Fin count → Atlas)
    {source target : PageElement owner} (arrow : PageElement.Arrow source target)
    (sourceValid : rawTraceValid positive members source) (targetValid : rawTraceValid positive members target)
    (datum : Datum a) (accepted : rawContains members source datum = true) :
    rawContains members target (retag (target := b) datum) = true := by
  obtain ⟨toCell, targetHit⟩ := Option.isSome_iff_exists.mp (occurrence_resolvable positive members target targetValid)
  cases sourceHit : sourceCell members source.page source.position with
  | none => simp [rawContains, cellContains_miss sourceHit] at accepted
  | some fromCell =>
    have transport := resolvedTransport positive members arrow sourceValid targetValid fromCell toCell
      (sourceCell_resolvedAt members source _ sourceHit) (sourceCell_resolvedAt members target _ targetHit)
    rw [rawContains, cellContains_hit targetHit, contains_retag]
    rw [rawContains, cellContains_hit sourceHit] at accepted
    exact contains_transport transport datum accepted

@[simp] theorem rawContains_retag {a b : PageElementCell} (members : Fin count → Atlas)
    (occurrence : PageElement owner) (datum : Datum a) :
    rawContains members occurrence (retag (target := b) datum) = rawContains members occurrence datum := by
  cases hit : sourceCell members occurrence.page occurrence.position with
  | none => simp [rawContains, cellContains_miss hit]
  | some selected => simp [rawContains, cellContains_hit hit]

-- ALIGN: SEQUENCE-RAW-CELL-DISJOINT.
theorem rawContains_disjoint {c : PageElementCell} (members : Fin count → Atlas)
    (first second : PageElement owner) (positive : 0 < first.page)
    (samePage : second.page = first.page) (different : second.position ≠ first.position)
    (datum : Datum c) (accepted : rawContains members first datum = true) :
    rawContains members second datum = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  cases a : sourceCell members first.page first.position with
  | none => simp [rawContains, cellContains_miss a] at accepted
  | some left =>
    cases b : sourceCell members second.page second.position with
    | none => simp [rawContains, cellContains_miss b] at other
    | some right =>
      have leftAt := sourceCell_resolvedAt members first left a
      have rightAt := sourceCell_resolvedAt members second right b
      rw [rawContains, cellContains_hit a] at accepted
      rw [rawContains, cellContains_hit b] at other
      cases left with
      | origin => simp only [resolvedAt] at leftAt; omega
      | member i x =>
        cases right with
        | origin => simp only [resolvedAt] at rightAt; omega
        | member j y =>
          simp only [resolvedAt] at leftAt rightAt
          simp only [contains, Bool.and_eq_true, beq_iff_eq] at accepted other
          have indices : i = j := Fin.ext (accepted.1.symm.trans other.1)
          subst j
          have same := (members i).cellContainsRank_samePage x y (by omega) datum.originRank accepted.2 other.2
          subst y
          exact different (rightAt.2.symm.trans leftAt.2)

-- ALIGN: SEQUENCE-RAW-DATA-INSERTION.
def rawDataMap (positive : 0 < count) (members : Fin count → Atlas)
    {source target : PageElement owner} (arrow : PageElement.Arrow source target)
    (sourceValid : rawTraceValid positive members source) (targetValid : rawTraceValid positive members target)
    (a b : PageElementCell) :
    DomanialInsertion (CellDatum (rawContains members source : Datum a → Bool))
      (CellDatum (rawContains members target : Datum b → Bool)) :=
  acceptedInsertion (rawContains members source) (rawContains members target)
    (rawContains_preserved positive members arrow sourceValid targetValid)

-- ALIGN: SEQUENCE-RAW-DATA-APPLY.
theorem rawDataMap_apply (positive : 0 < count) (members : Fin count → Atlas)
    {source target : PageElement owner} (arrow : PageElement.Arrow source target)
    (sourceValid : rawTraceValid positive members source) (targetValid : rawTraceValid positive members target)
    (a b : PageElementCell) (datum : CellDatum (rawContains members source : Datum a → Bool)) :
    ((rawDataMap positive members arrow sourceValid targetValid a b).map datum).val = retag datum.val := rfl

-- ALIGN: SEQUENCE-RAW-DATA-PREIMAGE.
theorem rawDataMap_preimage (positive : 0 < count) (members : Fin count → Atlas)
    {source target : PageElement owner} (arrow : PageElement.Arrow source target)
    (sourceValid : rawTraceValid positive members source) (targetValid : rawTraceValid positive members target)
    (a b : PageElementCell) (datum : CellDatum (rawContains members target : Datum b → Bool)) :
    ((rawDataMap positive members arrow sourceValid targetValid a b).preimage datum).map Subtype.val =
      preimageDatum (rawContains members source) datum.val :=
  (acceptedInsertion_functions _ _
    (rawContains_preserved positive members arrow sourceValid targetValid)).2 datum

-- ALIGN: SEQUENCE-RAW-ACTION.
def rawAction (positive : 0 < count) (members : Fin count → Atlas) : AtlasMembershipAction (folio positive members).data Datum :=
  AtlasMembershipAction.packagePredicate
    (PageElementDomain.ofFolio (folio positive members).data (folio positive members))
    (fun occurrence => rawContains members occurrence)
    (fun occurrence _ => rawDominion positive members occurrence.page occurrence.position occurrence.cell)
    (fun sourceValid targetValid arrow => rawDataMap positive members arrow
      (by simpa only [PageElementDomain.contains, PageElementDomain.ofFolio, FolioData.traceValid, decide_eq_true_eq, rawTraceValid, nativeFolio_eq] using sourceValid)
      (by simpa only [PageElementDomain.contains, PageElementDomain.ofFolio, FolioData.traceValid, decide_eq_true_eq, rawTraceValid, nativeFolio_eq] using targetValid) _ _)

instance rawAction_folioOwner (positive : 0 < count) (members : Fin count → Atlas) : AtlasMembershipAction.FolioOwner (rawAction positive members) :=
  ⟨(folio positive members).valid, rfl⟩

-- ALIGN: SEQUENCE-RAW-ACTION-IDENTITY.
theorem rawAction_identity (positive : 0 < count) (members : Fin count → Atlas) (source : (folio positive members).data.ValidElement)
    (datum : (rawAction positive members).membership.Carrier source.normalize.val) :
    (((rawAction positive members).normalizedMap (𝟙 source)).map datum).val = datum.val :=
  retag_self datum.val

-- ALIGN: SEQUENCE-RAW-ACTION-COMPOSITION.
theorem rawAction_composition (positive : 0 < count) (members : Fin count → Atlas) {source middle target : (folio positive members).data.ValidElement}
    (first : source ⟶ middle) (second : middle ⟶ target)
    (datum : (rawAction positive members).membership.Carrier source.normalize.val) :
    (((rawAction positive members).normalizedMap (first ≫ second)).map datum).val =
      (((rawAction positive members).normalizedMap second).map
        (((rawAction positive members).normalizedMap first).map datum)).val :=
  (retag_retag datum.val).symm

-- ALIGN: SEQUENCE-RAW-ACTION-COHERENCE.
theorem rawAction_coherence (positive : 0 < count) (members : Fin count → Atlas) (source : (folio positive members).data.ValidElement)
    (datum : (rawAction positive members).membership.Carrier source.normalize.val) :
    (((rawAction positive members).normalizedMap source.toNormalized).map datum).val = datum.val :=
  retag_self datum.val

-- ALIGN: SEQUENCE-RAW-ACTION-DISJOINT.
theorem rawAction_disjoint (positive : 0 < count) (members : Fin count → Atlas)
    {first second origin : (folio positive members).data.ValidElement}
    (samePage : second.val.page = first.val.page)
    (different : second.val.position ≠ first.val.position)
    (genuine : first.val.page ≤ (folio positive members).data.depth - 1)
    (atOrigin : origin.val.page = 0)
    (firstArrow : first ⟶ origin) (secondArrow : second ⟶ origin)
    (firstDatum : (rawAction positive members).membership.Carrier first.normalize.val)
    (secondDatum : (rawAction positive members).membership.Carrier second.normalize.val) :
    (((rawAction positive members).normalizedMap firstArrow).map firstDatum).val ≠
      (((rawAction positive members).normalizedMap secondArrow).map secondDatum).val := by
  by_cases atZero : first.val.page = 0
  · have firstPosition := FolioData.ValidElement.positionAtPage_arrow firstArrow
    have secondPosition := FolioData.ValidElement.positionAtPage_arrow secondArrow
    simp only [PageElement.positionAtPage, atOrigin, atZero, samePage, Nat.sub_self,
      List.drop_zero, first.trace_head, second.trace_head, Option.some.injEq] at firstPosition secondPosition
    exact (different (secondPosition.trans firstPosition.symm)).elim
  · intro same
    change retag (target := origin.normalize.val.cell) firstDatum.val = retag secondDatum.val at same
    have excluded := rawContains_disjoint members first.normalize.val second.normalize.val
      (by change 0 < min first.val.page ((folio positive members).data.depth - 1)
          rw [Nat.min_eq_left genuine]
          omega)
      (congrArg (fun n => min n ((folio positive members).data.depth - 1)) samePage)
      different firstDatum.val firstDatum.property
    have accepted : rawContains members second.normalize.val
        (retag (target := origin.normalize.val.cell) secondDatum.val) = true := by
      rw [rawContains_retag]
      exact secondDatum.property
    rw [← same, rawContains_retag, excluded] at accepted
    contradiction

theorem rawAction_laws (positive : 0 < count) (members : Fin count → Atlas) : (rawAction positive members).Laws where
  identity := rawAction_identity positive members
  composition := rawAction_composition positive members
  coherence := rawAction_coherence positive members
  disjoint samePage different genuine atOrigin firstArrow secondArrow firstDatum secondDatum :=
    rawAction_disjoint positive members samePage.symm (Ne.symm different) genuine atOrigin
      firstArrow secondArrow firstDatum secondDatum

-- ALIGN: SEQUENCE-RAW-PRESENTATION.
def rawPresentation (positive : 0 < count) (members : Fin count → Atlas) : AtlasPresentation :=
  AtlasPresentation.ofAction (pagination positive members) (rawAction positive members) (rawAction_laws positive members)

/-- A fresh scope retains both the exact allocated folio and the action
including its predicate, cell Dominions and both directions of each map. -/
-- ALIGN: SEQUENCE-ALLOCATED-ACTION.
theorem allocatedAction (positive : 0 < count) (members : Fin count → Atlas) (owner : Type) :
    let allocated := (rawPresentation positive members).allocateStored (Owner := owner)
    allocated.atlasDescription.pagination = pagination positive members ∧
      allocated.atlasDescription.action = rawAction positive members := ⟨rfl, rfl⟩

/-- Interpret the same stored presentation on accepted data. -/
-- ALIGN: SEQUENCE-RAW-ATLAS-CONSTRUCTION.
def rawAtlas (positive : 0 < count) (members : Fin count → Atlas) : Atlas :=
  (rawPresentation positive members).allocate

/-- Resolving any valid occurrence agrees with its stored cell, even when
testing a datum carried at the other end of an arrow. -/
theorem rawContains_stored (positive : 0 < count) (members : Fin count → Atlas)
    (source : (pagination positive members).Element) {cell : PageElementCell} (datum : Datum cell) :
    rawContains members source.val datum =
      contains (resolveStoredElement positive members source) datum := by
  have h := cellContains_stored positive members source.occurrence datum
  change cellContains members source.occurrence.toRaw.page source.occurrence.toRaw.position datum = _ at h
  rw [FolioData.ValidElement.occurrence_toRaw] at h
  exact h

theorem rawAcceptedCell_iff (positive : 0 < count) (members : Fin count → Atlas)
    {cell : PageElementCell} (datum : Datum cell) :
    (rawAction positive members).AcceptedCell cell datum ↔ datum.Valid positive members := by
  constructor
  · rintro ⟨source, same, accepted⟩
    subst cell
    exact (cellContains_valid positive members source.normalize datum).mp accepted
  · rintro ⟨source, same, accepted⟩
    subst cell
    exact ⟨source, rfl, (cellContains_valid positive members source.normalize datum).mpr
      ⟨source, rfl, accepted⟩⟩

/-- The two carriers have identical tags and origin ranks. -/
def rawIndexedEquiv (positive : 0 < count) (members : Fin count → Atlas) (cell : PageElementCell) :
    (rawAtlas positive members).cellData cell ≃ IndexedDatum positive members cell where
  toFun datum := ⟨datum.val, (rawAcceptedCell_iff positive members datum.val).mp datum.property⟩
  invFun datum := ⟨datum.val, (rawAcceptedCell_iff positive members datum.val).mpr datum.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rawIndexed_rank (positive : 0 < count) (members : Fin count → Atlas)
    (source : (pagination positive members).Element)
    (datum : (rawAtlas positive members).cellData source.val.cell) :
    ((rawAtlas positive members).dataAt source).rank datum =
      ((atlasSequence positive members).dataAt source).rank
        (rawIndexedEquiv positive members source.val.cell datum) :=
  AtlasMembershipAction.canonical_rank (pagination positive members) (rawAction positive members)
    (rawAction_laws positive members) source datum

theorem rawIndexed_map (positive : 0 < count) (members : Fin count → Atlas)
    {source target : (pagination positive members).Element} (arrow : source ⟶ target)
    (datum : (rawAtlas positive members).cellData source.val.cell) :
    rawIndexedEquiv positive members target.val.cell
        (((rawAtlas positive members).data.action.normalizedMap arrow).map datum) =
      ((atlasSequence positive members).data.action.normalizedMap arrow).map
        (rawIndexedEquiv positive members source.val.cell datum) := by
  apply Subtype.ext
  exact AtlasMembershipAction.canonical_map (pagination positive members) (rawAction positive members)
    (rawAction_laws positive members) arrow datum

theorem indexedDominion_unrank (positive : 0 < count) (members : Fin count → Atlas)
    (source : (pagination positive members).Element) (n : Nat) :
    ((indexedDominion positive members source).unrank n).map Subtype.val =
      lookupDatum count (contains (resolveStoredElement positive members source)) n := by
  simp [indexedDominion, Dominion.reindex, indexedDatumEquiv, dominionAt, Option.map_map, Function.comp_def]

/-- Equality of the entire decoder includes gaps in the member's rank image. -/
theorem rawIndexed_unrank (positive : 0 < count) (members : Fin count → Atlas)
    (source : (pagination positive members).Element) (n : Nat) :
    (((rawAtlas positive members).dataAt source).unrank n).map Subtype.val =
      (((atlasSequence positive members).dataAt source).unrank n).map Subtype.val := by
  refine (AtlasMembershipAction.canonical_unrank (pagination positive members)
    (rawAction positive members) (rawAction_laws positive members) source n).trans ?_
  change ((rawDominion positive members source.normalize.val.page source.normalize.val.position
      source.normalize.val.cell).unrank n).map Subtype.val =
    ((indexedDominion positive members source.normalize).unrank n).map Subtype.val
  rw [(rawDominion_functions positive members _ _ _).2, indexedDominion_unrank]
  congr 1
  funext value
  exact rawContains_stored positive members source.normalize value

theorem indexedDataMap_preimage {positive : 0 < count} {members : Fin count → Atlas}
    {source target : (pagination positive members).Element} (arrow : source ⟶ target)
    (datum : IndexedDatum positive members target.val.cell) :
    ((indexedDataMap arrow).preimage datum).map Subtype.val =
      preimageDatum (contains (resolveStoredElement positive members source)) datum.val := by
  unfold indexedDataMap DomanialInsertion.reindex
  rw [Option.map_map]
  unfold dataMap
  exact (acceptedInsertion_functions _ _ _).2 _

theorem rawTraceValid_normalize (positive : 0 < count) (members : Fin count → Atlas)
    (source : (pagination positive members).Element) :
    rawTraceValid positive members source.normalize.val := by
  simpa only [rawTraceValid, nativeFolio_eq, FolioData.traceValid, decide_eq_true_eq] using
    source.normalize.traceValid (folio positive members).valid

/-- The source test agrees even for target data outside the arrow's image. -/
theorem rawIndexed_preimage (positive : 0 < count) (members : Fin count → Atlas)
    {source target : (pagination positive members).Element} (arrow : source ⟶ target)
    (datum : (rawAtlas positive members).cellData target.val.cell) :
    (((rawAtlas positive members).data.action.normalizedMap arrow).preimage datum).map Subtype.val =
      (((atlasSequence positive members).data.action.normalizedMap arrow).preimage
        (rawIndexedEquiv positive members target.val.cell datum)).map Subtype.val := by
  refine (AtlasMembershipAction.canonical_preimage (pagination positive members)
    (rawAction positive members) (rawAction_laws positive members) arrow datum).trans ?_
  change ((rawDataMap positive members (FolioData.ValidElement.normalizeArrow arrow)
      (rawTraceValid_normalize positive members source) (rawTraceValid_normalize positive members target)
      _ _).preimage _).map Subtype.val =
    ((indexedDataMap (FolioData.ValidElement.normalizeArrow arrow)).preimage _).map Subtype.val
  rw [rawDataMap_preimage, indexedDataMap_preimage]
  congr 1
  funext value
  exact rawContains_stored positive members source.normalize value

noncomputable def rawRankComparison (positive : 0 < count) (members : Fin count → Atlas) :
    (rawAtlas positive members).RankComparison
      (Datra.Semantics.sequenceAtlas positive (fun i => (members i).toSemantics)) where
  folio := finiteComparison positive members
  dataEquiv source :=
    (rawIndexedEquiv positive members
      ((FolioData.ValidElement.fromFinite (pagination positive members).pages).obj source).val.cell).trans
      (finiteDataEquiv positive members source)
  data_rank source datum :=
    (finiteDataEquiv_rank positive members source _).trans
      (rawIndexed_rank positive members
        ((FolioData.ValidElement.fromFinite (pagination positive members).pages).obj source) datum).symm
  source_map_rank _ datum := retag_rank count datum.val
  target_map_rank _ _ := rfl

-- ALIGN: SEQUENCE-RAW-ATLAS-INTERPRETATION.
noncomputable def rawInterpretationIso (positive : 0 < count) (members : Fin count → Atlas) :
    (rawAtlas positive members).toSemantics ≅
      Datra.Semantics.sequenceAtlas positive (fun i => (members i).toSemantics) :=
  (rawRankComparison positive members).iso

end Datra.Executable.AtlasSequence
