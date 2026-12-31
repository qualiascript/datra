import Executable.Atlas.Sequence.InclusionData
import Executable.Atlas.Sequence.DataInterpretation

namespace Datra.Executable.AtlasSequence
open CategoryTheory

variable {count : Nat} {R : Type*}

/-- Elimination keeps the actual member, including its chosen carrier and inverse. -/
def withMember (member : Member) (use : Atlas → R) : R := use member.atlas

-- ALIGN: SEQUENCE-MEMBER-OBSERVE.
theorem withMember_observe (owner : Atlas) (use : Atlas → R) :
    withMember ⟨owner⟩ use = use owner := rfl

-- ALIGN: SEQUENCE-MEMBER-LOOKUP-BOUND.
theorem memberAt_present (members : List Member) (i : Nat) :
    members[i]?.isSome = true ↔ i < members.length := by simp

def withMemberAt (members : List Member) (i : Nat) (use : Atlas → R) : Option R :=
  members[i]?.map (fun m => withMember m use)

-- ALIGN: SEQUENCE-MEMBER-LOOKUP-HIT.
theorem withMemberAt_hit {members : List Member} {i : Nat} {owner : Atlas}
    (selected : members[i]? = some ⟨owner⟩) (use : Atlas → R) :
    withMemberAt members i use = some (use owner) := by
  simp [withMemberAt, selected, withMember]

-- ALIGN: SEQUENCE-MEMBER-LOOKUP-MISS.
theorem withMemberAt_miss (members : List Member) (i : Nat) (use : Atlas → R) :
    withMemberAt members i use = none ↔ members.length ≤ i := by
  simp [withMemberAt]

-- ALIGN: SEQUENCE-MEMBER-LOOKUP-OWNER.
theorem withMemberAt_native (members : Fin count → Atlas) (i : Fin count) (use : Atlas → R) :
    withMemberAt (nativeMembers members) i.val use = some (use (members i)) := by
  apply withMemberAt_hit
  simp [nativeMembers]

variable {cell : PageElementCell}

/-- The origin first selects the member by tag. Even a successful selection
can fail to decode the requested rank in that member's extent. -/
def extentContains (members : List Member) (index rank : Nat) : Bool :=
  (withMemberAt members index (fun owner => owner.extentContainsRank rank)).getD false

-- ALIGN: SEQUENCE-EXTENT-SELECTED.
theorem extentContains_selected (members : Fin count → Atlas) (i : Fin count) (rank : Nat) :
    extentContains (nativeMembers members) i.val rank = (members i).extentContainsRank rank := by
  rw [extentContains, withMemberAt_native]
  rfl

-- ALIGN: SEQUENCE-EXTENT-MISS.
theorem extentContains_miss (members : List Member) {index : Nat} (miss : members.length ≤ index)
    (rank : Nat) : extentContains members index rank = false := by
  rw [extentContains, (withMemberAt_miss members index _).mpr miss]
  rfl

-- ALIGN: SEQUENCE-ORIGIN-CONTAINS.
theorem origin_contains (members : Fin count → Atlas) (datum : Datum cell) :
    extentContains (nativeMembers members) datum.member datum.originRank =
      contains (SourceCell.origin (members := members)) datum := by
  simp only [contains]
  split
  · rename_i h
    exact extentContains_selected members ⟨datum.member, h⟩ _
  · apply extentContains_miss
    simpa [nativeMembers] using Nat.le_of_not_lt (by assumption : ¬datum.member < count)

/-- A raw position may be off the component page. Successful positions
open the dependent occurrence through the native trace eliminator. -/
def sourceCell (members : Fin count → Atlas) : Nat → Ordinal → Option (SourceCell members)
  | 0, _ => some .origin
  | n + 1, pos => ((pageChain members n).lookup pos).bind fun selected =>
      withNativeCell members n selected (fun i x _ _ => .member i x)

-- ALIGN: SEQUENCE-POSITION-RESOLVABLE.
theorem sourceCell_present (members : Fin count → Atlas) (n : Nat) (pos : Ordinal) :
    (sourceCell members (n + 1) pos).isSome =
      Ordinal.ordinalLT pos (ChainSequence.orderSum (pageOrders members n)) := by
  rw [sourceCell, pageChain_lookup, ← pageLookup_isSome]
  cases pageLookup members n pos with
  | none => rfl
  | some selected => simp only [Option.bind_some, withNativeCell_resolve, Option.isSome_some]

-- ALIGN: SEQUENCE-SELECTION-MEMBER.
theorem sourceCell_member (members : Fin count → Atlas) (i : Fin count)
    (s : (members i).pages.Occurrence) :
    sourceCell members (s.page + 1)
      (Ordinal.addOrdinals (ChainSequence.prefixOrder (pageOrders members s.page) i.val) s.toRaw.position) =
      some (.member i (FolioData.ValidElement.ofOccurrence s)) := by
  let value : PageValue members s.page := ⟨i, s.value⟩
  change sourceCell members (s.page + 1) ((componentSum members s.page).position value) = _
  rw [sourceCell, pageChain_lookup, pageLookup, resolvePosition_position]
  simp only [Option.map_some, Option.bind_some, withNativeCell_resolve, resolvePageCell]
  rw [decodedPageCell_encode]

-- ALIGN: SEQUENCE-SELECTION-OCCURRENCE.
theorem sourceCell_occurrence (positive : 0 < count) (members : Fin count → Atlas)
    (s : (pagination positive members).pages.Occurrence) :
    sourceCell members s.page s.toRaw.position = some (resolveOccurrence positive members s) := by
  obtain ⟨src, rfl⟩ := (occurrenceEquiv positive members).symm.surjective s
  change sourceCell members (sourceOccurrence positive members src).page
    (sourceOccurrence positive members src).toRaw.position = some (resolveOccurrence positive members
      (sourceOccurrence positive members src))
  rw [resolve_sourceOccurrence]
  cases src with
  | origin => rfl
  | member i x =>
    rw [sourceOccurrence, memberOccurrence_page, memberOccurrence_position, sourceCell_member,
        FolioData.ValidElement.ofOccurrence_occurrence]

def cellContains (members : Fin count → Atlas) (page : Nat) (pos : Ordinal) (datum : Datum cell) : Bool :=
  match sourceCell members page pos with
  | none => false
  | some .origin => extentContains (nativeMembers members) datum.member datum.originRank
  | some (.member i x) => datum.member == i.val && (members i).cellContainsRank x datum.originRank

-- ALIGN: SEQUENCE-RESOLVED-MISS.
theorem cellContains_miss {members : Fin count → Atlas} {page : Nat} {pos : Ordinal}
    (miss : sourceCell members page pos = none) (datum : Datum cell) :
    cellContains members page pos datum = false := by simp [cellContains, miss]

-- ALIGN: SEQUENCE-RESOLVED-HIT.
theorem cellContains_hit {members : Fin count → Atlas} {page : Nat} {pos : Ordinal}
    {selected : SourceCell members} (hit : sourceCell members page pos = some selected)
    (datum : Datum cell) : cellContains members page pos datum = contains selected datum := by
  rw [cellContains, hit]
  cases selected with
  | origin => exact origin_contains members datum
  | member => rfl

-- ALIGN: SEQUENCE-RAW-MEMBERSHIP-STORED.
/-- Runtime resolution uses the actual padded page. The stored semantic
cell clamps that page, without changing the admissible ranks. -/
theorem cellContains_stored (positive : 0 < count) (members : Fin count → Atlas)
    (s : (pagination positive members).pages.Occurrence) (datum : Datum cell) :
    cellContains members s.page s.toRaw.position datum =
      contains (resolveStoredOccurrence positive members s) datum := by
  rw [cellContains_hit (sourceCell_occurrence positive members s)]
  obtain ⟨src, rfl⟩ := (occurrenceEquiv positive members).symm.surjective s
  change contains (resolveOccurrence positive members (sourceOccurrence positive members src)) datum =
    contains (resolveStoredOccurrence positive members (sourceOccurrence positive members src)) datum
  cases src with
  | origin => rw [resolveStored_bounded positive members _ (Nat.zero_le _)]
  | member i x =>
    rw [resolve_sourceOccurrence]
    have stored := resolveStoredElement_member positive members i x
    rw [resolveStoredElement, memberElement, FolioData.ValidElement.occurrence_ofOccurrence] at stored
    rw [sourceOccurrence, stored]
    simp only [contains, clampedElement_containsRank]

-- ALIGN: SEQUENCE-RAW-MEMBERSHIP-VALID.
theorem cellContains_valid (positive : 0 < count) (members : Fin count → Atlas)
    (s : (pagination positive members).Element) (datum : Datum s.val.cell) :
    cellContains members s.val.page s.val.position datum = true ↔ datum.Valid positive members := by
  have h := cellContains_stored positive members s.occurrence datum
  change cellContains members s.occurrence.toRaw.page s.occurrence.toRaw.position datum = _ at h
  rw [FolioData.ValidElement.occurrence_toRaw] at h
  rw [h, Datum.valid_iff]
  rfl

-- ALIGN: SEQUENCE-RAW-MEMBERSHIP-FINITE.
/-- Test the raw operation directly against the finite semantic data object,
including out-of-range tags and ranks outside the selected image. -/
theorem cellContains_finite (positive : 0 < count) (members : Fin count → Atlas)
    (s : (atlasSequence positive members).toSemantics.El)
    (datum : Datum ((FolioData.ValidElement.fromFinite (pagination positive members).pages).obj s).val.cell) :
    let raw := (FolioData.ValidElement.fromFinite (pagination positive members).pages).obj s
    cellContains members raw.val.page raw.val.position datum = true ↔ datum.member < count ∧
      ∃ x : (Datra.Semantics.sequenceAtlas positive (fun i => (members i).toSemantics)).Da.obj
          (finiteElementEquiv positive members s),
        ((Datra.Semantics.sequenceAtlas positive (fun i => (members i).toSemantics)).Da.obj
          (finiteElementEquiv positive members s)).toDom.rank x = datumRank count datum :=
  (cellContains_valid positive members _ datum).trans (finiteDatum_valid_iff positive members s datum)

-- ALIGN: SEQUENCE-SELECTION-EXACT.
theorem sourceCell_selected (members : Fin count → Atlas) (i : Fin count)
    (source : (members i).Element) :
    (nativeMembers members)[i.val]? = some ⟨members i⟩ ∧
      sourceCell members (source.val.page + 1)
        (Ordinal.addOrdinals (ChainSequence.prefixOrder (pageOrders members source.val.page) i.val)
          source.val.position) = some (.member i source) := by
  refine ⟨by simp [nativeMembers], ?_⟩
  have h := sourceCell_member members i source.occurrence
  change sourceCell members (source.occurrence.toRaw.page + 1)
    (Ordinal.addOrdinals (ChainSequence.prefixOrder (pageOrders members source.occurrence.toRaw.page) i.val)
      source.occurrence.toRaw.position) = _ at h
  rwa [FolioData.ValidElement.occurrence_toRaw, FolioData.ValidElement.ofOccurrence_occurrence] at h

-- ALIGN: SEQUENCE-DATUM-DOMINION-FUNCTIONS.
theorem lookupDominion_functions (positive : 0 < count) (accepts : Datum cell → Bool) :
    (∀ x, (lookupDominion count positive accepts).rank x = datumRank count x.val) ∧
    (∀ n, ((lookupDominion count positive accepts).unrank n).map Subtype.val = lookupDatum count accepts n) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro n
  simp [lookupDominion, Option.map_map]

-- ALIGN: SEQUENCE-DATUM-INSERTION-FUNCTIONS.
theorem acceptedInsertion_functions {source target : PageElementCell}
    (fromCell : Datum source → Bool) (toCell : Datum target → Bool)
    (preserves : ∀ x, fromCell x = true → toCell (retag x) = true) :
    (acceptedInsertion fromCell toCell preserves).map = mapDatum fromCell toCell preserves ∧
    ∀ y, ((acceptedInsertion fromCell toCell preserves).preimage y).map Subtype.val =
      preimageDatum fromCell y.val := by
  refine ⟨rfl, ?_⟩
  intro y
  unfold acceptedInsertion preimageDatum
  split <;> simp_all

-- ALIGN: SEQUENCE-MEMBER-COUNT.
theorem memberCount_native (members : Fin count → Atlas) :
    (nativeMembers members).length = count := by simp [nativeMembers]

-- ALIGN: SEQUENCE-MEMBERSHIP-BOUND.
theorem cellContains_bound {members : Fin count → Atlas} {page : Nat} {pos : Ordinal} {x : Datum cell}
    (accepted : cellContains members page pos x = true) : x.member < count := by
  cases h : sourceCell members page pos with
  | none => simp [cellContains_miss h] at accepted
  | some selected => exact contains_bounded selected x ((cellContains_hit h x).symm.trans accepted)

-- ALIGN: SEQUENCE-RAW-DOMINION.
/-- The actual raw decoder uses the requested position even on a padded page.
The bound in the underlying Dominion follows from cell membership alone. -/
def rawDominion (positive : 0 < count) (members : Fin count → Atlas) (page : Nat) (pos : Ordinal)
    (c : PageElementCell) : Dominion (CellDatum (cellContains members page pos : Datum c → Bool)) where
  rank x := datumRank count x.val
  unrank n := ((lookupDominion count positive (cellContains members page pos : Datum c → Bool)).unrank n).map
    (fun x => ⟨x.val, x.property.2⟩)
  coherence x := by
    have h := (lookupDominion count positive (cellContains members page pos : Datum c → Bool)).coherence
      ⟨x.val, cellContains_bound x.property, x.property⟩
    rw [show datumRank count x.val =
      (lookupDominion count positive (cellContains members page pos : Datum c → Bool)).rank
        ⟨x.val, cellContains_bound x.property, x.property⟩ from rfl, h]
    rfl

-- ALIGN: SEQUENCE-RAW-DOMINION-FUNCTIONS.
theorem rawDominion_functions (positive : 0 < count) (members : Fin count → Atlas)
    (page : Nat) (pos : Ordinal) (c : PageElementCell) :
    (∀ x, (rawDominion positive members page pos c).rank x = datumRank count x.val) ∧
    ∀ n, ((rawDominion positive members page pos c).unrank n).map Subtype.val =
      lookupDatum count (cellContains members page pos : Datum c → Bool) n := by
  refine ⟨fun _ => rfl, ?_⟩
  intro n
  simp [rawDominion, lookupDominion, Option.map_map]

-- ALIGN: SEQUENCE-RAW-DOMINION-STORED.
theorem rawDominion_stored (positive : 0 < count) (members : Fin count → Atlas)
    (s : (pagination positive members).pages.Occurrence) (c : PageElementCell) (n : Nat) :
    ((rawDominion positive members s.page s.toRaw.position c).unrank n).map Subtype.val =
      ((dominionAt positive (resolveStoredOccurrence positive members s) c).unrank n).map Subtype.val := by
  rw [(rawDominion_functions positive members _ _ _).2]
  simp [dominionAt, Option.map_map, Function.comp_def, lookupDatum, cellContains_stored]

-- ALIGN: SEQUENCE-MEMBER-RAW-IMAGE.
def rawMemberImage {α : Type*} {c : PageElementCell} (i : Nat) (ranks : DomanialInsertion α Nat)
    (x : α) : Datum c := ⟨i, ranks.map x⟩

-- ALIGN: SEQUENCE-MEMBER-RAW-PREIMAGE.
def rawMemberPreimage {α : Type*} {c : PageElementCell} (i : Nat) (ranks : DomanialInsertion α Nat)
    (y : Datum c) : Option α :=
  if y.member == i then ranks.preimage y.originRank else none

-- ALIGN: SEQUENCE-MEMBER-RANK-ROUNDTRIP.
theorem memberRank_roundtrip {α : Type*} (i : Nat) (ranks : DomanialInsertion α Nat)
    (c : PageElementCell) (x : α) :
    rawMemberPreimage i ranks (rawMemberImage (c := c) i ranks x) = some x := by
  simp only [rawMemberImage, rawMemberPreimage, beq_self_eq_true, ↓reduceIte]
  exact ranks.leftInverse x

-- ALIGN: SEQUENCE-MEMBER-RANK-INSERTION.
/-- Allow every query at the inverse, including other members and unused codes. -/
def memberRankInsertion {α : Type*} (i : Nat) (ranks : DomanialInsertion α Nat) (c : PageElementCell) :
    DomanialInsertion α (Datum c) where
  map := rawMemberImage i ranks
  preimage := rawMemberPreimage i ranks
  leftInverse := memberRank_roundtrip i ranks c

-- ALIGN: SEQUENCE-MEMBER-RAW-INSERTION.
def rawMemberComponent (i : Nat) (owner : Atlas) (source : owner.Element) (c : PageElementCell) :
    DomanialInsertion (owner.cellData source.val.cell) (Datum c) :=
  memberRankInsertion i (owner.cellOriginRankInsertion source) c

-- ALIGN: SEQUENCE-MEMBER-SELECTED-IMAGE.
theorem rawMemberComponent_image {members : Fin count → Atlas} {page : Nat} {pos : Ordinal}
    {i : Fin count} {source : (members i).Element}
    (hit : sourceCell members page pos = some (.member i source))
    (c : PageElementCell) (x : (members i).cellData source.val.cell) :
    cellContains members page pos ((rawMemberComponent i.val (members i) source c).map x) = true ∧
      (rawMemberComponent i.val (members i) source c).map x =
        ((memberComponent members i source c).map x).val := by
  rw [cellContains_hit hit]
  exact ⟨((memberComponent members i source c).map x).property, rfl⟩

-- ALIGN: SEQUENCE-MEMBER-RAW-NATURALITY.
theorem rawMemberComponent_naturality (i : Nat) (owner : Atlas) {source target : owner.Element}
    (arrow : source ⟶ target) (a b : PageElementCell) (x : owner.cellData source.val.cell) :
    retag ((rawMemberComponent i owner source a).map x) =
      (rawMemberComponent i owner target b).map ((owner.data.action.normalizedMap arrow).map x) :=
  congrArg (Datum.mk i) (owner.cellOriginRankInsertion_map_arrow arrow x).symm

-- ALIGN: SEQUENCE-MEMBER-RAW-INDEXED.
/-- Restricting to indexed values changes neither the forward tag nor the inverse. -/
theorem rawMemberComponent_indexed (positive : 0 < count) (members : Fin count → Atlas)
    (i : Fin count) (source : (members i).Element) :
    let raw := rawMemberComponent i.val (members i) source (memberElement positive members i source).val.cell
    let checked := memberIndexedComponent positive members i source
    (∀ x, raw.map x = (checked.map x).val) ∧ (∀ y, checked.preimage y = raw.preimage y.val) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end Datra.Executable.AtlasSequence
