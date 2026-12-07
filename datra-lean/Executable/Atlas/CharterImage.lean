import Executable.Atlas.Charter

namespace Datra.Executable.Charter

/-- The runtime datum stores the original value and its finite cache code;
membership is a separate decision on the actual owning occurrence. -/
abbrev RawCachedDatum {Owner : Type} (owner : AtlasAllocation Owner)
    (cell : PageElementCell) := owner.atlasDescription.cellData cell × Nat

/-- Raw cache removal retains the dependent source and datum, without requiring
an owning-cell interpretation or a canonical code. -/
abbrev RawCachedImage {Owner : Type} (owner : AtlasAllocation Owner) :=
  (source : PageElement owner.atlasDescription.pagination.pages) ×
    RawCachedDatum owner source.cell

-- ALIGN: CHARTER-IMAGE-FORGET.
def rawForgetCachedImage {Owner : Type} {owner : AtlasAllocation Owner}
    (image : RawCachedImage owner) :
    (source : PageElement owner.atlasDescription.pagination.pages) ×
      owner.atlasDescription.cellData source.cell :=
  ⟨image.1, image.2.1⟩

/-- All four executable tests are retained, including rejection before any
owning-cell interpretation. Candidate and canonicality are the original code
observations; neither replaces the trace or raw datum membership test. -/
-- ALIGN: CHARTER-CELL-MEMBERSHIP.
def rawCachedDatumValid {Owner : Type} (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (source : PageElement owner.atlasDescription.pagination.pages)
    (datum : RawCachedDatum owner source.cell) : Bool :=
  owner.toAtlas.cellTraceValid source && owner.acceptsDatum source datum.1 &&
    candidate source datum.1 datum.2 && canonical source datum.1 datum.2

theorem rawCachedDatumValid_checks {Owner : Type} (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (source : PageElement owner.atlasDescription.pagination.pages)
    (datum : RawCachedDatum owner source.cell) :
    rawCachedDatumValid owner candidate canonical source datum = true ↔
      owner.toAtlas.cellTraceValid source = true ∧ owner.acceptsDatum source datum.1 = true ∧
        candidate source datum.1 datum.2 = true ∧ canonical source datum.1 datum.2 = true := by
  simp only [rawCachedDatumValid, Bool.and_eq_true, and_assoc]

/-- Allocation observes the retained cached predicate at every raw occurrence.
The membership premise is the predicate-action constructor's checked contract;
no interpretation of an arbitrary raw payload as an owning datum is used. -/
-- ALIGN: CHARTER-ALLOCATION-NORMALIZED-MEMBERSHIP.
theorem rawCachedAllocation_normalizedMembership {Owner CachedOwner : Type}
    (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (action : AtlasMembershipAction owner.atlasDescription.pagination.pages (RawCachedDatum owner))
    [action.FolioOwner]
    (membership : action.membership = .predicate (rawCachedDatumValid owner candidate canonical))
    (laws : action.Laws)
    (source : PageElement owner.atlasDescription.pagination.pages)
    (datum : RawCachedDatum owner source.cell) :
    ((AtlasPresentation.ofAction owner.atlasDescription.pagination action laws).allocateStored
      (Owner := CachedOwner)).acceptsDatum source datum =
        rawCachedDatumValid owner candidate canonical (Atlas.normalizeElement owner.toAtlas source) datum := by
  change action.membership.accepts
    (source.normalize (owner.atlasDescription.pagination.pages.depth - 1)
      owner.atlasDescription.pagination.pages.depth) datum = _
  rw [membership]
  rfl

/-- The counit projects the original raw datum. Its acceptance follows from
the allocated cached membership equation, including normalization. -/
-- ALIGN: CHARTER-COUNIT-ALLOCATED-VALUE.
def rawCachedCounitValue {Owner : Type} (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (source : PageElement owner.atlasDescription.pagination.pages)
    (datum : RawCachedDatum owner source.cell)
    (valid : rawCachedDatumValid owner candidate canonical
      (Atlas.normalizeElement owner.toAtlas source) datum = true) :
    owner.AcceptedDatum source := by
  refine ⟨datum.1, ?_⟩
  have accepted := ((rawCachedDatumValid_checks owner candidate canonical
    (Atlas.normalizeElement owner.toAtlas source) datum).mp valid).2.1
  change owner.atlasDescription.action.acceptsAt
    (owner.atlasDescription.pagination.pages.depth - 1) owner.atlasDescription.pagination.pages.depth
    (source.normalize (owner.atlasDescription.pagination.pages.depth - 1)
      owner.atlasDescription.pagination.pages.depth) datum.1 = true at accepted
  exact (AtlasMembershipAction.acceptsAt_normalize _ _ _ _ _).symm.trans accepted

/-- Complete images use the same runtime datum predicate. -/
def rawCachedImageValid {Owner : Type} (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (image : RawCachedImage owner) : Bool :=
  rawCachedDatumValid owner candidate canonical image.1 image.2

-- ALIGN: CHARTER-IMAGE-FORGET-VALID.
theorem rawForgetCachedImage_valid {Owner : Type} (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (image : RawCachedImage owner)
    (valid : rawCachedImageValid owner candidate canonical image = true) :
    Atlas.rawTransversalImageValid owner (rawForgetCachedImage image) = true := by
  have checks := (rawCachedDatumValid_checks owner candidate canonical image.1 image.2).mp valid
  simpa only [Atlas.rawTransversalImageValid, rawForgetCachedImage, Bool.and_eq_true] using
    And.intro checks.1 checks.2.1

def normalizeRawCachedImage {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawCachedImage owner) : RawCachedImage owner :=
  ⟨Atlas.normalizeElement owner.toAtlas image.1, image.2⟩

-- ALIGN: CHARTER-IMAGE-FORGET-NORMALIZED.
theorem rawForgetCachedImage_normalized {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawCachedImage owner) :
    rawForgetCachedImage (normalizeRawCachedImage owner image) =
      ⟨Atlas.normalizeElement owner.toAtlas (rawForgetCachedImage image).1,
        (rawForgetCachedImage image).2⟩ := rfl

/-- On the owning carrier, the same operation is the full cached-data projection. -/
theorem forgetCachedData_normalized {X : Atlas} (image : (cachedAtlas X).DataElement) :
    forgetCachedData (Atlas.normalizeTransversalImage (cachedAtlas X) image) =
      Atlas.normalizeTransversalImage X (forgetCachedData image) := rfl

end Datra.Executable.Charter
