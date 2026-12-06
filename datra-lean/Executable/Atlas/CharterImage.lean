import Executable.Atlas.Charter

namespace Datra.Executable.Charter

/-- Raw cache removal retains the dependent source and datum, without requiring
an owning-cell interpretation or a canonical code. -/
abbrev RawCachedImage {Owner : Type} (owner : AtlasAllocation Owner) :=
  (source : PageElement owner.atlasDescription.pagination.pages) ×
    owner.atlasDescription.cellData source.cell × Nat

-- ALIGN: CHARTER-IMAGE-FORGET.
def rawForgetCachedImage {Owner : Type} {owner : AtlasAllocation Owner}
    (image : RawCachedImage owner) :
    (source : PageElement owner.atlasDescription.pagination.pages) ×
      owner.atlasDescription.cellData source.cell :=
  ⟨image.1, image.2.1⟩

/-- The two cache tests are the candidate and canonical-code observations.
The raw owner/membership tests remain separate from dependent interpretation. -/
def rawCachedImageValid {Owner : Type} (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (image : RawCachedImage owner) : Bool :=
  owner.toAtlas.cellTraceValid image.1 && owner.acceptsDatum image.1 image.2.1 &&
    candidate image.1 image.2.1 image.2.2 && canonical image.1 image.2.1 image.2.2

-- ALIGN: CHARTER-IMAGE-FORGET-VALID.
theorem rawForgetCachedImage_valid {Owner : Type} (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (image : RawCachedImage owner)
    (valid : rawCachedImageValid owner candidate canonical image = true) :
    Atlas.rawTransversalImageValid owner (rawForgetCachedImage image) = true := by
  simp only [rawCachedImageValid, Bool.and_eq_true] at valid
  simpa only [Atlas.rawTransversalImageValid, rawForgetCachedImage, Bool.and_eq_true] using valid.1.1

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
