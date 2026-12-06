import Executable.Atlas.CharterImage

namespace Datra.Executable.Charter

/-- The raw cache predicates need only give a unique canonical code for each
complete dependent image. Equality of scalar coordinates is insufficient. -/
-- ALIGN: CHARTER-IMAGE-FORGET-INJECTIVE.
theorem rawForgetCachedImage_injectiveOn {Owner : Type} (owner : AtlasAllocation Owner)
    (candidate canonical : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Nat → Bool)
    (canonicalUnique : ∀ source datum left right,
      canonical source datum left = true → canonical source datum right = true → left = right)
    (left right : RawCachedImage owner)
    (leftValid : rawCachedImageValid owner candidate canonical left = true)
    (rightValid : rawCachedImageValid owner candidate canonical right = true)
    (same : rawForgetCachedImage left = rawForgetCachedImage right) : left = right := by
  rcases left with ⟨source, datum, leftCode⟩
  rcases right with ⟨target, other, rightCode⟩
  have sources := congrArg Sigma.fst same
  change source = target at sources
  subst target
  have values := eq_of_heq (Sigma.mk.inj same).2
  change datum = other at values
  subst other
  simp only [rawCachedImageValid, rawCachedDatumValid, Bool.and_eq_true] at leftValid rightValid
  have codes := canonicalUnique source datum leftCode rightCode leftValid.2 rightValid.2
  subst rightCode
  rfl

end Datra.Executable.Charter
