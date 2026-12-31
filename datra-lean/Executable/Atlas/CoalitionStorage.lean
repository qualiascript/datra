import Executable.Atlas.RawCoalition

namespace Datra.Executable.Atlas.RawCoalitionData

variable {Owner : Type} {owner : AtlasAllocation Owner}

/-- The private Eq and Show instances read only the cached origin rank.
The charted code used by coalitionUnrank has a separate meaning. -/
def equal (x y : RawCoalitionData owner) : Bool := x.originRank == y.originRank

def display (x : RawCoalitionData owner) : String :=
  "CoalitionElement " ++ toString x.originRank

theorem equal_iff (x y : RawCoalitionData owner) :
    equal x y = true ↔ x.originRank = y.originRank := beq_iff_eq

theorem display_of_equal (x y : RawCoalitionData owner) (same : equal x y = true) :
    x.display = y.display := by
  rw [display, display, (equal_iff x y).mp same]

/-- Viewing and eliminating the private constructor exposes the same dependent
pair for every raw record, regardless of what its two caches contain. -/
theorem withElement_view {Result : Sort*} (x : RawCoalitionData owner)
    (use : ∀ s : PageElement owner.atlasDescription.pagination.pages,
      owner.atlasDescription.cellData s.cell → Result) :
    x.withElement use = use x.view.1 x.view.2 := rfl

theorem rebuild (x : RawCoalitionData owner) :
    (⟨x.view.1, x.view.2, x.code, x.originRank⟩ : RawCoalitionData owner) = x := rfl

theorem certified_observations (x y : RawCoalitionData owner) (hx : x.Valid) (hy : y.Valid) :
    x.originRank = (x.toCanonical hx).rank ∧
    x.code = coalitionElementCode (x.toCanonical hx).val ∧
    equal x y = CertifiedCoalitionElement.equal (x.toCanonical hx) (y.toCanonical hy) :=
  ⟨rfl, rfl, rfl⟩

/-- The certified equality law also identifies the entire private record. -/
theorem equal_iff_record (x y : RawCoalitionData owner) (hx : x.Valid) (hy : y.Valid) :
    equal x y = true ↔ x = y := by
  rw [equal_iff]
  constructor
  · intro ranks
    have same := CertifiedCoalitionElement.ext_rank (x.toCanonical hx) (y.toCanonical hy) ranks
    exact Subtype.mk.inj ((canonicalEquiv owner).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) same)
  · exact congrArg originRank

theorem code_iff_record (x y : RawCoalitionData owner) (hx : x.Valid) (hy : y.Valid) :
    x.code = y.code ↔ x = y := by
  constructor
  · intro codes
    have found := decode_roundtrip x hx
    rw [codes, decode_roundtrip y hy] at found
    exact (Option.some.inj found).symm
  · exact congrArg code

/-- The two scalar observations distinguish the same certified values even
when a charted code is numerically different from the uncharted rank. -/
theorem equal_iff_code (x y : RawCoalitionData owner) (hx : x.Valid) (hy : y.Valid) :
    equal x y = true ↔ x.code = y.code :=
  (equal_iff_record x y hx hy).trans (code_iff_record x y hx hy).symm

/-- Neither cache can be recovered from an unchecked stored pair. Even with
the original owning source and accepted datum, the validity checks matter. -/
theorem independent_caches (x : RawCoalitionData owner) (hx : x.Valid) :
    let wrongCode := {x with code := x.code + 1}
    let wrongRank := {x with originRank := x.originRank + 1}
    wrongCode.SourceInvariant ∧ wrongRank.SourceInvariant ∧
    wrongCode.view = x.view ∧ wrongRank.view = x.view ∧
    equal wrongCode x = true ∧ wrongCode.display = x.display ∧ wrongCode.code ≠ x.code ∧
    equal wrongRank x = false ∧ wrongRank.code = x.code ∧
    ¬wrongCode.Valid ∧ ¬wrongRank.Valid := by
  intro wrongCode wrongRank
  have source := sourceInvariant_of_valid x hx
  have codeDiff : wrongCode.code ≠ x.code := Nat.succ_ne_self _
  have rankDiff : wrongRank.originRank ≠ x.originRank := Nat.succ_ne_self _
  have same : equal wrongCode x = true := (equal_iff _ _).mpr rfl
  refine ⟨⟨source.origin, source.accepts⟩, ⟨source.origin, source.accepts⟩, rfl, rfl,
    same, display_of_equal _ _ same, codeDiff, ?_, rfl, ?_, ?_⟩
  · exact Bool.eq_false_iff.mpr (fun h => rankDiff ((equal_iff _ _).mp h))
  · intro valid
    exact codeDiff (congrArg code ((equal_iff_record wrongCode x valid hx).mp same))
  · intro valid
    exact rankDiff (congrArg originRank ((code_iff_record wrongRank x valid hx).mp rfl))

end Datra.Executable.Atlas.RawCoalitionData
