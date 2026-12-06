import Executable.Atlas.CharterMap
import Executable.Atlas.WitnessProjection

namespace Datra.Executable.Charter

/-- Elimination preserves the raw membership predicate even outside the trace
domain. Equality of complete raw owners is stronger than semantic ownership. -/
-- ALIGN: CHARTER-WITNESS-RAW-DOMAIN.
theorem rawWitnessDomainAt (witnessOwner owner : RawAtlasOwner) (same : witnessOwner = owner)
    (source : PageElement witnessOwner.pagination.pages) (target : PageElement owner.pagination.pages)
    (sameSource : HEq source target)
    (datum : witnessOwner.cellData source.cell) (other : owner.cellData target.cell)
    (sameDatum : HEq datum other) :
    witnessOwner.pagination.pages.traceValid source = owner.pagination.pages.traceValid target ∧
      witnessOwner.accepts source datum = owner.accepts target other := by
  subst owner
  cases eq_of_heq sameSource
  cases eq_of_heq sameDatum
  exact ⟨rfl, rfl⟩

/-- On the interpreted dependent carrier, the supplied complete inverse is
transported along the recovered owner equality. No raw occurrence is converted
into a dependent element by this construction. -/
def cachedWitnessBackward (witness : AtlasWitness) (owner : Atlas)
    (same : atlasOwner owner = atlasWitnessOwner witness)
    (backward : (source : witness.owner.Element) → witness.owner.cellData source.val.cell →
      Option (IndexedCachedCellData witness.owner source.val.cell)) :
    (source : owner.Element) → owner.cellData source.val.cell →
      Option (IndexedCachedCellData owner source.val.cell) :=
  cachedBackwardFor (congrArg AtlasOwner.value same).symm backward

-- ALIGN: CHARTER-WITNESS-BACKWARD.
theorem cachedWitnessBackward_lookup (witness : AtlasWitness) (owner : Atlas)
    (same : atlasOwner owner = atlasWitnessOwner witness)
    (backward : (source : witness.owner.Element) → witness.owner.cellData source.val.cell →
      Option (IndexedCachedCellData witness.owner source.val.cell))
    (source : witness.owner.Element) (target : owner.Element) (sameSource : HEq source target)
    (datum : witness.owner.cellData source.val.cell) (other : owner.cellData target.val.cell)
    (sameDatum : HEq datum other) :
    HEq (cachedWitnessBackward witness owner same backward target other) (backward source datum) :=
  cachedBackwardFor_lookup _ backward source target sameSource datum other sameDatum

-- ALIGN: CHARTER-WITNESS-BACKWARD-LEFT-INVERSE.
theorem cachedWitnessBackward_leftInverse (witness : AtlasWitness) (owner : Atlas)
    (same : atlasOwner owner = atlasWitnessOwner witness)
    (backward : (source : witness.owner.Element) → witness.owner.cellData source.val.cell →
      Option (IndexedCachedCellData witness.owner source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    ∀ source datum, cachedWitnessBackward witness owner same backward source datum.val.value = some datum :=
  cachedBackwardFor_leftInverse _ backward leftInverse

end Datra.Executable.Charter
