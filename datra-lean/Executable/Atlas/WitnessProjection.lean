import Executable.Atlas.Witness

namespace Datra.Executable

/-- A projection consumes the complete stored Atlas without selecting new data. -/
-- ALIGN: ATLAS-WITNESS-PROJECTION.
def projectAtlasWitness {Result : Sort*} (project : Atlas → Result)
    (witness : AtlasWitness) : Result := project witness.owner

-- ALIGN: ATLAS-WITNESS-PROJECTION-OWNER.
theorem projectAtlasWitnessOwner {Result : Sort*} (project : Atlas → Result)
    (witness : AtlasWitness) (owner : Atlas)
    (same : atlasOwner owner = atlasWitnessOwner witness) :
    projectAtlasWitness project witness = project owner :=
  congrArg project (congrArg AtlasOwner.value same).symm

/-- An indexed observation receives the genuine index evidence together with
the complete stored owner. Its callback may require that owner agreement. -/
-- ALIGN: ATLAS-WITNESS-INDEXED-PROJECTION.
def projectAtlasWitnessWithIndex {Result : Sort*} (witness : AtlasWitness)
    (project : Unit → (owner : Atlas) → atlasOwner owner = atlasWitnessOwner witness → Result) : Result :=
  withAtlasWitness witness project

/-- Reopening the same owner yields exactly the same construction, including
any returned actions, inverse callbacks or selected witnesses. -/
-- ALIGN: ATLAS-WITNESS-INDEXED-PROJECTION-OWNER.
theorem projectAtlasWitnessWithIndexAt {Result : Sort*} (witness : AtlasWitness)
    (project : Unit → (owner : Atlas) → atlasOwner owner = atlasWitnessOwner witness → Result)
    (equality : Unit) (owner : Atlas) (same : atlasOwner owner = atlasWitnessOwner witness) :
    projectAtlasWitnessWithIndex witness project = project equality owner same := by
  cases witness with
  | mk original =>
    have owners : owner = original := congrArg AtlasOwner.value same
    subst owner
    cases equality
    rfl

/-- Two witnesses of the same endpoint equality transport exactly the same
data. An equality must already be supplied to open the nominal index. -/
theorem objectEqualitiesAgree {Index : Sort*} {object carrier : Index}
    (stored requested : object = carrier) : stored = requested :=
  Subsingleton.elim _ _

/-- The erased index argument in the projection can carry the stored proof
to a callback that transports its result along the actual endpoint equality. -/
theorem projectAtlasWitnessWithEqualityAt {Index Result : Sort*} {object carrier : Index}
    (witness : AtlasWitness) (stored requested : object = carrier)
    (project : object = carrier → (owner : Atlas) → atlasOwner owner = atlasWitnessOwner witness → Result)
    (owner : Atlas) (same : atlasOwner owner = atlasWitnessOwner witness) :
    projectAtlasWitnessWithIndex witness (fun _ => project stored) = project requested owner same := by
  rw [projectAtlasWitnessWithIndexAt witness _ () owner same,
    objectEqualitiesAgree stored requested]

end Datra.Executable
