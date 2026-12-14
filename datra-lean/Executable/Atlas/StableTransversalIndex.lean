import Executable.Atlas.StableTransversal
import Executable.Atlas.WitnessProjection
import Executable.Atlas.TransversalIndex

namespace Datra.Executable.StableTransversalIndex

-- ALIGN: ATLAS-STABLE-INDEX-IDENTITY.
def identity {Object : Type u} {Arrow : Object → Object → Type v}
    {source target : Object} (arrow : Arrow source target) : TransversalIndex.Identity Arrow :=
  TransversalIndex.identity arrow

-- ALIGN: ATLAS-STABLE-INDEX-IDENTITY-AGREEMENT.
theorem identity_agrees {Object : Type u} {Arrow : Object → Object → Type v}
    {source target : Object} (first second : Arrow source target)
    (same : identity second = identity first) : first = second :=
  TransversalIndex.identity_agrees first second same

end Datra.Executable.StableTransversalIndex

namespace Datra.Executable.Atlas.StableCoalitionSyntax

/-- Opening the target's carrier indices selects the same stored interpreter.
The owner is retained by the witness and is not used to reconstruct a callback. -/
-- ALIGN: ATLAS-STABLE-INDEXED-INVERSE-PROJECTION.
def inverseAt {X Y : Atlas} (arrow : Syntax X Y) (_equality : Unit) (_owner : Atlas) :
    CoalitionRawPreimage X Y := rawInverse arrow

-- ALIGN: ATLAS-STABLE-WITNESS-INVERSE.
def witnessInverse {X Y : Atlas} (witness : AtlasWitness) (arrow : Syntax X Y) :
    CoalitionRawPreimage X Y :=
  projectAtlasWitnessWithIndex witness fun equality owner _ => inverseAt arrow equality owner

/-- Exposing the target indices leaves the complete raw callback unchanged. -/
-- ALIGN: ATLAS-STABLE-WITNESS-INVERSE-AT.
theorem witnessInverse_at {X Y : Atlas} (witness : AtlasWitness)
    (arrow : Syntax X Y) :
    witnessInverse witness arrow = rawInverse arrow := by
  rw [witnessInverse, projectAtlasWitnessWithIndexAt witness _ () witness.owner rfl]
  rfl

/-- The owning witness restores only the erased nominal target name. The entire
native arrow, including its chosen raw callback, is retained. -/
-- ALIGN: ATLAS-STABLE-RESTORE-TARGET.
def restoreTarget {Arrow : Type u} (witness : AtlasWitness) (arrow : Arrow) : Arrow :=
  projectAtlasWitnessWithIndex witness fun _ _ _ => arrow

-- ALIGN: ATLAS-STABLE-RESTORE-TARGET-AT.
theorem restoreTarget_at {Arrow : Type u} (witness : AtlasWitness) (arrow : Arrow) :
    restoreTarget witness arrow = arrow := by
  rw [restoreTarget, projectAtlasWitnessWithIndexAt witness _ () witness.owner rfl]

theorem restoreTarget_observation {Arrow : Type u} {Result : Sort v}
    (witness : AtlasWitness) (arrow : Arrow) (observe : Arrow → Result) :
    observe (restoreTarget witness arrow) = observe arrow := by
  rw [restoreTarget_at]

theorem restoreTarget_rawInverse {X Y : Atlas} (witness : AtlasWitness) (arrow : Syntax X Y) :
    witnessInverse witness (restoreTarget witness arrow) = rawInverse arrow := by
  rw [restoreTarget_at, witnessInverse_at]

-- ALIGN: ATLAS-STABLE-WITNESS-PREIMAGE.
def witnessPreimage {X Y : Atlas} (witness : AtlasWitness) (arrow : Syntax X Y)
    (target : Y.CoalitionElement) : Option X.CoalitionElement :=
  (witnessInverse witness arrow).callback target

theorem witnessPreimage_eq {X Y : Atlas} (witness : AtlasWitness) (arrow : Syntax X Y)
    (target : Y.CoalitionElement) :
    witnessPreimage witness arrow target = rawPreimage arrow target := by
  rw [witnessPreimage, witnessInverse_at witness arrow]
  rfl

/-- The indexed public observation retains the primitive's chosen raw callback,
including failures and successful values outside its forward image. -/
theorem witnessPreimage_primitive {X Y : Atlas} (witness : AtlasWitness)
    (action : StableTransversalAction X Y) (target : Y.CoalitionElement) :
    witnessPreimage witness (.primitive action) target =
      (action.insertion.preimage target).map Subtype.val := by
  rw [witnessPreimage_eq, rawPreimage_primitive]

end Datra.Executable.Atlas.StableCoalitionSyntax
