import Executable.Atlas.CharterLift
import Executable.Atlas.CharterUnitObservation
import Executable.Atlas.CharterMapForget

namespace Datra.Executable.Charter

/-- Removing only the actual returned lift's canonical cache recovers the
original arrow's complete normalized occurrence and dependent datum. -/
-- ALIGN: CHARTER-LIFT-RETURNED-FORGET-IMAGE.
theorem cachedLiftFor_forget {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (forward) (forwardMatches) (image : X.DataElement) :
    forgetCachedData
      ((cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom.materialize.mapData image) =
      arrow.underlying.underlying.hom.materialize.mapData image := by
  rw [cachedLiftFor_hom, Atlas.symbolicMaterializedImage_composite]
  change forgetCachedData ((cachedMorphism arrow (cachedLiftBackward value)
    (cachedLiftLeftInverse value)).mapData
      ((cachedUnit value).underlying.underlying.hom.materialize.mapData image)) = _
  rw [cachedMorphism_forget]
  rcases image with ⟨source, datum⟩
  rw [cachedUnit_forget]
  exact Atlas.Morphism.mapData_normalize _ ⟨source, datum⟩

end Datra.Executable.Charter
