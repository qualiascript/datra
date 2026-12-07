import Executable.Atlas.CharterLiftOutput

namespace Datra.Executable.Charter

/-- The witnessed forward hom map retains the complete original output after
forgetting the canonical cache. Both witnesses and the source map stay fixed. -/
-- ALIGN: CHARTER-HOM-TO-WITNESSED-FORGET-IMAGE.
theorem cachedLiftForWitness_forget (sourceWitness targetWitness : AtlasWitness)
    (value : AtlasMap sourceWitness.owner)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches) (input : sourceWitness.owner.DataElement) :
    forgetCachedData ((cachedLiftForWitness sourceWitness targetWitness value arrow native
      nativeOrder forward forwardMatches).1.hom.materialize.mapData input) =
      arrow.underlying.underlying.hom.materialize.mapData input := by
  rw [cachedLiftForWitness_retains]
  exact cachedLiftFor_forget value arrow native nativeOrder forward forwardMatches input

end Datra.Executable.Charter
