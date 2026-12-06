import Executable.Atlas.CharterLiftOutput
import Executable.Atlas.CharterMapForget
import Executable.Atlas.TransversalHom

namespace Datra.Executable.Charter

/-- Mapping the target after the actual lift agrees on complete cached data
with lifting the original composite. The map keeps its supplied inverse. -/
-- ALIGN: CHARTER-LIFT-NATURALITY-RIGHT-RETURNED-IMAGE.
theorem cachedLiftFor_naturality_right_data {X Y Z : Atlas} (value : AtlasMap X)
    (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (firstNative : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (secondNative : Atlas.OwnedTransposalSyntax.Syntax Y Z)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax X Z)
    (firstOrder) (firstForward) (firstMatches)
    (secondOrder) (secondForward) (secondMatches)
    (compositeOrder) (compositeForward) (compositeMatches)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (input : X.DataElement) :
    (cachedLiftFor value (Atlas.Transversal.comp second first) compositeNative
      compositeOrder compositeForward compositeMatches).1.hom.materialize.mapData input =
      (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
        (cachedMapFor second secondNative secondOrder backward leftInverse secondForward secondMatches).1.1
        (cachedLiftFor value first firstNative firstOrder firstForward firstMatches).1.hom)).mapData input := by
  apply forgetCachedData_injective Z
  rw [cachedLiftFor_forget, Atlas.symbolicMaterializedImage_composite,
    cachedMapFor_forget, cachedLiftFor_forget, Atlas.Transversal.comp_hom]
  exact Atlas.symbolicMaterializedImage_composite _ _ input

end Datra.Executable.Charter
