import Executable.Atlas.CharterLiftOutput
import Executable.Atlas.TransversalHom

namespace Datra.Executable.Charter

/-- Lifting a composite agrees on complete cached images with composing into
the actual returned lift. The two source maps retain their own chosen coverage. -/
-- ALIGN: CHARTER-LIFT-NATURALITY-LEFT-RETURNED-IMAGE.
theorem cachedLiftFor_naturality_left_data {A X Y : Atlas}
    (sourceMap : AtlasMap A) (middleMap : AtlasMap X)
    (before : Atlas.Transversal A X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax A Y)
    (nativeOrder) (forward) (forwardMatches)
    (compositeOrder) (compositeForward) (compositeMatches) (input : A.DataElement) :
    (cachedLiftFor sourceMap (Atlas.Transversal.comp arrow before) compositeNative
      compositeOrder compositeForward compositeMatches).1.hom.materialize.mapData input =
      (Atlas.Hom.materialize (AtlasHom.composeAtlasHoms
        (cachedLiftFor middleMap arrow native nativeOrder forward forwardMatches).1.hom
        before.underlying.underlying.hom)).mapData input := by
  apply forgetCachedData_injective Y
  rw [cachedLiftFor_forget, Atlas.symbolicMaterializedImage_composite,
    cachedLiftFor_forget, Atlas.Transversal.comp_hom]
  exact Atlas.symbolicMaterializedImage_composite _ _ input

end Datra.Executable.Charter
