import Executable.Atlas.Charter

namespace Datra.Executable.Charter

/-- The named object action retains the complete chosen coverage operation. -/
def cachedFunctorObject (X : Atlas) : AtlasMap (cachedAtlas X) := cachedAtlasMap X

-- ALIGN: CHARTER-FUNCTOR-OBJECT.
theorem cachedFunctorObject_retains (X : Atlas) :
    cachedFunctorObject X = cachedAtlasMap X := rfl

end Datra.Executable.Charter
