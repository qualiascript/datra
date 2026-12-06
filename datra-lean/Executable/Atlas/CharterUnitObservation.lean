import Executable.Atlas.Charter

namespace Datra.Executable.Charter

-- ALIGN: CHARTER-UNIT-RETURNED-HOM.
theorem cachedUnit_hom (value : AtlasMap X) :
    (cachedUnit value).underlying.underlying.hom = (cachedUnitOrdered value).underlying.hom := rfl

-- ALIGN: CHARTER-UNIT-RETURNED-DATA.
theorem cachedUnit_data (value : AtlasMap X) (source : X.Element) :
    (cachedUnit value).underlying.underlying.hom.materialize.image source =
      Atlas.Morphism.image (.primitive (cachedUnitMorphism value).normalized) source :=
  cachedUnitOrdered_data value source

end Datra.Executable.Charter
