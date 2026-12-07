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

-- ALIGN: CHARTER-UNIT-RETURNED-IMAGE.
theorem cachedUnit_image {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    (cachedUnit value).underlying.underlying.hom.materialize.mapData ⟨source, datum⟩ =
      ⟨source.normalize, cachedUnitValue value source datum⟩ :=
  cachedUnitMorphism_data value source datum

-- ALIGN: CHARTER-UNIT-RETURNED-FORGET-IMAGE.
theorem cachedUnit_forget {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    forgetCachedData
      ((cachedUnit value).underlying.underlying.hom.materialize.mapData ⟨source, datum⟩) =
      Atlas.normalizeTransversalImage X ⟨source, datum⟩ := by
  rw [cachedUnit_image]
  rfl

end Datra.Executable.Charter
