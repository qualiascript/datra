import Executable.Atlas.Charter

namespace Datra.Executable.Charter

-- ALIGN: CHARTER-COUNIT-RETURNED-HOM.
theorem cachedCounit_hom (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedCounit X backward leftInverse).underlying.underlying.hom =
      (cachedCounitOrdered X backward leftInverse).underlying.hom := rfl

-- ALIGN: CHARTER-COUNIT-RETURNED-DATA.
theorem cachedCounit_data (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    (cachedCounit X backward leftInverse).underlying.underlying.hom.materialize.image source =
      Atlas.Morphism.image (.primitive (cachedCounitMorphism X backward leftInverse).normalized) source :=
  cachedCounitOrdered_data X backward leftInverse source

-- ALIGN: CHARTER-COUNIT-RETURNED-FORGET-IMAGE.
theorem cachedCounit_forget (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) (datum : IndexedCachedCellData X source.val.cell) :
    (cachedCounit X backward leftInverse).underlying.underlying.hom.materialize.mapData
      ⟨source, datum⟩ = ⟨source.normalize, datum.val.value⟩ :=
  cachedCounitMorphism_data X backward leftInverse source datum

end Datra.Executable.Charter
