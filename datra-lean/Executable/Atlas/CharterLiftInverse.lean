import Executable.Atlas.Charter

namespace Datra.Executable.Charter

-- ALIGN: CHARTER-LIFT-BACKWARD.
def cachedLiftBackward {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) : Option (IndexedCachedCellData X source.val.cell) :=
  some (cachedUnitValue value source datum)

-- ALIGN: CHARTER-LIFT-LEFT-INVERSE.
theorem cachedLiftLeftInverse {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) :
    cachedLiftBackward value source datum.val.value = some datum :=
  congrArg some (cachedUnitRoundTrip value source datum)

end Datra.Executable.Charter
