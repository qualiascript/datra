{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"

-- | The cached-data recipe determines the charted object's nominal index.
module Charter.Object (ChartedAtlasObject, ChartedAtlasObjectAt) where

import Atlas (AtlasObject, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData)
import Atlas.Construction (ConstructedAtlasScope)
import Charter.Data (ChartedDatum)

-- | Explicit carrier parameters keep raw construction contracts free of
-- unreduced projections through an already-known AtlasObject index.
type ChartedAtlasObjectAt a s d =
  AtlasObject
    (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)

type ChartedAtlasObject source =
  ChartedAtlasObjectAt (AtlasObjectAtlasScope source)
    (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
