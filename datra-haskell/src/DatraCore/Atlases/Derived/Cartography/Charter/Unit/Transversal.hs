{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Package the complete unit at the map's genuine nominal object index.
module Charter.Unit.Transversal (ChartedAtlasObject, chartUnitFor, chartUnit) where

import Atlas (AtlasObject, AtlasObjectEquality (..))
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Witness (withAtlasWitnessData)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal (AtlasTransversal)
import AtlasTransversal.Index (atlasTransversalIdentity)
import Charter.Data (ChartedDatum)
import Charter.Object (ChartedAtlasObject)
import Charter.Unit.Construction (chartUnitFor)
import Charter.Unit.WitnessConstruction (chartUnitWitnessConstruction)

-- ALIGN: CHARTER-UNIT-INTERPRETATION.
{-@ opaque-reflect chartUnit @-}
{-@ chartUnit :: value:AtlasMap source
      -> {result:AtlasTransversal source (ChartedAtlasObject source) |
           ChartUnitWitnessOwners (atlasMapAtlas value) result
           && atlasTransversalIdentity result
                == atlasTransversalIdentity (chartUnitWitnessConstruction value (atlasMapAtlas value))} @-}
chartUnit :: AtlasMap source -> AtlasTransversal source (ChartedAtlasObject source)
chartUnit value = withAtlasWitnessData (atlasMapAtlas value) $ \equality _ ->
  chartUnitAt value equality (chartUnitWitnessConstruction value (atlasMapAtlas value))

-- ALIGN: CHARTER-UNIT-OWNER-ELIMINATION.
{-@ chartUnitAt :: value:AtlasMap source -> AtlasObjectEquality source a s d
      -> constructed:{AtlasTransversal (AtlasObject a s d)
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           ChartUnitWitnessOwners (atlasMapAtlas value) constructed}
      -> {result:AtlasTransversal source (ChartedAtlasObject source) |
           ChartUnitWitnessOwners (atlasMapAtlas value) result
           && atlasTransversalIdentity result == atlasTransversalIdentity constructed} @-}
chartUnitAt :: AtlasMap source -> AtlasObjectEquality source a s d
  -> AtlasTransversal (AtlasObject a s d)
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
  -> AtlasTransversal source (ChartedAtlasObject source)
chartUnitAt _ AtlasObjectEquality constructed = constructed
