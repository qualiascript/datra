{-# LANGUAGE CPP #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | The public object action retains the entire allocated Atlas map.
module Charter.Functor.Object (charterFunctorObject) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitnessOwner)
import Atlas.Construction (ConstructedAtlasScope)
import AtlasMap (AtlasMap, atlasMapAtlas)
import Charter.Allocation (chartAtlas)
import Charter.Coverage (chartAtlasMap)
import Charter.Data (ChartedDatum)

-- ALIGN: CHARTER-FUNCTOR-OBJECT.
{-@ opaque-reflect chartAtlasMap @-}
{-@ opaque-reflect charterFunctorObject @-}
{-@ charterFunctorObject :: owner:Atlas a s d o f
      -> {result:AtlasMap (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           result == chartAtlasMap owner
           && atlasWitnessOwner (atlasMapAtlas result) == atlasOwner (chartAtlas owner)} @-}
charterFunctorObject :: Atlas a s d o f
  -> AtlasMap (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
charterFunctorObject owner = chartAtlasMap owner
