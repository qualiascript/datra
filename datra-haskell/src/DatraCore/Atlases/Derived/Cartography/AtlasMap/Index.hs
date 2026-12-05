{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Reveal an Atlas map's nominal indices while preserving its stored owner.
module AtlasMap.Index (atlasMapFor) where

import Atlas (AtlasObject, AtlasObjectEquality (..), atlasWitnessOwner)
import AtlasMap (AtlasMap, atlasMapAtlas)

-- ALIGN: ATLAS-MAP-INDEX.
{-@ opaque-reflect atlasMapFor @-}
{-@ atlasMapFor :: AtlasObjectEquality object a s d -> value:AtlasMap object
      -> {indexed:AtlasMap (AtlasObject a s d) |
           atlasWitnessOwner (atlasMapAtlas indexed) == atlasWitnessOwner (atlasMapAtlas value)} @-}
atlasMapFor :: forall object a s d. AtlasObjectEquality object a s d -> AtlasMap object
  -> AtlasMap (AtlasObject a s d)
atlasMapFor AtlasObjectEquality value = (value :: AtlasMap object)
