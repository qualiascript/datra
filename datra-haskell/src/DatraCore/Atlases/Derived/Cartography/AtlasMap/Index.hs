{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Reveal genuine object indices without rebuilding the owner or coverage.
module AtlasMap.Index (atlasMapFor, atlasMapIdentity, atlasMapIdentityAgrees) where

import Atlas (AtlasObject, AtlasObjectEquality (..), atlasWitnessOwner)
import AtlasMap (AtlasMap, atlasMapAtlas)

-- Erase only the nominal index so contracts can compare the complete map,
-- including the stored extent and its original coverage callback.
data MapIdentity where
  MapIdentity :: AtlasMap object -> MapIdentity

-- ALIGN: ATLAS-MAP-INDEX-IDENTITY.
{-@ reflect atlasMapIdentity @-}
atlasMapIdentity :: AtlasMap object -> MapIdentity
atlasMapIdentity = MapIdentity

-- ALIGN: ATLAS-MAP-INDEX-IDENTITY-AGREEMENT.
{-@ atlasMapIdentityAgrees :: first:AtlasMap object
      -> second:{AtlasMap object | atlasMapIdentity second == atlasMapIdentity first}
      -> {first == second} @-}
atlasMapIdentityAgrees :: AtlasMap object -> AtlasMap object -> ()
atlasMapIdentityAgrees _ _ = ()

-- ALIGN: ATLAS-MAP-INDEX.
{-@ opaque-reflect atlasMapFor @-}
{-@ atlasMapFor :: AtlasObjectEquality object a s d -> value:AtlasMap object
      -> {indexed:AtlasMap (AtlasObject a s d) |
           atlasMapIdentity indexed == atlasMapIdentity value
           && atlasWitnessOwner (atlasMapAtlas indexed) == atlasWitnessOwner (atlasMapAtlas value)} @-}
atlasMapFor :: forall object a s d. AtlasObjectEquality object a s d -> AtlasMap object
  -> AtlasMap (AtlasObject a s d)
atlasMapFor AtlasObjectEquality value = (value :: AtlasMap object)
