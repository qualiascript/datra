{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple" @-}

-- | Hidden proof-bearing representation of total Atlas maps.
module TotalAtlasMap.Internal
  ( SingletonDominion
  , singletonDominion
  , singletonDominionValue
  , singletonDominionUnique
  , TotalAtlasMap
  , totalAtlasMap
  , totalAtlasMapUnderlying
  , withTotalAtlasMap
  , totalAtlasMapEliminate
  ) where

import Atlas (AtlasObject, AtlasObjectEquality (..))
import AtlasMap.Index (atlasMapIdentity, atlasMapIdentityAgrees)
import AtlasMap (AtlasMap, atlasMapRegionValid, atlasMapAcceptsDatum)
import PageElements.Structure (PageElement)

-- | Constructive evidence that a type, and therefore any dominion over that
-- type, has exactly one inhabitant.  LiquidHaskell checks that every proposed
-- inhabitant is equal to the selected value.
{-@ data SingletonDominion value = SingletonDominion
  { singletonSelected :: value
  , singletonEquality :: candidate:value
      -> { proof:() | candidate == singletonSelected }
  }
@-}
data SingletonDominion value = SingletonDominion
  { singletonSelected :: value
  , singletonEquality :: value -> ()
  }

-- | A named measure keeps the selected value available through the abstract
-- public interface, independently of record-selector inlining.
{-@ measure singletonDominionValue @-}
singletonDominionValue :: SingletonDominion value -> value
singletonDominionValue (SingletonDominion selected _) = selected

{-@ singletonDominionUnique :: certificate:SingletonDominion value
      -> candidate:value -> {candidate == singletonDominionValue certificate} @-}
-- ALIGN: SINGLETON-DOMINION-UNIQUENESS.
singletonDominionUnique :: SingletonDominion value -> value -> ()
singletonDominionUnique (SingletonDominion _ unique) candidate = unique candidate

{-@
singletonDominion
  :: selected:value
  -> (candidate:value -> { proof:() | candidate == selected })
  -> {result:SingletonDominion value | singletonDominionValue result == selected}
@-}
-- ALIGN: SINGLETON-DOMINION-CONSTRUCTION.
singletonDominion
  :: value
  -> (value -> ())
  -> SingletonDominion value
singletonDominion selected unique = SingletonDominion selected unique

-- | An individual Atlas map with a proof that every region on its final page
-- is a singleton.  This refinement is intentionally independent from
-- Atlas-map federations: some federation kinds, including NaturalRange, have
-- only total members, but that is not true of federations in general.
-- ALIGN: TOTAL-ATLAS-MAP-UNDERLYING.
type role TotalAtlasMap nominal
{-@ data TotalAtlasMap object = TotalAtlasMap
      { totalAtlasMapUnderlying :: AtlasMap object
      , totalMapAt :: forall a s d. AtlasObjectEquality object a s d
          -> {stored:TotalAtlasMapData a s d |
               atlasMapIdentity (totalMapOwner stored) == atlasMapIdentity totalAtlasMapUnderlying}
      } @-}
data TotalAtlasMap object = TotalAtlasMap
  { totalAtlasMapUnderlying :: AtlasMap object
  , totalMapAt :: forall a s d. AtlasObjectEquality object a s d -> TotalAtlasMapData a s d
  }

{-@ type RegionSingletons s d M = forall cell.
      region:{PageElement s cell | atlasMapRegionValid M region}
      -> SingletonDominion ({datum:d cell | atlasMapAcceptsDatum M region datum}) @-}
type RegionSingletons s d = forall object. PageElement s object -> SingletonDominion (d object)

-- | The actual region and accepted carrier stay tied to the stored map.
type role TotalAtlasMapData nominal nominal nominal
{-@ data TotalAtlasMapData a s d = TotalAtlasMapData
      { totalMapOwner :: AtlasMap (AtlasObject a s d)
      , totalMapSingleton :: RegionSingletons s d totalMapOwner
      } @-}
data TotalAtlasMapData a s d = TotalAtlasMapData
  { totalMapOwner :: AtlasMap (AtlasObject a s d)
  , totalMapSingleton :: RegionSingletons s d
  }

-- | Recover the native indices without reconstructing the singleton family.
{-@ reflect atMapIndex @-}
{-@ atMapIndex :: stored:TotalAtlasMapData a s d
      -> AtlasObjectEquality (AtlasObject a s d) b t e
      -> {value:TotalAtlasMapData b t e |
           atlasMapIdentity (totalMapOwner value) == atlasMapIdentity (totalMapOwner stored)} @-}
atMapIndex :: forall a s d b t e. TotalAtlasMapData a s d
  -> AtlasObjectEquality (AtlasObject a s d) b t e -> TotalAtlasMapData b t e
atMapIndex stored AtlasObjectEquality = (stored :: TotalAtlasMapData a s d)

{-@ reflect totalAtlasMap @-}
{-@ totalAtlasMap :: valueMap:AtlasMap (AtlasObject a s d)
      -> RegionSingletons s d valueMap
      -> {value:TotalAtlasMap (AtlasObject a s d) | totalAtlasMapUnderlying value == valueMap} @-}
-- ALIGN: TOTAL-ATLAS-MAP-CONSTRUCTION.
-- ALIGN: TOTAL-ATLAS-MAP-INTERPRETATION.
-- ALIGN: TOTAL-ATLAS-MAP-RAW-INTERPRETATION.
totalAtlasMap
  :: AtlasMap (AtlasObject a s d)
  -> RegionSingletons s d
  -> TotalAtlasMap (AtlasObject a s d)
totalAtlasMap valueMap proveSingleton =
  TotalAtlasMap valueMap (atMapIndex (TotalAtlasMapData valueMap proveSingleton))

-- | Eliminate the map together with its dependent singleton certificates.
-- The callback receives the actual stored owner, so its final-region and
-- membership conditions cannot accidentally refer to another Atlas map.
-- ALIGN: TOTAL-ATLAS-MAP-ELIMINATION.
{-@ reflect withTotalAtlasMap @-}
{-@ withTotalAtlasMap :: value:TotalAtlasMap (AtlasObject a s d)
      -> (owner:{AtlasMap (AtlasObject a s d) | owner == totalAtlasMapUnderlying value}
           -> RegionSingletons s d owner
           -> result)
      -> result @-}
withTotalAtlasMap
  :: forall a s d result. TotalAtlasMap (AtlasObject a s d)
  -> (AtlasMap (AtlasObject a s d) -> RegionSingletons s d -> result)
  -> result
withTotalAtlasMap (TotalAtlasMap owner at) useMap =
  let stored = at (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a s d)
  in atlasMapIdentityAgrees owner (totalMapOwner stored) `seq`
     useMap (totalMapOwner stored) (totalMapSingleton stored)

-- | Opening a freshly constructed map supplies the original owner and
-- singleton family to every observer, including the selected datum lookup.
-- ALIGN: TOTAL-ATLAS-MAP-CONSTRUCTOR-ELIMINATION.
-- ALIGN: TOTAL-ATLAS-MAP-SELECTED-DATUM.
{-@ totalAtlasMapEliminate :: owner:AtlasMap (AtlasObject a s d)
      -> singleton:RegionSingletons s d owner
      -> useMap:(stored:AtlasMap (AtlasObject a s d) -> RegionSingletons s d stored -> result)
      -> {withTotalAtlasMap (totalAtlasMap owner singleton) useMap == useMap owner singleton} @-}
totalAtlasMapEliminate :: AtlasMap (AtlasObject a s d)
  -> RegionSingletons s d
  -> (AtlasMap (AtlasObject a s d) -> RegionSingletons s d -> result)
  -> ()
totalAtlasMapEliminate _ _ _ = ()
