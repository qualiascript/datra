{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
{-@ opaque-reflect identityAtlasTransversal @-}
{-@ opaque-reflect charterFunctorHom @-}

-- | Identity on the complete output of the public witnessed Charter functor.
module Charter.Functor.WitnessIdentity (charterFunctorIdentity) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality, AtlasWitness, atlasOwner, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasWitness, atlasAcceptsDatum )
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasTransversal (AtlasTransversal, identityAtlasTransversal, atlasTransversalHom)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import AtlasTransversal.Index.Laws (identityTransversalFor)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import Charter.Object (ChartedAtlasObject)
import AtlasTransversal.Image.Payload (TransversalImage (..), normalizeTransversalImage)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedCellData)
import Charter.Functor.Identity (chartMapForIdentityData)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Map.Witness (chartMap, charterFunctorHom)
import Charter.Map.WitnessObservation (chartMapWitnessAt)
import Charter.Map.WitnessDomain (chartWitnessBackward, chartWitnessLeftInverse)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-FUNCTOR-WITNESSED-IDENTITY-DATA.
{-@ charterFunctorIdentity :: witness:AtlasWitness source
      -> equality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) o f | atlasOwner owner == atlasWitnessOwner witness}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) witness
      -> leftInverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) witness backward
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) cell | cellTraceValid owner occurrence}
      -> datum:{ChartedCellData source cell | atlasAcceptsDatum (chartAtlas owner) occurrence datum}
      -> {mapMaterializedTransversalImage (chartAtlas owner) (chartAtlas owner)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas owner))
              (atlasTransversalHom (atlasTransversalMapTransversal
                (charterFunctorHom witness witness identityAtlasTransversal backward leftInverse))))
            (TransversalImage occurrence datum)
           == normalizeTransversalImage (chartAtlas owner) (TransversalImage occurrence datum)} @-}
charterFunctorIdentity :: forall source o f cell. AtlasWitness source
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) o f
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object))
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> ChartedCellData source object -> ())
  -> PageElement (AtlasObjectPaginationScope source) cell -> ChartedCellData source cell -> ()
charterFunctorIdentity witness equality owner backward leftInverse occurrence datum =
  charterFunctorIdentityResult witness equality owner backward leftInverse occurrence datum
    (charterFunctorHom witness witness (identityAtlasTransversal @source) backward leftInverse)

-- Keep the public map's newtype refinement on a typed argument until its
-- complete retained transversal is compared with the raw construction.
{-@ charterFunctorIdentityResult :: witness:AtlasWitness source
      -> equality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) o f | atlasOwner owner == atlasWitnessOwner witness}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) witness
      -> leftInverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) witness backward
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) cell | cellTraceValid owner occurrence}
      -> datum:{ChartedCellData source cell | atlasAcceptsDatum (chartAtlas owner) occurrence datum}
      -> returned:{AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject source) |
           returned == chartMap witness witness identityAtlasTransversal backward leftInverse}
      -> {mapMaterializedTransversalImage (chartAtlas owner) (chartAtlas owner)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas owner))
              (atlasTransversalHom (atlasTransversalMapTransversal returned)))
            (TransversalImage occurrence datum)
           == normalizeTransversalImage (chartAtlas owner) (TransversalImage occurrence datum)} @-}
charterFunctorIdentityResult :: forall source o f cell. AtlasWitness source
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) o f
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object))
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> ChartedCellData source object -> ())
  -> PageElement (AtlasObjectPaginationScope source) cell -> ChartedCellData source cell
  -> AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject source) -> ()
charterFunctorIdentityResult witness equality owner backward leftInverse occurrence datum returned =
  let identity = identityAtlasTransversal @source
      rawBackward :: forall object. PageElement (AtlasObjectPaginationScope source) object
        -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object)
      rawBackward = chartWitnessBackward witness owner backward
      rawInverse :: forall object. PageElement (AtlasObjectPaginationScope source) object
        -> ChartedCellData source object -> ()
      rawInverse = chartWitnessLeftInverse witness owner backward leftInverse
  in chartAtlas owner `seq`
     identityTransversalFor equality identity `seq`
     atlasWitness owner `seq`
     chartMapMorphismOwners owner owner (atlasTransversalFor equality equality identity) `seq`
     chartMapWitnessAt witness witness identity backward leftInverse equality owner equality owner `seq`
     atlasTransversalIdentityAgrees
       (atlasTransversalMapTransversal returned)
       (chartMapFor owner owner (atlasTransversalFor equality equality identity) rawBackward rawInverse) `seq`
     chartMapForIdentityData owner rawBackward rawInverse occurrence datum
