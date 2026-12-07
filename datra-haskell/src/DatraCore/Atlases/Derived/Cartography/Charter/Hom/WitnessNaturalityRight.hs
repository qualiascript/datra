{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
{-@ opaque-reflect charterFunctorHom @-}

-- | Target naturality of the actual public lift and witnessed Charter functor.
module Charter.Hom.WitnessNaturalityRight (chartHomEquivNaturalityRight) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality, AtlasWitness, atlasOwner, atlasWitness, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, composeAtlasTransversals)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import AtlasTransversal.Index.Laws (composeTransversalsFor)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageValid)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedCellData)
import Charter.Hom.NaturalityRight (chartLiftNaturalityRightForImage)
import Charter.Image.Composition (chartCompositeOwners)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Witness (chartLift, chartHomEquivTo)
import Charter.Lift.WitnessObservation (chartLiftWitnessAt)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Map.Witness (chartMap, charterFunctorHom)
import Charter.Map.WitnessDomain (chartWitnessBackward, chartWitnessLeftInverse)
import Charter.Map.WitnessObservation (chartMapWitnessAt)
import Charter.Object (ChartedAtlasObject)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-HOM-WITNESSED-NATURALITY-RIGHT-IMAGE.
{-@ chartHomEquivNaturalityRight :: value:AtlasMap source -> middleWitness:AtlasWitness middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> middleAtlas:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle)
           (AtlasObjectCellData middle) mo mf | atlasOwner middleAtlas == atlasWitnessOwner middleWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> first:{AtlasTransversal source middle |
           CharterWitnessOwned (atlasMapAtlas value) middleWitness first}
      -> second:{AtlasTransversal middle target |
           CharterWitnessOwned middleWitness targetWitness second}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness
      -> inverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness backward
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (chartHomEquivTo value targetWitness (composeAtlasTransversals second first)))))) input
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                    (composeAtlasTransversals
                      (atlasTransversalMapTransversal (charterFunctorHom middleWitness targetWitness second backward inverse))
                      (atlasTransversalMapTransversal (chartHomEquivTo value middleWitness first)))))) input} @-}
chartHomEquivNaturalityRight :: forall source middle target so sf mo mf to tf. AtlasMap source -> AtlasWitness middle -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
       (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversal source middle -> AtlasTransversal middle target
  -> (forall cell. PageElement (AtlasObjectPaginationScope middle) cell
        -> AtlasObjectCellData middle cell -> Maybe (ChartedCellData middle cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope middle) cell -> ChartedCellData middle cell -> ())
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
chartHomEquivNaturalityRight value middleWitness targetWitness sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas
    first second backward inverse input =
  let
      rawSourceWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope source)
        (AtlasObjectPaginationScope source) (AtlasObjectCellData source))
      rawSourceWitness = atlasWitness sourceAtlas
      rawMiddleWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope middle)
        (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle))
      rawMiddleWitness = atlasWitness middleAtlas
      rawTargetWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope target) (AtlasObjectCellData target))
      rawTargetWitness = atlasWitness targetAtlas
      indexedFirst = atlasTransversalFor sourceEquality middleEquality first
      indexedSecond = atlasTransversalFor middleEquality targetEquality second
      composite = composeAtlasTransversals second first
  in rawSourceWitness `seq` rawMiddleWitness `seq` rawTargetWitness `seq`
     chartCompositeOwners sourceAtlas middleAtlas targetAtlas indexedFirst indexedSecond `seq`
     composeTransversalsFor sourceEquality middleEquality targetEquality first second `seq`
     atlasTransversalFor sourceEquality targetEquality composite `seq`
     chartHomEquivNaturalityRightResults value middleWitness targetWitness sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas
       first second backward inverse input composite
       (chartHomEquivTo value targetWitness composite)
       (chartHomEquivTo value middleWitness first)
       (charterFunctorHom middleWitness targetWitness second backward inverse)

-- Retain the two actual lifts and the actual mapped target arrow before
-- observing their whole-arrow identities at the original three owners.
{-@ chartHomEquivNaturalityRightResults :: value:AtlasMap source -> middleWitness:AtlasWitness middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> middleAtlas:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle)
           (AtlasObjectCellData middle) mo mf | atlasOwner middleAtlas == atlasWitnessOwner middleWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> first:{AtlasTransversal source middle |
           CharterWitnessOwned (atlasMapAtlas value) middleWitness first}
      -> second:{AtlasTransversal middle target |
           CharterWitnessOwned middleWitness targetWitness second}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness
      -> inverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness backward
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> composite:{AtlasTransversal source target |
           composite == composeAtlasTransversals second first
           && CharterWitnessOwned (atlasMapAtlas value) targetWitness composite}
      -> compositeLift:{AtlasTransversalMap source (ChartedAtlasObject target) |
           compositeLift == chartLift value targetWitness composite}
      -> firstLift:{AtlasTransversalMap source (ChartedAtlasObject middle) |
           firstLift == chartLift value middleWitness first}
      -> mappedSecond:{AtlasTransversalMap (ChartedAtlasObject middle) (ChartedAtlasObject target) |
           mappedSecond == chartMap middleWitness targetWitness second backward inverse}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (compositeLift))))) input
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                    (composeAtlasTransversals
                      (atlasTransversalMapTransversal (mappedSecond))
                      (atlasTransversalMapTransversal (firstLift)))))) input} @-}
chartHomEquivNaturalityRightResults :: forall source middle target so sf mo mf to tf. AtlasMap source -> AtlasWitness middle -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
       (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversal source middle -> AtlasTransversal middle target
  -> (forall cell. PageElement (AtlasObjectPaginationScope middle) cell
        -> AtlasObjectCellData middle cell -> Maybe (ChartedCellData middle cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope middle) cell -> ChartedCellData middle cell -> ())
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasTransversal source target
  -> AtlasTransversalMap source (ChartedAtlasObject target)
  -> AtlasTransversalMap source (ChartedAtlasObject middle)
  -> AtlasTransversalMap (ChartedAtlasObject middle) (ChartedAtlasObject target) -> ()
chartHomEquivNaturalityRightResults value middleWitness targetWitness sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas
    first second backward inverse input composite compositeLift firstLift mappedSecond =
  let
      rawSourceWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope source)
        (AtlasObjectPaginationScope source) (AtlasObjectCellData source))
      rawSourceWitness = atlasWitness sourceAtlas
      rawMiddleWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope middle)
        (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle))
      rawMiddleWitness = atlasWitness middleAtlas
      rawTargetWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope target) (AtlasObjectCellData target))
      rawTargetWitness = atlasWitness targetAtlas
      indexedFirst = atlasTransversalFor sourceEquality middleEquality first
      indexedSecond = atlasTransversalFor middleEquality targetEquality second
      cachedMiddleWitness :: AtlasWitness (ChartedAtlasObject middle)
      cachedMiddleWitness = atlasWitness (chartAtlas middleAtlas)
      cachedTargetWitness :: AtlasWitness (ChartedAtlasObject target)
      cachedTargetWitness = atlasWitness (chartAtlas targetAtlas)
      indexedValue = atlasMapFor sourceEquality value
      indexedComposite = atlasTransversalFor sourceEquality targetEquality composite
      returnedFirst = atlasTransversalMapTransversal firstLift
      returnedSecond = atlasTransversalMapTransversal mappedSecond
      indexedCompositeLift = atlasTransversalFor sourceEquality atlasObjectEquality
        (atlasTransversalMapTransversal compositeLift)
      indexedFirstLift = atlasTransversalFor sourceEquality atlasObjectEquality returnedFirst
      indexedMappedSecond = atlasTransversalFor atlasObjectEquality atlasObjectEquality returnedSecond
      rawBackward :: forall cell. PageElement (AtlasObjectPaginationScope middle) cell
        -> AtlasObjectCellData middle cell -> Maybe (ChartedCellData middle cell)
      rawBackward = chartWitnessBackward middleWitness middleAtlas backward
      rawInverse :: forall cell. PageElement (AtlasObjectPaginationScope middle) cell -> ChartedCellData middle cell -> ()
      rawInverse = chartWitnessLeftInverse middleWitness middleAtlas backward inverse
  in rawSourceWitness `seq` rawMiddleWitness `seq` rawTargetWitness `seq`
     cachedMiddleWitness `seq` cachedTargetWitness `seq`
     chartCompositeOwners sourceAtlas middleAtlas targetAtlas indexedFirst indexedSecond `seq`
     composeTransversalsFor sourceEquality middleEquality targetEquality first second `seq`
     chartMapMorphismOwners sourceAtlas middleAtlas indexedFirst `seq`
     chartMapMorphismOwners sourceAtlas targetAtlas indexedComposite `seq`
     chartLiftWitnessAt value targetWitness composite sourceEquality sourceAtlas targetEquality targetAtlas `seq`
     chartLiftWitnessAt value middleWitness first sourceEquality sourceAtlas middleEquality middleAtlas `seq`
     chartMapWitnessAt middleWitness targetWitness second backward inverse
       middleEquality middleAtlas targetEquality targetAtlas `seq`
     let rawCompositeLift = chartLiftFor indexedValue sourceAtlas targetAtlas indexedComposite
         rawFirstLift = chartLiftFor indexedValue sourceAtlas middleAtlas indexedFirst
         rawMappedSecond = chartMapFor middleAtlas targetAtlas indexedSecond rawBackward rawInverse
     in atlasTransversalIdentityAgrees indexedCompositeLift (atlasTransversalMapTransversal rawCompositeLift) `seq`
        atlasTransversalIdentityAgrees indexedFirstLift (atlasTransversalMapTransversal rawFirstLift) `seq`
        atlasTransversalIdentityAgrees indexedMappedSecond rawMappedSecond `seq`
        composeTransversalsFor sourceEquality atlasObjectEquality atlasObjectEquality returnedFirst returnedSecond `seq`
        case input of
          TransversalImage occurrence datum ->
            chartLiftNaturalityRightForImage indexedValue sourceAtlas middleAtlas targetAtlas
              indexedFirst indexedSecond rawBackward rawInverse occurrence datum
