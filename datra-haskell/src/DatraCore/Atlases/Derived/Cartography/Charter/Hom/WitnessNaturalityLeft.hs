{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Source naturality of the actual public forward hom map.
module Charter.Hom.WitnessNaturalityLeft (chartHomEquivNaturalityLeft) where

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
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageValid)
import Charter.Allocation (chartAtlas)
import Charter.Hom.NaturalityLeft (chartLiftNaturalityLeftForImage)
import Charter.Image.Composition (chartCompositeOwners)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Witness (chartLift, chartHomEquivTo)
import Charter.Lift.WitnessObservation (chartLiftWitnessAt)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Object (ChartedAtlasObject)

-- ALIGN: CHARTER-HOM-WITNESSED-NATURALITY-LEFT-IMAGE.
{-@ chartHomEquivNaturalityLeft :: sourceMap:AtlasMap source -> middleMap:AtlasMap middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas sourceMap)}
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> middleAtlas:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle)
           (AtlasObjectCellData middle) mo mf | atlasOwner middleAtlas == atlasWitnessOwner (atlasMapAtlas middleMap)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> before:{AtlasTransversalMap source middle |
           CharterWitnessOwned (atlasMapAtlas sourceMap) (atlasMapAtlas middleMap)
             (atlasTransversalMapTransversal before)}
      -> arrow:{AtlasTransversal middle target |
           CharterWitnessOwned (atlasMapAtlas middleMap) targetWitness arrow}
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (chartHomEquivTo sourceMap targetWitness
                  (composeAtlasTransversals arrow (atlasTransversalMapTransversal before))))))) input
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                    (composeAtlasTransversals
                      (atlasTransversalMapTransversal (chartHomEquivTo middleMap targetWitness arrow))
                      (atlasTransversalMapTransversal before))))) input} @-}
chartHomEquivNaturalityLeft :: forall source middle target so sf mo mf to tf. AtlasMap source -> AtlasMap middle -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
       (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversalMap source middle -> AtlasTransversal middle target
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
chartHomEquivNaturalityLeft sourceMap middleMap targetWitness sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas
    before arrow input =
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
      first = atlasTransversalMapTransversal before
      indexedFirst = atlasTransversalFor sourceEquality middleEquality first
      indexedArrow = atlasTransversalFor middleEquality targetEquality arrow
      composite = composeAtlasTransversals arrow first
  in rawSourceWitness `seq` rawMiddleWitness `seq` rawTargetWitness `seq`
     chartCompositeOwners sourceAtlas middleAtlas targetAtlas indexedFirst indexedArrow `seq`
     composeTransversalsFor sourceEquality middleEquality targetEquality first arrow `seq`
     atlasTransversalFor sourceEquality targetEquality composite `seq`
     chartHomEquivNaturalityLeftResults sourceMap middleMap targetWitness sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas
       before arrow input composite
       (chartHomEquivTo sourceMap targetWitness composite)
       (chartHomEquivTo middleMap targetWitness arrow)

-- The actual returned maps retain their constructor equations through newtype
-- erasure. Genuine index transport relates their complete composite outputs.
{-@ chartHomEquivNaturalityLeftResults :: sourceMap:AtlasMap source -> middleMap:AtlasMap middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas sourceMap)}
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> middleAtlas:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle)
           (AtlasObjectCellData middle) mo mf | atlasOwner middleAtlas == atlasWitnessOwner (atlasMapAtlas middleMap)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> before:{AtlasTransversalMap source middle |
           CharterWitnessOwned (atlasMapAtlas sourceMap) (atlasMapAtlas middleMap)
             (atlasTransversalMapTransversal before)}
      -> arrow:{AtlasTransversal middle target |
           CharterWitnessOwned (atlasMapAtlas middleMap) targetWitness arrow}
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> composite:{AtlasTransversal source target |
           composite == composeAtlasTransversals arrow (atlasTransversalMapTransversal before)
           && CharterWitnessOwned (atlasMapAtlas sourceMap) targetWitness composite}
      -> leftLift:{AtlasTransversalMap source (ChartedAtlasObject target) |
           leftLift == chartLift sourceMap targetWitness composite}
      -> rightLift:{AtlasTransversalMap middle (ChartedAtlasObject target) |
           rightLift == chartLift middleMap targetWitness arrow}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (leftLift))))) input
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                    (composeAtlasTransversals
                      (atlasTransversalMapTransversal (rightLift))
                      (atlasTransversalMapTransversal before))))) input} @-}
chartHomEquivNaturalityLeftResults :: forall source middle target so sf mo mf to tf. AtlasMap source -> AtlasMap middle -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
       (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversalMap source middle -> AtlasTransversal middle target
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasTransversal source target
  -> AtlasTransversalMap source (ChartedAtlasObject target)
  -> AtlasTransversalMap middle (ChartedAtlasObject target) -> ()
chartHomEquivNaturalityLeftResults sourceMap middleMap targetWitness sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas
    before arrow input composite leftLift rightLift =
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
      first = atlasTransversalMapTransversal before
      indexedFirst = atlasTransversalFor sourceEquality middleEquality first
      indexedArrow = atlasTransversalFor middleEquality targetEquality arrow
      cachedTargetWitness :: AtlasWitness (ChartedAtlasObject target)
      cachedTargetWitness = atlasWitness (chartAtlas targetAtlas)
      indexedSourceMap = atlasMapFor sourceEquality sourceMap
      indexedMiddleMap = atlasMapFor middleEquality middleMap
      indexedComposite = atlasTransversalFor sourceEquality targetEquality composite
      returnedRight = atlasTransversalMapTransversal rightLift
      indexedLeft = atlasTransversalFor sourceEquality atlasObjectEquality (atlasTransversalMapTransversal leftLift)
      indexedRight = atlasTransversalFor middleEquality atlasObjectEquality returnedRight
  in rawSourceWitness `seq` rawMiddleWitness `seq` rawTargetWitness `seq` cachedTargetWitness `seq`
     chartCompositeOwners sourceAtlas middleAtlas targetAtlas indexedFirst indexedArrow `seq`
     composeTransversalsFor sourceEquality middleEquality targetEquality first arrow `seq`
     chartMapMorphismOwners sourceAtlas targetAtlas indexedComposite `seq`
     chartMapMorphismOwners middleAtlas targetAtlas indexedArrow `seq`
     chartLiftWitnessAt sourceMap targetWitness composite sourceEquality sourceAtlas targetEquality targetAtlas `seq`
     chartLiftWitnessAt middleMap targetWitness arrow middleEquality middleAtlas targetEquality targetAtlas `seq`
     let rawLeft = chartLiftFor indexedSourceMap sourceAtlas targetAtlas indexedComposite
         rawRight = chartLiftFor indexedMiddleMap middleAtlas targetAtlas indexedArrow
     in atlasTransversalIdentityAgrees indexedLeft (atlasTransversalMapTransversal rawLeft) `seq`
        atlasTransversalIdentityAgrees indexedRight (atlasTransversalMapTransversal rawRight) `seq`
        composeTransversalsFor sourceEquality middleEquality atlasObjectEquality first returnedRight `seq`
        case input of
          TransversalImage occurrence datum ->
            chartLiftNaturalityLeftForImage indexedSourceMap indexedMiddleMap sourceAtlas middleAtlas targetAtlas
              (atlasTransversalMap indexedFirst) indexedArrow occurrence datum
