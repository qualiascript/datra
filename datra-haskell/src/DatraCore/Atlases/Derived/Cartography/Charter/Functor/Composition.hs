{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Composition on the complete dependent outputs of the returned Charter maps.
module Charter.Functor.Composition (chartMapForCompositionData) where

import Atlas (Atlas, AtlasObject, atlasWitness, atlasAcceptsDatum)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, composeAtlasTransversals)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Image (forgetChartedImage, forgetChartedImageValid)
import Charter.Image.Composition (chartCompositeOwners, nativeCompositionImage)
import Charter.Image.Equality (forgetChartedImageInjective)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Forget (chartMapForForgets)
import Charter.Map.Morphism (chartMorphism)
import Charter.Map.Observation (chartMapForMaterializes)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-MAP-RETURNED-COMPOSITION-DATA.
{-@ chartMapForCompositionData :: sourceAtlas:Atlas sa ss sd so sf
      -> middleAtlas:Atlas ma ms md mo mf -> targetAtlas:Atlas ta ts td to tf
      -> first:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness middleAtlas) first}
      -> second:{AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness middleAtlas) (atlasWitness targetAtlas) second}
      -> backwardSource:ChartMapBackward sa ss sd sourceAtlas
      -> inverseSource:ChartMapLeftInverse sa ss sd sourceAtlas backwardSource
      -> backwardMiddle:ChartMapBackward ma ms md middleAtlas
      -> inverseMiddle:ChartMapLeftInverse ma ms md middleAtlas backwardMiddle
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{ChartedDatum sa ss sd object | atlasAcceptsDatum (chartAtlas sourceAtlas) source datum}
      -> {mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
              (atlasTransversalHom (chartMapFor sourceAtlas targetAtlas
                (composeAtlasTransversals second first) backwardSource inverseSource)))
            (TransversalImage source datum)
           == mapMaterializedTransversalImage (chartAtlas middleAtlas) (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness (chartAtlas middleAtlas))
                  (atlasTransversalHom (chartMapFor middleAtlas targetAtlas second backwardMiddle inverseMiddle)))
                (mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas middleAtlas)
                  (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
                    (atlasTransversalHom (chartMapFor sourceAtlas middleAtlas first backwardSource inverseSource)))
                  (TransversalImage source datum))} @-}
chartMapForCompositionData :: Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> (forall cell. PageElement ms cell -> md cell -> Maybe (ChartedDatum ma ms md cell))
  -> (forall cell. PageElement ms cell -> ChartedDatum ma ms md cell -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object -> ()
chartMapForCompositionData sourceAtlas middleAtlas targetAtlas first second
    backwardSource inverseSource backwardMiddle inverseMiddle source datum =
  let cachedSource = chartAtlas sourceAtlas
      cachedMiddle = chartAtlas middleAtlas
      cachedTarget = chartAtlas targetAtlas
      input = TransversalImage source datum
      composite = composeAtlasTransversals second first
  in cachedSource `seq` cachedMiddle `seq` cachedTarget `seq`
     chartCompositeOwners sourceAtlas middleAtlas targetAtlas first second `seq`
     chartMapForMaterializes sourceAtlas middleAtlas first backwardSource inverseSource `seq`
     chartMapForMaterializes middleAtlas targetAtlas second backwardMiddle inverseMiddle `seq`
     chartMapForMaterializes sourceAtlas targetAtlas composite backwardSource inverseSource `seq`
     chartMorphism sourceAtlas middleAtlas first backwardSource inverseSource `seq`
     chartMorphism middleAtlas targetAtlas second backwardMiddle inverseMiddle `seq`
     chartMorphism sourceAtlas targetAtlas composite backwardSource inverseSource `seq`
     let firstMap = materializeAtlasObjectHom (atlasWitness cachedSource)
           (atlasTransversalHom (chartMapFor sourceAtlas middleAtlas first backwardSource inverseSource))
         secondMap = materializeAtlasObjectHom (atlasWitness cachedMiddle)
           (atlasTransversalHom (chartMapFor middleAtlas targetAtlas second backwardMiddle inverseMiddle))
         compositeMap = materializeAtlasObjectHom (atlasWitness cachedSource)
           (atlasTransversalHom (chartMapFor sourceAtlas targetAtlas composite backwardSource inverseSource))
         firstImage = mapMaterializedTransversalImage cachedSource cachedMiddle firstMap input
         compositeImage = mapMaterializedTransversalImage cachedSource cachedTarget compositeMap input
     in forgetChartedImageValid sourceAtlas input `seq`
        nativeCompositionImage sourceAtlas middleAtlas targetAtlas first second (forgetChartedImage input) `seq`
        chartMapForForgets sourceAtlas middleAtlas first backwardSource inverseSource source datum `seq`
        chartMapForForgets sourceAtlas targetAtlas composite backwardSource inverseSource source datum `seq`
        case firstImage of
          TransversalImage middleCell middleDatum ->
            chartMapForForgets middleAtlas targetAtlas second backwardMiddle inverseMiddle middleCell middleDatum `seq`
            forgetChartedImageInjective targetAtlas compositeImage
              (mapMaterializedTransversalImage cachedMiddle cachedTarget secondMap firstImage)
