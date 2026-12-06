{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Forget the cache of the actual lift without changing its native output.
module Charter.Lift.Output (chartLiftForForgets) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner, atlasAcceptsDatum
  , normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasAcceptsDatumNormalized
  , atlasNormalizationAgrees )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, composeAtlasTransversals)
import AtlasTransversalMap (atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, mapMaterializedTransversalImageNormalizedInput )
import AtlasTransversal.Image.Payload (TransversalImage (..))
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Image (forgetChartedImage)
import Charter.Image.Composition (nativeCompositionImage)
import Charter.Lift (chartLiftFor, chartLiftBackward, chartLiftLeftInverse)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Forget (chartMapForForgets)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Unit.Component (chartUnitValue)
import Charter.Unit.Construction (chartUnitFor)
import Charter.Unit.Output (chartUnitForImage)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-LIFT-RETURNED-FORGET-IMAGE.
{-@ chartLiftForForgets :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness targetAtlas) arrow}
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {forgetChartedImage (mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalMapTransversal
                (chartLiftFor value sourceAtlas targetAtlas arrow)))) (TransversalImage source datum))
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow))
                (TransversalImage source datum)} @-}
chartLiftForForgets :: AtlasMap (AtlasObject sa ss sd)
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> PageElement ss object -> sd object -> ()
chartLiftForForgets value sourceAtlas targetAtlas arrow source datum =
  chartMapMorphismOwners sourceAtlas targetAtlas arrow `seq`
  chartLiftForResultForgets value sourceAtlas targetAtlas arrow
    (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas arrow)) source datum

-- Keep the returned raw arrow's constructor equation across the map newtype.
{-@ chartLiftForResultForgets :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness targetAtlas) arrow}
      -> returned:{AtlasTransversal (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           returned == composeAtlasTransversals
             (chartMapFor sourceAtlas targetAtlas arrow
               (chartLiftBackward value sourceAtlas) (chartLiftLeftInverse value sourceAtlas))
             (chartUnitFor value sourceAtlas)}
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {forgetChartedImage (mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom returned))
            (TransversalImage source datum))
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow))
                (TransversalImage source datum)} @-}
chartLiftForResultForgets :: forall sa ss sd so sf ta ts td to tf object.
  AtlasMap (AtlasObject sa ss sd) -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> AtlasTransversal (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> PageElement ss object -> sd object -> ()
chartLiftForResultForgets value sourceAtlas targetAtlas arrow _ source datum =
  chartMapMorphismOwners sourceAtlas targetAtlas arrow `seq`
  let backward :: forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell)
      backward = chartLiftBackward value sourceAtlas
      leftInverse :: forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ()
      leftInverse = chartLiftLeftInverse value sourceAtlas
      cachedSource = chartAtlas sourceAtlas
      cachedTarget = chartAtlas targetAtlas
      input = TransversalImage source datum
      unit = chartUnitFor value sourceAtlas
      mapped = chartMapFor sourceAtlas targetAtlas arrow backward leftInverse
      cachedDatum = chartUnitValue value sourceAtlas source datum
      native = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)
  in cachedSource `seq` cachedTarget `seq`
     atlasWitness sourceAtlas `seq` atlasWitness cachedSource `seq` atlasWitness cachedTarget `seq`
     nativeCompositionImage sourceAtlas cachedSource cachedTarget unit mapped input `seq`
     chartUnitForImage value sourceAtlas source datum `seq`
     atlasNormalizationAgrees sourceAtlas source `seq`
     atlasNormalizationAgrees cachedSource source `seq`
     normalizeAtlasElementTraceValid sourceAtlas source `seq`
     atlasAcceptsDatumNormalized cachedSource source cachedDatum `seq`
     chartMapForForgets sourceAtlas targetAtlas arrow backward leftInverse
       (normalizeAtlasElement sourceAtlas source) cachedDatum `seq`
     mapMaterializedTransversalImageNormalizedInput sourceAtlas targetAtlas native input
