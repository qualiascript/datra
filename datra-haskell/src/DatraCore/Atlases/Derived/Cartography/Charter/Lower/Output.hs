{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | The actual lowering operation projects the complete cached native image.
module Charter.Lower.Output (chartLowerForgets) where

import Atlas (Atlas, AtlasObject, atlasWitness)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, composeAtlasTransversals)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, mapMaterializedTransversalImageNormalizedOutput )
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageValid)
import Charter.Allocation (chartAtlas)
import Charter.Counit.Observation (chartCounitForgets)
import Charter.Counit.Transversal (chartCounit)
import Charter.Data (ChartedDatum)
import Charter.Image (forgetChartedImage, forgetChartedImageNormalized)
import Charter.Image.Composition (nativeCompositionImage)
import Charter.Lower (chartLower)
import Charter.Map.Ownership (chartMapMorphismOwners)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-LOWER-RETURNED-FORGET-IMAGE.
{-@ chartLowerForgets :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> backward:CounitBackward ta ts td targetAtlas
      -> leftInverse:CounitLeftInverse ta ts td targetAtlas backward
      -> arrow:{AtlasTransversalMap (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness (chartAtlas targetAtlas))
             (atlasTransversalMapTransversal arrow)}
      -> input:{TransversalImage ss sd | transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas targetAtlas
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (chartLower targetAtlas backward leftInverse arrow))) input
           == forgetChartedImage (mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalMapTransversal arrow))) input)} @-}
chartLowerForgets :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (forall cell. PageElement ts cell -> td cell -> Maybe (ChartedDatum ta ts td cell))
  -> (forall cell. PageElement ts cell -> ChartedDatum ta ts td cell -> ())
  -> AtlasTransversalMap (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> TransversalImage ss sd -> ()
chartLowerForgets sourceAtlas targetAtlas backward leftInverse arrow input =
  chartAtlas targetAtlas `seq`
  atlasWitness sourceAtlas `seq` atlasWitness (chartAtlas targetAtlas) `seq`
  chartLowerResultForgets sourceAtlas targetAtlas backward leftInverse
    (atlasTransversalMapTransversal arrow) (chartLower targetAtlas backward leftInverse arrow) input

-- Carry the actual lowering's retained constructor equation into the proof.
{-@ chartLowerResultForgets :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> backward:CounitBackward ta ts td targetAtlas
      -> leftInverse:CounitLeftInverse ta ts td targetAtlas backward
      -> first:{AtlasTransversal (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness (chartAtlas targetAtlas)) first}
      -> returned:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           returned == composeAtlasTransversals (chartCounit targetAtlas backward leftInverse) first}
      -> input:{TransversalImage ss sd | transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas targetAtlas
            (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom returned)) input
           == forgetChartedImage (mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom first)) input)} @-}
chartLowerResultForgets :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (forall cell. PageElement ts cell -> td cell -> Maybe (ChartedDatum ta ts td cell))
  -> (forall cell. PageElement ts cell -> ChartedDatum ta ts td cell -> ())
  -> AtlasTransversal (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> TransversalImage ss sd -> ()
chartLowerResultForgets sourceAtlas targetAtlas backward leftInverse first _ input =
  let cachedTarget = chartAtlas targetAtlas
      counit = chartCounit targetAtlas backward leftInverse
      native = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom first)
  in cachedTarget `seq`
     atlasWitness sourceAtlas `seq` atlasWitness cachedTarget `seq` atlasWitness targetAtlas `seq`
     chartMapMorphismOwners sourceAtlas cachedTarget first `seq`
     nativeCompositionImage sourceAtlas cachedTarget targetAtlas first counit input `seq`
     mapMaterializedTransversalImageNormalizedOutput sourceAtlas cachedTarget native input `seq`
     let image = mapMaterializedTransversalImage sourceAtlas cachedTarget native input
     in forgetChartedImageNormalized targetAtlas image `seq`
        case image of
          TransversalImage occurrence datum ->
            chartCounitForgets targetAtlas backward leftInverse occurrence datum
