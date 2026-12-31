{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | The forward hom map uses the checked unit for its canonical inverse.
module Charter.Lift (chartLiftBackward, chartLiftLeftInverse, chartLiftFor, chartAtlas) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransposal
  ( atlasTransposalSourceOwner, atlasTransposalTargetOwner, atlasTransposalCompositionOwners )
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal, composeAtlasTransversals
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import AtlasTransversalMap
  ( AtlasTransversalMap, atlasTransversalMap, atlasTransversalMapTransversal )
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Lift.Inverse (chartLiftBackward, chartLiftLeftInverse)
import Charter.Map.Construction (chartMapFor, ConstructedAtlasScope)
import Charter.Unit.Construction (chartUnitFor)

-- ALIGN: CHARTER-LIFT-CACHED-CONSTRUCTION.
-- ALIGN: CHARTER-LIFT-MAP-RETAINS.
{-@ opaque-reflect chartLiftFor @-}
{-@ chartLiftFor :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> {result:AtlasTransversalMap (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           atlasTransversalMapTransversal result == composeAtlasTransversals
             (chartMapFor sourceAtlas targetAtlas arrow
               (chartLiftBackward value sourceAtlas) (chartLiftLeftInverse value sourceAtlas))
             (chartUnitFor value sourceAtlas)
           && atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal result)
             == Just (atlasOwner sourceAtlas)
           && atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal result)
             == Just (atlasOwner (chartAtlas targetAtlas))
           && atlasTransversalCoverageCompatible (atlasTransversalMapTransversal result)
           && TransposalCompatible (atlasTransversalTransposal (atlasTransversalMapTransversal result))
           && atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal result))
             == Just (atlasOwner sourceAtlas)
           && atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal result))
             == Just (atlasOwner (chartAtlas targetAtlas))} @-}
chartLiftFor :: AtlasMap (AtlasObject sa ss sd) -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> AtlasTransversalMap (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
chartLiftFor value sourceAtlas targetAtlas arrow =
  let mapped = chartMapFor sourceAtlas targetAtlas arrow
        (chartLiftBackward value sourceAtlas) (chartLiftLeftInverse value sourceAtlas)
      unit = chartUnitFor value sourceAtlas
  in atlasTransposalCompositionOwners (atlasTransversalTransposal mapped) (atlasTransversalTransposal unit) `seq`
     atlasTransversalMap (composeAtlasTransversals mapped unit)
