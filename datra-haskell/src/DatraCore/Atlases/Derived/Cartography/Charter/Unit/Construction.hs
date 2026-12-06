{-# LANGUAGE CPP #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Assemble the raw unit with coverage of its actual ordered image.
module Charter.Unit.Construction (chartUnitFor) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitnessOwner)
import Atlas.Construction (ConstructedAtlasScope)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversal, atlasTransversalOrderedTransposal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Unit.Ordered (chartUnitOrdered)
import Charter.Unit.Coverage (chartUnitCoveredCoverage)

-- ALIGN: CHARTER-UNIT-CACHED-TRANSVERSAL.
{-@ opaque-reflect atlasTransversal @-}
{-@ opaque-reflect chartUnitFor @-}
{-@ chartUnitFor :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {result:AtlasTransversal (AtlasObject a s d)
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           result == atlasTransversal owner (chartAtlas owner) (chartUnitOrdered value owner) (chartUnitCoveredCoverage value owner)
           && atlasTransversalOrderedTransposal result == chartUnitOrdered value owner
           && atlasTransversalCoverageSourceOwner result == Just (atlasOwner owner)
           && atlasTransversalCoverageTargetOwner result == Just (atlasOwner (chartAtlas owner))
           && atlasTransversalCoverageCompatible result
           && TransposalCompatible (atlasTransversalTransposal result)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)
           && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner (chartAtlas owner))} @-}
chartUnitFor :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> AtlasTransversal (AtlasObject a s d)
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
chartUnitFor value owner =
  atlasTransversal owner (chartAtlas owner) (chartUnitOrdered value owner) (chartUnitCoveredCoverage value owner)

