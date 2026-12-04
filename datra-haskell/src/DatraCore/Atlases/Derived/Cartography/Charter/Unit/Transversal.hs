{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Assemble the complete unit with coverage of its actual ordered image.
module Charter.Unit.Transversal (ChartedAtlasObject, chartUnitFor, chartUnit) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality (..), atlasOwner, atlasWitnessOwner, withAtlasWitness
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import Atlas.Construction (ConstructedAtlasScope)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversal, atlasTransversalOrderedTransposal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum, ChartedCellData)
import Charter.Unit.Ordered (chartUnitOrdered)
import Charter.Unit.Coverage (chartUnitCoveredCoverage)

-- | The cached-data recipe and source owner determine the allocated object.
type ChartedAtlasObject source =
  AtlasObject
    (ConstructedAtlasScope ChartedDatum (AtlasObjectAtlasScope source)
      (AtlasObjectPaginationScope source) (AtlasObjectCellData source))
    (AtlasObjectPaginationScope source)
    (ChartedCellData source)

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

-- ALIGN: CHARTER-UNIT-INTERPRETATION.
{-@ opaque-reflect chartUnit @-}
{-@ chartUnit :: value:AtlasMap source
      -> {result:AtlasTransversal source (ChartedAtlasObject source) |
           atlasTransversalCoverageSourceOwner result == Just (atlasWitnessOwner (atlasMapAtlas value))
           && atlasTransversalCoverageCompatible result
           && TransposalCompatible (atlasTransversalTransposal result)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result) == Just (atlasWitnessOwner (atlasMapAtlas value))
           && atlasTransversalCoverageTargetOwner result == atlasTransposalTargetOwner (atlasTransversalTransposal result)
           && atlasTransversalCoverageTargetOwner result /= Nothing} @-}
chartUnit :: AtlasMap source -> AtlasTransversal source (ChartedAtlasObject source)
chartUnit value = withAtlasWitness (atlasMapAtlas value) (chartUnitAt value)

-- ALIGN: CHARTER-UNIT-OWNER-ELIMINATION.
{-@ chartUnitAt :: value:AtlasMap source -> AtlasObjectEquality source a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {result:AtlasTransversal source (ChartedAtlasObject source) |
           atlasTransversalCoverageSourceOwner result == Just (atlasOwner owner)
           && atlasTransversalCoverageTargetOwner result == Just (atlasOwner (chartAtlas owner))
           && atlasTransversalCoverageCompatible result
           && TransposalCompatible (atlasTransversalTransposal result)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)
           && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner (chartAtlas owner))} @-}
chartUnitAt :: AtlasMap source -> AtlasObjectEquality source a s d -> Atlas a s d o f
  -> AtlasTransversal source (ChartedAtlasObject source)
chartUnitAt value equality@AtlasObjectEquality owner = chartUnitFor (atlasMapFor equality value) owner
