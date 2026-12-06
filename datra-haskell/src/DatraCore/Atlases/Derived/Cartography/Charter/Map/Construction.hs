{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Assemble the raw charted transversal and its exact-image coverage.
-- The public witness boundary packages the result as an Atlas-map arrow.
module Charter.Map.Construction
  ( chartMapFor, chartOrdered, chartOrderedImageCoverage, chartAtlas
  , ChartedDatum, ConstructedAtlasScope
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner ) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversal, atlasTransversalTransposal
  , atlasTransversalOrderedTransposal, atlasTransversalCoverageSourceOwner
  , atlasTransversalCoverageTargetOwner )
import Charter.Coverage.Ordered (chartOrderedImageCoverage)
import Charter.Map.Ordered
  ( chartOrdered, chartAtlas, ChartedDatum, ConstructedAtlasScope
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner )
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-MAP-COVERED-CONSTRUCTION.
{-@ opaque-reflect atlasTransversal @-}
{-@ opaque-reflect chartMapFor @-}
{-@ chartMapFor :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> {result:AtlasTransversal
           (AtlasObject (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd))
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           result == atlasTransversal
             (chartAtlas sourceAtlas) (chartAtlas targetAtlas)
             (chartOrdered sourceAtlas targetAtlas arrow backward leftInverse)
             (chartOrderedImageCoverage (chartAtlas sourceAtlas) targetAtlas
               (chartOrdered sourceAtlas targetAtlas arrow backward leftInverse))
           && atlasTransversalOrderedTransposal result
             == chartOrdered sourceAtlas targetAtlas arrow backward leftInverse
           && atlasTransversalCoverageSourceOwner result
             == Just (atlasOwner (chartAtlas sourceAtlas))
           && atlasTransversalCoverageTargetOwner result
             == Just (atlasOwner (chartAtlas targetAtlas))
           && atlasTransversalCoverageCompatible result
           && TransposalCompatible (atlasTransversalTransposal result)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result)
             == Just (atlasOwner (chartAtlas sourceAtlas))
           && atlasTransposalTargetOwner (atlasTransversalTransposal result)
             == Just (atlasOwner (chartAtlas targetAtlas))} @-}
chartMapFor :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasTransversal
       (AtlasObject (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd))
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
chartMapFor sourceAtlas targetAtlas arrow backward leftInverse =
  let sourceChart = chartAtlas sourceAtlas
      targetChart = chartAtlas targetAtlas
      ordered = chartOrdered sourceAtlas targetAtlas arrow backward leftInverse
  in atlasTransversal sourceChart targetChart ordered
       (chartOrderedImageCoverage sourceChart targetAtlas ordered)
