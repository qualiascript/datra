{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Lower an arrow into the allocated Charter object through its checked counit.
module Charter.Lower (chartLower, chartHomEquivFrom) where

import Atlas (Atlas, AtlasObject, atlasOwner)
import Atlas.Construction (ConstructedAtlasScope)
import AtlasTransposal
  ( atlasTransposalSourceOwner, atlasTransposalTargetOwner, atlasTransposalCompositionOwners )
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner
  , composeAtlasTransversals )
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import Charter.Allocation (chartAtlas)
import Charter.Counit.Transversal (chartCounit)
import Charter.Data (ChartedDatum, chartedCellDataValue)
import PageElements.Structure (PageElement)

-- Native execution and coverage retain separate owners. Both must meet the
-- allocated counit source; matching their phantom object indices is not enough.
-- ALIGN: CHARTER-LOWER-ASSEMBLY.
-- ALIGN: CHARTER-LOWER-INTERPRETATION.
-- ALIGN: CHARTER-LOWER-FULL-SUBCATEGORY.
{-@ opaque-reflect chartLower @-}
{-@ chartLower :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> arrow:{AtlasTransversalMap source
          (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
        atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)
        && (atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Nothing
          || atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Just (atlasOwner (chartAtlas owner)))
        && TransposalCompatible (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))
        && (atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
          || atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Just (atlasOwner (chartAtlas owner)))}
      -> {result:AtlasTransversal source (AtlasObject a s d) |
        result == composeAtlasTransversals (chartCounit owner backward leftInverse) (atlasTransversalMapTransversal arrow)
        && atlasTransversalCoverageCompatible result
        && atlasTransversalCoverageTargetOwner result == Just (atlasOwner owner)
        && atlasTransversalCoverageSourceOwner result ==
          (if atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal arrow) == Nothing
           then Just (atlasOwner (chartAtlas owner))
           else atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal arrow))
        && TransposalCompatible (atlasTransversalTransposal result)
        && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)
        && atlasTransposalSourceOwner (atlasTransversalTransposal result) ==
          (if atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
           then Just (atlasOwner (chartAtlas owner))
           else atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)))} @-}
chartLower :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasTransversalMap source
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
  -> AtlasTransversal source (AtlasObject a s d)
chartLower owner backward leftInverse arrow =
  let first = atlasTransversalMapTransversal arrow
      second = chartCounit owner backward leftInverse
  in atlasTransposalCompositionOwners (atlasTransversalTransposal second) (atlasTransversalTransposal first) `seq`
     case atlasTransversalCoverageSourceOwner first of
       Nothing -> composeAtlasTransversals second first
       Just _ -> composeAtlasTransversals second first

-- | The inverse direction retains the entire executable composite, including
-- its inverse callbacks and the independently stored coverage action.
-- ALIGN: CHARTER-HOM-EQUIV-FROM.
{-@ opaque-reflect chartHomEquivFrom @-}
{-@ chartHomEquivFrom :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> arrow:{AtlasTransversalMap source
          (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
        atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)
        && (atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Nothing
          || atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal arrow) == Just (atlasOwner (chartAtlas owner)))
        && TransposalCompatible (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))
        && (atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
          || atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Just (atlasOwner (chartAtlas owner)))}
      -> {result:AtlasTransversal source (AtlasObject a s d) |
        result == composeAtlasTransversals (chartCounit owner backward leftInverse) (atlasTransversalMapTransversal arrow)
        && atlasTransversalCoverageCompatible result
        && atlasTransversalCoverageTargetOwner result == Just (atlasOwner owner)
        && atlasTransversalCoverageSourceOwner result ==
          (if atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal arrow) == Nothing
           then Just (atlasOwner (chartAtlas owner))
           else atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal arrow))
        && TransposalCompatible (atlasTransversalTransposal result)
        && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)
        && atlasTransposalSourceOwner (atlasTransversalTransposal result) ==
          (if atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
           then Just (atlasOwner (chartAtlas owner))
           else atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)))} @-}
chartHomEquivFrom :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasTransversalMap source
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
  -> AtlasTransversal source (AtlasObject a s d)
chartHomEquivFrom = chartLower
