{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Assemble the counit only after its independent image/coverage proof closes.
module Charter.Counit.Transversal (chartCounit) where

import Atlas (Atlas, AtlasObject, atlasOwner)
import Atlas.Construction (ConstructedAtlasScope)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversal, atlasTransversalOrderedTransposal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import Charter.Allocation (chartAtlas)
import Charter.Counit (chartCounitOrdered)
import Charter.Counit.Coverage (chartCounitCoveredCoverage)
import Charter.Data (ChartedDatum)
import PageElements.Structure (PageElement)

-- | Assemble the ordered action with checked coverage for its exact image.
-- ALIGN: CHARTER-COUNIT-ARROW.
-- ALIGN: CHARTER-COUNIT-CACHED-TRANSVERSAL.
{-@ opaque-reflect chartCounit @-}
{-@ chartCounit :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> {result:AtlasTransversal
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) (AtlasObject a s d) |
           atlasTransversalOrderedTransposal result == chartCounitOrdered owner backward leftInverse
           && atlasTransversalCoverageSourceOwner result == Just (atlasOwner (chartAtlas owner))
           && atlasTransversalCoverageTargetOwner result == Just (atlasOwner owner)
           && atlasTransversalCoverageCompatible result
           && TransposalCompatible (atlasTransversalTransposal result)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result) == Just (atlasOwner (chartAtlas owner))
           && atlasTransposalTargetOwner (atlasTransversalTransposal result) == Just (atlasOwner owner)} @-}
chartCounit :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasTransversal
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) (AtlasObject a s d)
chartCounit owner backward leftInverse =
  atlasTransversal (chartAtlas owner) owner (chartCounitOrdered owner backward leftInverse)
    (chartCounitCoveredCoverage owner backward leftInverse)
