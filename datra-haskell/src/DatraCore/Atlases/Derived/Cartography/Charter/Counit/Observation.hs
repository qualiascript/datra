{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Observe the Hom and complete data action of the actual covered counit.
module Charter.Counit.Observation (chartCounitHom, chartCounitData) where

import Atlas (Atlas, AtlasObject, AtlasObjectPaginationScope, atlasOwner, atlasWitnessOwner)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Witness (AtlasWitness, atlasWitnessElementValid)
import AtlasTransversal (atlasTransversalHom, mapAtlasTransversalData)
import Charter.Allocation (chartAtlas)
import Charter.Counit (chartCounitAction, chartCounitOrdered, chartCounitOrderedDataFor)
import Charter.Counit.Transversal (chartCounit)
import Charter.Data (ChartedDatum)
import OrderedAtlasTransposal (orderedAtlasTransposalHom)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-COUNIT-RETURNED-HOM.
{-@ chartCounitHom :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> {atlasTransversalHom (chartCounit owner backward leftInverse)
           == orderedAtlasTransposalHom (chartCounitOrdered owner backward leftInverse)} @-}
chartCounitHom :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ()) -> ()
{-@ ple chartCounitHom @-}
chartCounitHom owner backward leftInverse = chartCounit owner backward leftInverse `seq` ()

-- ALIGN: CHARTER-COUNIT-RETURNED-DATA.
{-@ chartCounitData :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> witness:{AtlasWitness (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           atlasWitnessOwner witness == atlasOwner (chartAtlas owner)}
      -> source:{PageElement (AtlasObjectPaginationScope
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object |
           atlasWitnessElementValid witness source}
      -> {mapAtlasTransversalData witness (chartCounit owner backward leftInverse) source
           == mapAtlasMorphismActionData
                (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                  (chartCounitAction owner backward leftInverse)) source} @-}
chartCounitData :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasWitness (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
  -> PageElement (AtlasObjectPaginationScope
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object -> ()
chartCounitData owner backward leftInverse witness source =
  mapAtlasTransversalData witness (chartCounit owner backward leftInverse) source `seq`
  chartCounitOrderedDataFor owner backward leftInverse witness source
