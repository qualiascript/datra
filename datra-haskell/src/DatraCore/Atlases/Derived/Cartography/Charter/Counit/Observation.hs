{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Observe the Hom and complete data action of the actual covered counit.
module Charter.Counit.Observation (chartCounitHom, chartCounitData, chartCounitForgets) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectPaginationScope, atlasOwner, atlasWitness, atlasWitnessOwner
  , atlasAcceptsDatum, normalizeAtlasElement )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Witness (AtlasWitness, atlasWitnessElementValid)
import AtlasExtent (cellTraceValid)
import AtlasTransposal (atlasTransposalTargetWitness)
import AtlasTransversal
  ( atlasTransversalHom, atlasTransversalHomOwned, atlasTransversalTransposal
  , mapAtlasTransversalData )
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Observation (transversalActionMaterializedData)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import Charter.Allocation (chartAtlas)
import Charter.Counit (chartCounitAction, chartCounitOrdered, chartCounitOrderedDataFor, chartCounitImage)
import Charter.Counit.Transversal (chartCounit)
import Charter.Data (ChartedDatum, chartedCellDataValue)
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

-- | The actual returned counit normalizes the owning occurrence and projects
-- its complete datum. The supplied inverse remains part of the retained arrow.
-- ALIGN: CHARTER-COUNIT-RETURNED-FORGET-IMAGE.
{-@ chartCounitForgets :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {mapMaterializedTransversalImage (chartAtlas owner) owner
            (materializeAtlasObjectHom (atlasWitness (chartAtlas owner))
              (atlasTransversalHom (chartCounit owner backward leftInverse)))
            (TransversalImage source datum)
           == TransversalImage (normalizeAtlasElement owner source) (chartedCellDataValue datum)} @-}
chartCounitForgets :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement s object -> ChartedDatum a s d object -> ()
{-@ ple chartCounitForgets @-}
chartCounitForgets owner backward leftInverse source datum =
  let charted = chartAtlas owner
      witness = atlasWitness charted
      counit = chartCounit owner backward leftInverse
      hom = atlasTransversalHom counit
      morphism = materializeAtlasObjectHom witness hom
      action = chartCounitAction owner backward leftInverse
  in charted `seq`
     action `seq`
     transversalActionMaterializedData atlasObjectEquality atlasObjectEquality action witness counit
       (chartCounitData owner backward leftInverse witness) morphism source `seq`
     atlasTransversalHomOwned witness counit `seq`
     atlasTransposalTargetWitness witness (atlasTransversalTransposal counit) `seq`
     chartCounitImage owner backward leftInverse source datum `seq`
     mapMaterializedTransversalImage charted owner morphism (TransversalImage source datum) `seq` ()
