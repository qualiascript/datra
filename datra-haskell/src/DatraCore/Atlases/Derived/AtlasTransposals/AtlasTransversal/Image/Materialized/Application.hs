{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Identify materialized evaluation with the original covered application.
module AtlasTransversal.Image.Materialized.Application
  ( materializedApplicationImage ) where

import Atlas (atlasAcceptsDatum)
import Atlas.Morphism (AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget)
import Atlas.Morphism.Data (primitiveMorphismDataAgrees)
import Atlas.Materialization (atlasMorphism)
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessCovers
  , withAtlasCoveredPageElementOf, atlasCoveredByWitness )
import AtlasExtent (cellTraceValid)
import AtlasTransversal.Image.Application
  ( coveredMorphismApplication, applicationImage, applicationImageAt )
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload
  ( TransversalImage (..), coveredTransversalImage, transversalImageValid )
import PageElements.Structure (PageElement)

-- | Compare the whole dependent pair, retaining the same accepted input.
-- ALIGN: ATLAS-MATERIALIZED-COVERED-APPLICATION.
{-@ materializedApplicationImage :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> input:{CoveredPageElement sa ss sd | coveredPageElementValid (atlasMorphismSource action) input}
      -> {transversalImageValid (atlasMorphismSource action) (coveredTransversalImage input)
           && mapMaterializedTransversalImage (atlasMorphismSource action) (atlasMorphismTarget action)
                (atlasMorphism action) (coveredTransversalImage input)
                == applicationImage (coveredMorphismApplication action input)} @-}
materializedApplicationImage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> CoveredPageElement sa ss sd -> ()
materializedApplicationImage action input =
  let owner = atlasMorphismSource action
  in withAtlasCoveredPageElementOf owner input $ \source datum witness ->
       atlasCoveredByWitness owner source datum witness `seq`
       materializedApplicationImageAt action input source datum witness

{-@ materializedApplicationImageAt :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> input:{CoveredPageElement sa ss sd | coveredPageElementValid (atlasMorphismSource action) input}
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> witness:{CoverageWitness sa ss sd |
           coverageWitnessCovers (atlasMorphismSource action) source datum witness
           && atlasCoveredByWitness (atlasMorphismSource action) source datum witness == input}
      -> {transversalImageValid (atlasMorphismSource action) (coveredTransversalImage input)
           && mapMaterializedTransversalImage (atlasMorphismSource action) (atlasMorphismTarget action)
                (atlasMorphism action) (coveredTransversalImage input)
                == applicationImage (coveredMorphismApplication action input)} @-}
materializedApplicationImageAt :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> CoveredPageElement sa ss sd -> PageElement ss object -> sd object
  -> CoverageWitness sa ss sd -> ()
materializedApplicationImageAt action input source datum witness =
  let owner = atlasMorphismSource action
  in atlasCoveredByWitness owner source datum witness `seq`
     coveredTransversalImage input `seq`
     transversalImageValid owner (TransversalImage source datum) `seq`
     primitiveMorphismDataAgrees action source `seq`
     applicationImageAt (coveredMorphismApplication action input) source datum witness `seq`
     mapMaterializedTransversalImage owner (atlasMorphismTarget action)
       (atlasMorphism action) (TransversalImage source datum) `seq` ()
