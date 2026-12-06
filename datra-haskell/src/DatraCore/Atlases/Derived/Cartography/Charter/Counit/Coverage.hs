{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
-- The explicit contracts keep the partially applied cached datum family out
-- of inference at the rank-polymorphic covered-input eliminator.
{-@ LIQUID "--fast" @-}

-- | Coverage of the exact dependent image of the allocated Charter counit.
module Charter.Counit.Coverage
  ( chartCounitCoveredImageAgrees, chartCounitCachedWitness, chartCounitCoveredCoverage ) where

import Atlas (Atlas, atlasAcceptsDatum)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism (IdentityAtlasObjectMap)
import Atlas.Morphism.Index (atlasObjectEquality)
import Atlas.Witness
  ( AtlasObject, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, atlasWitnessOwnerAgrees )
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessCovers
  , atlasCoveredByWitness, withAtlasCoveredPageElementOf, coveredObservationAt )
import AtlasExtent (cellTraceValid)
import AtlasTransversal.Image.Application
  ( coveredMorphismApplication, applicationImage, applicationImageAt
  , transportCoveredMorphismApplication, orderedApplicationImageAgrees )
import AtlasTransversal.Image
  ( transportCoverageOwner, transportCoverageInput, coverageSourceWitness
  , transversalImage, transversalImageFor
  , transversalImageIdentityAgrees, transversalImageWitnessCovers, transversalImageCovered )
import Charter.Allocation (chartAtlas)
import Charter.Counit
  ( chartCounitAction, chartCounitOrdered, chartCounitOrderedDataFor, chartCounitImageCoverage, chartCounitCoverage )
import Charter.Data (ChartedDatum, chartedCellDataValue, chartedCellCoverage)
import PageElements.Structure (PageElement)

-- | Transport the action together with its accepted input, then use pointwise
-- evaluator agreement before recovering equality of the complete image.
-- ALIGN: CHARTER-COUNIT-COVERED-IMAGE.
{-@ chartCounitCoveredImageAgrees :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> input:{CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coveredPageElementValid (chartAtlas owner) input}
      -> {transversalImageFor atlasObjectEquality atlasObjectEquality (chartAtlas owner)
            (chartCounitOrdered owner backward leftInverse) input
           == applicationImage (coveredMorphismApplication (chartCounitAction owner backward leftInverse) input)} @-}
chartCounitCoveredImageAgrees :: forall a s d o f. Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) -> ()
chartCounitCoveredImageAgrees owner backward leftInverse input =
  let action = chartCounitAction owner backward leftInverse
      application = coveredMorphismApplication action input
      native = transportCoveredMorphismApplication atlasObjectEquality atlasObjectEquality application
      sourceOwner = transportCoverageOwner atlasObjectEquality (chartAtlas owner)
      witness = coverageSourceWitness atlasObjectEquality sourceOwner
      ordered = chartCounitOrdered owner backward leftInverse
      image = transversalImageFor atlasObjectEquality atlasObjectEquality (chartAtlas owner) ordered input
  in orderedApplicationImageAgrees witness native ordered
       (\occurrence ->
         atlasWitnessOwnerAgrees
           @(AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
           @(AtlasObjectAtlasScope (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
           @(AtlasObjectPaginationScope (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
           @(AtlasObjectCellData (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
           @o @f witness sourceOwner occurrence `seq`
         chartCounitOrderedDataFor owner backward leftInverse witness occurrence) `seq`
     transversalImage witness sourceOwner ordered
       (transportCoverageInput atlasObjectEquality (chartAtlas owner) input) `seq`
     transversalImageIdentityAgrees @s @d (applicationImage application) image

-- | Eliminate the original covered payload only after retaining its complete
-- reconstruction. Its cached witness then covers the application image.
{-@ chartCounitApplicationCoverageAt :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> input:{CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coveredPageElementValid (chartAtlas owner) input}
      -> source:{PageElement s object | cellTraceValid (chartAtlas owner) source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> evidence:{CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coverageWitnessCovers (chartAtlas owner) source datum evidence
           && atlasCoveredByWitness (chartAtlas owner) source datum evidence == input}
      -> {transversalImageWitnessCovers owner
           (applicationImage (coveredMorphismApplication (chartCounitAction owner backward leftInverse) input))
           (chartCounitCachedWitness owner input)} @-}
chartCounitApplicationCoverageAt :: forall a s d o f object. Atlas a s d o f
  -> (forall cell. PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell))
  -> (forall cell. PageElement s cell -> ChartedDatum a s d cell -> ())
  -> CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> PageElement s object -> ChartedDatum a s d object
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> ()
chartCounitApplicationCoverageAt owner backward leftInverse input source datum evidence =
  coveredObservationAt @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d)
    @o @f @object @(CoverageWitness a s d)
    (chartAtlas owner) source datum evidence (chartCounitCachedWitnessAt owner) `seq`
  chartCounitCachedWitnessAt owner source datum evidence `seq`
  chartCounitCachedWitness owner input `seq`
  applicationImageAt @IdentityAtlasObjectMap @(ConstructedAtlasScope ChartedDatum a s d) @a
    @s @s @(ChartedDatum a s d) @d @o @f @o @f @object
    (coveredMorphismApplication (chartCounitAction owner backward leftInverse) input)
    source datum evidence `seq`
  chartCounitImageCoverage owner backward leftInverse source datum `seq` ()

-- | Observe the retained cache without running an inverse or evaluating the
-- ordered arrow. Coverage below identifies this witness with the exact image.
-- ALIGN: CHARTER-COUNIT-CACHED-WITNESS.
{-@ opaque-reflect chartCounitCachedWitness @-}
{-@ chartCounitCachedWitness :: owner:Atlas a s d o f
      -> input:{CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coveredPageElementValid (chartAtlas owner) input}
      -> {witness:CoverageWitness a s d | witness == withAtlasCoveredPageElementOf
           (chartAtlas owner) input (chartCounitCachedWitnessAt owner)} @-}
chartCounitCachedWitness :: forall a s d o f. Atlas a s d o f
  -> CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> CoverageWitness a s d
chartCounitCachedWitness owner input =
  withAtlasCoveredPageElementOf @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d)
    @o @f @(CoverageWitness a s d) (chartAtlas owner) input (chartCounitCachedWitnessAt owner)

{-@ opaque-reflect chartCounitCachedWitnessAt @-}
{-@ chartCounitCachedWitnessAt :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid (chartAtlas owner) source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
      -> {witness:CoverageWitness a s d | witness == chartedCellCoverage owner source datum} @-}
chartCounitCachedWitnessAt :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> CoverageWitness a s d
chartCounitCachedWitnessAt owner source datum _ =
  chartAtlas owner `seq` chartCounitCoverage owner source datum

-- ALIGN: CHARTER-COUNIT-COVERED-COVERAGE.
{-@ opaque-reflect chartCounitCoveredCoverage @-}
{-@ chartCounitCoveredCoverage :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> input:{CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coveredPageElementValid (chartAtlas owner) input}
      -> {witness:CoverageWitness a s d | witness == chartCounitCachedWitness owner input
           && transversalImageCovered (chartAtlas owner) owner
                (chartCounitOrdered owner backward leftInverse) input witness} @-}
chartCounitCoveredCoverage :: forall a s d o f. Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> CoveredPageElement (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> CoverageWitness a s d
chartCounitCoveredCoverage owner backward leftInverse input =
  -- Keep this owner named: the rank-polymorphic eliminator's refinements must
  -- refer to a binding that remains in scope when its result is generalized.
  let sourceOwner = chartAtlas owner
  in chartCounitCoveredImageAgrees owner backward leftInverse input `seq`
     withAtlasCoveredPageElementOf @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d)
       @o @f @() sourceOwner input (\source datum evidence ->
       atlasCoveredByWitness sourceOwner source datum evidence `seq`
       chartCounitApplicationCoverageAt owner backward leftInverse input source datum evidence) `seq`
     chartCounitCachedWitness owner input

