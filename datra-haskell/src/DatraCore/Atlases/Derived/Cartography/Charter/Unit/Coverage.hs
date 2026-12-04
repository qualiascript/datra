{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Coverage belongs to the complete dependent image of the unit action.
module Charter.Unit.Coverage
  ( chartUnitCoveredImageAgrees, chartUnitCoveredWitness, chartUnitCoveredCoverage ) where

import Atlas (Atlas, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism (IdentityAtlasObjectMap)
import Atlas.Morphism.Index (atlasObjectEquality)
import Atlas.Witness
  ( AtlasObject, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, atlasWitnessOwnerAgrees )
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessCovers
  , atlasCoveredByWitness, withAtlasCoveredPageElementOf, coveredObservationAt )
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal.Image.Application
  ( coveredMorphismApplication, applicationImage, applicationImageAt
  , transportCoveredMorphismApplication, orderedApplicationImageAgrees )
import AtlasTransversal.Image
  ( transportCoverageOwner, transportCoverageInput, coverageSourceWitness
  , transversalImage, transversalImageFor
  , transversalImageIdentityAgrees, transversalImageWitnessCovers, transversalImageCovered )
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Unit.Action (chartUnitAction)
import Charter.Unit.Ordered (chartUnitOrdered, chartUnitOrderedDataFor)
import Charter.Unit.Image (chartUnitImageCoverage)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-UNIT-COVERED-IMAGE.
{-@ chartUnitCoveredImageAgrees :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> input:{CoveredPageElement a s d | coveredPageElementValid owner input}
      -> {transversalImageFor atlasObjectEquality atlasObjectEquality owner
            (chartUnitOrdered value owner) input
           == applicationImage (coveredMorphismApplication (chartUnitAction value owner) input)} @-}
chartUnitCoveredImageAgrees :: forall a s d o f. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> CoveredPageElement a s d -> ()
chartUnitCoveredImageAgrees value owner input =
  let action = chartUnitAction value owner
      application = coveredMorphismApplication action input
      native = transportCoveredMorphismApplication atlasObjectEquality atlasObjectEquality application
      sourceOwner = transportCoverageOwner atlasObjectEquality owner
      witness = coverageSourceWitness atlasObjectEquality sourceOwner
      ordered = chartUnitOrdered value owner
      image = transversalImageFor atlasObjectEquality atlasObjectEquality owner ordered input
  in orderedApplicationImageAgrees witness native ordered
       (\occurrence ->
         atlasWitnessOwnerAgrees @(AtlasObject a s d)
           @(AtlasObjectAtlasScope (AtlasObject a s d))
           @(AtlasObjectPaginationScope (AtlasObject a s d))
           @(AtlasObjectCellData (AtlasObject a s d)) @o @f witness sourceOwner occurrence `seq`
         chartUnitOrderedDataFor value owner witness occurrence) `seq`
     transversalImage witness sourceOwner ordered
       (transportCoverageInput atlasObjectEquality owner input) `seq`
     transversalImageIdentityAgrees @s @(ChartedDatum a s d) (applicationImage application) image

{-@ chartUnitApplicationCoverageAt :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> input:{CoveredPageElement a s d | coveredPageElementValid owner input}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> evidence:{CoverageWitness a s d | coverageWitnessCovers owner source datum evidence
           && atlasCoveredByWitness owner source datum evidence == input}
      -> {transversalImageWitnessCovers (chartAtlas owner)
           (applicationImage (coveredMorphismApplication (chartUnitAction value owner) input))
           (chartUnitCoveredWitness value owner input)} @-}
chartUnitApplicationCoverageAt :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> CoveredPageElement a s d -> PageElement s object -> d object -> CoverageWitness a s d -> ()
chartUnitApplicationCoverageAt value owner input source datum evidence =
  coveredObservationAt @a @s @d @o @f @object
    @(CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
    owner source datum evidence (chartUnitCoveredWitnessAt value owner) `seq`
  chartUnitCoveredWitnessAt value owner source datum evidence `seq`
  chartUnitCoveredWitness value owner input `seq`
  applicationImageAt @IdentityAtlasObjectMap @a @(ConstructedAtlasScope ChartedDatum a s d)
    @s @s @d @(ChartedDatum a s d) @o @f @o @f @object
    (coveredMorphismApplication (chartUnitAction value owner) input) source datum evidence `seq`
  chartUnitImageCoverage value owner source datum `seq` ()

-- ALIGN: CHARTER-UNIT-COVERED-WITNESS.
{-@ opaque-reflect chartUnitCoveredWitness @-}
{-@ chartUnitCoveredWitness :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> input:{CoveredPageElement a s d | coveredPageElementValid owner input}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           witness == withAtlasCoveredPageElementOf owner input (chartUnitCoveredWitnessAt value owner)} @-}
chartUnitCoveredWitness :: forall a s d o f. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> CoveredPageElement a s d
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
chartUnitCoveredWitness value owner input =
  withAtlasCoveredPageElementOf @a @s @d @o @f
    @(CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
    owner input (chartUnitCoveredWitnessAt value owner)

{-@ opaque-reflect chartUnitCoveredWitnessAt @-}
{-@ chartUnitCoveredWitnessAt :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> CoverageWitness a s d
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           witness == chartUnitImageCoverage value owner source datum} @-}
chartUnitCoveredWitnessAt :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> CoverageWitness a s d
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
chartUnitCoveredWitnessAt value owner source datum _ = chartUnitImageCoverage value owner source datum

-- ALIGN: CHARTER-UNIT-COVERED-COVERAGE.
{-@ opaque-reflect chartUnitCoveredCoverage @-}
{-@ chartUnitCoveredCoverage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> input:{CoveredPageElement a s d | coveredPageElementValid owner input}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           witness == chartUnitCoveredWitness value owner input
           && transversalImageCovered owner (chartAtlas owner) (chartUnitOrdered value owner) input witness} @-}
chartUnitCoveredCoverage :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> CoveredPageElement a s d
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
chartUnitCoveredCoverage value owner input =
  chartUnitCoveredImageAgrees value owner input `seq`
  withAtlasCoveredPageElementOf owner input (\source datum evidence ->
    atlasCoveredByWitness owner source datum evidence `seq`
    chartUnitApplicationCoverageAt value owner input source datum evidence) `seq`
  chartUnitCoveredWitness value owner input
