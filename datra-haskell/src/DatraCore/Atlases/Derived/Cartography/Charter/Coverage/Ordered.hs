{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Cover the exact native image of an existing arrow into a charted Atlas.
module Charter.Coverage.Ordered (chartOrderedImageCoverage) where

import Atlas (Atlas, AtlasObject)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasCoveredPageElement (CoveredPageElement, CoverageWitness, coveredPageElementValid)
import AtlasTransversal.Image (transversalImageFor, transversalImageCovered)
import AtlasTransversal.Image.Validity (transversalImageForValid)
import Charter.Allocation (chartAtlas)
import Charter.Coverage.Image (chartImageCoverage)
import Charter.Data (ChartedDatum)
import OrderedAtlasTransposal (OrderedAtlasTransposal)

-- ALIGN: CHARTER-COVERAGE-ORDERED-IMAGE.
{-@ opaque-reflect chartOrderedImageCoverage @-}
{-@ chartOrderedImageCoverage :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> ordered:{OrderedAtlasTransposal (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           TransversalOwners sourceAtlas (chartAtlas targetAtlas) ordered}
      -> input:{CoveredPageElement sa ss sd | coveredPageElementValid sourceAtlas input}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td) |
           transversalImageCovered sourceAtlas (chartAtlas targetAtlas) ordered input witness
           && witness == chartImageCoverage targetAtlas
                (transversalImageFor atlasObjectEquality atlasObjectEquality sourceAtlas ordered input)} @-}
chartOrderedImageCoverage :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> OrderedAtlasTransposal (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> CoveredPageElement sa ss sd
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)
chartOrderedImageCoverage sourceAtlas targetAtlas ordered input =
  transversalImageForValid atlasObjectEquality atlasObjectEquality
    sourceAtlas (chartAtlas targetAtlas) ordered input `seq`
  chartImageCoverage targetAtlas
    (transversalImageFor atlasObjectEquality atlasObjectEquality sourceAtlas ordered input)
