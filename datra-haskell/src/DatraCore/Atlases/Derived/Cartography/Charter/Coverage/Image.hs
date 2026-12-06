{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Cover the exact dependent occurrence and datum of an admitted charted image.
module Charter.Coverage.Image (chartImageCoverage) where

import Atlas (Atlas)
import Atlas.Construction (ConstructedAtlasScope)
import AtlasCoveredPageElement (CoverageWitness)
import AtlasTransversal.Image.Payload
  ( TransversalImage (..), transversalImageValid, transversalImageWitnessCovers )
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Coverage (chartCoverageWitness)
import Charter.Data (ChartedDatum)

-- ALIGN: CHARTER-COVERAGE-DEPENDENT-IMAGE.
{-@ reflect chartImageCoverage @-}
{-@ chartImageCoverage :: owner:Atlas a s d o f
      -> image:{TransversalImage s (ChartedDatum a s d) | transversalImageValid (chartAtlas owner) image}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transversalImageWitnessCovers (chartAtlas owner) image witness} @-}
chartImageCoverage :: Atlas a s d o f -> TransversalImage s (ChartedDatum a s d)
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
chartImageCoverage owner (TransversalImage occurrence datum) =
  chartAtlas owner `seq`
  chartAtlasMembership owner occurrence datum `seq`
  chartCoverageWitness owner occurrence datum
