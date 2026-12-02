{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Assemble cached coverage through the exposed allocation and data interfaces.
module Charter.LiquidInternal (chartCoverageWitness, chartAtlasMap) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitnessOwner, normalizeAtlasElement
  , atlasNormalizationAgrees, normalizeAtlasElementTraceValid )
import Atlas.Construction (ConstructedAtlasScope)
import AtlasMap (AtlasMap, atlasMap, atlasMapAtlas)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement
  ( CoverageWitness, atlasCoverageWitness, withAtlasCoverageWitness
  , coverageWitnessCovers, coverageWitnessRankMatches
  , coverageRankCanonicalSameOrigin, coverageRankCanonicalUnique )
import Charter.Allocation (chartAtlas, chartAtlasMembership, chartAtlasOriginRank)
import Charter.Data
  ( ChartedDatum, chartedDatumValid, chartedDatumValidNormalized
  , chartedCellDataValue, chartedCellDataRank, chartCellData, chartedCellCoverage )
import PageElements.Structure (PageElement)

-- | Lift the original final-region witness with its canonical cached datum.
-- ALIGN: CHARTER-COVERAGE-WITNESS.
{-@ chartCoverageWitness :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | chartedDatumValid owner source datum}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           coverageWitnessCovers (chartAtlas owner) source datum witness} @-}
chartCoverageWitness :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
chartCoverageWitness owner source datum =
  let original = chartedCellCoverage owner source datum
      value = chartedCellDataValue datum
      charted = chartAtlas owner
  in coverageWitnessRankMatches owner source value original `seq`
     withAtlasCoverageWitness owner original (\region regionDatum ->
       coverageWitnessCovers owner region regionDatum original `seq`
       let cachedRegion = chartCellData owner region regionDatum original ()
           normalizedSource = normalizeAtlasElement charted source
           normalizedRegion = normalizeAtlasElement charted region
       in coverageRankCanonicalSameOrigin owner source value region regionDatum (chartedCellDataRank datum) `seq`
          coverageRankCanonicalUnique owner region regionDatum (chartedCellDataRank datum) (chartedCellDataRank cachedRegion) `seq`
          chartAtlasMembership owner source datum `seq`
          chartAtlasMembership owner region cachedRegion `seq`
          atlasNormalizationAgrees owner source `seq`
          atlasNormalizationAgrees charted source `seq`
          atlasNormalizationAgrees owner region `seq`
          atlasNormalizationAgrees charted region `seq`
          normalizeAtlasElementTraceValid owner source `seq`
          normalizeAtlasElementTraceValid owner region `seq`
          chartedDatumValidNormalized owner source datum `seq`
          chartedDatumValidNormalized owner region cachedRegion `seq`
          chartAtlasOriginRank owner source datum `seq`
          chartAtlasOriginRank owner normalizedSource datum `seq`
          chartAtlasOriginRank owner normalizedRegion cachedRegion `seq`
          atlasCoverageWitness charted source datum region cachedRegion ())

-- | Every accepted cached datum carries coverage for the actual derived owner.
-- ALIGN: CHARTER-ATLAS-COVERED.
{-@ chartAtlasMap :: owner:Atlas a s d o f
      -> {result:AtlasMap (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           atlasWitnessOwner (atlasMapAtlas result) == atlasOwner (chartAtlas owner)} @-}
chartAtlasMap :: Atlas a s d o f
  -> AtlasMap (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
chartAtlasMap owner =
  atlasMap (chartAtlas owner) (\source datum ->
    chartAtlasMembership owner source datum `seq` chartCoverageWitness owner source datum)
