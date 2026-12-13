{-# LANGUAGE CPP #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Recover the complete canonical coalition from its actual covered image.
module Coalition.Element.Image (coalitionFromCoveredImage) where

import Atlas (Atlas, atlasPageElements, normalizeAtlasElement,
  normalizeAtlasElementTraceValid, atlasAcceptsDatum, atlasAcceptsDatumNormalized)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessCovers
  , withAtlasCoveredPageElementOf, atlasCoveredPageElementWitness
  , coverageWitnessOriginRank, coverageWitnessNormalized, coverageWitnessRankMatches )
import AtlasTransversal.Image.Payload
  ( TransversalImage (..), coveredTransversalImage, normalizeTransversalImage, transversalImageWitnessCovers )
import Coalition.Element.Data
  ( CoalitionData, coalitionElementValid, coalitionElementSource, coalitionElementRank
  , coalitionFromCovered, coalitionElementRankExtensionality )
import PageElements (PageElement, originPageElement)

-- | Both witnesses certify the very same complete normalized dependent pair.
{-@ coveredImageRankAgrees :: owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> expected:{CoverageWitness a s d | transversalImageWitnessCovers owner
           (normalizeTransversalImage owner (coveredTransversalImage covered)) expected}
      -> {coverageWitnessOriginRank (atlasCoveredPageElementWitness covered) == coverageWitnessOriginRank expected} @-}
coveredImageRankAgrees :: Atlas a s d o f -> CoveredPageElement a s d -> CoverageWitness a s d -> ()
coveredImageRankAgrees owner covered expected =
  withAtlasCoveredPageElementOf owner covered (coveredImageRankAt owner covered expected)

{-@ coveredImageRankAt :: owner:Atlas a s d o f -> covered:CoveredPageElement a s d
      -> expected:{CoverageWitness a s d | transversalImageWitnessCovers owner
           (normalizeTransversalImage owner (coveredTransversalImage covered)) expected}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> original:{CoverageWitness a s d | coverageWitnessCovers owner source datum original
           && original == atlasCoveredPageElementWitness covered
           && coveredTransversalImage covered == TransversalImage source datum}
      -> {coverageWitnessOriginRank (atlasCoveredPageElementWitness covered) == coverageWitnessOriginRank expected} @-}
coveredImageRankAt :: Atlas a s d o f -> CoveredPageElement a s d -> CoverageWitness a s d
  -> PageElement s object -> d object -> CoverageWitness a s d -> ()
coveredImageRankAt owner _ expected source datum original =
  let normalized = normalizeAtlasElement owner source
  in normalizeAtlasElementTraceValid owner source `seq`
     atlasAcceptsDatumNormalized owner source datum `seq`
     coverageWitnessNormalized owner source datum original `seq`
     coverageWitnessRankMatches owner normalized datum original `seq`
     coverageWitnessRankMatches owner normalized datum expected

-- | Canonical extensionality recovers the whole record only after the witness
-- has been checked against the actual image, including its dependent datum.
-- ALIGN: COALITION-FROM-COVERED-IMAGE.
{-@ coalitionFromCoveredImage :: owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> expected:{CoalitionData a s d | coalitionElementValid owner expected
           && coalitionElementSource expected == originPageElement (atlasPageElements owner)}
      -> witness:{CoverageWitness a s d | transversalImageWitnessCovers owner
           (normalizeTransversalImage owner (coveredTransversalImage covered)) witness
           && coverageWitnessOriginRank witness == coalitionElementRank expected}
      -> {coalitionFromCovered owner covered == expected} @-}
coalitionFromCoveredImage :: Atlas a s d o f -> CoveredPageElement a s d
  -> CoalitionData a s d -> CoverageWitness a s d -> ()
coalitionFromCoveredImage owner covered expected witness =
  coveredImageRankAgrees owner covered witness `seq`
  coalitionElementRankExtensionality owner (coalitionFromCovered owner covered) expected
