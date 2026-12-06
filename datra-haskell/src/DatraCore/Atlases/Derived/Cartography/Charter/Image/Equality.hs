{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Recover complete cached-image equality from complete native-image equality.
module Charter.Image.Equality (forgetChartedImageInjective) where

import Atlas (Atlas)
import AtlasCoveredPageElement (coverageRankCanonical, coverageRankCanonicalUnique)
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageValid)
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Data
  ( ChartedDatum, chartedCellDataRank
  , chartedUnrank, chartedRankRoundTrip )
import Charter.Image (forgetChartedImage, forgetChartedImageValid)
import Numeric.Natural (Natural)

{-@ reflect chartedImageRank @-}
chartedImageRank :: TransversalImage s (ChartedDatum a s d) -> Natural
chartedImageRank (TransversalImage _ datum) = chartedCellDataRank datum

{-@ reflect imageCodeCanonical @-}
{-@ imageCodeCanonical :: owner:Atlas a s d o f
      -> image:{TransversalImage s d | transversalImageValid owner image}
      -> Natural -> Bool @-}
imageCodeCanonical :: Atlas a s d o f -> TransversalImage s d -> Natural -> Bool
imageCodeCanonical owner (TransversalImage source datum) code =
  coverageRankCanonical owner source datum code

{-@ chartedImageCodeCanonical :: owner:Atlas a s d o f
      -> image:{TransversalImage s (ChartedDatum a s d) |
           transversalImageValid (chartAtlas owner) image}
      -> {imageCodeCanonical owner (forgetChartedImage image) (chartedImageRank image)} @-}
chartedImageCodeCanonical :: Atlas a s d o f -> TransversalImage s (ChartedDatum a s d) -> ()
chartedImageCodeCanonical owner image@(TransversalImage source datum) =
  forgetChartedImageValid owner image `seq`
  chartAtlasMembership owner source datum

{-@ imageCodeCanonicalUnique :: owner:Atlas a s d o f
      -> image:{TransversalImage s d | transversalImageValid owner image}
      -> first:{Natural | imageCodeCanonical owner image first}
      -> second:{Natural | imageCodeCanonical owner image second}
      -> {first == second} @-}
imageCodeCanonicalUnique :: Atlas a s d o f -> TransversalImage s d -> Natural -> Natural -> ()
imageCodeCanonicalUnique owner (TransversalImage source datum) first second =
  coverageRankCanonicalUnique owner source datum first second

-- Decode at the occurrence already retained in the complete native pair.
-- No scalar comparison is used to identify two existential cell indices.
{-@ reflect chartedImageFromCode @-}
{-@ chartedImageFromCode :: owner:Atlas a s d o f
      -> image:{TransversalImage s d | transversalImageValid owner image}
      -> Natural -> Maybe (TransversalImage s (ChartedDatum a s d)) @-}
chartedImageFromCode :: Atlas a s d o f -> TransversalImage s d -> Natural
  -> Maybe (TransversalImage s (ChartedDatum a s d))
chartedImageFromCode owner (TransversalImage source _) code =
  case chartedUnrank owner source code of
    Nothing -> Nothing
    Just datum -> Just (TransversalImage source datum)

{-@ chartedImageCodeRoundTrip :: owner:Atlas a s d o f
      -> image:{TransversalImage s (ChartedDatum a s d) |
           transversalImageValid (chartAtlas owner) image}
      -> {chartedImageFromCode owner (forgetChartedImage image) (chartedImageRank image)
           == Just image} @-}
chartedImageCodeRoundTrip :: Atlas a s d o f -> TransversalImage s (ChartedDatum a s d) -> ()
chartedImageCodeRoundTrip owner image@(TransversalImage source datum) =
  forgetChartedImageValid owner image `seq`
  chartAtlasMembership owner source datum `seq`
  chartedRankRoundTrip owner source datum

-- ALIGN: CHARTER-IMAGE-FORGET-INJECTIVE.
{-@ forgetChartedImageInjective :: owner:Atlas a s d o f
      -> first:{TransversalImage s (ChartedDatum a s d) |
           transversalImageValid (chartAtlas owner) first}
      -> second:{TransversalImage s (ChartedDatum a s d) |
           transversalImageValid (chartAtlas owner) second
           && forgetChartedImage second == forgetChartedImage first}
      -> {first == second} @-}
forgetChartedImageInjective :: Atlas a s d o f
  -> TransversalImage s (ChartedDatum a s d) -> TransversalImage s (ChartedDatum a s d) -> ()
forgetChartedImageInjective owner first second =
  forgetChartedImageValid owner first `seq`
  chartedImageCodeCanonical owner first `seq`
  chartedImageCodeCanonical owner second `seq`
  imageCodeCanonicalUnique owner (forgetChartedImage first)
    (chartedImageRank first) (chartedImageRank second) `seq`
  chartedImageCodeRoundTrip owner first `seq`
  chartedImageCodeRoundTrip owner second
