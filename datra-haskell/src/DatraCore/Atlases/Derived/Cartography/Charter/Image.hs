{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Forget only the canonical cache in a complete dependent image.
module Charter.Image
  ( forgetChartedImage, forgetChartedImageValid, forgetChartedImageNormalized ) where

import Atlas (Atlas, atlasNormalizationAgrees)
import AtlasTransversal.Image.Payload
  ( TransversalImage (..), transversalImageValid, normalizeTransversalImage )
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Data (ChartedDatum, chartedCellDataValue)

-- ALIGN: CHARTER-IMAGE-FORGET.
{-@ reflect forgetChartedImage @-}
forgetChartedImage :: TransversalImage s (ChartedDatum a s d) -> TransversalImage s d
forgetChartedImage (TransversalImage occurrence datum) =
  TransversalImage occurrence (chartedCellDataValue datum)

-- ALIGN: CHARTER-IMAGE-FORGET-VALID.
{-@ forgetChartedImageValid :: owner:Atlas a s d o f
      -> image:{TransversalImage s (ChartedDatum a s d) |
           transversalImageValid (chartAtlas owner) image}
      -> {transversalImageValid owner (forgetChartedImage image)} @-}
forgetChartedImageValid :: Atlas a s d o f -> TransversalImage s (ChartedDatum a s d) -> ()
forgetChartedImageValid owner (TransversalImage occurrence datum) =
  chartAtlas owner `seq`
  chartAtlasMembership owner occurrence datum `seq` ()

-- ALIGN: CHARTER-IMAGE-FORGET-NORMALIZED.
{-@ forgetChartedImageNormalized :: owner:Atlas a s d o f
      -> image:TransversalImage s (ChartedDatum a s d)
      -> {forgetChartedImage (normalizeTransversalImage (chartAtlas owner) image)
           == normalizeTransversalImage owner (forgetChartedImage image)} @-}
forgetChartedImageNormalized :: Atlas a s d o f -> TransversalImage s (ChartedDatum a s d) -> ()
forgetChartedImageNormalized owner (TransversalImage occurrence _) =
  chartAtlas owner `seq`
  atlasNormalizationAgrees owner occurrence `seq`
  atlasNormalizationAgrees (chartAtlas owner) occurrence
