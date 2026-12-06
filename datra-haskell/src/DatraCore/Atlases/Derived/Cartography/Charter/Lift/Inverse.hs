{-# LANGUAGE CPP #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | The cache inverse and its complete round trip depend only on the unit value.
module Charter.Lift.Inverse (chartLiftBackward, chartLiftLeftInverse) where

import Atlas (Atlas, AtlasObject, atlasAcceptsDatum, atlasOwner, atlasWitnessOwner)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import Charter.Allocation (chartAtlasMembership)
import Charter.Data (ChartedDatum, chartedCellDataValue, chartedDatumValid)
import Charter.Unit.Component (chartUnitValue, chartUnitRoundTrip)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-LIFT-BACKWARD.
{-@ reflect chartLiftBackward @-}
{-@ chartLiftBackward :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s cell | cellTraceValid owner source}
      -> datum:{d cell | atlasAcceptsDatum owner source datum}
      -> {result:Maybe ({charted:ChartedDatum a s d cell | chartedDatumValid owner source charted}) |
           result == Just (chartUnitValue value owner source datum)} @-}
chartLiftBackward :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell)
chartLiftBackward value owner source datum = Just (chartUnitValue value owner source datum)

-- ALIGN: CHARTER-LIFT-LEFT-INVERSE.
{-@ opaque-reflect chartLiftLeftInverse @-}
{-@ chartLiftLeftInverse :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s cell | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d cell | chartedDatumValid owner source datum}
      -> {chartLiftBackward value owner source (chartedCellDataValue datum) == Just datum} @-}
chartLiftLeftInverse :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s cell -> ChartedDatum a s d cell -> ()
chartLiftLeftInverse value owner source datum =
  chartAtlasMembership owner source datum `seq`
  chartUnitRoundTrip value owner source datum
