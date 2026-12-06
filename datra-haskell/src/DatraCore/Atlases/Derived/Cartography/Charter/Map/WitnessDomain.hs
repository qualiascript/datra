{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Transport the original cache inverse across complete witness elimination.
module Charter.Map.WitnessDomain
  ( chartWitnessAccepts, chartedWitnessValid, chartWitnessDomainAt, chartedWitnessValidAt
  , chartWitnessBackward, chartWitnessLeftInverse ) where

import Atlas (Atlas, atlasAcceptsDatum, atlasOwner, atlasWitnessOwner)
import Atlas.Witness (AtlasWitnessData, atlasWitnessElementValid, atlasWitnessOwnerAgrees)
import Atlas.Witness.Projection (projectAtlasWitness, projectAtlasWitnessOwner)
import AtlasExtent (cellTraceValid)
import Charter.Data (ChartedDatum, chartedDatumValid, chartedCellDataValue)
import PageElements.Structure (PageElement)

{-@ reflect chartOccurrenceMembership @-}
chartOccurrenceMembership :: PageElement s cell -> d cell -> Atlas a s d o f -> Bool
chartOccurrenceMembership source datum owner = atlasAcceptsDatum owner source datum

{-@ reflect chartOccurrenceCachedValidity @-}
chartOccurrenceCachedValidity :: PageElement s cell -> ChartedDatum a s d cell
  -> Atlas a s d o f -> Bool
chartOccurrenceCachedValidity source datum owner = chartedDatumValid owner source datum

{-@ reflect chartWitnessAccepts @-}
chartWitnessAccepts :: AtlasWitnessData object a s d -> PageElement s cell -> d cell -> Bool
chartWitnessAccepts witness source datum =
  projectAtlasWitness (chartOccurrenceMembership source datum) witness

{-@ reflect chartedWitnessValid @-}
chartedWitnessValid :: AtlasWitnessData object a s d -> PageElement s cell
  -> ChartedDatum a s d cell -> Bool
chartedWitnessValid witness source datum =
  projectAtlasWitness (chartOccurrenceCachedValidity source datum) witness

{-@ type CharterWitnessBackward a s d W = forall cell.
      source:{PageElement s cell | atlasWitnessElementValid W source}
      -> datum:{d cell | chartWitnessAccepts W source datum}
      -> Maybe ({cached:ChartedDatum a s d cell | chartedWitnessValid W source cached}) @-}
{-@ type CharterWitnessLeftInverse a s d W B = forall cell.
      source:{PageElement s cell | atlasWitnessElementValid W source}
      -> datum:{ChartedDatum a s d cell | chartedWitnessValid W source datum}
      -> {B source (chartedCellDataValue datum) == Just datum} @-}

-- ALIGN: CHARTER-WITNESS-RAW-DOMAIN.
{-@ chartWitnessDomainAt :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> source:PageElement s cell -> datum:d cell
      -> {(atlasWitnessElementValid witness source <=> cellTraceValid owner source)
           && (chartWitnessAccepts witness source datum <=> atlasAcceptsDatum owner source datum)} @-}
chartWitnessDomainAt :: AtlasWitnessData object a s d -> Atlas a s d o f
  -> PageElement s cell -> d cell -> ()
chartWitnessDomainAt witness owner source datum =
  atlasWitnessOwnerAgrees witness owner source `seq`
  projectAtlasWitnessOwner (chartOccurrenceMembership source datum) witness owner

{-@ chartedWitnessValidAt :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> source:PageElement s cell -> datum:ChartedDatum a s d cell
      -> {chartedWitnessValid witness source datum <=> chartedDatumValid owner source datum} @-}
chartedWitnessValidAt :: AtlasWitnessData object a s d -> Atlas a s d o f
  -> PageElement s cell -> ChartedDatum a s d cell -> ()
chartedWitnessValidAt witness owner source datum =
  projectAtlasWitnessOwner (chartOccurrenceCachedValidity source datum) witness owner

-- ALIGN: CHARTER-WITNESS-BACKWARD.
{-@ opaque-reflect chartWitnessBackward @-}
{-@ chartWitnessBackward :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> backward:CharterWitnessBackward a s d witness
      -> source:{PageElement s cell | cellTraceValid owner source}
      -> datum:{d cell | atlasAcceptsDatum owner source datum}
      -> {result:Maybe ({cached:ChartedDatum a s d cell | chartedDatumValid owner source cached}) |
           result == backward source datum} @-}
chartWitnessBackward :: AtlasWitnessData object a s d -> Atlas a s d o f
  -> (forall cell. PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell))
  -> PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell)
chartWitnessBackward witness owner backward source datum =
  chartWitnessDomainAt witness owner source datum `seq`
  case backward source datum of
    Nothing -> Nothing
    Just cached -> chartedWitnessValidAt witness owner source cached `seq` Just cached

-- ALIGN: CHARTER-WITNESS-BACKWARD-LEFT-INVERSE.
{-@ opaque-reflect chartWitnessLeftInverse @-}
{-@ chartWitnessLeftInverse :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> backward:CharterWitnessBackward a s d witness
      -> leftInverse:CharterWitnessLeftInverse a s d witness backward
      -> source:{PageElement s cell | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d cell | chartedDatumValid owner source datum}
      -> {chartWitnessBackward witness owner backward source (chartedCellDataValue datum) == Just datum} @-}
chartWitnessLeftInverse :: AtlasWitnessData object a s d -> Atlas a s d o f
  -> (forall cell. PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell))
  -> (forall cell. PageElement s cell -> ChartedDatum a s d cell -> ())
  -> PageElement s cell -> ChartedDatum a s d cell -> ()
chartWitnessLeftInverse witness owner backward leftInverse source datum =
  chartedWitnessValidAt witness owner source datum `seq`
  chartWitnessDomainAt witness owner source (chartedCellDataValue datum) `seq`
  leftInverse source datum `seq`
  chartWitnessBackward witness owner backward source (chartedCellDataValue datum) `seq` ()
