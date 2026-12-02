{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
-- All carrier and law contracts are explicit. Avoid inferring refinements on
-- the partially applied carrier family as though it were a cell datum.
{-@ LIQUID "--fast" @-}

-- | Assemble the certified cached action through the public Atlas interface.
module Charter.LiquidInternal (chartedPresentation, chartAtlas, chartAtlasMembership) where

import Atlas
  ( Atlas, AtlasPresentation, atlasPresentationForPredicate
  , atlasPresentationPagination, atlasPresentationAction, atlasPagination, atlasDescription
  , atlasAcceptsDatum, atlasDescriptionMembership, atlasMembership, atlasNormalizationAgrees )
import Atlas.Construction (AtlasDataConstruction (..), ConstructedAtlasScope, constructAtlasData)
import AtlasExtent (cellTraceValid)
import PageElements.Structure (PageElement)
import Charter.Data
  ( ChartedDatum, chartedDatumValid, chartedDatumValidNormalized, chartedAction
  , chartedNormalizedIdentityLaw, chartedNormalizedCompositionLaw
  , chartedNormalizedCoherenceLaw, chartedNormalizedDisjointLaw )

{-@ opaque-reflect chartedAction @-}

{-@ opaque-reflect atlasPresentationPagination @-}
{-@ opaque-reflect atlasPresentationAction @-}

-- | Certify the owning pagination and the complete normalized data assignment.
-- ALIGN: CHARTER-PRESENTATION-INTERPRETATION.
{-@ chartedPresentation :: owner:Atlas a s d o f
      -> {presentation:AtlasPresentation s (ChartedDatum a s d) o f |
           atlasPresentationPagination presentation == atlasPagination owner
           && atlasPresentationAction presentation == chartedAction owner} @-}
chartedPresentation :: Atlas a s d o f -> AtlasPresentation s (ChartedDatum a s d) o f
chartedPresentation owner =
  atlasPresentationForPredicate (atlasPagination owner) (chartedDatumValid owner) (chartedAction owner)
    (chartedNormalizedIdentityLaw owner)
    (chartedNormalizedCompositionLaw owner)
    (chartedNormalizedCoherenceLaw owner)
    (chartedNormalizedDisjointLaw owner)

-- The canonical cached-data recipe is fixed for this data-family constructor.
{-@ instance AtlasDataConstruction ChartedDatum where
      atlasDataPresentation :: owner:Atlas a s d o f
        -> {presentation:AtlasPresentation s (ChartedDatum a s d) o f |
             atlasPresentationPagination presentation == atlasPagination owner
             && atlasPresentationAction presentation == chartedAction owner}
  @-}
instance AtlasDataConstruction ChartedDatum where
  atlasDataPresentation = chartedPresentation

-- | Retain the canonical cached presentation when allocating the derived owner.
-- ALIGN: CHARTER-ATLAS-INTERPRETATION.
{-@ opaque-reflect chartAtlas @-}
{-@ chartAtlas :: owner:Atlas a s d o f
      -> {value:Atlas (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) o f |
           atlasPagination value == atlasPagination owner
           && atlasPresentationAction (atlasDescription value) == chartedAction owner} @-}
chartAtlas :: Atlas a s d o f
  -> Atlas (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) o f
chartAtlas owner =
  retainChartedAtlas owner (atlasDataPresentation @ChartedDatum owner) (constructAtlasData owner)

{-@ retainChartedAtlas :: owner:Atlas a s d o f
      -> presentation:{AtlasPresentation s (ChartedDatum a s d) o f |
           atlasPresentationAction presentation == chartedAction owner}
      -> value:{Atlas (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) o f |
           atlasDescription value == presentation && atlasPagination value == atlasPagination owner}
      -> {result:Atlas (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) o f |
           atlasPagination result == atlasPagination owner
           && atlasPresentationAction (atlasDescription result) == chartedAction owner} @-}
retainChartedAtlas :: Atlas a s d o f -> AtlasPresentation s (ChartedDatum a s d) o f
  -> Atlas (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) o f
  -> Atlas (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) o f
retainChartedAtlas _ _ value = value

-- | Allocation keeps exactly the original owner's canonical cached carrier.
-- ALIGN: CHARTER-ALLOCATION-MEMBERSHIP.
{-@ chartAtlasMembership :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:ChartedDatum a s d object
      -> {atlasAcceptsDatum (chartAtlas owner) source datum == chartedDatumValid owner source datum} @-}
chartAtlasMembership :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ()
chartAtlasMembership owner source datum =
  chartedAction owner `seq`
  atlasMembership (chartedDatumValid owner) `seq`
  atlasNormalizationAgrees owner source `seq`
  atlasNormalizationAgrees (chartAtlas owner) source `seq`
  atlasDescriptionMembership (chartAtlas owner) source datum `seq`
  chartedDatumValidNormalized owner source datum
