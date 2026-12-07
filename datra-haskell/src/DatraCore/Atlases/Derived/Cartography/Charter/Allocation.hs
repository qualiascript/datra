{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
-- Explicit contracts avoid inferring a cell-datum refinement for a partially
-- applied carrier family in the higher-kinded presentation constructor.
{-@ LIQUID "--fast" @-}

-- | Assemble the certified cached action through the public Atlas interface.
module Charter.Allocation
  ( chartedPresentation, chartAtlas, chartAtlasMembership, chartAtlasDataRank, chartAtlasDataMap
  , chartAtlasOriginRank, chartAtlasNormalizedMembership ) where

import Atlas
  ( Atlas, AtlasPresentation, atlasPresentationForPredicate
  , atlasPresentationPagination, atlasPresentationAction, atlasPagination, atlasDescription
  , atlasAcceptsDatum, atlasDescriptionMembership, atlasMembership, atlasNormalizationAgrees
  , atlasDataAt, normalizeAtlasElement, normalizeAtlasElementTraceValid
  , mapAtlasData, atlasDescriptionMap, atlasArrowNormalizationAgrees, atlasPageElements )
import Atlas.Construction (AtlasDataConstruction (..), ConstructedAtlasScope, constructAtlasData)
import AtlasExtent (cellTraceValid, cellTraceHasOrigin, atlasCellOriginRankAt)
import AtlasCoveredPageElement (atlasOriginImageRank)
import PageElements.Structure (PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget, pageElementArrow)
import qualified PageElements as Elements
import Dominion (rank)
import DomanialInsertion (applyInsertion)
import Charter.Data
  ( ChartedDatum, chartedDatumValid, chartedDatumValidNormalized, chartedAction
  , chartedCellDataRank, chartedDominion, chartedDataMap, chartedNormalizedInsertionMap
  , chartedNormalizedIdentityLaw, chartedNormalizedCompositionLaw
  , chartedNormalizedCoherenceLaw, chartedNormalizedDisjointLaw )

{-@ opaque-reflect chartedAction @-}

{-@ opaque-reflect atlasPresentationPagination @-}
{-@ opaque-reflect atlasPresentationAction @-}
{-@ opaque-reflect rank @-}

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

-- | Raw occurrences are observed through their owning normalized carrier.
-- ALIGN: CHARTER-ALLOCATION-NORMALIZED-MEMBERSHIP.
{-@ chartAtlasNormalizedMembership :: owner:Atlas a s d o f
      -> source:PageElement s object -> datum:ChartedDatum a s d object
      -> {atlasAcceptsDatum (chartAtlas owner) source datum
           == chartedDatumValid owner (normalizeAtlasElement owner source) datum} @-}
chartAtlasNormalizedMembership :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ()
chartAtlasNormalizedMembership owner source datum =
  chartedAction owner `seq`
  atlasMembership (chartedDatumValid owner) `seq`
  atlasNormalizationAgrees owner source `seq`
  atlasNormalizationAgrees (chartAtlas owner) source `seq`
  atlasDescriptionMembership (chartAtlas owner) source datum

-- | Allocation keeps exactly the original owner's canonical cached carrier.
-- ALIGN: CHARTER-ALLOCATION-MEMBERSHIP.
{-@ chartAtlasMembership :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:ChartedDatum a s d object
      -> {atlasAcceptsDatum (chartAtlas owner) source datum == chartedDatumValid owner source datum} @-}
chartAtlasMembership :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ()
chartAtlasMembership owner source datum =
  chartAtlasNormalizedMembership owner source datum `seq`
  chartedDatumValidNormalized owner source datum

-- | The allocated cell Dominion uses the retained canonical coverage code.
-- ALIGN: CHARTER-ALLOCATION-RANK.
{-@ chartAtlasDataRank :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | chartedDatumValid owner source datum}
      -> {rank (atlasDataAt (chartAtlas owner) source) datum == chartedCellDataRank datum} @-}
chartAtlasDataRank :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ()
chartAtlasDataRank owner source datum =
  let charted = chartAtlas owner
  in chartAtlasMembership owner source datum `seq`
     atlasNormalizationAgrees owner source `seq`
     atlasNormalizationAgrees charted source `seq`
     normalizeAtlasElementTraceValid owner source `seq`
     chartedDatumValidNormalized owner source datum `seq`
     chartedAction owner `seq`
     chartedDominion owner (normalizeAtlasElement owner source) `seq`
     atlasDataAt charted source `seq` ()

-- | The allocated normalized insertion is the certified cached-data map.
-- ALIGN: CHARTER-ALLOCATION-MAP.
{-@ chartAtlasDataMap :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{ChartedDatum a s d source | chartedDatumValid owner (arrowSource arrow) datum}
      -> {applyInsertion (mapAtlasData (chartAtlas owner) arrow) datum == chartedDataMap owner arrow datum} @-}
chartAtlasDataMap :: Atlas a s d o f -> PageElementArrow s source target -> ChartedDatum a s d source -> ()
chartAtlasDataMap owner arrow datum =
  let charted = chartAtlas owner
  in chartedAction owner `seq`
     atlasArrowNormalizationAgrees owner arrow `seq`
     atlasArrowNormalizationAgrees charted arrow `seq`
     atlasDescriptionMap charted arrow `seq`
     chartedNormalizedInsertionMap owner arrow datum

-- | Transport to the origin preserves the canonical cached coverage code.
-- ALIGN: CHARTER-ALLOCATION-ORIGIN-RANK.
{-@ chartAtlasOriginRank :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | chartedDatumValid owner source datum}
      -> {atlasOriginImageRank (chartAtlas owner) source datum == chartedCellDataRank datum} @-}
chartAtlasOriginRank :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> ()
chartAtlasOriginRank owner source datum =
  let charted = chartAtlas owner
  in cellTraceHasOrigin charted source `seq`
     chartAtlasMembership owner source datum `seq`
     case Elements.originPageElement (atlasPageElements owner) of
       SomePageElement origin ->
         let arrow = pageElementArrow source origin
             mapped = chartedDataMap owner arrow datum
         in chartAtlasDataMap owner arrow datum `seq`
            chartAtlasDataRank owner origin mapped `seq`
            atlasCellOriginRankAt charted source origin datum `seq`
            atlasOriginImageRank charted source datum `seq` ()
