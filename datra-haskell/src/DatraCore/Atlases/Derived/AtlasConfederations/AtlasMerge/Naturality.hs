{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=6" @-}

-- | Compare the two paths through a binary merge on accepted data.
module AtlasMerge.Naturality
  ( mergeAtlasMap, mergeComponentNaturality, mergeComponentSquare ) where

import Atlas
  ( Atlas, atlasAcceptsDatumNormalized, atlasDescriptionMap, mapAtlasDataNormalized
  , normalizeAtlasArrow, normalizeAtlasArrowTraceValid )
import qualified AtlasExtent as Extent
import AtlasMerge.Action (mergeDataMapApply)
import AtlasMerge.Component (mergeAtlasAccepts)
import AtlasMerge.Data (AtlasMergeDatum, AtlasMergeSide (..))
import AtlasMerge.Page (AtlasMergePageCell)
import PageElements.Structure (PageElementArrow, arrowSource, arrowTarget)

#ifdef DATRA_LIQUID
import Numeric.Natural (Natural)
import Atlas (atlasFolio, atlasActionMembership, atlasActionMap, atlasDescription, atlasMembership
  , atlasPresentationAction, atlasAcceptsDatum, normalizeAtlasElement, mapAtlasData)
import AtlasMerge.Action (mergeDataMap)
import AtlasMerge.Assembly (atlasMergeFolio, atlasMergeLength)
import AtlasMerge.Data (retagMergeDatum)
import AtlasMerge.Page (mergePageContains)
import AtlasMerge.Resolution (mergeCellContains)
import AtlasMerge.Source (mergeComponent)
import DomanialInsertion.Core (applyInsertion)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect atlasMembership @-}
{-@ opaque-reflect atlasActionMembership @-}
{-@ opaque-reflect atlasActionMap @-}
{-@ type MergeMapCell L R = {cell:AtlasMergePageCell |
      mergePageContains (atlasFolio L) (atlasFolio R) (atlasMergeLength L R - 2) cell} @-}
{-@ predicate MergeMapOwner L R M =
      (atlasFolio M == atlasMergeFolio L R
       && atlasActionMembership (atlasPresentationAction (atlasDescription M)) == atlasMembership (mergeCellContains L R)
       && atlasActionMap (atlasPresentationAction (atlasDescription M)) == mergeDataMap L R) @-}

-- ALIGN: MERGE-OWNER-MAP.
{-@ ple mergeAtlasMap @-}
{-@ mergeAtlasMap :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (MergeMapCell left right) | MergeMapOwner left right merged}
      -> arrow:{PageElementArrow t x y | Extent.cellTraceValid merged (arrowSource arrow)
           && Extent.cellTraceValid merged (arrowTarget arrow)}
      -> datum:{AtlasMergeDatum x | atlasAcceptsDatum merged (arrowSource arrow) datum}
      -> {applyInsertion (mapAtlasData merged arrow) datum == retagMergeDatum datum} @-}
mergeAtlasMap :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElementArrow t x y -> AtlasMergeDatum x -> ()
mergeAtlasMap left right merged arrow datum =
  mergeAtlasAccepts left right merged (arrowSource arrow) datum `seq`
  normalizeAtlasArrowTraceValid merged arrow `seq`
  atlasDescriptionMap merged arrow `seq`
  mergeDataMapApply left right (normalizeAtlasArrow merged arrow) datum

-- ALIGN: MERGE-COMPONENT-RAW-NATURALITY.
{-@ ple mergeComponentNaturality @-}
{-@ mergeComponentNaturality :: side:AtlasMergeSide -> owner:Atlas a s d o f
      -> arrow:{PageElementArrow s x z |
           Extent.cellHasOrigin owner (arrowSource arrow) && Extent.cellTraceValid owner (arrowSource arrow)
           && Extent.cellHasOrigin owner (arrowTarget arrow) && Extent.cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d x | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {retagMergeDatum (applyInsertion (mergeComponent side owner (arrowSource arrow)) datum)
           == applyInsertion (mergeComponent side owner (arrowTarget arrow))
                (applyInsertion (mapAtlasData owner arrow) datum)} @-}
mergeComponentNaturality :: AtlasMergeSide -> Atlas a s d o f -> PageElementArrow s x z -> d x -> ()
mergeComponentNaturality AtlasMergeLeft owner arrow datum = Extent.cellOriginRankMap owner arrow datum
mergeComponentNaturality AtlasMergeRight owner arrow datum = Extent.cellOriginRankMap owner arrow datum

-- ALIGN: MERGE-COMPONENT-NORMALIZED-SQUARE.
{-@ ple mergeComponentSquare @-}
{-@ mergeComponentSquare :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (MergeMapCell left right) | MergeMapOwner left right merged}
      -> side:AtlasMergeSide -> owner:Atlas a s d o f
      -> arrow:{PageElementArrow s x z | Extent.cellTraceValid owner (arrowSource arrow)
           && Extent.cellTraceValid owner (arrowTarget arrow)}
      -> lifted:{PageElementArrow t y w | Extent.cellTraceValid merged (arrowSource lifted)
           && Extent.cellTraceValid merged (arrowTarget lifted)}
      -> datum:{d x | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> image:{AtlasMergeDatum y | atlasAcceptsDatum merged (arrowSource lifted) image
           && image == applyInsertion (mergeComponent side owner (normalizeAtlasElement owner (arrowSource arrow))) datum}
      -> {applyInsertion (mergeComponent side owner (normalizeAtlasElement owner (arrowTarget arrow)))
               (applyInsertion (mapAtlasData owner arrow) datum)
           == applyInsertion (mapAtlasData merged lifted) image} @-}
mergeComponentSquare :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> AtlasMergeSide -> Atlas a s d o f
  -> PageElementArrow s x z -> PageElementArrow t y w -> d x -> AtlasMergeDatum y -> ()
mergeComponentSquare left right merged side owner arrow lifted datum image =
  let normal = normalizeAtlasArrow owner arrow
  in normalizeAtlasArrowTraceValid owner arrow `seq`
     Extent.cellTraceHasOrigin owner (arrowSource normal) `seq`
     Extent.cellTraceHasOrigin owner (arrowTarget normal) `seq`
     atlasAcceptsDatumNormalized owner (arrowSource arrow) datum `seq`
     mapAtlasDataNormalized owner arrow `seq`
     mergeComponentNaturality side owner normal datum `seq`
     mergeAtlasMap left right merged lifted image
