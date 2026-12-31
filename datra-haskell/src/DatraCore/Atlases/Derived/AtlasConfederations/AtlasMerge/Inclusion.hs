{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=6" @-}

-- | The two injections into the page sum, including its padded tail.
module AtlasMerge.Inclusion
  ( leftMergeLookup, rightMergeLookup, rightMergePosition
  , withMergePageElementAt, leftMergeElement, rightMergeElement
  , leftMergeIncludedImage, rightMergeIncludedImage ) where

import Atlas (Atlas, atlasFolio, atlasPageElements)
import qualified AtlasExtent as Extent
import AtlasMerge.Data (AtlasMergeDatum (..))
import AtlasMerge.Page (AtlasMergePageCell (..))
import AtlasMerge.Resolution (resolveMergeCell)
import AtlasMerge.Source
  ( AtlasMergeSource, leftMergeSource, rightMergeSource, leftMergeComponentImage, rightMergeComponentImage
  , mergeSourceContainsPreserved )
import AtlasMerge.Transport (mergeFullCellLookup, mergeOccurrenceResolvable, mergeResolvedTransport)
import DatraOrdinal (Ordinal, addOrdinals)
import Numeric.Natural (Natural)
import PageElements
  ( PageElementIndex, folioPageOrderType, pageElementIndex, pageElement, pageElementTraceValidShape )
import PageElements.Ownership (OwnedPageElement, ownedPageElement, withIndexedPageElement)
import PageElements.Structure (PageElement (..), identityPageElementArrow)
import PageElements.TraceChain (traceHeadMatches)

#ifdef DATRA_LIQUID
import Atlas (atlasAcceptsDatum)
import PageElements.TraceChain (traceHead)
import AtlasMerge.Assembly (atlasMergeFolio, atlasMergeLength, atlasMergePrefix)
import AtlasMerge.Data (AtlasMergeSide (..))
import AtlasMerge.Page (mergePageContains)
import AtlasMerge.Resolution (mergeCellContains, mergeResolvedAt)
import AtlasMerge.Source (mergeSourceValid, mergeSourceContains, mergeComponent)
import AtlasMerge.Transport (mergeOccurrenceTraceValid)
import DomanialInsertion.Core (applyInsertion)
import PageElements (folioTraceLookup, genuinePageElementTrace, pageElementDomain, traceLookupPresent)
import PageElements.Ownership (ownedPageElementDomain, pageElementLookupResult)
import PageElements.Structure (SomePageElement (..))
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect pageElementIndex @-}
{-@ opaque-reflect pageElement @-}

{-@ type MergeTarget L R = {cell:AtlasMergePageCell |
      mergePageContains (atlasFolio L) (atlasFolio R) (atlasMergeLength L R - 2) cell} @-}
{-@ predicate MergeImage L R X P Y =
      (mergeOccurrenceTraceValid L R Y
        && pageElementPage Y == pageElementPage X + 1 && pageElementPosition Y == P) @-}

{-@ reflect rightMergePosition @-}
rightMergePosition :: Atlas a s d o f -> PageElement t x -> Ordinal
rightMergePosition left source =
  addOrdinals (folioPageOrderType (atlasFolio left) (pageElementPage source)) (pageElementPosition source)

-- Project the page and trace before hiding the object chosen by the index.
{-@ ple mergeIndexAt @-}
{-@ mergeIndexAt :: owner:Atlas a s d o f -> page:Natural -> position:Ordinal
      -> index:{PageElementIndex s | pageElementIndex (atlasPageElements owner) page position == Just index}
      -> x:{PageElement s v | SomePageElement x == pageElement index}
      -> {pageElementPage x == page && pageElementPosition x == position
           && folioTraceLookup (atlasFolio owner) page position == Just (pageElementTrace x)
           && pageElementLookupResult (pageElementIndex (atlasPageElements owner) page position)
                == Just (SomePageElement x)} @-}
mergeIndexAt :: Atlas a s d o f -> Natural -> Ordinal -> PageElementIndex s -> PageElement s v -> ()
mergeIndexAt owner page position _ _ =
  case pageElementIndex (atlasPageElements owner) page position of
    Nothing -> ()
    Just index -> pageElement index `seq` ()

{-@ ple withMergePageElementAt @-}
{-@ withMergePageElementAt :: owner:Atlas a s AtlasMergeDatum () f -> page:Natural
      -> position:{Ordinal | traceLookupPresent (folioTraceLookup (atlasFolio owner) page position)}
      -> (forall x. selected:{OwnedPageElement s x |
           ownedPageElementDomain selected == pageElementDomain (atlasPageElements owner)
           && pageElementPage (ownedPageElement selected) == page
           && pageElementPosition (ownedPageElement selected) == position
           && folioTraceLookup (atlasFolio owner) page position == Just (pageElementTrace (ownedPageElement selected))
           && pageElementLookupResult (pageElementIndex (atlasPageElements owner) page position)
                == Just (SomePageElement (ownedPageElement selected))} -> result)
      -> result @-}
withMergePageElementAt :: Atlas a s AtlasMergeDatum () f -> Natural -> Ordinal
  -> (forall x. OwnedPageElement s x -> result) -> result
withMergePageElementAt owner page position use =
  case withIndexedPageElement (atlasPageElements owner) page position (\index selected ->
         let proof = mergeIndexAt owner page position index (ownedPageElement selected)
         in const (use selected) proof) of
    Just result -> result
    Nothing -> error "Atlas merge inclusion produced an invalid cell"

{-@ ple retypePageElement @-}
{-@ retypePageElement :: source:PageElement t x
      -> {result:PageElement t y | SomePageElement result == SomePageElement source
           && pageElementPage result == pageElementPage source
           && pageElementPosition result == pageElementPosition source
           && pageElementTrace result == pageElementTrace source} @-}
retypePageElement :: PageElement t x -> PageElement t y
retypePageElement (PageElement page position trace cell) = PageElement page position trace cell

-- The resolver may choose a different existential token at the same
-- coordinates. Transport along the identity to certify its selected datum.
{-@ ple mergeSelectedImage @-}
{-@ mergeSelectedImage :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> target:{PageElement t y | mergeOccurrenceTraceValid left right target}
      -> source:{AtlasMergeSource ls rs | mergeSourceValid left right source && mergeResolvedAt left target source}
      -> image:{AtlasMergeDatum y | mergeSourceContains left right source image}
      -> {mergeCellContains left right target image} @-}
mergeSelectedImage :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElement t y
  -> AtlasMergeSource ls rs -> AtlasMergeDatum y -> ()
mergeSelectedImage left right target source image =
  mergeOccurrenceResolvable left right target `seq`
    case resolveMergeCell left right target of
      Nothing -> ()
      Just selected ->
        mergeResolvedTransport left right (identityPageElementArrow target) source selected `seq`
        mergeSourceContainsPreserved left right source selected image `seq`
          case image of
            AtlasMergeLeftDatum _ -> ()
            AtlasMergeRightDatum _ -> ()

{-@ ple leftMergeLookup @-}
{-@ leftMergeLookup :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> source:{PageElement ls x | Extent.cellTraceValid left source}
      -> {mergePageContains (atlasFolio left) (atlasFolio right) (pageElementPage source)
              (AtlasMergeLeftCell (pageElementTrace source))
           && traceHead (pageElementTrace source) == pageElementPosition source
           && folioTraceLookup (atlasMergeFolio left right) (pageElementPage source + 1) (pageElementPosition source)
                == Just (genuinePageElementTrace (atlasMergePrefix left right (pageElementPage source + 1))
                     (AtlasMergeLeftCell (pageElementTrace source)))} @-}
leftMergeLookup :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElement ls x -> ()
leftMergeLookup left right source =
  let trace = pageElementTrace source
  in Extent.cellNativeTrace left source `seq`
     pageElementTraceValidShape (atlasPageElements left) source `seq`
     traceHeadMatches (pageElementPosition source) trace `seq`
     mergeFullCellLookup left right (pageElementPage source + 1) (AtlasMergeLeftCell trace)

-- ALIGN: MERGE-LEFT-OBJECT.
-- ALIGN: MERGE-LEFT-PAGE.
-- ALIGN: MERGE-LEFT-POSITION.
-- ALIGN: MERGE-LEFT-RESOLVED.
-- ALIGN: MERGE-LEFT-CHECKED-LOOKUP.
-- ALIGN: MERGE-LEFT-OBJECT-INTERPRETATION.
{-@ ple leftMergeElement @-}
{-@ leftMergeElement :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (MergeTarget left right) | atlasFolio merged == atlasMergeFolio left right}
      -> source:{PageElement ls x | Extent.cellTraceValid left source}
      -> {result:PageElement t AtlasMergePageCell | MergeImage left right source (pageElementPosition source) result
           && pageElementLookupResult (pageElementIndex (atlasPageElements merged)
                (pageElementPage result) (pageElementPosition result)) == Just (SomePageElement result)} @-}
leftMergeElement :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement ls x -> PageElement t AtlasMergePageCell
leftMergeElement left right merged source =
  let proof = leftMergeLookup left right source
  in const (withMergePageElementAt merged (pageElementPage source + 1) (pageElementPosition source)
       (\selected -> retypePageElement (ownedPageElement selected))) proof

-- ALIGN: MERGE-LEFT-INCLUDED-IMAGE.
{-@ ple leftMergeIncludedImage @-}
{-@ leftMergeIncludedImage :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> source:{PageElement ls x | Extent.cellHasOrigin left source && Extent.cellTraceValid left source}
      -> target:{PageElement t y | MergeImage left right source (pageElementPosition source) target}
      -> datum:{ld x | atlasAcceptsDatum left source datum}
      -> image:{AtlasMergeDatum y | image == applyInsertion (mergeComponent AtlasMergeLeft left source) datum}
      -> {mergeCellContains left right target image
           && image == AtlasMergeLeftDatum (applyInsertion (Extent.atlasCellOriginRankInsertion left source) datum)} @-}
leftMergeIncludedImage :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement ls x -> PageElement t y -> ld x -> AtlasMergeDatum y -> ()
leftMergeIncludedImage left right source target datum image =
  leftMergeLookup left right source `seq`
  leftMergeComponentImage left right source datum image `seq`
  mergeSelectedImage left right target (leftMergeSource left right source) image

{-@ ple rightMergeLookup @-}
{-@ rightMergeLookup :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> source:{PageElement rs x | Extent.cellTraceValid right source}
      -> {mergePageContains (atlasFolio left) (atlasFolio right) (pageElementPage source)
              (AtlasMergeRightCell (pageElementTrace source))
           && traceHead (pageElementTrace source) == pageElementPosition source
           && folioTraceLookup (atlasMergeFolio left right) (pageElementPage source + 1) (rightMergePosition left source)
                == Just (genuinePageElementTrace (atlasMergePrefix left right (pageElementPage source + 1))
                     (AtlasMergeRightCell (pageElementTrace source)))} @-}
rightMergeLookup :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> PageElement rs x -> ()
rightMergeLookup left right source =
  let trace = pageElementTrace source
  in Extent.cellNativeTrace right source `seq`
     pageElementTraceValidShape (atlasPageElements right) source `seq`
     traceHeadMatches (pageElementPosition source) trace `seq`
     mergeFullCellLookup left right (pageElementPage source + 1) (AtlasMergeRightCell trace)

-- ALIGN: MERGE-RIGHT-OBJECT.
-- ALIGN: MERGE-RIGHT-PAGE.
-- ALIGN: MERGE-RIGHT-POSITION.
-- ALIGN: MERGE-RIGHT-RESOLVED.
-- ALIGN: MERGE-RIGHT-CHECKED-LOOKUP.
-- ALIGN: MERGE-RIGHT-OBJECT-INTERPRETATION.
{-@ ple rightMergeElement @-}
{-@ rightMergeElement :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (MergeTarget left right) | atlasFolio merged == atlasMergeFolio left right}
      -> source:{PageElement rs x | Extent.cellTraceValid right source}
      -> {result:PageElement t AtlasMergePageCell | MergeImage left right source (rightMergePosition left source) result
           && pageElementLookupResult (pageElementIndex (atlasPageElements merged)
                (pageElementPage result) (pageElementPosition result)) == Just (SomePageElement result)} @-}
rightMergeElement :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement rs x -> PageElement t AtlasMergePageCell
rightMergeElement left right merged source =
  let proof = rightMergeLookup left right source
  in const (withMergePageElementAt merged (pageElementPage source + 1) (rightMergePosition left source)
       (\selected -> retypePageElement (ownedPageElement selected))) proof

-- ALIGN: MERGE-RIGHT-INCLUDED-IMAGE.
{-@ ple rightMergeIncludedImage @-}
{-@ rightMergeIncludedImage :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> source:{PageElement rs x | Extent.cellHasOrigin right source && Extent.cellTraceValid right source}
      -> target:{PageElement t y | MergeImage left right source (rightMergePosition left source) target}
      -> datum:{rd x | atlasAcceptsDatum right source datum}
      -> image:{AtlasMergeDatum y | image == applyInsertion (mergeComponent AtlasMergeRight right source) datum}
      -> {mergeCellContains left right target image
           && image == AtlasMergeRightDatum (applyInsertion (Extent.atlasCellOriginRankInsertion right source) datum)} @-}
rightMergeIncludedImage :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement rs x -> PageElement t y -> rd x -> AtlasMergeDatum y -> ()
rightMergeIncludedImage left right source target datum image =
  rightMergeLookup left right source `seq`
  rightMergeComponentImage left right source datum image `seq`
  mergeSelectedImage left right target (rightMergeSource left right source) image
