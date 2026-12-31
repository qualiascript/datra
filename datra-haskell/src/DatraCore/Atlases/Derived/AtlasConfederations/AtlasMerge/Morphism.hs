{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ LIQUID "--higherorder" @-}

-- | A raw endpoint can be transported without being a valid occurrence.
-- Keep its trace, but prevent an invalid position from selecting either side.
module AtlasMerge.Morphism
  ( LeftAtlasMergeObjectMap, RightAtlasMergeObjectMap
  , mergeShift, mergePrefixTrace, leftMergeTraceLookup, rightMergeTraceLookup
  , leftMergeObject, rightMergeObject, leftMergeArrow, rightMergeArrow ) where

import Atlas (Atlas, AtlasMappedObject, AtlasObjectMap, atlasFolio, atlasPageElements)
import qualified AtlasExtent as Extent
import AtlasInclusionTrace (inclusionTrace, inclusionTraceStep, liftedArrow, outsideElement, retainElement)
import AtlasMerge.Assembly (atlasMergePrefixTrace, atlasMergePrefixOriginTrace)
import AtlasMerge.Data (AtlasMergeDatum, AtlasMergeSide (..))
import AtlasMerge.Inclusion (leftMergeElement, rightMergeElement, leftMergeLookup, rightMergeLookup)
import AtlasMerge.Page (AtlasMergePageCell (..), previousMergeCell)
import DatraOrdinal (Ordinal, addOrdinals)
import Numeric.Natural (Natural)
import PageElements (folioPageOrderType, pageElementTraceValidShape)
import PageElements.TraceChain (previousPageTrace, previousTrace)
import PageElements.Structure (PageElement (..), SomePageElement (..))

#ifdef DATRA_LIQUID
import Atlas (mapPrimitiveElement)
import AtlasMerge.Assembly (atlasMergeFolio, atlasMergeLength, atlasMergePrefix)
import AtlasMerge.Inclusion (rightMergePosition)
import AtlasMerge.Page (mergePageContains, mergePagePosition)
import PageElements.TraceChain (traceHead)
import AtlasMerge.Transport (mergeOccurrenceTraceValid)
import PageElements (genuinePageElementTrace, pageElementIndex)
import PageElements.Ownership (pageElementLookupResult)
import PageElements.Structure (somePageElementPrecedes, somePageElementTransported)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect pageElementIndex @-}

data LeftAtlasMergeObjectMap
data RightAtlasMergeObjectMap
type instance AtlasMappedObject LeftAtlasMergeObjectMap x = AtlasMergePageCell
type instance AtlasMappedObject RightAtlasMergeObjectMap x = AtlasMergePageCell

-- ALIGN: MERGE-PAGE-SHIFT.
{-@ reflect mergeShift @-}
mergeShift :: Atlas a s d o f -> AtlasMergeSide -> Natural -> Ordinal -> Ordinal
mergeShift _ AtlasMergeLeft _ p = p
mergeShift left AtlasMergeRight page p = addOrdinals (folioPageOrderType (atlasFolio left) page) p

{-@ reflect mergeTraceCell @-}
mergeTraceCell :: AtlasMergeSide -> [Ordinal] -> AtlasMergePageCell
mergeTraceCell AtlasMergeLeft xs = AtlasMergeLeftCell xs
mergeTraceCell AtlasMergeRight xs = AtlasMergeRightCell xs

{-@ ple mergeTraceHead @-}
{-@ mergeTraceHead :: left:Atlas a s d o f -> side:AtlasMergeSide -> page:Natural -> xs:[Ordinal]
      -> {mergePagePosition (folioPageOrderType (atlasFolio left) page) (mergeTraceCell side xs)
           == mergeShift left side page (traceHead xs)} @-}
mergeTraceHead :: Atlas a s d o f -> AtlasMergeSide -> Natural -> [Ordinal] -> ()
mergeTraceHead _ AtlasMergeLeft _ _ = ()
mergeTraceHead _ AtlasMergeRight _ _ = ()

{-@ ple mergeTracePrevious @-}
{-@ mergeTracePrevious :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:{Natural | page > 0} -> side:AtlasMergeSide
      -> xs:{[Ordinal] | mergePageContains (atlasFolio left) (atlasFolio right) page (mergeTraceCell side xs)}
      -> {previousMergeCell left right page (mergeTraceCell side xs)
           == mergeTraceCell side (previousTrace xs)} @-}
mergeTracePrevious :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergeSide -> [Ordinal] -> ()
mergeTracePrevious left _ page AtlasMergeLeft xs =
  previousPageTrace (atlasFolio left) (page - 1) xs `seq` ()
mergeTracePrevious _ right page AtlasMergeRight xs =
  previousPageTrace (atlasFolio right) (page - 1) xs `seq` ()

-- ALIGN: MERGE-RAW-PREFIX-TRACE.
{-@ ple mergePrefixTrace @-}
{-@ mergePrefixTrace :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:Natural -> side:AtlasMergeSide -> xs:{[Ordinal] | len xs == page + 1
           && mergePageContains (atlasFolio left) (atlasFolio right) page (mergeTraceCell side xs)}
      -> {genuinePageElementTrace (atlasMergePrefix left right (page + 1)) (mergeTraceCell side xs)
           == inclusionTrace (mergeShift left side) xs} / [page] @-}
mergePrefixTrace :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Natural -> AtlasMergeSide -> [Ordinal] -> ()
mergePrefixTrace left right page side xs =
  let cell = mergeTraceCell side xs
  in inclusionTraceStep (mergeShift left side) page xs `seq`
     mergeTraceHead left side page xs `seq`
     if page == 0
       then atlasMergePrefixOriginTrace left right cell
       else atlasMergePrefixTrace left right page cell `seq`
         mergeTracePrevious left right page side xs `seq`
         previousMergeCell left right page cell `seq`
         mergePrefixTrace left right (page - 1) side (previousTrace xs)

{-@ type ArrowFinal L R = {cell:AtlasMergePageCell |
      mergePageContains (atlasFolio L) (atlasFolio R) (atlasMergeLength L R - 2) cell} @-}

-- ALIGN: MERGE-LEFT-TRACE-LOOKUP.
{-@ ple leftMergeTraceLookup @-}
{-@ leftMergeTraceLookup :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> source:{PageElement ls x | Extent.cellTraceValid left source}
      -> target:{PageElement t y | mergeOccurrenceTraceValid left right target
           && pageElementPage target == pageElementPage source + 1
           && pageElementPosition target == pageElementPosition source}
      -> {pageElementTrace target == inclusionTrace (mergeShift left AtlasMergeLeft) (pageElementTrace source)} @-}
leftMergeTraceLookup :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement ls x -> PageElement t y -> ()
leftMergeTraceLookup left right source _ =
  pageElementTraceValidShape (atlasPageElements left) source `seq`
  leftMergeLookup left right source `seq`
  mergePrefixTrace left right (pageElementPage source) AtlasMergeLeft (pageElementTrace source)

-- ALIGN: MERGE-LEFT-RAW-OBJECT.
{-@ opaque-reflect leftMergeObject @-}
{-@ ple leftMergeObject @-}
{-@ leftMergeObject :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ArrowFinal left right) | atlasFolio merged == atlasMergeFolio left right}
      -> source:PageElement ls x
      -> {result:PageElement t (AtlasMappedObject LeftAtlasMergeObjectMap x) |
           pageElementPage result == pageElementPage source + 1
           && pageElementTrace result == inclusionTrace (mergeShift left AtlasMergeLeft) (pageElementTrace source)
           && (Extent.cellTraceValid left source <=> Extent.cellTraceValid merged result)
           && (Extent.cellTraceValid left source =>
                mergeOccurrenceTraceValid left right result
                && pageElementPosition result == pageElementPosition source
                && pageElementLookupResult (pageElementIndex (atlasPageElements merged)
                     (pageElementPage result) (pageElementPosition result)) == Just (SomePageElement result))} @-}
leftMergeObject :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> PageElement ls x -> PageElement t (AtlasMappedObject LeftAtlasMergeObjectMap x)
leftMergeObject left right merged source
  | Extent.cellTraceValid left source =
      let result = leftMergeElement left right merged source
      in retainElement result (leftMergeTraceLookup left right source result)
  | otherwise = outsideElement merged (pageElementPage source + 1)
      (inclusionTrace (mergeShift left AtlasMergeLeft) (pageElementTrace source))

-- ALIGN: MERGE-LEFT-RAW-ARROW.
{-@ leftMergeArrow :: witness:AtlasObjectMap LeftAtlasMergeObjectMap
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ArrowFinal left right) | atlasFolio merged == atlasMergeFolio left right}
      -> first:SomePageElement ls
      -> second:{SomePageElement ls | somePageElementPrecedes first second && somePageElementTransported first second}
      -> {somePageElementPrecedes
            (mapPrimitiveElement witness left merged (leftMergeObject left right merged) first)
            (mapPrimitiveElement witness left merged (leftMergeObject left right merged) second)
           && somePageElementTransported
            (mapPrimitiveElement witness left merged (leftMergeObject left right merged) first)
            (mapPrimitiveElement witness left merged (leftMergeObject left right merged) second)} @-}
leftMergeArrow :: AtlasObjectMap LeftAtlasMergeObjectMap
  -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> SomePageElement ls -> SomePageElement ls -> ()
leftMergeArrow witness left right merged =
  liftedArrow witness (mergeShift left AtlasMergeLeft) left merged (leftMergeObject left right merged)

-- ALIGN: MERGE-RIGHT-TRACE-LOOKUP.
{-@ ple rightMergeTraceLookup @-}
{-@ rightMergeTraceLookup :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> source:{PageElement rs x | Extent.cellTraceValid right source}
      -> target:{PageElement t y | mergeOccurrenceTraceValid left right target
           && pageElementPage target == pageElementPage source + 1
           && pageElementPosition target == rightMergePosition left source}
      -> {pageElementTrace target == inclusionTrace (mergeShift left AtlasMergeRight) (pageElementTrace source)} @-}
rightMergeTraceLookup :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement rs x -> PageElement t y -> ()
rightMergeTraceLookup left right source _ =
  pageElementTraceValidShape (atlasPageElements right) source `seq`
  rightMergeLookup left right source `seq`
  mergePrefixTrace left right (pageElementPage source) AtlasMergeRight (pageElementTrace source)

-- ALIGN: MERGE-RIGHT-RAW-OBJECT.
{-@ opaque-reflect rightMergeObject @-}
{-@ ple rightMergeObject @-}
{-@ rightMergeObject :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ArrowFinal left right) | atlasFolio merged == atlasMergeFolio left right}
      -> source:PageElement rs x
      -> {result:PageElement t (AtlasMappedObject RightAtlasMergeObjectMap x) |
           pageElementPage result == pageElementPage source + 1
           && pageElementTrace result == inclusionTrace (mergeShift left AtlasMergeRight) (pageElementTrace source)
           && (Extent.cellTraceValid right source <=> Extent.cellTraceValid merged result)
           && (Extent.cellTraceValid right source =>
                mergeOccurrenceTraceValid left right result
                && pageElementPosition result == rightMergePosition left source
                && pageElementLookupResult (pageElementIndex (atlasPageElements merged)
                     (pageElementPage result) (pageElementPosition result)) == Just (SomePageElement result))} @-}
rightMergeObject :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> PageElement rs x -> PageElement t (AtlasMappedObject RightAtlasMergeObjectMap x)
rightMergeObject left right merged source
  | Extent.cellTraceValid right source =
      let result = rightMergeElement left right merged source
      in retainElement result (rightMergeTraceLookup left right source result)
  | otherwise = outsideElement merged (pageElementPage source + 1)
      (inclusionTrace (mergeShift left AtlasMergeRight) (pageElementTrace source))

-- ALIGN: MERGE-RIGHT-RAW-ARROW.
{-@ rightMergeArrow :: witness:AtlasObjectMap RightAtlasMergeObjectMap
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ArrowFinal left right) | atlasFolio merged == atlasMergeFolio left right}
      -> first:SomePageElement rs
      -> second:{SomePageElement rs | somePageElementPrecedes first second && somePageElementTransported first second}
      -> {somePageElementPrecedes
            (mapPrimitiveElement witness right merged (rightMergeObject left right merged) first)
            (mapPrimitiveElement witness right merged (rightMergeObject left right merged) second)
           && somePageElementTransported
            (mapPrimitiveElement witness right merged (rightMergeObject left right merged) first)
            (mapPrimitiveElement witness right merged (rightMergeObject left right merged) second)} @-}
rightMergeArrow :: AtlasObjectMap RightAtlasMergeObjectMap
  -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> SomePageElement rs -> SomePageElement rs -> ()
rightMergeArrow witness left right merged =
  liftedArrow witness (mergeShift left AtlasMergeRight) right merged (rightMergeObject left right merged)
