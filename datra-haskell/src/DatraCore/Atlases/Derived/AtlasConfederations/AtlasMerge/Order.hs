{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=6" @-}

-- | Compare merge inclusions on the earlier page of the input pair.
module AtlasMerge.Order
  ( mergePrefixPositionAt, leftMergePositionAt, rightMergePositionAt
  , leftMergeOrder, rightMergeOrder ) where

import Atlas (Atlas, atlasFolio, atlasPageElements)
import AtlasMerge.Assembly (atlasMergePrefix, atlasMergePrefixTrace)
import AtlasMerge.Inclusion (leftMergeLookup, rightMergeLookup)
import AtlasMerge.Page (AtlasMergePageCell (..), previousMergeCell)
import AtlasTransposal.Element (TransposalElementData)
import AtlasTransposal.Element.Order (transposalOrderAt)
import DatraOrdinal (Ordinal, addOrdinals)
import DatraOrdinal.Laws (ordinalAddRightComparison)
import Numeric.Natural (Natural)
import PageElements (folioPageOrderType, genuinePageElementTrace, pageElementTraceValidShape)
import PageElements.Structure (PageElement (..))
import PageElements.TraceChain (genuineTraceHead, traceHead)

#ifdef DATRA_LIQUID
import qualified AtlasExtent as Extent
import AtlasMerge.Inclusion (rightMergePosition)
import AtlasMerge.Page (mergePageContains, mergePagePosition)
import AtlasMerge.Transport (mergeOccurrenceTraceValid)
import AtlasTransposal (atlasTransposalElementLT)
import Chain (chainPosition)
import Folio (Folio, folioLength, lastChain)
import AtlasTransposal.Element (transposalElementSource)
import PageElements.Structure (SomePageElement (..), positionAtPage, tracePosition)
import PageElements.TraceChain (previousTrace)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

{-@ reflect memberTrace @-}
memberTrace :: AtlasMergePageCell -> [Ordinal]
memberTrace (AtlasMergeLeftCell xs) = xs
memberTrace (AtlasMergeRightCell xs) = xs

#ifdef DATRA_LIQUID
{-@ reflect shiftAt @-}
shiftAt :: Atlas a s d o f -> Natural -> AtlasMergePageCell -> Ordinal -> Ordinal
shiftAt _ _ (AtlasMergeLeftCell _) p = p
shiftAt left page (AtlasMergeRightCell _) p =
  addOrdinals (folioPageOrderType (atlasFolio left) page) p
#endif

{-@ ple mergeHead @-}
{-@ mergeHead :: left:Atlas a s d o f -> page:Natural -> cell:AtlasMergePageCell
      -> {mergePagePosition (folioPageOrderType (atlasFolio left) page) cell
           == shiftAt left page cell (traceHead (memberTrace cell))} @-}
mergeHead :: Atlas a s d o f -> Natural -> AtlasMergePageCell -> ()
mergeHead _ _ (AtlasMergeLeftCell _) = ()
mergeHead _ _ (AtlasMergeRightCell _) = ()

-- A trace includes its current position and exactly one entry per ancestor.
{-@ ple traceStep @-}
{-@ traceStep :: xs:{[Ordinal] | len xs > 0} -> offset:{Natural | offset < len xs}
      -> { (offset == 0 => tracePosition 0 xs == Just (traceHead xs))
           && (offset > 0 => len (previousTrace xs) == len xs - 1
                && tracePosition offset xs == tracePosition (offset - 1) (previousTrace xs)) } @-}
traceStep :: [Ordinal] -> Natural -> ()
traceStep [] _ = ()
traceStep [_] _ = ()
traceStep (_ : _ : _) _ = ()

-- ALIGN: MERGE-PREFIX-POSITION-AT.
{-@ ple mergePrefixPositionAt @-}
{-@ mergePrefixPositionAt :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> page:Natural -> cell:{AtlasMergePageCell |
           mergePageContains (atlasFolio left) (atlasFolio right) page cell && len (memberTrace cell) == page + 1}
      -> offset:{Natural | offset <= page}
      -> {p:Ordinal | tracePosition offset (memberTrace cell) == Just p
           && tracePosition offset (genuinePageElementTrace (atlasMergePrefix left right (page + 1)) cell)
                == Just (shiftAt left (page - offset) cell p)} / [offset] @-}
mergePrefixPositionAt :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Natural -> AtlasMergePageCell -> Natural -> Ordinal
mergePrefixPositionAt left right page cell offset =
  let xs = memberTrace cell
      {-@ prefix :: {result:Folio () {c:AtlasMergePageCell |
            mergePageContains (atlasFolio left) (atlasFolio right) page c} |
            folioLength result == page + 2 && chainPosition (lastChain result) == mergePagePosition (folioPageOrderType (atlasFolio left) page)} @-}
      prefix = atlasMergePrefix left right (page + 1)
  in traceStep xs offset `seq`
     if offset == 0
       then genuineTraceHead prefix cell `seq`
         traceStep (genuinePageElementTrace prefix cell) 0 `seq`
         mergeHead left page cell `seq` traceHead xs
       else atlasMergePrefixTrace left right page cell `seq`
         let prev = previousMergeCell left right page cell
         in case cell of
              AtlasMergeLeftCell _ -> mergePrefixPositionAt left right (page - 1) prev (offset - 1)
              AtlasMergeRightCell _ -> mergePrefixPositionAt left right (page - 1) prev (offset - 1)

{-@ predicate OrderedMergeImage L R X P Y =
      (mergeOccurrenceTraceValid L R Y
       && pageElementPage Y == pageElementPage X + 1 && pageElementPosition Y == P) @-}

-- ALIGN: MERGE-LEFT-COMMON-POSITION.
{-@ ple leftMergePositionAt @-}
{-@ leftMergePositionAt :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> x:{PageElement ls u | Extent.cellTraceValid left x}
      -> y:{PageElement t v | OrderedMergeImage left right x (pageElementPosition x) y}
      -> page:{Natural | page <= pageElementPage x}
      -> {p:Ordinal | positionAtPage page x == Just p
           && positionAtPage (page + 1) y == Just p} @-}
leftMergePositionAt :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement ls u -> PageElement t v -> Natural -> Ordinal
leftMergePositionAt left right x _ page =
  pageElementTraceValidShape (atlasPageElements left) x `seq`
  leftMergeLookup left right x `seq`
  mergePrefixPositionAt left right (pageElementPage x) (AtlasMergeLeftCell (pageElementTrace x))
    (pageElementPage x - page)

-- ALIGN: MERGE-LEFT-ORDER-REFLECTION.
{-@ ple leftMergeOrder @-}
{-@ leftMergeOrder :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> a:TransposalElementData la ls ld -> b:TransposalElementData la ls ld
      -> first:TransposalElementData c t e -> second:TransposalElementData c t e
      -> x:{PageElement ls u | Extent.cellTraceValid left x && SomePageElement x == transposalElementSource a}
      -> y:{PageElement ls v | Extent.cellTraceValid left y && SomePageElement y == transposalElementSource b}
      -> p:{PageElement t w | OrderedMergeImage left right x (pageElementPosition x) p && SomePageElement p == transposalElementSource first}
      -> q:{PageElement t z | OrderedMergeImage left right y (pageElementPosition y) q && SomePageElement q == transposalElementSource second}
      -> {atlasTransposalElementLT a b == atlasTransposalElementLT first second} @-}
leftMergeOrder :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> TransposalElementData la ls ld -> TransposalElementData la ls ld
  -> TransposalElementData c t e -> TransposalElementData c t e
  -> PageElement ls u -> PageElement ls v -> PageElement t w -> PageElement t z -> ()
leftMergeOrder left right a b first second x y p q =
  let page = min (pageElementPage x) (pageElementPage y)
      u = leftMergePositionAt left right x p page
      v = leftMergePositionAt left right y q page
  in min (pageElementPage p) (pageElementPage q) `seq`
     transposalOrderAt a b x y page u v `seq`
     transposalOrderAt first second p q (page + 1) u v

-- ALIGN: MERGE-RIGHT-COMMON-POSITION.
{-@ ple rightMergePositionAt @-}
{-@ rightMergePositionAt :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> x:{PageElement rs u | Extent.cellTraceValid right x}
      -> y:{PageElement t v | OrderedMergeImage left right x (rightMergePosition left x) y}
      -> page:{Natural | page <= pageElementPage x}
      -> {p:Ordinal | positionAtPage page x == Just p
           && positionAtPage (page + 1) y == Just (addOrdinals (folioPageOrderType (atlasFolio left) page) p)} @-}
rightMergePositionAt :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> PageElement rs u -> PageElement t v -> Natural -> Ordinal
rightMergePositionAt left right x _ page =
  pageElementTraceValidShape (atlasPageElements right) x `seq`
  rightMergeLookup left right x `seq`
  mergePrefixPositionAt left right (pageElementPage x) (AtlasMergeRightCell (pageElementTrace x))
    (pageElementPage x - page)

-- ALIGN: MERGE-RIGHT-ORDER-REFLECTION.
{-@ ple rightMergeOrder @-}
{-@ rightMergeOrder :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> a:TransposalElementData ra rs rd -> b:TransposalElementData ra rs rd
      -> first:TransposalElementData c t e -> second:TransposalElementData c t e
      -> x:{PageElement rs u | Extent.cellTraceValid right x && SomePageElement x == transposalElementSource a}
      -> y:{PageElement rs v | Extent.cellTraceValid right y && SomePageElement y == transposalElementSource b}
      -> p:{PageElement t w | OrderedMergeImage left right x (rightMergePosition left x) p && SomePageElement p == transposalElementSource first}
      -> q:{PageElement t z | OrderedMergeImage left right y (rightMergePosition left y) q && SomePageElement q == transposalElementSource second}
      -> {atlasTransposalElementLT a b == atlasTransposalElementLT first second} @-}
rightMergeOrder :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> TransposalElementData ra rs rd -> TransposalElementData ra rs rd
  -> TransposalElementData c t e -> TransposalElementData c t e
  -> PageElement rs u -> PageElement rs v -> PageElement t w -> PageElement t z -> ()
rightMergeOrder left right a b first second x y p q =
  let page = min (pageElementPage x) (pageElementPage y)
      u = rightMergePositionAt left right x p page
      v = rightMergePositionAt left right y q page
      width = folioPageOrderType (atlasFolio left) page
  in min (pageElementPage p) (pageElementPage q) `seq`
     transposalOrderAt a b x y page u v `seq`
     transposalOrderAt first second p q (page + 1) (addOrdinals width u) (addOrdinals width v) `seq`
     ordinalAddRightComparison width u v
