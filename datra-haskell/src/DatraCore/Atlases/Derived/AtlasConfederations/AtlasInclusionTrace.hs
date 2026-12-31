{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ LIQUID "--higherorder" @-}

-- | A page inclusion shifts every position on its own page and appends
-- the common origin. The same rule must act on arbitrary raw endpoints.
module AtlasInclusionTrace
  ( inclusionTrace, inclusionTraceSuffix, inclusionTraceStep, outsideElement
  , retainElement, liftedArrow ) where

import Atlas (Atlas, AtlasMappedObject, AtlasObjectMap, atlasCardinality, atlasFolio
  , atlasPageElements, atlasNormalizationAgrees, normalizeAtlasElement)
import qualified AtlasExtent as Extent
import Chain (chainPositionBelow)
import DatraOrdinal (Ordinal, finiteOrdinal)
import DatraOrdinal.Laws (ordinalLTIrreflexive)
import Numeric.Natural (Natural)
import PageElements (folioPageOrderType, originPageElement, pageElementTraceValidShape)
import PageElements.Structure (PageElement (..), SomePageElement (..), normalizePageElementPreservesArrowAt)
import PageElements.TraceChain (pageTraceChain, traceHeadMatches)

#ifdef DATRA_LIQUID
import Atlas (mapPrimitiveElement)
import Folio.Assembly (firstPageTrace)
import PageElements (prependCopies)
import PageElements.Structure
  ( pageElementPrecedes, pageElementTransported, somePageElementPrecedes, somePageElementTransported, traceSuffix )
import PageElements.TraceChain (previousTrace, traceHead)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

-- Count once. The page of each entry is determined by the remaining
-- suffix, even on raw traces whose length disagrees with their page.
{-@ reflect traceSize @-}
{-@ traceSize :: xs:[Ordinal] -> {n:Natural | n == len xs} @-}
traceSize :: [Ordinal] -> Natural
traceSize [] = 0
traceSize (_ : xs) = 1 + traceSize xs

{-@ reflect shiftTrace @-}
{-@ shiftTrace :: (Natural -> Ordinal -> Ordinal) -> n:Natural
      -> xs:{[Ordinal] | len xs == n} -> [Ordinal] / [len xs] @-}
shiftTrace :: (Natural -> Ordinal -> Ordinal) -> Natural -> [Ordinal] -> [Ordinal]
shiftTrace _ _ [] = [finiteOrdinal 0]
shiftTrace shift n (x : xs) =
  shift (n - 1) x : shiftTrace shift (n - 1) xs

-- ALIGN: INCLUSION-TRACE.
{-@ reflect inclusionTrace @-}
inclusionTrace :: (Natural -> Ordinal -> Ordinal) -> [Ordinal] -> [Ordinal]
inclusionTrace shift xs = shiftTrace shift (traceSize xs) xs

-- ALIGN: INCLUSION-TRACE-SUFFIX.
{-@ ple inclusionTraceSuffix @-}
{-@ inclusionTraceSuffix :: shift:(Natural -> Ordinal -> Ordinal)
      -> xs:[Ordinal] -> ys:{[Ordinal] | traceSuffix xs ys}
      -> {traceSuffix (inclusionTrace shift xs) (inclusionTrace shift ys)} / [len xs] @-}
inclusionTraceSuffix :: (Natural -> Ordinal -> Ordinal) -> [Ordinal] -> [Ordinal] -> ()
inclusionTraceSuffix shift xs ys
  | xs == ys = ()
  | inclusionTrace shift xs == inclusionTrace shift ys = ()
inclusionTraceSuffix _ [] _ = ()
inclusionTraceSuffix shift (_ : rest) ys = inclusionTraceSuffix shift rest ys

{-@ ple inclusionTraceStep @-}
{-@ inclusionTraceStep :: shift:(Natural -> Ordinal -> Ordinal) -> page:Natural
      -> xs:{[Ordinal] | len xs == page + 1}
      -> { (page == 0 => inclusionTrace shift xs ==
                firstPageTrace (shift 0 (traceHead xs)))
        && (page > 0 => len (previousTrace xs) == page
              && inclusionTrace shift xs == prependCopies 1
                   (shift page (traceHead xs))
                   (inclusionTrace shift (previousTrace xs))) } @-}
inclusionTraceStep :: (Natural -> Ordinal -> Ordinal) -> Natural -> [Ordinal] -> ()
inclusionTraceStep _ _ [] = ()
inclusionTraceStep _ _ [_] = ()
inclusionTraceStep _ _ (_ : rest@(_ : _)) = traceSize rest `seq` ()

-- This argument is evidence for LiquidHaskell. Running the proof would
-- reconstruct every prefix of the folio on a successful object lookup.
{-@ retainElement :: x:a -> () -> {v:a | v == x} @-}
retainElement :: a -> () -> a
retainElement x _ = x

{-@ ple outsidePage @-}
{-@ outsidePage :: owner:Atlas b t d o f
      -> value:{PageElement t y | pageElementPosition value ==
           folioPageOrderType (atlasFolio owner) (pageElementPage value)}
      -> {not (Extent.cellTraceValid owner value)} @-}
outsidePage :: Atlas b t d o f -> PageElement t y -> ()
outsidePage owner value
  | Extent.cellTraceValid owner value =
      let pages = atlasFolio owner
          page = pageElementPage value
          position = pageElementPosition value
      in Extent.cellNativeTrace owner value `seq`
         pageElementTraceValidShape (atlasPageElements owner) value `seq`
         traceHeadMatches position (pageElementTrace value) `seq`
         chainPositionBelow (pageTraceChain pages page) (pageElementTrace value) `seq`
         ordinalLTIrreflexive position
  | otherwise = ()

-- ALIGN: INCLUSION-INVALID-ENDPOINT.
{-@ ple outsideElement @-}
{-@ outsideElement :: owner:Atlas b t d o f -> page:Natural -> trace:[Ordinal]
      -> {v:PageElement t y | pageElementPage v == page && pageElementTrace v == trace
           && pageElementPosition v == folioPageOrderType (atlasFolio owner) page
           && not (Extent.cellTraceValid owner v)} @-}
outsideElement :: Atlas b t d o f -> Natural -> [Ordinal] -> PageElement t y
outsideElement owner page trace =
  let position = folioPageOrderType (atlasFolio owner) page
      cell = case originPageElement (atlasPageElements owner) of
        SomePageElement origin -> pageElementCell origin
      result = PageElement page position trace cell
  in retainElement result (outsidePage owner result)

{-@ ple normalizeMemberEndpoints @-}
{-@ normalizeMemberEndpoints :: owner:Atlas a s d o f -> source:PageElement s x
      -> target:{PageElement s y | pageElementPrecedes source target && pageElementTransported source target}
      -> {pageElementPrecedes (normalizeAtlasElement owner source) (normalizeAtlasElement owner target)
           && pageElementTransported (normalizeAtlasElement owner source) (normalizeAtlasElement owner target)} @-}
normalizeMemberEndpoints :: Atlas a s d o f -> PageElement s x -> PageElement s y -> ()
normalizeMemberEndpoints owner source target =
  atlasNormalizationAgrees owner source `seq`
  atlasNormalizationAgrees owner target `seq`
  normalizePageElementPreservesArrowAt (atlasCardinality owner - 1)
    (fromIntegral (atlasCardinality owner)) source target

-- Keep the mapped object abstract through normalization. Page order and
-- transport depend only on the two scalar projections below.
-- ALIGN: INCLUSION-LIFTED-ARROW.
{-@ ple liftedArrow @-}
{-@ liftedArrow :: witness:AtlasObjectMap m -> shift:(Natural -> Ordinal -> Ordinal)
      -> owner:Atlas a s d o f -> target:Atlas b t e r g
      -> lift:(forall x. v:PageElement s x -> {w:PageElement t (AtlasMappedObject m x) |
            pageElementPage w == pageElementPage v + 1
            && pageElementTrace w == inclusionTrace shift (pageElementTrace v)})
      -> first:SomePageElement s
      -> second:{SomePageElement s | somePageElementPrecedes first second && somePageElementTransported first second}
      -> {somePageElementPrecedes (mapPrimitiveElement witness owner target lift first)
                                  (mapPrimitiveElement witness owner target lift second)
           && somePageElementTransported (mapPrimitiveElement witness owner target lift first)
                                        (mapPrimitiveElement witness owner target lift second)} @-}
liftedArrow :: AtlasObjectMap m -> (Natural -> Ordinal -> Ordinal)
  -> Atlas a s d o f -> Atlas b t e r g
  -> (forall x. PageElement s x -> PageElement t (AtlasMappedObject m x))
  -> SomePageElement s -> SomePageElement s -> ()
liftedArrow _ shift owner target lift (SomePageElement source) (SomePageElement destination) =
  let x = normalizeAtlasElement owner source
      y = normalizeAtlasElement owner destination
  in normalizeMemberEndpoints owner source destination `seq`
     inclusionTraceSuffix shift (pageElementTrace x) (pageElementTrace y) `seq`
     normalizeMemberEndpoints target (lift x) (lift y)
