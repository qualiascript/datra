{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ LIQUID "--higherorder" @-}

-- | Inclusion on the entire descending trace of a sequence member.
module AtlasSequence.Morphism
  ( sequenceMemberTrace, sequenceMemberTraceSuffix, memberPrefixTrace, sequenceMemberTraceLookup
  , AtlasSequenceObjectMap, sequenceMemberObject, sequenceMemberArrow ) where

import Atlas
  ( Atlas, AtlasMappedObject, AtlasObjectMap, atlasCardinality, atlasFolio, atlasPageElements
  , atlasNormalizationAgrees, normalizeAtlasElement )
import qualified AtlasExtent as Extent
import AtlasSequence.Assembly (atlasSequencePrefixOriginTrace, atlasSequencePrefixTrace)
import AtlasSequence.Data (AtlasSequenceDatum)
import AtlasSequence.Inclusion
  ( sequenceMemberElement, sequenceMemberLookup, sequenceMemberPosition, sequenceMemberTracePosition )
import AtlasSequence.Member
  ( AtlasSequenceMember, atlasSequenceMember, memberList, memberPreviousTrace )
import AtlasSequence.Page (AtlasSequencePageCell (..), previousCellTrace)
import Chain (chainPositionBelow)
import Data.List.NonEmpty (NonEmpty)
import DatraOrdinal (Ordinal, finiteOrdinal)
import DatraOrdinal.Laws (ordinalLTIrreflexive)
import Numeric.Natural (Natural)
import PageElements (folioPageOrderType, originPageElement, pageElementTraceValidShape)
import PageElements.Structure (PageElement (..), SomePageElement (..), normalizePageElementPreservesArrowAt)
import PageElements.TraceChain (pageTraceChain, traceHeadMatches)

#ifdef DATRA_LIQUID
import Atlas (mapPrimitiveElement)
import AtlasSequence.Assembly (atlasSequenceFolio, atlasSequenceLength, atlasSequencePrefix)
import AtlasSequence.Member (memberAt, memberPageContains)
import AtlasSequence.Page (sequencePageContains)
import AtlasSequence.Transport (sequenceOccurrenceTraceValid)
import Folio.Assembly (firstPageTrace)
import PageElements (genuinePageElementTrace, prependCopies, pageElementIndex)
import PageElements.Ownership (pageElementLookupResult)
import PageElements.Structure
  ( pageElementPrecedes, pageElementTransported, somePageElementPrecedes, somePageElementTransported, traceSuffix )
import PageElements.TraceChain (previousTrace, traceHead)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect pageElementIndex @-}

-- Count once. The page of each entry is determined by the remaining
-- suffix, even on raw traces whose length disagrees with their page.
{-@ reflect traceSize @-}
{-@ traceSize :: xs:[Ordinal] -> {n:Natural | n == len xs} @-}
traceSize :: [Ordinal] -> Natural
traceSize [] = 0
traceSize (_ : xs) = 1 + traceSize xs

{-@ reflect shiftTrace @-}
{-@ shiftTrace :: [AtlasSequenceMember] -> Natural -> n:Natural
      -> xs:{[Ordinal] | len xs == n} -> [Ordinal] / [len xs] @-}
shiftTrace :: [AtlasSequenceMember] -> Natural -> Natural -> [Ordinal] -> [Ordinal]
shiftTrace _ _ _ [] = [finiteOrdinal 0]
shiftTrace members i n (x : xs) =
  sequenceMemberPosition members i (n - 1) x : shiftTrace members i (n - 1) xs

-- ALIGN: SEQUENCE-MEMBER-TRACE.
{-@ reflect sequenceMemberTrace @-}
sequenceMemberTrace :: [AtlasSequenceMember] -> Natural -> [Ordinal] -> [Ordinal]
sequenceMemberTrace members i xs = shiftTrace members i (traceSize xs) xs

-- ALIGN: SEQUENCE-MEMBER-TRACE-SUFFIX.
{-@ ple sequenceMemberTraceSuffix @-}
{-@ sequenceMemberTraceSuffix :: members:[AtlasSequenceMember] -> i:Natural
      -> xs:[Ordinal] -> ys:{[Ordinal] | traceSuffix xs ys}
      -> {traceSuffix (sequenceMemberTrace members i xs) (sequenceMemberTrace members i ys)} / [len xs] @-}
sequenceMemberTraceSuffix :: [AtlasSequenceMember] -> Natural -> [Ordinal] -> [Ordinal] -> ()
sequenceMemberTraceSuffix members i xs ys
  | xs == ys = ()
  | sequenceMemberTrace members i xs == sequenceMemberTrace members i ys = ()
sequenceMemberTraceSuffix _ _ [] _ = ()
sequenceMemberTraceSuffix members i (_ : rest) ys = sequenceMemberTraceSuffix members i rest ys

{-@ ple memberTraceStep @-}
{-@ memberTraceStep :: members:[AtlasSequenceMember] -> i:Natural -> page:Natural
      -> xs:{[Ordinal] | len xs == page + 1}
      -> { (page == 0 => sequenceMemberTrace members i xs ==
                firstPageTrace (sequenceMemberPosition members i 0 (traceHead xs)))
        && (page > 0 => len (previousTrace xs) == page
              && sequenceMemberTrace members i xs == prependCopies 1
                   (sequenceMemberPosition members i page (traceHead xs))
                   (sequenceMemberTrace members i (previousTrace xs))) } @-}
memberTraceStep :: [AtlasSequenceMember] -> Natural -> Natural -> [Ordinal] -> ()
memberTraceStep _ _ _ [] = ()
memberTraceStep _ _ _ [_] = ()
memberTraceStep _ _ _ (_ : rest@(_ : _)) = traceSize rest `seq` ()

-- ALIGN: SEQUENCE-MEMBER-PREFIX-TRACE.
{-@ memberPrefixTrace :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{AtlasSequenceMember | memberAt (memberList members) i == Just owner}
      -> page:Natural -> xs:{[Ordinal] | memberPageContains owner page xs && len xs == page + 1}
      -> {genuinePageElementTrace (atlasSequencePrefix members (page + 1)) (AtlasSequencePageCell i xs)
           == sequenceMemberTrace (memberList members) i xs} / [page] @-}
memberPrefixTrace :: NonEmpty AtlasSequenceMember -> Natural -> AtlasSequenceMember -> Natural -> [Ordinal] -> ()
memberPrefixTrace members i owner page xs =
  let entries = memberList members
      cell = AtlasSequencePageCell i xs
  in memberTraceStep entries i page xs `seq` sequenceMemberTracePosition entries i page owner xs `seq`
    if page == 0
      then atlasSequencePrefixOriginTrace members cell
      else atlasSequencePrefixTrace members page cell `seq`
        previousCellTrace entries page i xs `seq`
        memberPrefixTrace members i owner (page - 1) (memberPreviousTrace owner (page - 1) xs)

-- ALIGN: SEQUENCE-MEMBER-TRACE-LOOKUP.
{-@ ple sequenceMemberTraceLookup @-}
{-@ sequenceMemberTraceLookup :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | memberAt (memberList members) i == Just (atlasSequenceMember owner)}
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> target:{PageElement t y | sequenceOccurrenceTraceValid members target
           && pageElementPage target == pageElementPage source + 1
           && pageElementPosition target == sequenceMemberPosition (memberList members) i
                (pageElementPage source) (pageElementPosition source)}
      -> {pageElementTrace target == sequenceMemberTrace (memberList members) i (pageElementTrace source)} @-}
sequenceMemberTraceLookup :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> PageElement s x -> PageElement t y -> ()
sequenceMemberTraceLookup members i owner source _ =
  Extent.cellNativeTrace owner source `seq`
  pageElementTraceValidShape (atlasPageElements owner) source `seq`
  sequenceMemberLookup members i owner source `seq`
  memberPrefixTrace members i (atlasSequenceMember owner) (pageElementPage source) (pageElementTrace source)

{-@ type SequenceTargetCell MS = {cell:AtlasSequencePageCell |
      sequencePageContains (memberList MS) (atlasSequenceLength MS - 2) cell} @-}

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

-- The page law quantifies over raw endpoints. A malformed endpoint
-- keeps its shifted trace but has no index on the destination page.
-- In particular it cannot claim the next member's first position.
-- ALIGN: SEQUENCE-MEMBER-RAW-OBJECT.
{-@ opaque-reflect sequenceMemberObject @-}
{-@ ple sequenceMemberObject @-}
{-@ sequenceMemberObject :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | memberAt (memberList members) i == Just (atlasSequenceMember owner)}
      -> target:{Atlas b t AtlasSequenceDatum () (SequenceTargetCell members) |
           atlasFolio target == atlasSequenceFolio members}
      -> source:PageElement s x
      -> {result:PageElement t (AtlasMappedObject AtlasSequenceObjectMap x) |
           pageElementPage result == pageElementPage source + 1
           && pageElementTrace result == sequenceMemberTrace (memberList members) i (pageElementTrace source)
           && (Extent.cellTraceValid owner source <=> Extent.cellTraceValid target result)
           && (Extent.cellTraceValid owner source =>
                  sequenceOccurrenceTraceValid members result
                  && pageElementLookupResult (pageElementIndex (atlasPageElements target)
                       (pageElementPage result) (pageElementPosition result)) == Just (SomePageElement result)
                  && pageElementPosition result == sequenceMemberPosition (memberList members) i
                       (pageElementPage source) (pageElementPosition source))} @-}
sequenceMemberObject :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> PageElement s x -> PageElement t (AtlasMappedObject AtlasSequenceObjectMap x)
sequenceMemberObject members i owner target source
  | Extent.cellTraceValid owner source =
      let result = sequenceMemberElement members i owner target source
      in retainElement result (sequenceMemberTraceLookup members i owner source result)
  | otherwise = outsideElement target (pageElementPage source + 1)
      (sequenceMemberTrace (memberList members) i (pageElementTrace source))

data AtlasSequenceObjectMap

type instance AtlasMappedObject AtlasSequenceObjectMap sourceObject = AtlasSequencePageCell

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
{-@ ple liftedArrow @-}
{-@ liftedArrow :: witness:AtlasObjectMap m -> entries:[AtlasSequenceMember] -> i:Natural
      -> owner:Atlas a s d o f -> target:Atlas b t e r g
      -> lift:(forall x. v:PageElement s x -> {w:PageElement t (AtlasMappedObject m x) |
            pageElementPage w == pageElementPage v + 1
            && pageElementTrace w == sequenceMemberTrace entries i (pageElementTrace v)})
      -> first:SomePageElement s
      -> second:{SomePageElement s | somePageElementPrecedes first second && somePageElementTransported first second}
      -> {somePageElementPrecedes (mapPrimitiveElement witness owner target lift first)
                                  (mapPrimitiveElement witness owner target lift second)
           && somePageElementTransported (mapPrimitiveElement witness owner target lift first)
                                        (mapPrimitiveElement witness owner target lift second)} @-}
liftedArrow :: AtlasObjectMap m -> [AtlasSequenceMember] -> Natural
  -> Atlas a s d o f -> Atlas b t e r g
  -> (forall x. PageElement s x -> PageElement t (AtlasMappedObject m x))
  -> SomePageElement s -> SomePageElement s -> ()
liftedArrow _ entries i owner target lift (SomePageElement source) (SomePageElement destination) =
  let x = normalizeAtlasElement owner source
      y = normalizeAtlasElement owner destination
  in normalizeMemberEndpoints owner source destination `seq`
     sequenceMemberTraceSuffix entries i (pageElementTrace x) (pageElementTrace y) `seq`
     normalizeMemberEndpoints target (lift x) (lift y)

-- ALIGN: SEQUENCE-MEMBER-RAW-ARROW.
{-@ sequenceMemberArrow :: witness:AtlasObjectMap AtlasSequenceObjectMap
      -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | memberAt (memberList members) i == Just (atlasSequenceMember owner)}
      -> target:{Atlas b t AtlasSequenceDatum () (SequenceTargetCell members) |
           atlasFolio target == atlasSequenceFolio members}
      -> first:SomePageElement s
      -> second:{SomePageElement s | somePageElementPrecedes first second && somePageElementTransported first second}
      -> {somePageElementPrecedes
            (mapPrimitiveElement witness owner target (sequenceMemberObject members i owner target) first)
            (mapPrimitiveElement witness owner target (sequenceMemberObject members i owner target) second)
           && somePageElementTransported
            (mapPrimitiveElement witness owner target (sequenceMemberObject members i owner target) first)
            (mapPrimitiveElement witness owner target (sequenceMemberObject members i owner target) second)} @-}
sequenceMemberArrow :: AtlasObjectMap AtlasSequenceObjectMap
  -> NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell -> SomePageElement s -> SomePageElement s -> ()
sequenceMemberArrow witness members i owner target =
  liftedArrow witness (memberList members) i owner target (sequenceMemberObject members i owner target)
