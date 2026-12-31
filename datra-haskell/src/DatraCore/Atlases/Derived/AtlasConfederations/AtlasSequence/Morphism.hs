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

import Atlas (Atlas, AtlasMappedObject, AtlasObjectMap, atlasPageElements)
import AtlasInclusionTrace
  ( inclusionTrace, inclusionTraceSuffix, inclusionTraceStep, liftedArrow, outsideElement, retainElement )
import qualified AtlasExtent as Extent
import AtlasSequence.Assembly (atlasSequencePrefixOriginTrace, atlasSequencePrefixTrace)
import AtlasSequence.Data (AtlasSequenceDatum)
import AtlasSequence.Inclusion
  ( sequenceMemberElement, sequenceMemberLookup, sequenceMemberPosition, sequenceMemberTracePosition )
import AtlasSequence.Member
  ( AtlasSequenceMember, atlasSequenceMember, memberList, memberPreviousTrace )
import AtlasSequence.Page (AtlasSequencePageCell (..), previousCellTrace)
import Data.List.NonEmpty (NonEmpty)
import DatraOrdinal (Ordinal)
import Numeric.Natural (Natural)
import PageElements (pageElementTraceValidShape)
import PageElements.Structure (PageElement (..), SomePageElement (..))

#ifdef DATRA_LIQUID
import Atlas (atlasFolio, mapPrimitiveElement)
import AtlasSequence.Assembly (atlasSequenceFolio, atlasSequenceLength, atlasSequencePrefix)
import AtlasSequence.Member (memberAt, memberPageContains)
import AtlasSequence.Page (sequencePageContains)
import AtlasSequence.Transport (sequenceOccurrenceTraceValid)
import PageElements (genuinePageElementTrace, pageElementIndex)
import PageElements.Ownership (pageElementLookupResult)
import PageElements.Structure
  ( somePageElementPrecedes, somePageElementTransported, traceSuffix )
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect pageElementIndex @-}

-- ALIGN: SEQUENCE-MEMBER-TRACE.
{-@ reflect sequenceMemberTrace @-}
sequenceMemberTrace :: [AtlasSequenceMember] -> Natural -> [Ordinal] -> [Ordinal]
sequenceMemberTrace members i xs = inclusionTrace (sequenceMemberPosition members i) xs

-- ALIGN: SEQUENCE-MEMBER-TRACE-SUFFIX.
{-@ ple sequenceMemberTraceSuffix @-}
{-@ sequenceMemberTraceSuffix :: members:[AtlasSequenceMember] -> i:Natural
      -> xs:[Ordinal] -> ys:{[Ordinal] | traceSuffix xs ys}
      -> {traceSuffix (sequenceMemberTrace members i xs) (sequenceMemberTrace members i ys)} @-}
sequenceMemberTraceSuffix :: [AtlasSequenceMember] -> Natural -> [Ordinal] -> [Ordinal] -> ()
sequenceMemberTraceSuffix members i xs ys =
  inclusionTraceSuffix (sequenceMemberPosition members i) xs ys

-- ALIGN: SEQUENCE-MEMBER-PREFIX-TRACE.
{-@ ple memberPrefixTrace @-}
{-@ memberPrefixTrace :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{AtlasSequenceMember | memberAt (memberList members) i == Just owner}
      -> page:Natural -> xs:{[Ordinal] | memberPageContains owner page xs && len xs == page + 1}
      -> {genuinePageElementTrace (atlasSequencePrefix members (page + 1)) (AtlasSequencePageCell i xs)
           == sequenceMemberTrace (memberList members) i xs} / [page] @-}
memberPrefixTrace :: NonEmpty AtlasSequenceMember -> Natural -> AtlasSequenceMember -> Natural -> [Ordinal] -> ()
memberPrefixTrace members i owner page xs =
  let entries = memberList members
      cell = AtlasSequencePageCell i xs
  in inclusionTraceStep (sequenceMemberPosition entries i) page xs `seq`
     sequenceMemberTracePosition entries i page owner xs `seq`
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

-- ALIGN: SEQUENCE-MEMBER-RAW-ARROW.
{-@ ple sequenceMemberArrow @-}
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
  liftedArrow witness (sequenceMemberPosition (memberList members) i) owner target (sequenceMemberObject members i owner target)
