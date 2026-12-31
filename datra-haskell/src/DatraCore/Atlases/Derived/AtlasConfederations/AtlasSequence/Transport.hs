{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ qualif SequenceAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}

-- | Recover a member arrow from the sequence folio's ordinal positions and traces.
module AtlasSequence.Transport
  ( sequenceNativeTransport, sequencePrefixNativeTransport, sequencePaddedPreviousPosition
  , sequenceFullCellLookup, sequenceOccurrenceTraceValid, sequenceLookupNative
  , sequenceOccurrenceResolvable, sequenceArrowNativeTransport ) where

import Atlas (Atlas, atlasFolio)
import AtlasSequence.Member
  ( AtlasSequenceMember, memberList, withAtlasSequenceMember, memberLength )
import AtlasSequence.Assembly
  ( sequenceDepth, atlasSequenceLength, atlasSequenceFolio, atlasSequencePrefix
  , atlasSequencePrefixTrace, atlasSequenceCellLookup, atlasSequencePageLookup )
import AtlasSequence.Page
  ( AtlasSequencePageCell (..), atlasSequencePageChain, sequencePagePosition
  , sequencePageTransition, previousSequenceCell, previousCellTrace, nextSequenceCell )
import Chain
  ( Chain, chainPositionInjective, chainPositionBelow, chainPositionSurjective, chainPosition, chainLookup )
import Consolidation.Ordered (orderedPreimageProof)
import Data.List.NonEmpty (NonEmpty)
import DatraOrdinal (Ordinal)
import Folio (folioLength)
import Numeric.Natural (Natural)
import PageElements
  ( genuinePageElementTrace, folioTraceLookup, folioFinalPrefixLookup
  , prefixTraceLookup, prefixTraceLookupObject )
import PageElements.Structure
  ( PageElement (..), PageElementArrow (..), traceSuffix, traceSuffixTransitive
  , traceSuffixSameLength, traceSuffixDropHead )
import PageElements.TraceChain
  ( genuineTraceHead, previousTraceSuffix, paddedPreviousHead, folioPageOrderTypePadded
  , folioLookupPaddedStep, folioLookupPaddedPrevious, previousTrace )

#ifdef DATRA_LIQUID
import AtlasSequence.Member (atlasSequenceMember, memberPageOrder, memberPageContains)
import AtlasSequence.Page (sequencePageContains)
import AtlasSequence.Resolution (sequencePositionResolvable)
import Chain (chainIndex)
import Folio (Folio, lastChain)
import PageElements (traceLookupPresent)
import PageElements.TraceChain (traceHead)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

-- ALIGN: SEQUENCE-NATIVE-TRANSPORT.
{-@ reflect sequenceNativeTransport @-}
sequenceNativeTransport :: AtlasSequencePageCell -> AtlasSequencePageCell -> Bool
sequenceNativeTransport (AtlasSequencePageCell i source) (AtlasSequencePageCell j target) =
  i == j && traceSuffix source target

{-@ ple sequencePrefixSamePage @-}
{-@ sequencePrefixSamePage :: members:NonEmpty AtlasSequenceMember -> page:Natural
      -> source:{AtlasSequencePageCell | sequencePageContains (memberList members) page source}
      -> target:{AtlasSequencePageCell | sequencePageContains (memberList members) page target
           && traceSuffix (genuinePageElementTrace (atlasSequencePrefix members (page + 1)) source)
                (genuinePageElementTrace (atlasSequencePrefix members (page + 1)) target)}
      -> {source == target} @-}
sequencePrefixSamePage :: NonEmpty AtlasSequenceMember -> Natural
  -> AtlasSequencePageCell -> AtlasSequencePageCell -> ()
sequencePrefixSamePage members page source target =
  let prefix = atlasSequencePrefix members (page + 1)
  in traceSuffixSameLength (genuinePageElementTrace prefix source) (genuinePageElementTrace prefix target) `seq`
     genuineTraceHead prefix source `seq` genuineTraceHead prefix target `seq`
     chainPositionInjective (atlasSequencePageChain (memberList members) page) source target

-- ALIGN: SEQUENCE-PREFIX-NATIVE-TRANSPORT.
{-@ ple sequencePrefixNativeTransport @-}
{-@ sequencePrefixNativeTransport :: members:NonEmpty AtlasSequenceMember
      -> sourcePage:Natural -> targetPage:{Natural | targetPage <= sourcePage}
      -> source:{AtlasSequencePageCell | sequencePageContains (memberList members) sourcePage source}
      -> target:{AtlasSequencePageCell | sequencePageContains (memberList members) targetPage target
           && traceSuffix (genuinePageElementTrace (atlasSequencePrefix members (sourcePage + 1)) source)
                (genuinePageElementTrace (atlasSequencePrefix members (targetPage + 1)) target)}
      -> {sequenceNativeTransport source target} / [sourcePage - targetPage] @-}
sequencePrefixNativeTransport :: NonEmpty AtlasSequenceMember -> Natural -> Natural
  -> AtlasSequencePageCell -> AtlasSequencePageCell -> ()
sequencePrefixNativeTransport members sourcePage targetPage source@(AtlasSequencePageCell i xs) target@(AtlasSequencePageCell _ ys)
  | sourcePage == targetPage = sequencePrefixSamePage members sourcePage source target
  | otherwise =
      let previous = previousSequenceCell (memberList members) sourcePage source
          sourceTrace = genuinePageElementTrace (atlasSequencePrefix members (sourcePage + 1)) source
          targetTrace = genuinePageElementTrace (atlasSequencePrefix members (targetPage + 1)) target
      in atlasSequencePrefixTrace members sourcePage source `seq`
         traceSuffixDropHead sourceTrace targetTrace `seq`
         previousCellTrace (memberList members) sourcePage i xs `seq`
         sequencePrefixNativeTransport members (sourcePage - 1) targetPage previous target `seq`
         previousTraceSuffix xs `seq` traceSuffixTransitive xs (previousTrace xs) ys

-- Unfold the folio projections only after opening the existential owner.
{-@ ple paddedOwnerOrder @-}
{-@ paddedOwnerOrder :: member:AtlasSequenceMember -> page:{Natural | page >= memberLength member}
      -> owner:{Atlas a s d o f | atlasSequenceMember owner == member}
      -> {memberPageOrder member page == memberPageOrder member (page - 1)} @-}
paddedOwnerOrder :: AtlasSequenceMember -> Natural -> Atlas a s d o f -> ()
paddedOwnerOrder _ page owner =
  folioLength (atlasFolio owner) `seq` folioPageOrderTypePadded (atlasFolio owner) page

{-@ paddedMemberOrder :: member:AtlasSequenceMember -> page:{Natural | page >= memberLength member}
      -> {memberPageOrder member page == memberPageOrder member (page - 1)} @-}
paddedMemberOrder :: AtlasSequenceMember -> Natural -> ()
paddedMemberOrder member page = withAtlasSequenceMember member (paddedOwnerOrder member page)

{-@ ple paddedOwnerHead @-}
{-@ paddedOwnerHead :: member:AtlasSequenceMember -> page:{Natural | page >= memberLength member}
      -> xs:{[Ordinal] | memberPageContains member page xs}
      -> owner:{Atlas a s d o f | atlasSequenceMember owner == member}
      -> {traceHead (previousTrace xs) == traceHead xs} @-}
paddedOwnerHead :: AtlasSequenceMember -> Natural -> [Ordinal] -> Atlas a s d o f -> ()
paddedOwnerHead _ page xs owner =
  folioLength (atlasFolio owner) `seq` paddedPreviousHead (atlasFolio owner) page xs

{-@ paddedMemberHead :: member:AtlasSequenceMember -> page:{Natural | page >= memberLength member}
      -> xs:{[Ordinal] | memberPageContains member page xs}
      -> {traceHead (previousTrace xs) == traceHead xs} @-}
paddedMemberHead :: AtlasSequenceMember -> Natural -> [Ordinal] -> ()
paddedMemberHead member page xs = withAtlasSequenceMember member (paddedOwnerHead member page xs)

-- Once every member is padded, the earlier summands keep their widths
-- and the selected summand keeps its own position.
{-@ ple paddedTracePosition @-}
{-@ paddedTracePosition :: members:[AtlasSequenceMember]
      -> page:{Natural | page > 0 && page >= sequenceDepth members}
      -> i:Natural -> xs:{[Ordinal] | sequencePageContains members page (AtlasSequencePageCell i xs)
            && sequencePageContains members (page - 1) (AtlasSequencePageCell i (previousTrace xs))}
      -> {sequencePagePosition members page (AtlasSequencePageCell i xs)
           == sequencePagePosition members (page - 1) (AtlasSequencePageCell i (previousTrace xs))}
      / [len members] @-}
paddedTracePosition :: [AtlasSequenceMember] -> Natural -> Natural -> [Ordinal] -> ()
paddedTracePosition [] _ _ _ = ()
paddedTracePosition entries@(member : rest) page i xs =
  sequenceDepth entries `seq` max (memberLength member) (sequenceDepth rest) `seq`
  if i == 0
    then paddedMemberHead member page xs
    else paddedMemberOrder member page `seq` paddedTracePosition rest page (i - 1) xs

-- ALIGN: SEQUENCE-PADDED-PREVIOUS-POSITION.
{-@ ple sequencePaddedPreviousPosition @-}
{-@ sequencePaddedPreviousPosition :: members:[AtlasSequenceMember]
      -> page:{Natural | page > 0 && page >= sequenceDepth members}
      -> cell:{AtlasSequencePageCell | sequencePageContains members page cell}
      -> {sequencePagePosition members page cell == sequencePagePosition members (page - 1)
           (previousSequenceCell members page cell)} @-}
sequencePaddedPreviousPosition :: [AtlasSequenceMember] -> Natural -> AtlasSequencePageCell -> ()
sequencePaddedPreviousPosition members page cell@(AtlasSequencePageCell i xs) =
  previousSequenceCell members page cell `seq` previousCellTrace members page i xs `seq`
  paddedTracePosition members page i xs

-- ALIGN: SEQUENCE-FULL-CELL-LOOKUP.
{-@ ple sequenceFullCellLookup @-}
{-@ sequenceFullCellLookup :: members:NonEmpty AtlasSequenceMember -> page:{Natural | page > 0}
      -> cell:{AtlasSequencePageCell | sequencePageContains (memberList members) (page - 1) cell}
      -> {folioTraceLookup (atlasSequenceFolio members) page
             (sequencePagePosition (memberList members) (page - 1) cell)
           == Just (genuinePageElementTrace (atlasSequencePrefix members page) cell)} / [page] @-}
sequenceFullCellLookup :: NonEmpty AtlasSequenceMember -> Natural -> AtlasSequencePageCell -> ()
sequenceFullCellLookup members page cell
  | page < atlasSequenceLength members = atlasSequenceCellLookup members page cell
  | otherwise =
      let entries = memberList members
          previous = previousSequenceCell entries (page - 1) cell
          position = sequencePagePosition entries (page - 1) cell
          positions = genuinePageElementTrace (atlasSequencePrefix members (page - 1)) previous
      in sequencePaddedPreviousPosition entries (page - 1) cell `seq`
         sequenceFullCellLookup members (page - 1) previous `seq`
         folioLength (atlasSequenceFolio members) `seq`
         folioLookupPaddedStep (atlasSequenceFolio members) page position positions `seq`
         atlasSequencePrefixTrace members (page - 1) cell

-- ALIGN: SEQUENCE-RAW-TRACE-VALIDITY.
{-@ reflect sequenceOccurrenceTraceValid @-}
sequenceOccurrenceTraceValid :: NonEmpty AtlasSequenceMember -> PageElement ms object -> Bool
sequenceOccurrenceTraceValid members occurrence =
  folioTraceLookup (atlasSequenceFolio members) (pageElementPage occurrence) (pageElementPosition occurrence)
    == Just (pageElementTrace occurrence)

-- A valid raw trace selects a native cell even beyond the last stored
-- page. Move back into the finite folio, then use the checked right
-- inverse to lift the witness without changing its position.
-- ALIGN: SEQUENCE-RAW-NATIVE-WITNESS.
{-@ ple sequenceLookupNative @-}
{-@ sequenceLookupNative :: members:NonEmpty AtlasSequenceMember
      -> page:{Natural | page > 0} -> position:Ordinal
      -> positions:{[Ordinal] | folioTraceLookup (atlasSequenceFolio members) page position == Just positions}
      -> {result:Maybe {cell:AtlasSequencePageCell |
           sequencePageContains (memberList members) (page - 1) cell
           && sequencePagePosition (memberList members) (page - 1) cell == position} |
           traceLookupPresent result} / [page] @-}
sequenceLookupNative :: NonEmpty AtlasSequenceMember -> Natural -> Ordinal -> [Ordinal]
  -> Maybe AtlasSequencePageCell
sequenceLookupNative members page position positions
  | page < atlasSequenceLength members =
      let {-@ prefix :: {result:Folio () {cell:AtlasSequencePageCell |
                sequencePageContains (memberList members) (page - 1) cell} |
                folioLength result == page + 1
                && chainPosition (lastChain result) == sequencePagePosition (memberList members) (page - 1)} @-}
          prefix = atlasSequencePrefix members page
      in atlasSequencePageLookup members page position `seq`
         folioLength prefix `seq` folioFinalPrefixLookup prefix position `seq`
         prefixTraceLookup prefix 0 position `seq` prefixTraceLookupObject prefix position
  | otherwise =
      folioLength (atlasSequenceFolio members) `seq`
      folioLookupPaddedPrevious (atlasSequenceFolio members) page position positions `seq`
      case sequenceLookupNative members (page - 1) position (previousTrace positions) of
        Nothing -> Nothing
        Just previous ->
          let entries = memberList members
              step = sequencePageTransition entries (page - 1) (atlasSequencePageChain entries (page - 2))
              cell = nextSequenceCell entries (page - 1) previous
          in orderedPreimageProof step previous `seq`
             sequencePaddedPreviousPosition entries (page - 1) cell `seq` Just cell

{-@ ple nativeIndexPresent @-}
{-@ nativeIndexPresent :: chain:Chain a -> value:a
      -> {traceLookupPresent (chainIndex chain (chainPosition chain value))} @-}
nativeIndexPresent :: Chain a -> a -> ()
nativeIndexPresent chain value =
  chainPositionBelow chain value `seq`
  chainPositionSurjective chain (chainPosition chain value) `seq`
  case chainLookup chain (chainPosition chain value) of
    Nothing -> ()
    Just _ -> ()

-- ALIGN: SEQUENCE-RAW-RESOLVABLE.
{-@ ple sequenceOccurrenceResolvable @-}
{-@ sequenceOccurrenceResolvable :: members:NonEmpty AtlasSequenceMember
      -> occurrence:{PageElement ms object | sequenceOccurrenceTraceValid members occurrence}
      -> {sequencePositionResolvable (memberList members) occurrence} @-}
sequenceOccurrenceResolvable :: NonEmpty AtlasSequenceMember -> PageElement ms object -> ()
sequenceOccurrenceResolvable members occurrence
  | pageElementPage occurrence == 0 = ()
  | otherwise =
      case sequenceLookupNative members (pageElementPage occurrence) (pageElementPosition occurrence)
          (pageElementTrace occurrence) of
        Nothing -> ()
        Just cell -> nativeIndexPresent (atlasSequencePageChain (memberList members) (pageElementPage occurrence - 1)) cell

{-@ predicate SequenceNative MS OCC C =
     (sequencePageContains (memberList MS) (pageElementPage OCC - 1) C
       && sequencePagePosition (memberList MS) (pageElementPage OCC - 1) C == pageElementPosition OCC) @-}

{-@ ple sequenceOccurrenceTrace @-}
{-@ sequenceOccurrenceTrace :: members:NonEmpty AtlasSequenceMember
      -> occurrence:{PageElement ms object | sequenceOccurrenceTraceValid members occurrence
           && pageElementPage occurrence > 0}
      -> cell:{AtlasSequencePageCell | SequenceNative members occurrence cell}
      -> {pageElementTrace occurrence == genuinePageElementTrace (atlasSequencePrefix members (pageElementPage occurrence)) cell} @-}
sequenceOccurrenceTrace :: NonEmpty AtlasSequenceMember -> PageElement ms object -> AtlasSequencePageCell -> ()
sequenceOccurrenceTrace members occurrence cell = sequenceFullCellLookup members (pageElementPage occurrence) cell

-- ALIGN: SEQUENCE-ARROW-NATIVE-TRANSPORT.
{-@ ple sequenceArrowNativeTransport @-}
{-@ sequenceArrowNativeTransport :: members:NonEmpty AtlasSequenceMember
      -> arrow:{PageElementArrow ms x y | sequenceOccurrenceTraceValid members (arrowSource arrow)
           && sequenceOccurrenceTraceValid members (arrowTarget arrow) && pageElementPage (arrowTarget arrow) > 0}
      -> source:{AtlasSequencePageCell | SequenceNative members (arrowSource arrow) source}
      -> target:{AtlasSequencePageCell | SequenceNative members (arrowTarget arrow) target}
      -> {sequenceNativeTransport source target} @-}
sequenceArrowNativeTransport :: NonEmpty AtlasSequenceMember -> PageElementArrow ms x y
  -> AtlasSequencePageCell -> AtlasSequencePageCell -> ()
sequenceArrowNativeTransport members (PageElementArrow source target) fromCell toCell =
  sequenceOccurrenceTrace members source fromCell `seq`
  sequenceOccurrenceTrace members target toCell `seq`
  sequencePrefixNativeTransport members (pageElementPage source - 1) (pageElementPage target - 1) fromCell toCell
