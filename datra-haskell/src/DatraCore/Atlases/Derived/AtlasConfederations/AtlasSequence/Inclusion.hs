{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Locate a member inside the ordinal sum on the source's own page.
module AtlasSequence.Inclusion
  ( prefixPageOrder, sequenceMemberPosition, sequenceMemberPositionPreimage
  , sequenceMemberPositionRoundtrip, sequenceMemberPositionOrder
  , sequenceMemberTracePosition, sequenceMemberLookup, sequenceMemberElement, sequenceMemberIncludedImage ) where

import Atlas (Atlas, atlasPageElements)
import qualified AtlasExtent as Extent
import AtlasSequence.Action (sequenceResolvedPreserved)
import AtlasSequence.Data (AtlasSequenceDatum (..))
import AtlasSequence.Member
  ( AtlasSequenceMember, atlasSequenceMember, memberAt, memberList, memberPageOrder )
import AtlasSequence.Page (AtlasSequencePageCell (..), sequencePagePosition)
import AtlasSequence.Resolution (SequenceSource (..), sequenceSourceCell)
import AtlasSequence.Transport (sequenceFullCellLookup, sequenceOccurrenceResolvable)
import Data.List.NonEmpty (NonEmpty)
import DatraOrdinal (Ordinal, addOrdinals, finiteOrdinal, ordinalLT)
import DatraOrdinal.Addition (ordinalAddAssociative, ordinalAddZeroLeft)
import DatraOrdinal.Laws
  ( ordinalAddRightBelow, ordinalAddRightComparison, ordinalAddRightInjective
  , ordinalAddSeparatesLeft, ordinalSubtractBetween )
import DomanialInsertion.Core (insertionLeftInverse)
import Numeric.Natural (Natural)
import PageElements (PageElementIndex, pageElementTraceValidShape, pageElementIndex, pageElement)
import PageElements.Structure (PageElement (..), SomePageElement (..), identityPageElementArrow)
import PageElements.TraceChain (traceHeadMatches)

#ifdef DATRA_LIQUID
import Atlas (atlasAcceptsDatum, atlasFolio)
import AtlasSequence.Assembly (atlasSequenceFolio, atlasSequenceLength, atlasSequencePrefix)
import AtlasSequence.Member (memberPageContains)
import AtlasSequence.Page (sequencePageContains)
import AtlasSequence.Resolution (sequenceCellContains, sequenceMemberComponent)
import AtlasSequence.Transport (sequenceOccurrenceTraceValid)
import DomanialInsertion.Core (applyInsertion)
import PageElements
  ( folioTraceLookup, genuinePageElementTrace, pageElementIndexPage, pageElementIndexPosition, pageElementIndexTrace )
import PageElements.Ownership (pageElementLookupResult)
import PageElements.TraceChain (traceHead)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect pageElementIndex @-}
{-@ opaque-reflect pageElement @-}

-- ALIGN: SEQUENCE-PAGE-PREFIX-FROM.
{-@ reflect prefixFrom @-}
{-@ prefixFrom :: members:[AtlasSequenceMember] -> Natural -> Natural -> Ordinal
      -> Ordinal / [len members] @-}
prefixFrom :: [AtlasSequenceMember] -> Natural -> Natural -> Ordinal -> Ordinal
prefixFrom [] _ _ accumulated = accumulated
prefixFrom (member : rest) i page accumulated
  | i == 0 = accumulated
  | otherwise = prefixFrom rest (i - 1) page (addOrdinals accumulated (memberPageOrder member page))

-- ALIGN: SEQUENCE-PAGE-PREFIX-ORDER.
{-@ reflect prefixPageOrder @-}
prefixPageOrder :: [AtlasSequenceMember] -> Natural -> Natural -> Ordinal
prefixPageOrder members i page = prefixFrom members i page (finiteOrdinal 0)

-- ALIGN: SEQUENCE-MEMBER-PAGE-POSITION.
{-@ reflect sequenceMemberPosition @-}
sequenceMemberPosition :: [AtlasSequenceMember] -> Natural -> Natural -> Ordinal -> Ordinal
sequenceMemberPosition members i page position = addOrdinals (prefixPageOrder members i page) position

-- ALIGN: SEQUENCE-MEMBER-POSITION-ORDER.
{-@ ple sequenceMemberPositionOrder @-}
{-@ sequenceMemberPositionOrder :: members:[AtlasSequenceMember] -> i:Natural -> page:Natural
      -> x:Ordinal -> y:Ordinal
      -> {ordinalLT (sequenceMemberPosition members i page x) (sequenceMemberPosition members i page y)
           == ordinalLT x y} @-}
sequenceMemberPositionOrder :: [AtlasSequenceMember] -> Natural -> Natural -> Ordinal -> Ordinal -> ()
sequenceMemberPositionOrder members i page = ordinalAddRightComparison (prefixPageOrder members i page)

-- | Decode precisely the selected half-open interval. The subtraction
-- witness carries the reconstruction and the original source bound.
-- ALIGN: SEQUENCE-MEMBER-POSITION-PREIMAGE.
{-@ reflect sequenceMemberPositionPreimage @-}
{-@ ple sequenceMemberPositionPreimage @-}
{-@ sequenceMemberPositionPreimage :: members:[AtlasSequenceMember] -> i:Natural -> page:Natural
      -> width:Ordinal -> position:Ordinal
      -> {result:Maybe {x:Ordinal | ordinalLT x width && sequenceMemberPosition members i page x == position} |
            (result /= Nothing <=> (not (ordinalLT position (prefixPageOrder members i page))
               && ordinalLT position (sequenceMemberPosition members i page width)))} @-}
sequenceMemberPositionPreimage :: [AtlasSequenceMember] -> Natural -> Natural -> Ordinal -> Ordinal -> Maybe Ordinal
sequenceMemberPositionPreimage members i page width position
  | ordinalLT position prefix = Nothing
  | ordinalLT position (addOrdinals prefix width) = Just (ordinalSubtractBetween prefix width position)
  | otherwise = Nothing
  where
    prefix = prefixPageOrder members i page

-- ALIGN: SEQUENCE-INCLUSION-POSITION-ROUNDTRIP.
{-@ ple sequenceMemberPositionRoundtrip @-}
{-@ sequenceMemberPositionRoundtrip :: members:[AtlasSequenceMember] -> i:Natural -> page:Natural
      -> width:Ordinal -> x:{Ordinal | ordinalLT x width}
      -> {sequenceMemberPositionPreimage members i page width (sequenceMemberPosition members i page x) == Just x} @-}
sequenceMemberPositionRoundtrip :: [AtlasSequenceMember] -> Natural -> Natural -> Ordinal -> Ordinal -> ()
sequenceMemberPositionRoundtrip members i page width x
  | ordinalLT position prefix = ordinalAddSeparatesLeft prefix position x
  | otherwise = ordinalAddRightBelow prefix x width `seq`
      case sequenceMemberPositionPreimage members i page width position of
        Nothing -> ()
        Just y -> ordinalAddRightInjective prefix x y
  where
    prefix = prefixPageOrder members i page
    position = sequenceMemberPosition members i page x

{-@ ple prefixTrace @-}
{-@ prefixTrace :: members:[AtlasSequenceMember] -> i:Natural -> page:Natural
      -> owner:{AtlasSequenceMember | memberAt members i == Just owner}
      -> xs:{[Ordinal] | memberPageContains owner page xs} -> accumulated:Ordinal
      -> {sequencePageContains members page (AtlasSequencePageCell i xs)
           && addOrdinals accumulated (sequencePagePosition members page (AtlasSequencePageCell i xs))
              == addOrdinals (prefixFrom members i page accumulated) (traceHead xs)} / [len members] @-}
prefixTrace :: [AtlasSequenceMember] -> Natural -> Natural -> AtlasSequenceMember -> [Ordinal] -> Ordinal -> ()
prefixTrace [] _ _ _ _ _ = ()
prefixTrace (member : rest) i page owner xs accumulated
  | i == 0 = ()
  | otherwise =
      let width = memberPageOrder member page
      in prefixTrace rest (i - 1) page owner xs (addOrdinals accumulated width) `seq`
           ordinalAddAssociative accumulated width (sequencePagePosition rest page (AtlasSequencePageCell (i - 1) xs))

-- ALIGN: SEQUENCE-MEMBER-TRACE-POSITION.
{-@ ple sequenceMemberTracePosition @-}
{-@ sequenceMemberTracePosition :: members:[AtlasSequenceMember] -> i:Natural -> page:Natural
      -> owner:{AtlasSequenceMember | memberAt members i == Just owner}
      -> xs:{[Ordinal] | memberPageContains owner page xs}
      -> {sequencePageContains members page (AtlasSequencePageCell i xs)
           && sequencePagePosition members page (AtlasSequencePageCell i xs)
                == sequenceMemberPosition members i page (traceHead xs)} @-}
sequenceMemberTracePosition :: [AtlasSequenceMember] -> Natural -> Natural -> AtlasSequenceMember -> [Ordinal] -> ()
sequenceMemberTracePosition members i page owner xs =
  prefixTrace members i page owner xs (finiteOrdinal 0) `seq`
    ordinalAddZeroLeft (sequencePagePosition members page (AtlasSequencePageCell i xs))

-- ALIGN: SEQUENCE-MEMBER-NATIVE-LOOKUP.
{-@ ple sequenceMemberLookup @-}
{-@ sequenceMemberLookup :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | memberAt (memberList members) i == Just (atlasSequenceMember owner)}
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> {sequencePageContains (memberList members) (pageElementPage source)
             (AtlasSequencePageCell i (pageElementTrace source))
           && sequencePagePosition (memberList members) (pageElementPage source)
                (AtlasSequencePageCell i (pageElementTrace source))
              == sequenceMemberPosition (memberList members) i (pageElementPage source) (pageElementPosition source)
           && folioTraceLookup (atlasSequenceFolio members) (pageElementPage source + 1)
                (sequenceMemberPosition (memberList members) i (pageElementPage source) (pageElementPosition source))
              == Just (genuinePageElementTrace (atlasSequencePrefix members (pageElementPage source + 1))
                   (AtlasSequencePageCell i (pageElementTrace source)))} @-}
sequenceMemberLookup :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f -> PageElement s x -> ()
sequenceMemberLookup members i owner source =
  let page = pageElementPage source
      xs = pageElementTrace source
  in Extent.cellNativeTrace owner source `seq`
     pageElementTraceValidShape (atlasPageElements owner) source `seq`
     traceHeadMatches (pageElementPosition source) xs `seq`
     sequenceMemberTracePosition (memberList members) i page (atlasSequenceMember owner) xs `seq`
     sequenceFullCellLookup members (page + 1) (AtlasSequencePageCell i xs)

{-@ type IncludedFinalCell MS = {cell:AtlasSequencePageCell |
      sequencePageContains (memberList MS) (atlasSequenceLength MS - 2) cell} @-}
{-@ predicate MemberTarget MS I SOURCE TARGET =
      (sequenceOccurrenceTraceValid MS TARGET
        && pageElementPage TARGET == pageElementPage SOURCE + 1
        && pageElementPosition TARGET == sequenceMemberPosition (memberList MS) I
            (pageElementPage SOURCE) (pageElementPosition SOURCE)) @-}

-- Keep the index lookup polymorphic in the final chain. Its native
-- membership refinement belongs to the producing Atlas.
{-@ ple memberIndexAt @-}
{-@ memberIndexAt :: owner:Atlas a s d o f -> page:Natural -> position:Ordinal
      -> {result:Maybe ({index:PageElementIndex s | pageElementIndexPage index == page
           && pageElementIndexPosition index == position
           && folioTraceLookup (atlasFolio owner) page position == Just (pageElementIndexTrace index)
           && pageElementLookupResult (pageElementIndex (atlasPageElements owner) page position)
                == Just (pageElement index)}) |
           result == pageElementIndex (atlasPageElements owner) page position
           && ((result == Nothing) <=> (folioTraceLookup (atlasFolio owner) page position == Nothing))} @-}
memberIndexAt :: Atlas a s d o f -> Natural -> Ordinal -> Maybe (PageElementIndex s)
memberIndexAt owner page position =
  case pageElementIndex (atlasPageElements owner) page position of
    Nothing -> Nothing
    Just index -> Just index

-- The type family fixes the image token, but the index supplies the
-- whole occurrence, including the stored chain and its selected value.
{-@ ple memberAtIndex @-}
{-@ memberAtIndex :: index:PageElementIndex s
      -> {result:PageElement s x |
           SomePageElement result == pageElement index
           && pageElementPage result == pageElementIndexPage index
           && pageElementPosition result == pageElementIndexPosition index
           && pageElementTrace result == pageElementIndexTrace index} @-}
memberAtIndex :: PageElementIndex s -> PageElement s x
memberAtIndex index = case pageElement index of
  SomePageElement (PageElement p x trace cell) -> PageElement p x trace cell

-- The impossibility proof is demanded only on a lookup miss. Preserve the
-- exact dependent cell returned by the target Atlas when hiding its token.
-- ALIGN: SEQUENCE-MEMBER-OBJECT.
-- ALIGN: SEQUENCE-MEMBER-RESOLVED.
-- ALIGN: SEQUENCE-MEMBER-PAGE.
-- ALIGN: SEQUENCE-MEMBER-POSITION.
-- ALIGN: SEQUENCE-MEMBER-CHECKED-LOOKUP.
-- ALIGN: SEQUENCE-MEMBER-OBJECT-INTERPRETATION.
{-@ ple sequenceMemberElement @-}
{-@ sequenceMemberElement :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | memberAt (memberList members) i == Just (atlasSequenceMember owner)}
      -> target:{Atlas b t AtlasSequenceDatum () (IncludedFinalCell members) |
           atlasFolio target == atlasSequenceFolio members}
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> {result:PageElement t AtlasSequencePageCell | MemberTarget members i source result
           && pageElementLookupResult (pageElementIndex (atlasPageElements target)
                (pageElementPage result) (pageElementPosition result)) == Just (SomePageElement result)} @-}
sequenceMemberElement :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell -> PageElement s x -> PageElement t AtlasSequencePageCell
sequenceMemberElement members i owner target source =
  let page = pageElementPage source
      position = sequenceMemberPosition (memberList members) i page (pageElementPosition source)
  in case memberIndexAt target (page + 1) position of
    Just index -> memberAtIndex index
    Nothing -> sequenceMemberLookup members i owner source `seq` error "Atlas sequence inclusion produced an invalid cell"

-- A raw cell may carry a different existential token from the resolver's
-- result. Transport along the identity at its actual coordinates to use
-- the selected owner's rank without equating those tokens.
-- ALIGN: SEQUENCE-MEMBER-INCLUDED-IMAGE.
{-@ ple sequenceMemberIncludedImage @-}
{-@ sequenceMemberIncludedImage :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | memberAt (memberList members) i == Just (atlasSequenceMember owner)}
      -> source:{PageElement s x | Extent.cellHasOrigin owner source && Extent.cellTraceValid owner source}
      -> target:{PageElement t y | MemberTarget members i source target}
      -> datum:{d x | atlasAcceptsDatum owner source datum}
      -> image:{AtlasSequenceDatum y | image == applyInsertion (sequenceMemberComponent i owner source) datum}
      -> {sequenceCellContains members target image
           && image == AtlasSequenceDatum i (applyInsertion (Extent.atlasCellOriginRankInsertion owner source) datum)} @-}
sequenceMemberIncludedImage :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> PageElement s x -> PageElement t y -> d x -> AtlasSequenceDatum y -> ()
sequenceMemberIncludedImage members i owner source target datum image@(AtlasSequenceDatum _ _) =
  memberAt (memberList members) i `seq`
  sequenceMemberLookup members i owner source `seq`
  insertionLeftInverse (Extent.atlasCellOriginRankInsertion owner source) datum `seq`
  sequenceOccurrenceResolvable members target `seq`
    case sequenceSourceCell members target of
      Nothing -> ()
      Just selected -> sequenceResolvedPreserved members (identityPageElementArrow target)
        (SequenceComponent i owner source) selected image
