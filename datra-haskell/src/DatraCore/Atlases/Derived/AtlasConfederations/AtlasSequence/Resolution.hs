{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}

#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Member selection and cell resolution with checked origin evidence.
module AtlasSequence.Resolution
  ( AtlasSequenceMember
  , atlasSequenceMember
  , withAtlasSequenceMember
  , withMemberAt
  , withSequenceNativeCell
  , SequenceSource (..)
  , sequenceSourceIndex
  , sequenceSourceOwner
  , sequenceResolvedAt
  , sequencePositionResolvable
  , sequenceSourceCell
  , sequenceSourceContains
  , sequenceExtentContains
  , sequenceCellContains
  , memberCount
  , sequenceDominionAt
  , sequenceMemberImage
  , sequenceMemberPreimage
  , sequenceMemberComponent
  , sequenceMemberImageAt
  , sequenceMemberNaturality
  ) where

import Atlas (Atlas, atlasAcceptsDatum, mapAtlasData)
import qualified AtlasExtent as Extent
import AtlasSequence.Member
  ( AtlasSequenceMember, atlasSequenceMember, withAtlasSequenceMember
  , memberAt, memberList, memberPageContains, withMemberTrace )
import AtlasSequence.Page
  ( AtlasSequencePageCell (..), sequencePageContains, sequenceCellMember
  , sequencePagePosition, atlasSequencePageChain )
import AtlasSequence.Data
  ( AtlasSequenceDatum (..), atlasSequenceDatumMember, retagSequenceDatum
  , sequenceDatumDominion, sequenceDatumRank, sequenceDatumLookup )
import DomanialInsertion.Core (DomanialInsertion (..))
import Dominion (Dominion, dominion, dominionCoherence, rank, unrank)
import Chain (chainIndex, chainObjectAt)
import DatraOrdinal (Ordinal)
import Data.List.NonEmpty (NonEmpty)
import Numeric.Natural (Natural)
-- Resolve the polymorphic success predicate in AtlasExtent's lookup contracts.
import PageElements (traceLookupPresent)
import PageElements.Structure (PageElement (..), PageElementArrow, arrowSource, arrowTarget)

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

-- | Preserve the result of the selected owner, including a failed lookup.
{-@ reflect withMemberAt @-}
{-@ ple withMemberAt @-}
{-@ withMemberAt :: forall <p :: result -> Bool>. members:[AtlasSequenceMember] -> index:Natural
      -> (forall a s d o f. {owner:Atlas a s d o f |
            memberAt members index == Just (atlasSequenceMember owner) && index < len members}
            -> result<p>)
      -> {found:Maybe (result<p>) | (found == Nothing <=> memberAt members index == Nothing)
           && (found /= Nothing <=> index < len members)} @-}
-- ALIGN: SEQUENCE-MEMBER-LOOKUP-HIT.
-- ALIGN: SEQUENCE-MEMBER-LOOKUP-MISS.
-- ALIGN: SEQUENCE-MEMBER-LOOKUP-OWNER.
withMemberAt
  :: [AtlasSequenceMember]
  -> Natural
  -> (forall atlasScope paginationScope cellData origin final.
       Atlas atlasScope paginationScope cellData origin final
       -> result)
  -> Maybe result
withMemberAt members index useAtlas =
  case memberAt members index of
    Nothing -> Nothing
    Just member -> Just (withAtlasSequenceMember member useAtlas)

-- | Expose both coordinates before passing the trace to a polymorphic consumer.
{-@ ple selectedMember @-}
{-@ selectedMember :: members:[AtlasSequenceMember] -> page:Natural -> i:Natural
      -> trace:{[Ordinal] | sequencePageContains members page (AtlasSequencePageCell i trace)}
      -> {m:AtlasSequenceMember | memberAt members i == Just m && i < len members
            && memberPageContains m page trace} @-}
selectedMember :: [AtlasSequenceMember] -> Natural -> Natural -> [Ordinal] -> AtlasSequenceMember
selectedMember members page index trace = sequenceCellMember members page (AtlasSequencePageCell index trace)

-- | Consume the selected member's exact native trace from the sequence chain.
-- ALIGN: SEQUENCE-MEMBER-INDEX-BOUND.
-- ALIGN: SEQUENCE-NATIVE-CELL-RESOLUTION.
-- ALIGN: SEQUENCE-NATIVE-CELL-RESOLUTION-INTERPRETATION.
{-@ withSequenceNativeCell :: members:[AtlasSequenceMember] -> page:Natural
      -> cell:{AtlasSequencePageCell | sequencePageContains members page cell}
      -> (forall a s d o f object.
           index:{Natural | index < len members}
           -> owner:Atlas a s d o f
           -> source:{PageElement s object | memberAt members index == Just (atlasSequenceMember owner)
                && Extent.cellHasOrigin owner source
                && Extent.cellTraceValid owner source && pageElementPage source == page
                && cell == AtlasSequencePageCell index (pageElementTrace source)} -> result)
      -> {resolved:Maybe result | traceLookupPresent resolved} / [len members] @-}
withSequenceNativeCell :: [AtlasSequenceMember] -> Natural -> AtlasSequencePageCell
  -> (forall a s d o f object. Natural -> Atlas a s d o f -> PageElement s object -> result)
  -> Maybe result
withSequenceNativeCell members page (AtlasSequencePageCell index positions) useCell =
  let member = selectedMember members page index positions
  in withMemberTrace member page positions (\owner source -> useCell index owner source)

-- | A successful lookup retains the chosen owner alongside its dependent
-- occurrence. Only the fresh sequence origin has no member cell.
data SequenceSource where
  SequenceOrigin :: SequenceSource
  SequenceComponent :: Natural -> Atlas a s d o f -> PageElement s x -> SequenceSource

-- The origin has no component. Only read its index on the component branch.
{-@ reflect sequenceSourceIndex @-}
sequenceSourceIndex :: SequenceSource -> Natural
sequenceSourceIndex SequenceOrigin = 0
sequenceSourceIndex (SequenceComponent index _ _) = index

{-@ reflect sequenceSourceOwner @-}
sequenceSourceOwner :: SequenceSource -> Maybe AtlasSequenceMember
sequenceSourceOwner SequenceOrigin = Nothing
sequenceSourceOwner (SequenceComponent _ owner _) = Just (atlasSequenceMember owner)

{-@ reflect sequenceResolvedAt @-}
sequenceResolvedAt :: [AtlasSequenceMember] -> PageElement ms object -> SequenceSource -> Bool
sequenceResolvedAt _ occurrence SequenceOrigin = pageElementPage occurrence == 0
sequenceResolvedAt members occurrence (SequenceComponent index owner source)
  | sequencePageContains members page cell =
      Extent.cellHasOrigin owner source && Extent.cellTraceValid owner source
        && page + 1 == pageElementPage occurrence
        && sequencePagePosition members page cell == pageElementPosition occurrence
  | otherwise = False
  where
    page = pageElementPage source
    cell = AtlasSequencePageCell index (pageElementTrace source)

{-@ predicate SequenceResolved MS OCC X =
       (sequenceResolvedAt MS OCC X && (X /= SequenceOrigin => (sequenceSourceIndex X < len MS
         && memberAt MS (sequenceSourceIndex X) == sequenceSourceOwner X))) @-}

-- | Close over the actual lookup before hiding the selected carrier.
{-@ ple componentSource @-}
{-@ componentSource :: members:[AtlasSequenceMember] -> occurrence:PageElement ms object
      -> i:{Natural | i < len members} -> owner:Atlas a s d o f
      -> source:{PageElement s x | memberAt members i == Just (atlasSequenceMember owner)
            && Extent.cellHasOrigin owner source && Extent.cellTraceValid owner source
            && pageElementPage source + 1 == pageElementPage occurrence
            && sequencePageContains members (pageElementPage source) (AtlasSequencePageCell i (pageElementTrace source))
            && sequencePagePosition members (pageElementPage source) (AtlasSequencePageCell i (pageElementTrace source))
                 == pageElementPosition occurrence}
      -> {r:SequenceSource | SequenceResolved members occurrence r && r /= SequenceOrigin
            && r == SequenceComponent i owner source} @-}
componentSource :: [AtlasSequenceMember] -> PageElement ms object -> Natural -> Atlas a s d o f
  -> PageElement s x -> SequenceSource
componentSource _ _ index owner source = SequenceComponent index owner source

{-@ resolveNative :: members:[AtlasSequenceMember] -> occurrence:PageElement ms object
      -> page:{Natural | page + 1 == pageElementPage occurrence}
      -> cell:{AtlasSequencePageCell | sequencePageContains members page cell
           && sequencePagePosition members page cell == pageElementPosition occurrence}
      -> {result:Maybe ({r:SequenceSource | SequenceResolved members occurrence r && r /= SequenceOrigin})
            | traceLookupPresent result} @-}
resolveNative :: [AtlasSequenceMember] -> PageElement ms object -> Natural -> AtlasSequencePageCell
  -> Maybe SequenceSource
resolveNative members occurrence page cell =
  withSequenceNativeCell members page cell
    (\i owner source -> componentSource members occurrence i owner source)

{-@ opaque-reflect atlasSequencePageChain @-}
{-@ reflect sequencePositionResolvable @-}
-- ALIGN: SEQUENCE-POSITION-RESOLVABLE.
sequencePositionResolvable :: [AtlasSequenceMember] -> PageElement ms object -> Bool
sequencePositionResolvable members occurrence
  | pageElementPage occurrence == 0 = True
  | otherwise = traceLookupPresent
      (chainIndex (atlasSequencePageChain members (pageElementPage occurrence - 1)) (pageElementPosition occurrence))

-- ALIGN: SEQUENCE-COMPONENT-DECODER.
-- ALIGN: SEQUENCE-SOURCE-RESOLUTION.
-- ALIGN: SEQUENCE-SOURCE-RESOLUTION-EQUIV.
-- ALIGN: SEQUENCE-NORMALIZED-RESOLUTION.
{-@ reflect sequenceSourceCell @-}
{-@ ple sequenceSourceCell @-}
{-@ sequenceSourceCell :: members:NonEmpty AtlasSequenceMember -> occurrence:PageElement ms object
      -> {result:Maybe ({resolved:SequenceSource | SequenceResolved (memberList members) occurrence resolved}) |
            traceLookupPresent result == sequencePositionResolvable (memberList members) occurrence
            && (result == Just SequenceOrigin <=> pageElementPage occurrence == 0)} @-}
-- ALIGN: SEQUENCE-SELECTION-EXACT.
-- ALIGN: SEQUENCE-SELECTION-MEMBER.
-- ALIGN: SEQUENCE-SELECTION-OCCURRENCE.
sequenceSourceCell :: NonEmpty AtlasSequenceMember -> PageElement ms object -> Maybe SequenceSource
sequenceSourceCell members occurrence
  | pageElementPage occurrence == 0 = Just SequenceOrigin
  | otherwise =
      let sourcePage = pageElementPage occurrence - 1
          position = pageElementPosition occurrence
      in case chainIndex (atlasSequencePageChain (memberList members) sourcePage) position of
          Nothing -> Nothing
          Just selected ->
            case resolveNative (memberList members) occurrence sourcePage (chainObjectAt selected) of
              Nothing -> Nothing
              Just resolved -> Just resolved

{-@ reflect extentAtRank @-}
extentAtRank :: Natural -> Atlas a s d o f -> Bool
extentAtRank valueRank owner = Extent.extentContainsRank owner valueRank

{-@ reflect sequenceExtentContains @-}
{-@ ple sequenceExtentContains @-}
{-@ sequenceExtentContains :: members:[AtlasSequenceMember] -> index:Natural -> Natural
      -> {accepted:Bool | accepted => index < len members} @-}
-- ALIGN: SEQUENCE-EXTENT-SELECTED.
-- ALIGN: SEQUENCE-EXTENT-MISS.
-- ALIGN: SEQUENCE-ORIGIN-CONTAINS.
sequenceExtentContains :: [AtlasSequenceMember] -> Natural -> Natural -> Bool
sequenceExtentContains members index valueRank =
  case withMemberAt members index (extentAtRank valueRank) of
    Nothing -> False
    Just accepted -> accepted

{-@ reflect sequenceSourceContains @-}
{-@ ple sequenceSourceContains @-}
{-@ sequenceSourceContains :: members:[AtlasSequenceMember] -> occurrence:PageElement ms object
      -> resolved:{SequenceSource | SequenceResolved members occurrence resolved}
      -> datum:AtlasSequenceDatum x
      -> {accepted:Bool | accepted => atlasSequenceDatumMember datum < len members} @-}
-- ALIGN: SEQUENCE-RESOLVED-HIT.
sequenceSourceContains :: [AtlasSequenceMember] -> PageElement ms object -> SequenceSource
  -> AtlasSequenceDatum x -> Bool
sequenceSourceContains members _ SequenceOrigin (AtlasSequenceDatum index valueRank) =
  sequenceExtentContains members index valueRank
sequenceSourceContains _ _ (SequenceComponent sourceIndex owner source) (AtlasSequenceDatum index valueRank) =
  sourceIndex == index && Extent.cellContainsRank owner source valueRank

-- ALIGN: SEQUENCE-CELL-MEMBERSHIP.
-- ALIGN: SEQUENCE-CELL-ROOT-IMAGE.
-- ALIGN: SEQUENCE-RESOLVED-CELL.
-- ALIGN: SEQUENCE-FINITE-MEMBERSHIP.
{-@ reflect sequenceCellContains @-}
{-@ ple sequenceCellContains @-}
{-@ sequenceCellContains :: members:NonEmpty AtlasSequenceMember -> occurrence:PageElement ms object
      -> datum:AtlasSequenceDatum x
      -> {accepted:Bool | accepted => (atlasSequenceDatumMember datum < len (memberList members)
            && sequencePositionResolvable (memberList members) occurrence)} @-}
-- ALIGN: SEQUENCE-RESOLVED-MISS.
-- ALIGN: SEQUENCE-RAW-MEMBERSHIP-STORED.
-- ALIGN: SEQUENCE-RAW-MEMBERSHIP-VALID.
-- ALIGN: SEQUENCE-RAW-MEMBERSHIP-FINITE.
-- ALIGN: SEQUENCE-MEMBERSHIP-BOUND.
sequenceCellContains :: NonEmpty AtlasSequenceMember -> PageElement ms object -> AtlasSequenceDatum x -> Bool
sequenceCellContains members occurrence datum =
  case sequenceSourceCell members occurrence of
    Nothing -> False
    Just resolved -> sequenceSourceContains (memberList members) occurrence resolved datum

-- | The radix is the size of the same list used for selection.
{-@ memberCount :: members:NonEmpty AtlasSequenceMember
      -> {n:Natural | n == len (memberList members) && n > 0} @-}
-- ALIGN: SEQUENCE-MEMBER-COUNT.
memberCount :: NonEmpty AtlasSequenceMember -> Natural
memberCount members = fromIntegral (length (memberList members))

-- | Retain both functions of the actual cell decoder, including misses.
{-@ opaque-reflect rank @-}
{-@ opaque-reflect unrank @-}
{-@ ple sequenceDominionAt @-}
{-@ sequenceDominionAt :: members:NonEmpty AtlasSequenceMember -> occurrence:PageElement ms object
      -> {carrier:Dominion ({datum:AtlasSequenceDatum object | sequenceCellContains members occurrence datum}) |
           rank carrier == sequenceDatumRank (len (memberList members))
           && unrank carrier == sequenceDatumLookup (len (memberList members)) (sequenceCellContains members occurrence)} @-}
-- ALIGN: SEQUENCE-DOMINION-ROUNDTRIP.
-- ALIGN: SEQUENCE-DOMINION-INTERPRETATION.
-- ALIGN: SEQUENCE-DOMINION-RANK.
-- ALIGN: SEQUENCE-INDEXED-DOMINION.
-- ALIGN: SEQUENCE-INDEXED-INTERPRETATION.
-- ALIGN: SEQUENCE-ATLAS-RANK-INTERPRETATION.
-- ALIGN: SEQUENCE-FINITE-DATA-DECODE.
-- ALIGN: SEQUENCE-FINITE-DATA-EQUIVALENCE.
-- ALIGN: SEQUENCE-FINITE-DATA-RANK.
-- ALIGN: SEQUENCE-RAW-DOMINION.
-- ALIGN: SEQUENCE-RAW-DOMINION-FUNCTIONS.
-- ALIGN: SEQUENCE-RAW-DOMINION-STORED.
sequenceDominionAt
  :: NonEmpty AtlasSequenceMember
  -> PageElement mergeScope object
  -> Dominion (AtlasSequenceDatum object)
sequenceDominionAt members occurrence =
  let count = memberCount members
      carrier = sequenceDatumDominion count (sequenceCellContains members occurrence)
  in dominion (sequenceDatumRank count) (unrank carrier) $ \datum ->
       sequenceCellContains members occurrence datum `seq` dominionCoherence carrier datum

-- The same rank insertion supplies both directions.  The inverse remains
-- defined on arbitrary tags, including ranks outside this cell's image.
-- ALIGN: SEQUENCE-MEMBER-RAW-IMAGE.
{-@ reflect sequenceMemberImage @-}
sequenceMemberImage :: Natural -> DomanialInsertion a Natural -> a -> AtlasSequenceDatum y
sequenceMemberImage i ranks datum = AtlasSequenceDatum i (applyInsertion ranks datum)

-- ALIGN: SEQUENCE-MEMBER-RAW-PREIMAGE.
{-@ reflect sequenceMemberPreimage @-}
sequenceMemberPreimage :: Natural -> DomanialInsertion a Natural -> AtlasSequenceDatum y -> Maybe a
sequenceMemberPreimage i ranks (AtlasSequenceDatum tag n)
  | tag == i = preimage ranks n
  | otherwise = Nothing

-- ALIGN: SEQUENCE-MEMBER-RANK-ROUNDTRIP.
{-@ reflect sequenceMemberRoundTrip @-}
{-@ ple sequenceMemberRoundTrip @-}
{-@ sequenceMemberRoundTrip :: i:Natural -> ranks:DomanialInsertion a Natural -> datum:a
      -> {sequenceMemberPreimage i ranks (sequenceMemberImage i ranks datum) == Just datum} @-}
sequenceMemberRoundTrip :: Natural -> DomanialInsertion a Natural -> a -> ()
sequenceMemberRoundTrip _ ranks datum = insertionLeftInverse ranks datum

-- Package the callbacks while their common domain is still abstract.
-- ALIGN: SEQUENCE-MEMBER-RANK-INSERTION.
{-@ reflect sequenceMemberInsertion @-}
{-@ ple sequenceMemberInsertion @-}
{-@ sequenceMemberInsertion :: i:Natural -> ranks:DomanialInsertion a Natural
      -> {mapping:DomanialInsertion a (AtlasSequenceDatum y) |
           applyInsertion mapping == sequenceMemberImage i ranks
           && preimage mapping == sequenceMemberPreimage i ranks} @-}
sequenceMemberInsertion :: Natural -> DomanialInsertion a Natural -> DomanialInsertion a (AtlasSequenceDatum y)
sequenceMemberInsertion i ranks =
  DomanialInsertion (sequenceMemberImage i ranks) (sequenceMemberPreimage i ranks)
    (sequenceMemberRoundTrip i ranks)

-- ALIGN: SEQUENCE-MEMBER-COMPONENT.
-- ALIGN: SEQUENCE-MEMBER-INDEXED-COMPONENT.
-- ALIGN: SEQUENCE-MEMBER-RAW-INSERTION.
-- ALIGN: SEQUENCE-MEMBER-RAW-INDEXED.
{-@ reflect sequenceMemberComponent @-}
{-@ sequenceMemberComponent :: i:Natural -> owner:Atlas a s d o f
      -> source:{PageElement s x | Extent.cellHasOrigin owner source && Extent.cellTraceValid owner source}
      -> {mapping:DomanialInsertion ({datum:d x | atlasAcceptsDatum owner source datum}) (AtlasSequenceDatum y) |
           applyInsertion mapping == sequenceMemberImage i (Extent.atlasCellOriginRankInsertion owner source)
           && preimage mapping == sequenceMemberPreimage i (Extent.atlasCellOriginRankInsertion owner source)} @-}
sequenceMemberComponent :: Natural -> Atlas a s d o f -> PageElement s x
  -> DomanialInsertion (d x) (AtlasSequenceDatum y)
sequenceMemberComponent i owner source =
  sequenceMemberInsertion i (Extent.atlasCellOriginRankInsertion owner source)

-- ALIGN: SEQUENCE-MEMBER-INDEXED-MEMBERSHIP.
-- ALIGN: SEQUENCE-MEMBER-SELECTED-IMAGE.
{-@ ple sequenceMemberImageAt @-}
{-@ sequenceMemberImageAt :: members:NonEmpty AtlasSequenceMember -> occurrence:PageElement ms y
      -> i:Natural -> owner:Atlas a s d o f
      -> source:{PageElement s x | Extent.cellHasOrigin owner source && Extent.cellTraceValid owner source
            && sequenceSourceCell members occurrence == Just (SequenceComponent i owner source)}
      -> datum:{d x | atlasAcceptsDatum owner source datum}
      -> image:{AtlasSequenceDatum y | image == applyInsertion (sequenceMemberComponent i owner source) datum}
      -> {sequenceCellContains members occurrence image
           && image == AtlasSequenceDatum i (applyInsertion (Extent.atlasCellOriginRankInsertion owner source) datum)} @-}
sequenceMemberImageAt :: NonEmpty AtlasSequenceMember -> PageElement ms y -> Natural
  -> Atlas a s d o f -> PageElement s x -> d x -> AtlasSequenceDatum y -> ()
sequenceMemberImageAt _ _ _ owner source datum _ =
  insertionLeftInverse (Extent.atlasCellOriginRankInsertion owner source) datum

-- ALIGN: SEQUENCE-MEMBER-NATURALITY.
-- ALIGN: SEQUENCE-MEMBER-RAW-NATURALITY.
{-@ ple sequenceMemberNaturality @-}
{-@ sequenceMemberNaturality :: i:Natural -> owner:Atlas a s d o f
      -> arrow:{PageElementArrow s x z |
           Extent.cellHasOrigin owner (arrowSource arrow) && Extent.cellTraceValid owner (arrowSource arrow)
           && Extent.cellHasOrigin owner (arrowTarget arrow) && Extent.cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d x | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {retagSequenceDatum (applyInsertion (sequenceMemberComponent i owner (arrowSource arrow)) datum)
           == applyInsertion (sequenceMemberComponent i owner (arrowTarget arrow))
                (applyInsertion (mapAtlasData owner arrow) datum)} @-}
sequenceMemberNaturality :: Natural -> Atlas a s d o f -> PageElementArrow s x z -> d x -> ()
sequenceMemberNaturality _ owner arrow datum = Extent.cellOriginRankMap owner arrow datum
