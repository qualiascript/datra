{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ LIQUID "--higherorder" @-}

-- | Compare member occurrences at the earlier of their two pages.
module AtlasSequence.Order
  ( memberPrefixPositionAt, sequenceMemberPositionAt, sequenceMemberOrder
  , sequenceMemberNormalized, sequencePrimitiveOrder ) where

import Atlas (Atlas, AtlasMappedObject, AtlasObjectMap, atlasPageElements, atlasFolio, atlasNormalizationAgrees)
import qualified AtlasExtent as Extent
import AtlasSequence.Assembly (atlasSequenceFolio, atlasSequencePrefix, atlasSequencePrefixTrace, sequenceDepth)
import AtlasSequence.Data (AtlasSequenceDatum)
import AtlasSequence.Inclusion
  ( sequenceMemberTracePosition, sequenceMemberLookup, sequenceMemberPosition, sequenceMemberPositionOrder )
import AtlasSequence.Member (AtlasSequenceMember, atlasSequenceMember, memberLength, memberList, memberPreviousTrace)
import AtlasSequence.Morphism (AtlasSequenceObjectMap, sequenceMemberObject)
import AtlasSequence.Page (AtlasSequencePageCell (..), previousCellTrace)
import AtlasTransposal.Element (TransposalElementData, withTransposalElementOf)
import AtlasTransposal.Element.Order (transposalOrderAt)
import Data.List.NonEmpty (NonEmpty)
import DatraOrdinal (Ordinal)
import Folio (folioLength)
import Numeric.Natural (Natural)
import PageElements (pageElementTraceValidShape, genuinePageElementTrace, normalizePageElement)
import PageElements.Structure (PageElement (..), trimTraceWithinLength)
import PageElements.TraceChain (genuineTraceHead, traceHead)

#ifdef DATRA_LIQUID
import Atlas (mapPrimitiveElement, normalizeAtlasElement)
import AtlasSequence.Assembly (atlasSequenceLength)
import AtlasSequence.Member (memberAt, memberPageContains)
import AtlasSequence.Page (sequencePageContains)
import AtlasSequence.Transport (sequenceOccurrenceTraceValid)
import AtlasTransposal (atlasTransposalElementLT)
import AtlasTransposal.Element (transposalElementSource, transposalElementValid)
import PageElements.Structure (SomePageElement (..), positionAtPage, tracePosition)
import PageElements.TraceChain (previousTrace)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

{-@ ple traceAtHead @-}
{-@ traceAtHead :: xs:{[Ordinal] | len xs > 0} -> {tracePosition 0 xs == Just (traceHead xs)} @-}
traceAtHead :: [Ordinal] -> ()
traceAtHead [] = ()
traceAtHead (_ : _) = ()

{-@ ple traceAtPrevious @-}
{-@ traceAtPrevious :: xs:{[Ordinal] | len xs > 1} -> n:{Natural | n > 0}
      -> {len (previousTrace xs) == len xs - 1
           && tracePosition n xs == tracePosition (n - 1) (previousTrace xs)} @-}
traceAtPrevious :: [Ordinal] -> Natural -> ()
traceAtPrevious [] _ = ()
traceAtPrevious [_] _ = ()
traceAtPrevious (_ : _ : _) _ = ()

-- ALIGN: SEQUENCE-MEMBER-PREFIX-POSITION-AT.
{-@ ple memberPrefixPositionAt @-}
{-@ memberPrefixPositionAt :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{AtlasSequenceMember | memberAt (memberList members) i == Just owner}
      -> page:Natural -> xs:{[Ordinal] | memberPageContains owner page xs && len xs == page + 1}
      -> offset:{Natural | offset <= page}
      -> {p:Ordinal | tracePosition offset xs == Just p
           && tracePosition offset
                (genuinePageElementTrace (atlasSequencePrefix members (page + 1)) (AtlasSequencePageCell i xs))
              == Just (sequenceMemberPosition (memberList members) i (page - offset) p)} / [offset] @-}
memberPrefixPositionAt :: NonEmpty AtlasSequenceMember -> Natural -> AtlasSequenceMember
  -> Natural -> [Ordinal] -> Natural -> Ordinal
memberPrefixPositionAt members i owner page xs offset =
  let entries = memberList members
      cell = AtlasSequencePageCell i xs
  in sequenceMemberTracePosition entries i page owner xs `seq`
     if offset == 0
       then let prefix = atlasSequencePrefix members (page + 1)
            in traceAtHead xs `seq` genuineTraceHead prefix cell `seq`
               traceAtHead (genuinePageElementTrace prefix cell) `seq` traceHead xs
       else atlasSequencePrefixTrace members page cell `seq`
         previousCellTrace entries page i xs `seq`
         traceAtPrevious xs offset `seq`
         memberPrefixPositionAt members i owner (page - 1)
           (memberPreviousTrace owner (page - 1) xs) (offset - 1)

{-@ predicate OrderedMember MS I A = (memberAt (memberList MS) I == Just (atlasSequenceMember A)) @-}
{-@ predicate OrderedImage MS I X Y =
      (sequenceOccurrenceTraceValid MS Y && pageElementPage Y == pageElementPage X + 1
        && pageElementPosition Y == sequenceMemberPosition (memberList MS) I (pageElementPage X) (pageElementPosition X)) @-}

-- ALIGN: SEQUENCE-MEMBER-COMMON-POSITION.
{-@ ple sequenceMemberPositionAt @-}
{-@ sequenceMemberPositionAt :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | OrderedMember members i owner}
      -> x:{PageElement s u | Extent.cellTraceValid owner x}
      -> y:{PageElement t v | OrderedImage members i x y}
      -> page:{Natural | page <= pageElementPage x}
      -> {p:Ordinal | positionAtPage page x == Just p
           && positionAtPage (page + 1) y == Just (sequenceMemberPosition (memberList members) i page p)} @-}
sequenceMemberPositionAt :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> PageElement s u -> PageElement t v -> Natural -> Ordinal
sequenceMemberPositionAt members i owner x _ page =
  Extent.cellNativeTrace owner x `seq`
  pageElementTraceValidShape (atlasPageElements owner) x `seq`
  sequenceMemberLookup members i owner x `seq`
  memberPrefixPositionAt members i (atlasSequenceMember owner) (pageElementPage x)
    (pageElementTrace x) (pageElementPage x - page)

-- ALIGN: SEQUENCE-MEMBER-ORDER-REFLECTION.
{-@ ple sequenceMemberOrder @-}
{-@ sequenceMemberOrder :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | OrderedMember members i owner}
      -> left:TransposalElementData a s d -> right:TransposalElementData a s d
      -> first:TransposalElementData b t e -> second:TransposalElementData b t e
      -> x:{PageElement s u | Extent.cellTraceValid owner x && SomePageElement x == transposalElementSource left}
      -> y:{PageElement s v | Extent.cellTraceValid owner y && SomePageElement y == transposalElementSource right}
      -> p:{PageElement t w | OrderedImage members i x p && SomePageElement p == transposalElementSource first}
      -> q:{PageElement t z | OrderedImage members i y q && SomePageElement q == transposalElementSource second}
      -> {atlasTransposalElementLT left right == atlasTransposalElementLT first second} @-}
sequenceMemberOrder :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> TransposalElementData a s d -> TransposalElementData a s d
  -> TransposalElementData b t e -> TransposalElementData b t e
  -> PageElement s u -> PageElement s v -> PageElement t w -> PageElement t z -> ()
sequenceMemberOrder members i owner left right first second x y p q =
  let page = min (pageElementPage x) (pageElementPage y)
      a = sequenceMemberPositionAt members i owner x p page
      b = sequenceMemberPositionAt members i owner y q page
      shift = sequenceMemberPosition (memberList members) i page
  in min (pageElementPage p) (pageElementPage q) `seq`
     transposalOrderAt left right x y page a b `seq`
     transposalOrderAt first second p q (page + 1) (shift a) (shift b) `seq`
     sequenceMemberPositionOrder (memberList members) i page a b

{-@ type OrderFinal MS = {cell:AtlasSequencePageCell |
      sequencePageContains (memberList MS) (atlasSequenceLength MS - 2) cell} @-}

{-@ ple memberFits @-}
{-@ memberFits :: entries:[AtlasSequenceMember] -> i:Natural
      -> owner:{AtlasSequenceMember | memberAt entries i == Just owner}
      -> {memberLength owner <= sequenceDepth entries} / [len entries] @-}
memberFits :: [AtlasSequenceMember] -> Natural -> AtlasSequenceMember -> ()
memberFits [] _ _ = ()
memberFits (member : rest) i owner =
  max (memberLength member) (sequenceDepth rest) `seq`
    if i == 0 then () else memberFits rest (i - 1) owner

{-@ ple normalizedBelow @-}
{-@ normalizedBelow :: owner:Atlas a s d o f
      -> value:{PageElement s x | normalizeAtlasElement owner value == value}
      -> {pageElementPage value < folioLength (atlasFolio owner)} @-}
normalizedBelow :: Atlas a s d o f -> PageElement s x -> ()
normalizedBelow owner value = atlasNormalizationAgrees owner value `seq`
  normalizePageElement (atlasPageElements owner) value `seq` ()

{-@ ple normalizedWithin @-}
{-@ normalizedWithin :: owner:Atlas a s d o f
      -> value:{PageElement s x | Extent.cellTraceValid owner value && pageElementPage value < folioLength (atlasFolio owner)}
      -> {normalizeAtlasElement owner value == value} @-}
normalizedWithin :: Atlas a s d o f -> PageElement s x -> ()
normalizedWithin owner value@(PageElement _ _ xs _) =
  atlasNormalizationAgrees owner value `seq`
  pageElementTraceValidShape (atlasPageElements owner) value `seq`
  trimTraceWithinLength (fromIntegral (folioLength (atlasFolio owner))) xs

-- A genuine member occurrence always lands inside the genuine sequence
-- spine. A padded input must be normalized before applying this fact.
-- ALIGN: SEQUENCE-MEMBER-NORMALIZED-IMAGE.
{-@ ple sequenceMemberNormalized @-}
{-@ sequenceMemberNormalized :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | OrderedMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (OrderFinal members) | atlasFolio target == atlasSequenceFolio members}
      -> x:{PageElement s u | normalizeAtlasElement owner x == x}
      -> p:{PageElement t v | Extent.cellTraceValid target p && pageElementPage p == pageElementPage x + 1}
      -> {normalizeAtlasElement target p == p} @-}
sequenceMemberNormalized :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell -> PageElement s u -> PageElement t v -> ()
sequenceMemberNormalized members i owner target x p =
  normalizedBelow owner x `seq`
  memberFits (memberList members) i (atlasSequenceMember owner) `seq`
  atlasSequenceFolio members `seq`
  normalizedWithin target p

{-@ ple orderViaObject @-}
{-@ orderViaObject :: witness:AtlasObjectMap m -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | OrderedMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (OrderFinal members) | atlasFolio target == atlasSequenceFolio members}
      -> lift:(forall cell. x:PageElement s cell -> {p:PageElement t (AtlasMappedObject m cell) |
           Extent.cellTraceValid owner x => (Extent.cellTraceValid target p && OrderedImage members i x p)})
      -> left:TransposalElementData a s d -> right:TransposalElementData a s d
      -> first:{TransposalElementData b t AtlasSequenceDatum | transposalElementSource first ==
           mapPrimitiveElement witness owner target lift (transposalElementSource left)}
      -> second:{TransposalElementData b t AtlasSequenceDatum | transposalElementSource second ==
           mapPrimitiveElement witness owner target lift (transposalElementSource right)}
      -> x:{PageElement s u | Extent.cellTraceValid owner x && normalizeAtlasElement owner x == x
           && SomePageElement x == transposalElementSource left}
      -> y:{PageElement s v | Extent.cellTraceValid owner y && normalizeAtlasElement owner y == y
           && SomePageElement y == transposalElementSource right}
      -> {atlasTransposalElementLT left right == atlasTransposalElementLT first second} @-}
orderViaObject :: AtlasObjectMap m -> NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> (forall cell. PageElement s cell -> PageElement t (AtlasMappedObject m cell))
  -> TransposalElementData a s d -> TransposalElementData a s d
  -> TransposalElementData b t AtlasSequenceDatum -> TransposalElementData b t AtlasSequenceDatum
  -> PageElement s u -> PageElement s v -> ()
orderViaObject _ members i owner target lift left right first second x y =
  let p = lift x
      q = lift y
  in sequenceMemberNormalized members i owner target x p `seq`
     sequenceMemberNormalized members i owner target y q `seq`
     sequenceMemberOrder members i owner left right first second x y p q

-- ALIGN: SEQUENCE-MEMBER-PRIMITIVE-ORDER.
{-@ ple sequencePrimitiveOrder @-}
{-@ sequencePrimitiveOrder :: witness:AtlasObjectMap AtlasSequenceObjectMap
      -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | OrderedMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (OrderFinal members) | atlasFolio target == atlasSequenceFolio members}
      -> left:{TransposalElementData a s d | transposalElementValid owner left}
      -> right:{TransposalElementData a s d | transposalElementValid owner right}
      -> first:{TransposalElementData b t AtlasSequenceDatum | transposalElementSource first ==
           mapPrimitiveElement witness owner target (sequenceMemberObject members i owner target) (transposalElementSource left)}
      -> second:{TransposalElementData b t AtlasSequenceDatum | transposalElementSource second ==
           mapPrimitiveElement witness owner target (sequenceMemberObject members i owner target) (transposalElementSource right)}
      -> {atlasTransposalElementLT left right == atlasTransposalElementLT first second} @-}
sequencePrimitiveOrder :: AtlasObjectMap AtlasSequenceObjectMap -> NonEmpty AtlasSequenceMember -> Natural
  -> Atlas a s d o f -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> TransposalElementData a s d -> TransposalElementData a s d
  -> TransposalElementData b t AtlasSequenceDatum -> TransposalElementData b t AtlasSequenceDatum -> ()
sequencePrimitiveOrder witness members i owner target left right first second =
  withTransposalElementOf owner left $ \x ->
    withTransposalElementOf owner right $
      orderViaObject witness members i owner target (sequenceMemberObject members i owner target)
        left right first second x
