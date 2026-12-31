{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ qualif SequenceAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}

-- | Transport the selected member's origin rank along actual sequence arrows.
module AtlasSequence.Action
  ( atlasSequence, sequenceResolvedPreserved, sequenceCellContainsPreserved, sequenceCellContainsDisjoint
  , sequenceDataMap, sequenceDataMapApply, sequenceDataAction
  , sequenceActionIdentity, sequenceActionComposition, sequenceActionCoherence, sequenceActionDisjoint ) where

import Atlas
  ( Atlas, AtlasPresentation, atlasPresentationForPredicate, withAtlasPresentation
  , AtlasDataAction, atlasPredicateDataAction )
import qualified AtlasExtent as Extent
import AtlasSequence.Assembly (atlasSequenceFolio)
import AtlasSequence.Data (AtlasSequenceDatum (..), sequenceDatumInsertion, sequenceDatumMap)
import AtlasSequence.Member (AtlasSequenceMember)
import AtlasSequence.Page (AtlasSequencePageCell (..))
import AtlasSequence.Resolution
  ( SequenceSource (..), sequenceSourceCell, sequenceCellContains, sequenceDominionAt )
import AtlasSequence.Transport (sequenceOccurrenceResolvable, sequenceArrowNativeTransport)
import Data.List.NonEmpty (NonEmpty)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion)
import Numeric.Natural (Natural)
import qualified Pagination
import PageElements
  ( PageElements, normalizePageElement, normalizePageElementArrow
  , pageElementTraceValidNormalize, pageElementValidArrowPosition )
import PageElements.Structure
  ( PageElement (..), PageElementArrow (..), pageElementArrow
  , identityPageElementArrow, composePageElementArrows )

#ifdef DATRA_LIQUID
import Atlas
  ( atlasFolio, atlasPageElements, atlasDescription, atlasPresentationPagination
  , atlasPresentationAction, atlasMembership, atlasActionDomain, atlasActionMembership
  , atlasActionDataAt, atlasActionMap )
import AtlasSequence.Assembly (atlasSequenceLength)
import AtlasSequence.Data (retagSequenceDatum, sequenceDatumPreimage)
import AtlasSequence.Member (atlasSequenceMember, memberList)
import AtlasSequence.Page (sequencePageContains)
import AtlasSequence.Resolution (sequenceSourceContains)
import AtlasSequence.Transport (sequenceOccurrenceTraceValid)
import DomanialInsertion.Core (preimage)
import Folio (folioLength)
import PageElements (pageElementsFolio, pageElementDomain, pageElementTraceValid)
import PageElements.Structure (traceSuffix)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

-- Both existential packages came from the same entry of memberList. Keep
-- the target's original dependent cell and all of its coordinates when
-- opening the arrow in that member's scope. No such arrow is returned.
{-@ ple memberRankTransport @-}
{-@ memberRankTransport :: owner:Atlas a s d o f
      -> source:{PageElement s x | Extent.cellHasOrigin owner source && Extent.cellTraceValid owner source}
      -> other:{Atlas b t e p g | atlasSequenceMember other == atlasSequenceMember owner}
      -> target:{PageElement t y | Extent.cellHasOrigin other target && Extent.cellTraceValid other target
            && pageElementPage target <= pageElementPage source
            && traceSuffix (pageElementTrace source) (pageElementTrace target)}
      -> n:{Natural | Extent.cellContainsRank owner source n}
      -> {Extent.cellContainsRank other target n} @-}
memberRankTransport :: Atlas a s d o f -> PageElement s x -> Atlas b t e p g -> PageElement t y -> Natural -> ()
memberRankTransport owner source _ (PageElement page position positions cell) n =
  Extent.cellContainsRankPreserved owner (pageElementArrow source (PageElement page position positions cell)) n

-- ALIGN: SEQUENCE-RESOLVED-TRANSPORT.
{-@ ple sequenceResolvedPreserved @-}
{-@ sequenceResolvedPreserved :: members:NonEmpty AtlasSequenceMember
      -> arrow:{PageElementArrow ms x y | sequenceOccurrenceTraceValid members (arrowSource arrow)
           && sequenceOccurrenceTraceValid members (arrowTarget arrow)}
      -> source:{SequenceSource | SequenceResolved (memberList members) (arrowSource arrow) source}
      -> target:{SequenceSource | SequenceResolved (memberList members) (arrowTarget arrow) target}
      -> datum:{AtlasSequenceDatum x | sequenceSourceContains (memberList members) (arrowSource arrow) source datum}
      -> {sequenceSourceContains (memberList members) (arrowTarget arrow) target (retagSequenceDatum datum)} @-}
sequenceResolvedPreserved :: NonEmpty AtlasSequenceMember -> PageElementArrow ms x y
  -> SequenceSource -> SequenceSource -> AtlasSequenceDatum x -> ()
sequenceResolvedPreserved _ _ SequenceOrigin SequenceOrigin (AtlasSequenceDatum _ _) = ()
sequenceResolvedPreserved _ (PageElementArrow _ _) SequenceOrigin (SequenceComponent _ _ _) _ = ()
sequenceResolvedPreserved _ _ (SequenceComponent _ owner source) SequenceOrigin (AtlasSequenceDatum _ n) =
  Extent.cellContainsRankInExtent owner source n
sequenceResolvedPreserved members arrow@(PageElementArrow _ _)
    (SequenceComponent i owner source) (SequenceComponent j other target) (AtlasSequenceDatum _ n) =
  sequenceArrowNativeTransport members arrow
    (AtlasSequencePageCell i (pageElementTrace source)) (AtlasSequencePageCell j (pageElementTrace target)) `seq`
  memberRankTransport owner source other target n

-- ALIGN: SEQUENCE-RAW-MEMBERSHIP-PRESERVED.
{-@ ple sequenceCellContainsPreserved @-}
{-@ sequenceCellContainsPreserved :: members:NonEmpty AtlasSequenceMember
      -> arrow:{PageElementArrow ms x y | sequenceOccurrenceTraceValid members (arrowSource arrow)
           && sequenceOccurrenceTraceValid members (arrowTarget arrow)}
      -> datum:{AtlasSequenceDatum x | sequenceCellContains members (arrowSource arrow) datum}
      -> {sequenceCellContains members (arrowTarget arrow) (retagSequenceDatum datum)} @-}
sequenceCellContainsPreserved :: NonEmpty AtlasSequenceMember -> PageElementArrow ms x y -> AtlasSequenceDatum x -> ()
sequenceCellContainsPreserved members arrow datum =
  case sequenceSourceCell members (arrowSource arrow) of
    Nothing -> ()
    Just source -> sequenceOccurrenceResolvable members (arrowTarget arrow) `seq`
      case sequenceSourceCell members (arrowTarget arrow) of
        Nothing -> ()
        Just target -> sequenceResolvedPreserved members arrow source target datum

-- The forward operation only retags the datum. Its proof can traverse
-- several padded pages and must stay lazy when the insertion is applied.
{-@ opaque-reflect sequenceDataPreserves @-}
{-@ sequenceDataPreserves :: members:NonEmpty AtlasSequenceMember
      -> arrow:{PageElementArrow ms x y | sequenceOccurrenceTraceValid members (arrowSource arrow)
           && sequenceOccurrenceTraceValid members (arrowTarget arrow)}
      -> datum:{AtlasSequenceDatum x | sequenceCellContains members (arrowSource arrow) datum}
      -> {sequenceCellContains members (arrowTarget arrow) (retagSequenceDatum datum)} @-}
sequenceDataPreserves :: NonEmpty AtlasSequenceMember -> PageElementArrow ms x y -> AtlasSequenceDatum x -> ()
sequenceDataPreserves members arrow datum = const () (sequenceCellContainsPreserved members arrow datum)

-- ALIGN: SEQUENCE-DATA-INSERTION.
-- ALIGN: SEQUENCE-DATA-INTERPRETATION.
-- ALIGN: SEQUENCE-RESOLVED-ARROW.
-- ALIGN: SEQUENCE-ATLAS-DATA-INTERPRETATION.
-- ALIGN: SEQUENCE-FINITE-DATA-NATURALITY.
-- ALIGN: SEQUENCE-RAW-DATA-INSERTION.
-- ALIGN: SEQUENCE-RAW-DATA-PREIMAGE.
{-@ opaque-reflect sequenceDataMap @-}
{-@ ple sequenceDataMap @-}
{-@ sequenceDataMap :: members:NonEmpty AtlasSequenceMember
      -> arrow:{PageElementArrow ms x y | sequenceOccurrenceTraceValid members (arrowSource arrow)
           && sequenceOccurrenceTraceValid members (arrowTarget arrow)}
      -> {mapping:DomanialInsertion
           ({datum:AtlasSequenceDatum x | sequenceCellContains members (arrowSource arrow) datum})
           ({datum:AtlasSequenceDatum y | sequenceCellContains members (arrowTarget arrow) datum}) |
           applyInsertion mapping == sequenceDatumMap (sequenceCellContains members (arrowSource arrow))
             (sequenceCellContains members (arrowTarget arrow)) (sequenceDataPreserves members arrow)
           && preimage mapping == sequenceDatumPreimage (sequenceCellContains members (arrowSource arrow))} @-}
sequenceDataMap :: NonEmpty AtlasSequenceMember -> PageElementArrow ms x y
  -> DomanialInsertion (AtlasSequenceDatum x) (AtlasSequenceDatum y)
sequenceDataMap members arrow =
  sequenceDatumInsertion (sequenceCellContains members (arrowSource arrow))
    (sequenceCellContains members (arrowTarget arrow)) (sequenceDataPreserves members arrow)

-- ALIGN: SEQUENCE-RAW-DATA-APPLY.
{-@ ple sequenceDataMapApply @-}
{-@ sequenceDataMapApply :: members:NonEmpty AtlasSequenceMember
      -> arrow:{PageElementArrow ms x y | sequenceOccurrenceTraceValid members (arrowSource arrow)
           && sequenceOccurrenceTraceValid members (arrowTarget arrow)}
      -> datum:{AtlasSequenceDatum x | sequenceCellContains members (arrowSource arrow) datum}
      -> {applyInsertion (sequenceDataMap members arrow) datum == retagSequenceDatum datum} @-}
sequenceDataMapApply :: NonEmpty AtlasSequenceMember -> PageElementArrow ms x y -> AtlasSequenceDatum x -> ()
sequenceDataMapApply members arrow datum =
  sequenceDataMap members arrow `seq`
  sequenceDatumMap (sequenceCellContains members (arrowSource arrow))
    (sequenceCellContains members (arrowTarget arrow)) (sequenceDataPreserves members arrow) datum `seq` ()

-- Two hits at different positions with the same tag must have different
-- member traces. For one owner and page, the trace is fixed by its position.
{-@ ple memberRankDisjoint @-}
{-@ memberRankDisjoint :: owner:Atlas a s d o f
      -> source:{PageElement s x | Extent.cellHasOrigin owner source && Extent.cellTraceValid owner source}
      -> other:{Atlas b t e p g | atlasSequenceMember other == atlasSequenceMember owner}
      -> target:{PageElement t y | Extent.cellHasOrigin other target && Extent.cellTraceValid other target
            && pageElementPage target == pageElementPage source && pageElementTrace target /= pageElementTrace source}
      -> n:{Natural | Extent.cellContainsRank owner source n}
      -> {not (Extent.cellContainsRank other target n)} @-}
memberRankDisjoint :: Atlas a s d o f -> PageElement s x -> Atlas b t e p g -> PageElement t y -> Natural -> ()
memberRankDisjoint owner source _ (PageElement page position positions cell) n =
  Extent.cellContainsRankDisjoint owner source (PageElement page position positions cell) n

-- ALIGN: SEQUENCE-RAW-CELL-DISJOINT.
{-@ ple sequenceCellContainsDisjoint @-}
{-@ sequenceCellContainsDisjoint :: members:NonEmpty AtlasSequenceMember
      -> first:{PageElement ms x | pageElementPage first > 0}
      -> second:{PageElement ms y | pageElementPage second == pageElementPage first
           && pageElementPosition second /= pageElementPosition first}
      -> datum:{AtlasSequenceDatum z | sequenceCellContains members first datum}
      -> {not (sequenceCellContains members second datum)} @-}
sequenceCellContainsDisjoint :: NonEmpty AtlasSequenceMember -> PageElement ms x -> PageElement ms y
  -> AtlasSequenceDatum z -> ()
sequenceCellContainsDisjoint members first second (AtlasSequenceDatum tag n) =
  case sequenceSourceCell members first of
    Just (SequenceComponent _ owner source) ->
      case sequenceSourceCell members second of
        Just (SequenceComponent i other target)
          | tag == i -> memberRankDisjoint owner source other target n
        _ -> ()
    _ -> ()

{-@ type SequenceFinalCell MS = {cell:AtlasSequencePageCell |
      sequencePageContains (memberList MS) (atlasSequenceLength MS - 2) cell} @-}
{-@ type SequenceCategory ms MS = {category:PageElements ms () (SequenceFinalCell MS) |
      pageElementsFolio category == atlasSequenceFolio MS} @-}
{-@ predicate SequenceArrow C F =
      (pageElementTraceValid C (arrowSource F) && pageElementTraceValid C (arrowTarget F)) @-}
{-@ opaque-reflect sequenceDominionAt @-}
-- ALIGN: SEQUENCE-RAW-ACTION.
{-@ opaque-reflect sequenceDataAction @-}
{-@ opaque-reflect atlasMembership @-}
{-@ opaque-reflect atlasActionDomain @-}
{-@ opaque-reflect atlasActionMembership @-}
{-@ opaque-reflect atlasActionDataAt @-}
{-@ opaque-reflect atlasActionMap @-}
{-@ sequenceDataAction :: members:NonEmpty AtlasSequenceMember
      -> category:SequenceCategory ms {members}
      -> {action:AtlasDataAction ms AtlasSequenceDatum |
           atlasActionDomain action == pageElementDomain category
           && atlasActionMembership action == atlasMembership (sequenceCellContains members)
           && atlasActionDataAt action == sequenceDominionAt members
           && atlasActionMap action == sequenceDataMap members} @-}
{-@ ple sequenceDataAction @-}
sequenceDataAction :: NonEmpty AtlasSequenceMember
  -> PageElements ms () AtlasSequencePageCell -> AtlasDataAction ms AtlasSequenceDatum
sequenceDataAction members category =
  atlasPredicateDataAction category (sequenceCellContains members)
    (sequenceDominionAt members) (sequenceDataMap members)

{-@ sequenceActionSameCell :: members:NonEmpty AtlasSequenceMember
      -> category:SequenceCategory ms {members}
      -> arrow:{PageElementArrow ms object object | SequenceArrow category arrow}
      -> datum:{AtlasSequenceDatum object | sequenceCellContains members (normalizePageElement category (arrowSource arrow)) datum}
      -> {applyInsertion (atlasActionMap (sequenceDataAction members category)
           (normalizePageElementArrow category arrow)) datum == datum} @-}
{-@ ple sequenceActionSameCell @-}
sequenceActionSameCell :: NonEmpty AtlasSequenceMember
  -> PageElements ms () AtlasSequencePageCell -> PageElementArrow ms object object -> AtlasSequenceDatum object -> ()
sequenceActionSameCell members category arrow datum@(AtlasSequenceDatum _ _) =
  pageElementTraceValidNormalize category (arrowSource arrow) `seq`
  pageElementTraceValidNormalize category (arrowTarget arrow) `seq`
  sequenceDataAction members category `seq`
  sequenceDataMapApply members (normalizePageElementArrow category arrow) datum

-- ALIGN: SEQUENCE-RAW-ACTION-IDENTITY.
{-@ sequenceActionIdentity :: members:NonEmpty AtlasSequenceMember
      -> category:SequenceCategory ms {members}
      -> occurrence:{PageElement ms object | pageElementTraceValid category occurrence}
      -> datum:{AtlasSequenceDatum object | sequenceCellContains members (normalizePageElement category occurrence) datum}
      -> {applyInsertion (atlasActionMap (sequenceDataAction members category)
           (normalizePageElementArrow category (identityPageElementArrow occurrence))) datum == datum} @-}
{-@ ple sequenceActionIdentity @-}
sequenceActionIdentity :: NonEmpty AtlasSequenceMember
  -> PageElements ms () AtlasSequencePageCell -> PageElement ms object -> AtlasSequenceDatum object -> ()
sequenceActionIdentity members category occurrence =
  sequenceActionSameCell members category (identityPageElementArrow occurrence)

-- ALIGN: SEQUENCE-RAW-ACTION-COMPOSITION.
{-@ sequenceActionComposition :: members:NonEmpty AtlasSequenceMember
      -> category:SequenceCategory ms {members}
      -> second:{PageElementArrow ms middle target | SequenceArrow category second}
      -> first:{PageElementArrow ms source middle | SequenceArrow category first}
      -> alignment:{() | arrowTarget first == arrowSource second}
      -> datum:{AtlasSequenceDatum source | sequenceCellContains members (normalizePageElement category (arrowSource first)) datum}
      -> {applyInsertion (atlasActionMap (sequenceDataAction members category)
             (normalizePageElementArrow category (composePageElementArrows second first))) datum
           == applyInsertion (atlasActionMap (sequenceDataAction members category) (normalizePageElementArrow category second))
                (applyInsertion (atlasActionMap (sequenceDataAction members category) (normalizePageElementArrow category first)) datum)} @-}
{-@ ple sequenceActionComposition @-}
sequenceActionComposition :: NonEmpty AtlasSequenceMember
  -> PageElements ms () AtlasSequencePageCell -> PageElementArrow ms middle target
  -> PageElementArrow ms source middle -> () -> AtlasSequenceDatum source -> ()
sequenceActionComposition members category second first _ datum@(AtlasSequenceDatum _ _) =
  pageElementTraceValidNormalize category (arrowSource first) `seq`
  pageElementTraceValidNormalize category (arrowTarget first) `seq`
  pageElementTraceValidNormalize category (arrowTarget second) `seq`
  sequenceDataAction members category `seq`
  let normalizedFirst = normalizePageElementArrow category first
      normalizedSecond = normalizePageElementArrow category second
      mapped = applyInsertion (sequenceDataMap members normalizedFirst) datum
  in sequenceDataMapApply members normalizedFirst datum `seq`
     sequenceDataMapApply members normalizedSecond mapped `seq`
     sequenceDataMapApply members (normalizePageElementArrow category (composePageElementArrows second first)) datum

-- ALIGN: SEQUENCE-RAW-ACTION-COHERENCE.
{-@ sequenceActionCoherence :: members:NonEmpty AtlasSequenceMember
      -> category:SequenceCategory ms {members}
      -> occurrence:{PageElement ms object | pageElementTraceValid category occurrence}
      -> arrow:{PageElementArrow ms object object | SequenceArrow category arrow}
      -> conditions:{() | arrowSource arrow == occurrence && arrowTarget arrow == normalizePageElement category occurrence}
      -> datum:{AtlasSequenceDatum object | sequenceCellContains members (normalizePageElement category occurrence) datum}
      -> {applyInsertion (atlasActionMap (sequenceDataAction members category)
           (normalizePageElementArrow category arrow)) datum == datum} @-}
{-@ ple sequenceActionCoherence @-}
sequenceActionCoherence :: NonEmpty AtlasSequenceMember
  -> PageElements ms () AtlasSequencePageCell -> PageElement ms object
  -> PageElementArrow ms object object -> () -> AtlasSequenceDatum object -> ()
sequenceActionCoherence members category _ arrow _ = sequenceActionSameCell members category arrow

-- ALIGN: SEQUENCE-RAW-ACTION-DISJOINT.
{-@ sequenceActionDisjoint :: members:NonEmpty AtlasSequenceMember
      -> category:SequenceCategory ms {members}
      -> first:{PageElement ms a | pageElementTraceValid category first}
      -> second:{PageElement ms b | pageElementTraceValid category second}
      -> firstArrow:{PageElementArrow ms a c | SequenceArrow category firstArrow}
      -> secondArrow:{PageElementArrow ms b c | SequenceArrow category secondArrow}
      -> conditions:{() | pageElementPage second == pageElementPage first
           && pageElementPosition second /= pageElementPosition first
           && pageElementPage first <= folioLength (pageElementsFolio category) - 1
           && arrowSource firstArrow == first && arrowSource secondArrow == second
           && pageElementPage (arrowTarget firstArrow) == 0
           && arrowTarget secondArrow == arrowTarget firstArrow}
      -> firstDatum:{AtlasSequenceDatum a | sequenceCellContains members (normalizePageElement category first) firstDatum}
      -> secondDatum:{AtlasSequenceDatum b | sequenceCellContains members (normalizePageElement category second) secondDatum}
      -> {applyInsertion (atlasActionMap (sequenceDataAction members category)
             (normalizePageElementArrow category firstArrow)) firstDatum
           /= applyInsertion (atlasActionMap (sequenceDataAction members category)
             (normalizePageElementArrow category secondArrow)) secondDatum} @-}
{-@ ple sequenceActionDisjoint @-}
sequenceActionDisjoint :: NonEmpty AtlasSequenceMember
  -> PageElements ms () AtlasSequencePageCell -> PageElement ms a -> PageElement ms b
  -> PageElementArrow ms a c -> PageElementArrow ms b c -> ()
  -> AtlasSequenceDatum a -> AtlasSequenceDatum b -> ()
sequenceActionDisjoint members category first second firstArrow secondArrow _ firstDatum@(AtlasSequenceDatum _ _) secondDatum@(AtlasSequenceDatum _ _)
  | pageElementPage first == 0 =
      pageElementValidArrowPosition category firstArrow `seq`
      pageElementValidArrowPosition category secondArrow `seq`
      pageElementValidArrowPosition category (identityPageElementArrow first) `seq`
      pageElementValidArrowPosition category (identityPageElementArrow second)
  | otherwise =
      pageElementTraceValidNormalize category first `seq`
      pageElementTraceValidNormalize category second `seq`
      pageElementTraceValidNormalize category (arrowTarget firstArrow) `seq`
      sequenceDataAction members category `seq`
      sequenceDataMapApply members (normalizePageElementArrow category firstArrow) firstDatum `seq`
      sequenceDataMapApply members (normalizePageElementArrow category secondArrow) secondDatum `seq`
      sequenceCellContainsDisjoint members (normalizePageElement category first)
        (normalizePageElement category second) firstDatum

-- | The folio, predicate, data assignment and laws all use one pagination.
-- ALIGN: SEQUENCE-RAW-PRESENTATION.
{-@ opaque-reflect atlasPresentationAction @-}
{-@ opaque-reflect atlasPresentationPagination @-}
{-@ sequencePresentation :: members:NonEmpty AtlasSequenceMember
      -> pages:{Pagination.Pagination ms () (SequenceFinalCell members) |
           pageElementsFolio (Pagination.paginationPageElements pages) == atlasSequenceFolio members}
      -> {result:AtlasPresentation ms AtlasSequenceDatum () (SequenceFinalCell members) |
           atlasPresentationPagination result == pages
           && atlasPresentationAction result == sequenceDataAction members (Pagination.paginationPageElements pages)
           && atlasActionMembership (atlasPresentationAction result) == atlasMembership (sequenceCellContains members)
           && atlasActionDataAt (atlasPresentationAction result) == sequenceDominionAt members
           && atlasActionMap (atlasPresentationAction result) == sequenceDataMap members} @-}
sequencePresentation :: NonEmpty AtlasSequenceMember
  -> Pagination.Pagination ms () AtlasSequencePageCell -> AtlasPresentation ms AtlasSequenceDatum () AtlasSequencePageCell
sequencePresentation members pages =
  let category = Pagination.paginationPageElements pages
  in atlasPresentationForPredicate pages (sequenceCellContains members)
       (sequenceDataAction members category)
       (sequenceActionIdentity members category)
       (sequenceActionComposition members category)
       (sequenceActionCoherence members category)
       (sequenceActionDisjoint members category)

-- | Build all pages and their data action from the same nonempty member list.
-- ALIGN: SEQUENCE-DATA-IDENTITY.
-- ALIGN: SEQUENCE-DATA-COMPOSITION.
-- ALIGN: SEQUENCE-ATLAS-IDENTITY.
-- ALIGN: SEQUENCE-ATLAS-COMPOSITION.
-- ALIGN: SEQUENCE-ATLAS-COHERENCE.
-- ALIGN: SEQUENCE-ATLAS-DISJOINT.
-- ALIGN: SEQUENCE-ATLAS-CONSTRUCTION.
-- ALIGN: SEQUENCE-RAW-ATLAS-CONSTRUCTION.
-- ALIGN: SEQUENCE-ALLOCATED-ACTION.
-- ALIGN: SEQUENCE-RAW-ATLAS-INTERPRETATION.
-- ALIGN: SEQUENCE-FINITE-ELEMENTS-EQUIVALENCE.
-- ALIGN: SEQUENCE-ATLAS-ISOMORPHISM.
{-@ ple atlasSequence @-}
{-@ atlasSequence :: members:NonEmpty AtlasSequenceMember
      -> (forall sequenceAtlasScope sequenceScope.
           resultAtlas:{Atlas sequenceAtlasScope sequenceScope AtlasSequenceDatum () (SequenceFinalCell members) |
             atlasFolio resultAtlas == atlasSequenceFolio members
             && atlasPresentationAction (atlasDescription resultAtlas) == sequenceDataAction members (atlasPageElements resultAtlas)
             && atlasActionMembership (atlasPresentationAction (atlasDescription resultAtlas)) == atlasMembership (sequenceCellContains members)
             && atlasActionDataAt (atlasPresentationAction (atlasDescription resultAtlas)) == sequenceDominionAt members
             && atlasActionMap (atlasPresentationAction (atlasDescription resultAtlas)) == sequenceDataMap members}
           -> result)
      -> result @-}
atlasSequence
  :: forall result. NonEmpty AtlasSequenceMember
  -> (forall sequenceAtlasScope sequenceScope.
       Atlas
         sequenceAtlasScope
         sequenceScope
         AtlasSequenceDatum
         ()
         AtlasSequencePageCell
       -> result)
  -> result
atlasSequence members useSequence =
  let pages = atlasSequenceFolio members
      {-@ build :: forall sequenceScope. value:{Pagination.Pagination sequenceScope () (SequenceFinalCell members) |
            pageElementsFolio (Pagination.paginationPageElements value) == atlasSequenceFolio members} -> result @-}
      build :: forall sequenceScope. Pagination.Pagination sequenceScope () AtlasSequencePageCell -> result
      build sequencePagination =
        withAtlasPresentation (sequencePresentation members sequencePagination) useSequence
  in Pagination.pagination pages build

