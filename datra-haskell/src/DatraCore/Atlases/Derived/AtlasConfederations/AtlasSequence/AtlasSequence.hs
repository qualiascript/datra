{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ LIQUID "--higherorder" @-}

-- | A flattened, ordered merge of a nonempty sequence of Atlases.
module AtlasSequence
  ( AtlasSequenceMember
  , atlasSequenceMember
  , withAtlasSequenceMember
  , AtlasSequenceDatum
  , AtlasSequencePageCell
  , atlasSequenceDatumMember
  , atlasSequenceDatumRank
  , atlasSequenceLength
  , atlasSequence
  , atlasSequenceMemberOrderedTransposal
  , withSequencePageElementAt
  ) where

import Atlas
  ( Atlas, AtlasMappedObject, AtlasObject, AtlasObjectMap, atlasObjectMap, atlasFolio
  , atlasPageElements, atlasWitness )
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import qualified AtlasExtent as Extent
import AtlasSequence.Action (atlasSequence)
import AtlasSequence.Assembly (atlasSequenceLength)
import AtlasSequence.Data (AtlasSequenceDatum, atlasSequenceDatumMember, atlasSequenceDatumRank)
import AtlasSequence.Inclusion
  ( sequenceMemberPosition, sequenceMemberPositionPreimage, sequenceMemberPositionRoundtrip )
import AtlasSequence.Member (memberList, memberPageOrder)
import AtlasSequence.MemberAction (sequenceMemberAction)
import AtlasSequence.Morphism (AtlasSequenceObjectMap, sequenceMemberObject)
import AtlasSequence.Order (sequenceMemberNormalized, sequencePrimitiveOrder)
import AtlasSequence.Page (AtlasSequencePageCell, sequencePageContains)
import AtlasSequence.Resolution (AtlasSequenceMember, atlasSequenceMember, withAtlasSequenceMember)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Element
  ( TransposalElementData, transposalElementSource, transposalElementsEqual, withTransposalElementOf )
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, ownedTransposalElementAt, ownedTransposalElementRaw
  , ownedTransposalElementValidAt, indexedOwnedTransposal, ownedTransposalLookup )
import Chain (chainPositionBelow)
import Data.List.NonEmpty (NonEmpty)
import DatraOrdinal (Ordinal)
import Numeric.Natural (Natural)
import OrderedAtlasTransposal (OrderedAtlasTransposal)
import OrderedAtlasTransposal.Action
  ( OrderedMorphismAction, orderedMorphismAction, orderedMorphism, orderedMorphismActionFor
  , orderedAtlasTransposalFromAction )
import PageElements (pageElementTraceValidShape)
import PageElements.Ownership (OwnedPageElement, withIndexedPageElement)
import PageElements.Structure
  ( PageElement (..), somePageElementPage, somePageElementPosition )
import PageElements.TraceChain (pageTraceChain, traceHeadMatches)

#ifdef DATRA_LIQUID
import Atlas
  ( atlasOwner, atlasActionMembership, atlasActionMap, atlasMembership, atlasDescription, atlasPresentationAction
  , atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness, mapAtlasMorphismActionObject
  , normalizeAtlasElement, normalizeSomeAtlasElement, mapPrimitiveElement )
import AtlasSequence.Action (sequenceDataMap)
import AtlasSequence.Assembly (atlasSequenceFolio)
import AtlasSequence.Member (memberAt)
import AtlasSequence.Resolution (sequenceCellContains)
import AtlasTransposal
  ( atlasTransposalSourceOwner, atlasTransposalTargetOwner, mapAtlasTransposalObject, atlasTransposalPreimage )
import AtlasTransposal.Element (transposalElementValid)
import AtlasTransposal.Element.Ownership (ownedTransposalElementOwner, ownedTransposalPreimageRaw)
import OrderedAtlasTransposal (orderedAtlasTransposalTransposal)
import OrderedAtlasTransposal.Action (orderedObjectPreimage, orderedObjectPreimageFor)
import PageElements (folioTraceLookup, traceLookupPresent, pageElementIndex, pageElement, pageElementDomain)
import PageElements.Ownership (ownedPageElement, ownedPageElementDomain, pageElementLookupResult)
import PageElements.Structure (SomePageElement (..))
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect pageElementIndex @-}
{-@ opaque-reflect pageElement @-}
{-@ opaque-reflect indexedOwnedTransposal @-}
{-@ opaque-reflect atlasMembership @-}
{-@ opaque-reflect atlasActionMembership @-}
{-@ opaque-reflect atlasActionMap @-}
{-@ opaque-reflect sequenceMemberAction @-}
{-@ opaque-reflect sequenceMemberObject @-}
{-@ opaque-reflect atlasWitness @-}
{-@ opaque-reflect orderedAtlasTransposalFromAction @-}

{-@ type FinalCell MS = {cell:AtlasSequencePageCell |
      sequencePageContains (memberList MS) (atlasSequenceLength MS - 2) cell} @-}
{-@ qualif SequenceAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}
{-@ predicate MemberOf MS I A = (memberAt (memberList MS) I == Just (atlasSequenceMember A)) @-}
{-@ predicate SequenceOf MS A =
      (atlasFolio A == atlasSequenceFolio MS
       && atlasActionMembership (atlasPresentationAction (atlasDescription A)) == atlasMembership (sequenceCellContains MS)
       && atlasActionMap (atlasPresentationAction (atlasDescription A)) == sequenceDataMap MS) @-}

-- | Only a successful native lookup admits a callback. Its hidden object
-- token and the complete cell both come from the target folio.
{-@ ple withSequencePageElementAt @-}
{-@ withSequencePageElementAt :: target:Atlas b t AtlasSequenceDatum () f
      -> page:Natural -> position:{Ordinal | traceLookupPresent (folioTraceLookup (atlasFolio target) page position)}
      -> (forall x. owned:{OwnedPageElement t x |
           ownedPageElementDomain owned == pageElementDomain (atlasPageElements target)
           && pageElementLookupResult (pageElementIndex (atlasPageElements target) page position)
                == Just (SomePageElement (ownedPageElement owned))} -> result)
      -> result @-}
withSequencePageElementAt :: Atlas b t AtlasSequenceDatum () f -> Natural -> Ordinal
  -> (forall x. OwnedPageElement t x -> result) -> result
withSequencePageElementAt target page position useElement =
  case withIndexedPageElement (atlasPageElements target) page position (\_ owned -> useElement owned) of
    Just result -> result
    Nothing -> error "Atlas sequence inclusion produced an invalid cell"

-- | Exclude the common origin, decode the selected member's half-open
-- ordinal interval and normalize the actual occurrence in its owning Atlas.
{-@ reflect sequenceMemberOwnedPreimage @-}
{-@ ple sequenceMemberOwnedPreimage @-}
{-@ sequenceMemberOwnedPreimage :: members:[AtlasSequenceMember] -> i:Natural
      -> owner:Atlas a s d o f -> TransposalElementData b t AtlasSequenceDatum
      -> Maybe ({source:OwnedTransposalElement a s d | ownedTransposalElementOwner source == atlasOwner owner
           && transposalElementValid owner (ownedTransposalElementRaw source)}) @-}
sequenceMemberOwnedPreimage :: [AtlasSequenceMember] -> Natural -> Atlas a s d o f
  -> TransposalElementData b t AtlasSequenceDatum -> Maybe (OwnedTransposalElement a s d)
sequenceMemberOwnedPreimage members i owner target =
  let occurrence = transposalElementSource target
      page = somePageElementPage occurrence
  in if page == 0
    then Nothing
    else let previous = page - 1
             width = memberPageOrder (atlasSequenceMember owner) previous
         in case sequenceMemberPositionPreimage members i previous width (somePageElementPosition occurrence) of
           Nothing -> Nothing
           Just position -> indexedOwnedTransposal owner previous position

-- ALIGN: SEQUENCE-MEMBER-OBJECT-ROUNDTRIP.
-- ALIGN: SEQUENCE-MEMBER-OBJECT-INVERSE-SOUND.
-- ALIGN: SEQUENCE-MEMBER-OBJECT-OPPOSITE-REJECT.
-- ALIGN: SEQUENCE-MEMBER-NORMALIZED-OBJECT-ROUNDTRIP.
{-@ opaque-reflect sequenceMemberObjectPreimage @-}
{-@ ple sequenceMemberObjectPreimage @-}
{-@ sequenceMemberObjectPreimage :: members:[AtlasSequenceMember] -> i:Natural
      -> owner:Atlas a s d o f -> target:TransposalElementData b t AtlasSequenceDatum
      -> {result:Maybe ({source:TransposalElementData a s d | transposalElementValid owner source}) |
           result == ownedTransposalPreimageRaw (sequenceMemberOwnedPreimage members i owner target)} @-}
sequenceMemberObjectPreimage :: [AtlasSequenceMember] -> Natural -> Atlas a s d o f
  -> TransposalElementData b t AtlasSequenceDatum -> Maybe (TransposalElementData a s d)
sequenceMemberObjectPreimage members i owner target =
  case sequenceMemberOwnedPreimage members i owner target of
    Nothing -> Nothing
    Just source -> Just (ownedTransposalElementRaw source)

{-@ predicate MemberCoordinates MS I X Y =
      (somePageElementPage Y == somePageElementPage X + 1
        && somePageElementPosition Y == sequenceMemberPosition MS I
             (somePageElementPage X) (somePageElementPosition X)) @-}

-- Only owning sources admit the full inverse. Scalar validity on its own
-- would allow an unrelated payload at those same coordinates.
-- ALIGN: SEQUENCE-MEMBER-OWNING-INVERSE.
{-@ ple memberInverseAt @-}
{-@ memberInverseAt :: members:[AtlasSequenceMember] -> i:Natural -> owner:Atlas a s d o f
      -> source:{OwnedTransposalElement a s d | ownedTransposalElementOwner source == atlasOwner owner}
      -> image:{TransposalElementData b t AtlasSequenceDatum |
           MemberCoordinates members i (transposalElementSource (ownedTransposalElementRaw source))
             (transposalElementSource image)}
      -> x:{PageElement s v | Extent.cellTraceValid owner x
           && SomePageElement x == transposalElementSource (ownedTransposalElementRaw source)}
      -> {sequenceMemberObjectPreimage members i owner image == Just (ownedTransposalElementRaw source)} @-}
memberInverseAt :: [AtlasSequenceMember] -> Natural -> Atlas a s d o f -> OwnedTransposalElement a s d
  -> TransposalElementData b t AtlasSequenceDatum -> PageElement s v -> ()
memberInverseAt members i owner source image x =
  let page = pageElementPage x
      width = memberPageOrder (atlasSequenceMember owner) page
      position = pageElementPosition x
  in Extent.cellNativeTrace owner x `seq`
     pageElementTraceValidShape (atlasPageElements owner) x `seq`
     traceHeadMatches position (pageElementTrace x) `seq`
     chainPositionBelow (pageTraceChain (atlasFolio owner) page) (pageElementTrace x) `seq`
     sequenceMemberPositionRoundtrip members i page width position `seq`
     ownedTransposalLookup owner source `seq`
     sequenceMemberObjectPreimage members i owner image `seq` ()

-- Both the owning forward map and the inverse use the coordinates of the
-- primitive action, with normalization on each side of its object callback.
{-@ predicate MappedMember MS I X Y A =
      (MemberCoordinates (memberList MS) I X Y
       && normalizeSomeAtlasElement A Y == Y
       && traceLookupPresent (folioTraceLookup (atlasFolio A) (somePageElementPage Y) (somePageElementPosition Y))
       && pageElementLookupResult (pageElementIndex (atlasPageElements A)
            (somePageElementPage Y) (somePageElementPosition Y)) == Just Y) @-}

{-@ ple memberImageAt @-}
{-@ memberImageAt :: witness:AtlasObjectMap m -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | MemberOf members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (FinalCell members) | atlasFolio target == atlasSequenceFolio members}
      -> lift:(forall v. x:PageElement s v -> {p:PageElement t (AtlasMappedObject m v) |
           Extent.cellTraceValid owner x => (Extent.cellTraceValid target p
             && pageElementPage p == pageElementPage x + 1
             && pageElementPosition p == sequenceMemberPosition (memberList members) i
                  (pageElementPage x) (pageElementPosition x)
             && pageElementLookupResult (pageElementIndex (atlasPageElements target)
                  (pageElementPage p) (pageElementPosition p)) == Just (SomePageElement p))})
      -> x:{PageElement s u | Extent.cellTraceValid owner x && normalizeAtlasElement owner x == x}
      -> {MappedMember members i (SomePageElement x)
           (mapPrimitiveElement witness owner target lift (SomePageElement x)) target} @-}
memberImageAt :: AtlasObjectMap m -> NonEmpty AtlasSequenceMember -> Natural
  -> Atlas a s d o f -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> (forall v. PageElement s v -> PageElement t (AtlasMappedObject m v)) -> PageElement s u -> ()
memberImageAt _ members i owner target lift x =
  sequenceMemberNormalized members i owner target x (lift x)

{-@ ple ownImage @-}
{-@ ownImage :: target:Atlas b t AtlasSequenceDatum () f
      -> image:{TransposalElementData b t AtlasSequenceDatum |
           normalizeSomeAtlasElement target (transposalElementSource image) == transposalElementSource image}
      -> selected:{OwnedPageElement t v |
           ownedPageElementDomain selected == pageElementDomain (atlasPageElements target)
           && SomePageElement (ownedPageElement selected) == transposalElementSource image}
      -> {result:OwnedTransposalElement b t AtlasSequenceDatum |
           ownedTransposalElementOwner result == atlasOwner target
           && ownedTransposalElementRaw result == image} @-}
ownImage :: Atlas b t AtlasSequenceDatum () f -> TransposalElementData b t AtlasSequenceDatum
  -> OwnedPageElement t v -> OwnedTransposalElement b t AtlasSequenceDatum
ownImage target image selected =
  let result = ownedTransposalElementAt target selected
  in const result (transposalElementsEqual (ownedTransposalElementRaw result) image)

-- Keep the proof lazy. Computing the mapped object just to check a
-- successful native lookup would index the destination twice.
{-@ ple memberForwardAt @-}
{-@ memberForwardAt :: witness:AtlasObjectMap AtlasSequenceObjectMap
      -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | MemberOf members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (FinalCell members) | atlasFolio target == atlasSequenceFolio members}
      -> x:{PageElement s u | Extent.cellTraceValid owner x && normalizeAtlasElement owner x == x}
      -> image:{TransposalElementData b t AtlasSequenceDatum | transposalElementSource image ==
           mapPrimitiveElement witness owner target (sequenceMemberObject members i owner target) (SomePageElement x)}
      -> {result:OwnedTransposalElement b t AtlasSequenceDatum |
           ownedTransposalElementOwner result == atlasOwner target
           && ownedTransposalElementRaw result == image} @-}
memberForwardAt :: AtlasObjectMap AtlasSequenceObjectMap -> NonEmpty AtlasSequenceMember -> Natural
  -> Atlas a s d o f -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> PageElement s u -> TransposalElementData b t AtlasSequenceDatum -> OwnedTransposalElement b t AtlasSequenceDatum
memberForwardAt witness members i owner target x image =
  let proof = memberImageAt witness members i owner target (sequenceMemberObject members i owner target) x
      page = pageElementPage x
      position = sequenceMemberPosition (memberList members) i page (pageElementPosition x)
  in const (withSequencePageElementAt target (page + 1) position (ownImage target image)) proof

{-@ ple memberBackward @-}
{-@ memberBackward :: members:[AtlasSequenceMember] -> i:Natural -> owner:Atlas a s d o f
      -> target:OwnedTransposalElement b t AtlasSequenceDatum
      -> {result:Maybe ({source:OwnedTransposalElement a s d | ownedTransposalElementOwner source == atlasOwner owner}) |
           ownedTransposalPreimageRaw result == sequenceMemberObjectPreimage members i owner (ownedTransposalElementRaw target)} @-}
memberBackward :: [AtlasSequenceMember] -> Natural -> Atlas a s d o f
  -> OwnedTransposalElement b t AtlasSequenceDatum -> Maybe (OwnedTransposalElement a s d)
memberBackward members i owner target =
  let raw = ownedTransposalElementRaw target
      proof = sequenceMemberObjectPreimage members i owner raw
  in const (sequenceMemberOwnedPreimage members i owner raw) proof

-- Bundle the ordered insertion with the very same primitive morphism that
-- maps data. Only its inverse law needs a source carrying native ownership.
-- ALIGN: SEQUENCE-MEMBER-ORDERED-ACTION.
{-@ opaque-reflect sequenceMemberOrderedAction @-}
{-@ ple sequenceMemberOrderedAction @-}
{-@ sequenceMemberOrderedAction :: witness:AtlasObjectMap AtlasSequenceObjectMap
      -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | MemberOf members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (FinalCell members) | SequenceOf members target}
      -> {packet:OrderedMorphismAction AtlasSequenceObjectMap a b s t d AtlasSequenceDatum o f () (FinalCell members) |
           orderedMorphism packet == sequenceMemberAction witness members i owner target
           && atlasMorphismSource (orderedMorphism packet) == owner
           && atlasMorphismTarget (orderedMorphism packet) == target
           && orderedObjectPreimage packet == sequenceMemberObjectPreimage (memberList members) i owner} @-}
sequenceMemberOrderedAction :: AtlasObjectMap AtlasSequenceObjectMap -> NonEmpty AtlasSequenceMember
  -> Natural -> Atlas a s d o f -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> OrderedMorphismAction AtlasSequenceObjectMap a b s t d AtlasSequenceDatum o f () AtlasSequencePageCell
sequenceMemberOrderedAction witness members i owner target =
  let entries = memberList members
      action = sequenceMemberAction witness members i owner target
  in orderedMorphismAction action (sequenceMemberObjectPreimage entries i owner)
    (\source ->
      let raw = ownedTransposalElementRaw source
          validity = ownedTransposalElementValidAt owner source
      in const (withTransposalElementOf owner raw $ \x ->
           memberForwardAt witness members i owner target x (mapTransposalMorphismElement action raw)) validity)
    (memberBackward entries i owner)
    (\source -> ownedTransposalElementValidAt owner source `seq`
      let raw = ownedTransposalElementRaw source
          image = mapTransposalMorphismElement action raw
      in withTransposalElementOf owner raw $ \x ->
           memberImageAt witness members i owner target (sequenceMemberObject members i owner target) x `seq`
           memberInverseAt entries i owner source image x)
    (\left right -> sequencePrimitiveOrder witness members i owner target left right
      (mapTransposalMorphismElement action left) (mapTransposalMorphismElement action right))

-- Keep the target carrier predicate in scope during both index conversions.
-- Ownership and the operation on each side come from the same packet.
{-@ indexOrderedMember :: accepts:(g -> Bool) -> owner:Atlas a s d o f
      -> target:Atlas b t e h {v:g | accepts v}
      -> packet:{OrderedMorphismAction m a b s t d e o f h {v:g | accepts v} |
           atlasMorphismSource (orderedMorphism packet) == owner
           && atlasMorphismTarget (orderedMorphism packet) == target}
      -> {result:OrderedAtlasTransposal (AtlasObject a s d) (AtlasObject b t e) |
           result == orderedAtlasTransposalFromAction (atlasWitness owner) (atlasWitness target)
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality packet)
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)
                == mapTransposalMorphismElement (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                     (orderedMorphism packet))
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result)
                == orderedObjectPreimageFor atlasObjectEquality atlasObjectEquality packet
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner owner)
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner target)} @-}
indexOrderedMember :: (g -> Bool) -> Atlas a s d o f -> Atlas b t e h g
  -> OrderedMorphismAction m a b s t d e o f h g
  -> OrderedAtlasTransposal (AtlasObject a s d) (AtlasObject b t e)
indexOrderedMember _ owner target packet =
  let native = orderedMorphismActionFor atlasObjectEquality atlasObjectEquality packet
  in atlasMorphismActionFor atlasObjectEquality atlasObjectEquality (orderedMorphism packet) `seq`
     orderedAtlasTransposalFromAction (atlasWitness owner) (atlasWitness target) native

-- | The order-preserving inclusion of one member into a sequence merge.
-- Its extent lands at the cell whose page-1 position is its member index.
-- ALIGN: SEQUENCE-MEMBER-OBJECT-INSERTION.
-- ALIGN: SEQUENCE-MEMBER-ARROW.
-- ALIGN: SEQUENCE-MEMBER-MORPHISM.
-- ALIGN: SEQUENCE-MEMBER-TRANSPOSAL.
-- ALIGN: SEQUENCE-MEMBER-ORDER.
-- ALIGN: SEQUENCE-MEMBER-ORDERED-TRANSPOSAL.
-- ALIGN: SEQUENCE-MEMBER-MORPHISM-RANK.
-- ALIGN: SEQUENCE-MEMBER-MORPHISM-INTERPRETATION.
-- ALIGN: SEQUENCE-MEMBER-ORDERED-INTERPRETATION.
-- ALIGN: SEQUENCE-MEMBER-NATIVE-ORDERED.
{-@ opaque-reflect atlasObjectMap @-}
{-@ ple atlasSequenceMemberOrderedTransposal @-}
{-@ atlasSequenceMemberOrderedTransposal :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | MemberOf members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (FinalCell members) | SequenceOf members target}
      -> {result:OrderedAtlasTransposal (AtlasObject a s d) (AtlasObject b t AtlasSequenceDatum) |
           result == orderedAtlasTransposalFromAction (atlasWitness owner) (atlasWitness target)
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality
                (sequenceMemberOrderedAction atlasObjectMap members i owner target))
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)
                == mapTransposalMorphismElement (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                     (sequenceMemberAction atlasObjectMap members i owner target))
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result)
                == orderedObjectPreimageFor atlasObjectEquality atlasObjectEquality
                     (sequenceMemberOrderedAction atlasObjectMap members i owner target)
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner owner)
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner target)} @-}
atlasSequenceMemberOrderedTransposal :: NonEmpty AtlasSequenceMember -> Natural
  -> Atlas a s d o f -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> OrderedAtlasTransposal (AtlasObject a s d) (AtlasObject b t AtlasSequenceDatum)
atlasSequenceMemberOrderedTransposal members i owner target =
  indexOrderedMember (sequencePageContains (memberList members) (atlasSequenceLength members - 2))
    owner target (sequenceMemberOrderedAction atlasObjectMap members i owner target)
