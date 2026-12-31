{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ LIQUID "--higherorder" @-}
{-@ qualif SequenceAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}

-- | The member insertion on the actual normalized data of a sequence.
module AtlasSequence.MemberAction
  ( sequenceAtlasAccepts, sequenceAtlasMap, sequenceMemberAccepted, sequenceMemberSquare
  , sequenceMemberAt, sequenceMemberApply, componentFor, sequenceMemberAction ) where

import Atlas
  ( Atlas, AtlasMappedObject, AtlasObjectMap, AtlasMorphismAction, atlasMorphismAction
  , atlasAcceptsDatum, atlasDescriptionMembership, atlasDescriptionMap, atlasMembership
  , normalizeAtlasElementTraceValid, mapAtlasData
  , atlasNormalizationArrow, normalizeAtlasArrow, normalizeAtlasArrowTraceValid
  , normalizeAtlasElement, atlasAcceptsDatumNormalized, mapAtlasDataNormalized )
import qualified AtlasExtent as Extent
import AtlasSequence.Action (sequenceCellContainsPreserved, sequenceDataMapApply)
import AtlasSequence.Data (AtlasSequenceDatum (..))
import AtlasSequence.Inclusion (sequenceMemberIncludedImage)
import AtlasSequence.Member (AtlasSequenceMember)
import AtlasSequence.Morphism (AtlasSequenceObjectMap, sequenceMemberArrow, sequenceMemberObject)
import AtlasSequence.Page (AtlasSequencePageCell)
import AtlasSequence.Resolution (sequenceCellContains, sequenceMemberNaturality, sequenceMemberComponent)
import Data.List.NonEmpty (NonEmpty)
import DomanialInsertion.Core (DomanialInsertion (..), insertionOn)
import Numeric.Natural (Natural)
import PageElements.Structure
  ( PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget, pageElementArrow )

#ifdef DATRA_LIQUID
import Atlas (atlasFolio, atlasDescription, atlasActionMembership, atlasActionMap
  , atlasPresentationAction, atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent, mapPrimitiveElement )
import AtlasSequence.Action (sequenceDataMap)
import AtlasSequence.Assembly (atlasSequenceFolio, atlasSequenceLength)
import AtlasSequence.Data (retagSequenceDatum)
import AtlasSequence.Inclusion (sequenceMemberPosition)
import AtlasSequence.Member (memberList, memberAt, atlasSequenceMember)
import AtlasSequence.Page (sequencePageContains)
import AtlasSequence.Transport (sequenceOccurrenceTraceValid)
import PageElements.Structure (pageElementPage, pageElementPosition, somePageElementPrecedes, somePageElementTransported)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect atlasMembership @-}
{-@ opaque-reflect atlasActionMembership @-}
{-@ opaque-reflect atlasActionMap @-}
{-@ type ActionFinalCell MS = {cell:AtlasSequencePageCell |
      sequencePageContains (memberList MS) (atlasSequenceLength MS - 2) cell} @-}
{-@ predicate SequenceOwner MS A =
      (atlasFolio A == atlasSequenceFolio MS
       && atlasActionMembership (atlasPresentationAction (atlasDescription A)) == atlasMembership (sequenceCellContains MS)
       && atlasActionMap (atlasPresentationAction (atlasDescription A)) == sequenceDataMap MS) @-}
{-@ predicate ActionMember MS I A = (memberAt (memberList MS) I == Just (atlasSequenceMember A)) @-}
{-@ predicate ActionImage MS I X Y =
      (sequenceOccurrenceTraceValid MS Y && pageElementPage Y == pageElementPage X + 1
        && pageElementPosition Y == sequenceMemberPosition (memberList MS) I (pageElementPage X) (pageElementPosition X)) @-}

-- ALIGN: SEQUENCE-OWNER-ACCEPTS.
{-@ ple sequenceAtlasAccepts @-}
{-@ sequenceAtlasAccepts :: members:NonEmpty AtlasSequenceMember
      -> target:{Atlas b t AtlasSequenceDatum o f | atlasActionMembership (atlasPresentationAction (atlasDescription target))
           == atlasMembership (sequenceCellContains members)}
      -> value:PageElement t y -> datum:AtlasSequenceDatum y
      -> {atlasAcceptsDatum target value datum == sequenceCellContains members (normalizeAtlasElement target value) datum} @-}
sequenceAtlasAccepts :: NonEmpty AtlasSequenceMember -> Atlas b t AtlasSequenceDatum o f
  -> PageElement t y -> AtlasSequenceDatum y -> ()
sequenceAtlasAccepts members target value datum =
  atlasDescriptionMembership target value datum `seq`
  atlasMembership (sequenceCellContains members) `seq`
  sequenceCellContains members (normalizeAtlasElement target value) datum `seq` ()

-- ALIGN: SEQUENCE-OWNER-MAP.
{-@ ple sequenceAtlasMap @-}
{-@ sequenceAtlasMap :: members:NonEmpty AtlasSequenceMember
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> arrow:{PageElementArrow t x y | Extent.cellTraceValid target (arrowSource arrow)
           && Extent.cellTraceValid target (arrowTarget arrow)}
      -> datum:{AtlasSequenceDatum x | atlasAcceptsDatum target (arrowSource arrow) datum}
      -> {applyInsertion (mapAtlasData target arrow) datum == retagSequenceDatum datum} @-}
sequenceAtlasMap :: NonEmpty AtlasSequenceMember -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> PageElementArrow t x y -> AtlasSequenceDatum x -> ()
sequenceAtlasMap members target arrow datum =
  sequenceAtlasAccepts members target (arrowSource arrow) datum `seq`
  normalizeAtlasArrowTraceValid target arrow `seq`
  atlasDescriptionMap target arrow `seq`
  sequenceDataMapApply members (normalizeAtlasArrow target arrow) datum

-- A short member can already be padded on a genuine page of the
-- sequence. Transport its image along the target's own normalization.
-- ALIGN: SEQUENCE-MEMBER-ACCEPTED-IMAGE.
{-@ ple sequenceMemberAccepted @-}
{-@ sequenceMemberAccepted :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | ActionMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> value:{PageElement t y | ActionImage members i source value}
      -> datum:{d x | atlasAcceptsDatum owner source datum}
      -> image:{AtlasSequenceDatum y | image == applyInsertion (sequenceMemberComponent i owner source) datum}
      -> {atlasAcceptsDatum target value image} @-}
sequenceMemberAccepted :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> PageElement s x -> PageElement t y -> d x -> AtlasSequenceDatum y -> ()
sequenceMemberAccepted members i owner target source value datum image@(AtlasSequenceDatum _ _) =
  Extent.cellTraceHasOrigin owner source `seq`
  sequenceMemberIncludedImage members i owner source value datum image `seq`
  sequenceCellContainsPreserved members (atlasNormalizationArrow target value) image `seq`
  sequenceAtlasAccepts members target value image

-- ALIGN: SEQUENCE-MEMBER-NORMALIZED-SQUARE.
{-@ ple sequenceMemberSquare @-}
{-@ sequenceMemberSquare :: members:NonEmpty AtlasSequenceMember -> i:Natural -> owner:Atlas a s d o f
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> arrow:{PageElementArrow s x z | Extent.cellTraceValid owner (arrowSource arrow)
           && Extent.cellTraceValid owner (arrowTarget arrow)}
      -> lifted:{PageElementArrow t y w | Extent.cellTraceValid target (arrowSource lifted)
           && Extent.cellTraceValid target (arrowTarget lifted)}
      -> datum:{d x | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> image:{AtlasSequenceDatum y | atlasAcceptsDatum target (arrowSource lifted) image
           && image == applyInsertion (sequenceMemberComponent i owner (normalizeAtlasElement owner (arrowSource arrow))) datum}
      -> {applyInsertion (sequenceMemberComponent i owner (normalizeAtlasElement owner (arrowTarget arrow)))
               (applyInsertion (mapAtlasData owner arrow) datum)
           == applyInsertion (mapAtlasData target lifted) image} @-}
sequenceMemberSquare :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> PageElementArrow s x z -> PageElementArrow t y w -> d x -> AtlasSequenceDatum y -> ()
sequenceMemberSquare members i owner target arrow lifted datum image =
  let normal = normalizeAtlasArrow owner arrow
  in normalizeAtlasArrowTraceValid owner arrow `seq`
     Extent.cellTraceHasOrigin owner (arrowSource normal) `seq`
     Extent.cellTraceHasOrigin owner (arrowTarget normal) `seq`
     atlasAcceptsDatumNormalized owner (arrowSource arrow) datum `seq`
     mapAtlasDataNormalized owner arrow `seq`
     sequenceMemberNaturality i owner normal datum `seq`
     sequenceAtlasMap members target lifted image

-- Keep the membership and lookup proofs lazy. The forward callback
-- computes the original tagged rank once and shares the same inverse.
{-@ withOrigin :: owner:Atlas a s d o f
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> {Extent.cellHasOrigin owner source} @-}
withOrigin :: Atlas a s d o f -> PageElement s x -> ()
withOrigin owner source = const () (Extent.cellTraceHasOrigin owner source)

{-@ opaque-reflect memberForward @-}
{-@ memberForward :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | ActionMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> value:{PageElement t y | ActionImage members i source value}
      -> datum:{d x | atlasAcceptsDatum owner source datum}
      -> {image:AtlasSequenceDatum y | atlasAcceptsDatum target value image
           && image == applyInsertion (sequenceMemberComponent i owner source) datum} @-}
memberForward :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> PageElement s x -> PageElement t y -> d x -> AtlasSequenceDatum y
memberForward members i owner target source value datum =
  withOrigin owner source `seq`
    let image = applyInsertion (sequenceMemberComponent i owner source) datum
    in const image (sequenceMemberAccepted members i owner target source value datum image)

-- ALIGN: SEQUENCE-MEMBER-OWNER-INSERTION.
{-@ opaque-reflect sequenceMemberAt @-}
{-@ ple sequenceMemberAt @-}
{-@ sequenceMemberAt :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | ActionMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> value:{PageElement t y | ActionImage members i source value}
      -> {mapping:DomanialInsertion ({datum:d x | atlasAcceptsDatum owner source datum})
              ({image:AtlasSequenceDatum y | atlasAcceptsDatum target value image}) |
           applyInsertion mapping == memberForward members i owner target source value
           && preimage mapping == preimage (sequenceMemberComponent i owner source)} @-}
sequenceMemberAt :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> PageElement s x -> PageElement t y -> DomanialInsertion (d x) (AtlasSequenceDatum y)
sequenceMemberAt members i owner target source value =
  withOrigin owner source `seq`
    let original = sequenceMemberComponent i owner source
        forward = memberForward members i owner target source value
    in insertionOn (atlasAcceptsDatum owner source) (atlasAcceptsDatum target value)
        forward (preimage original)
        (\datum -> forward datum `seq` insertionLeftInverse original datum)

-- ALIGN: SEQUENCE-MEMBER-OWNER-APPLY.
{-@ sequenceMemberApply :: members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | ActionMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> value:{PageElement t y | ActionImage members i source value}
      -> datum:{d x | atlasAcceptsDatum owner source datum}
      -> {applyInsertion (sequenceMemberAt members i owner target source value) datum
            == applyInsertion (sequenceMemberComponent i owner source) datum
           && atlasAcceptsDatum target value (applyInsertion (sequenceMemberAt members i owner target source value) datum)} @-}
sequenceMemberApply :: NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> PageElement s x -> PageElement t y -> d x -> ()
sequenceMemberApply members i owner target source value datum =
  sequenceMemberAt members i owner target source value `seq`
  memberForward members i owner target source value datum `seq` ()

-- Parameterizing by the actual object map keeps its dependent return
-- type intact while checking the component and both normalized endpoints.
{-@ reflect componentFor @-}
{-@ componentFor :: witness:AtlasObjectMap m
      -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | ActionMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> lift:(forall v. x:PageElement s v
           -> {y:PageElement t (AtlasMappedObject m v) | Extent.cellTraceValid owner x =>
                (Extent.cellTraceValid target y && ActionImage members i x y)})
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> {mapping:DomanialInsertion ({datum:d x | atlasAcceptsDatum owner source datum})
              ({image:AtlasSequenceDatum (AtlasMappedObject m x) | atlasAcceptsDatum target (lift source) image}) |
            mapping == sequenceMemberAt members i owner target source (lift source)} @-}
componentFor :: AtlasObjectMap m -> NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> (forall v. PageElement s v -> PageElement t (AtlasMappedObject m v))
  -> PageElement s x -> DomanialInsertion (d x) (AtlasSequenceDatum (AtlasMappedObject m x))
componentFor _ members i owner target lift source =
  sequenceMemberAt members i owner target source (lift source)

-- ALIGN: SEQUENCE-MEMBER-ACTION-NATURALITY.
{-@ ple memberNaturalityFor @-}
{-@ memberNaturalityFor :: witness:AtlasObjectMap m
      -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | ActionMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> lift:(forall v. x:PageElement s v
           -> {y:PageElement t (AtlasMappedObject m v) | Extent.cellTraceValid owner x =>
                (Extent.cellTraceValid target y && ActionImage members i x y)})
      -> pageLaw:(first:SomePageElement s
           -> second:{SomePageElement s | somePageElementPrecedes first second && somePageElementTransported first second}
           -> {somePageElementPrecedes (mapPrimitiveElement witness owner target lift first)
                                       (mapPrimitiveElement witness owner target lift second)
                && somePageElementTransported (mapPrimitiveElement witness owner target lift first)
                                             (mapPrimitiveElement witness owner target lift second)})
      -> arrow:{PageElementArrow s x z | Extent.cellTraceValid owner (arrowSource arrow)
           && Extent.cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d x | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {applyInsertion
            (componentFor witness members i owner target lift (normalizeAtlasElement owner (arrowTarget arrow)))
            (applyInsertion (mapAtlasData owner arrow) datum)
           == applyInsertion
                (mapAtlasData target
                  (pageElementArrow
                    (normalizeAtlasElement target (lift (normalizeAtlasElement owner (arrowSource arrow))))
                    (normalizeAtlasElement target (lift (normalizeAtlasElement owner (arrowTarget arrow))))))
                (applyInsertion
                  (componentFor witness members i owner target lift (normalizeAtlasElement owner (arrowSource arrow))) datum)} @-}
memberNaturalityFor :: AtlasObjectMap m -> NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> (forall v. PageElement s v -> PageElement t (AtlasMappedObject m v))
  -> (SomePageElement s -> SomePageElement s -> ())
  -> PageElementArrow s x z -> d x -> ()
memberNaturalityFor _ members i owner target lift pageLaw arrow datum =
  let source = arrowSource arrow
      destination = arrowTarget arrow
      x = normalizeAtlasElement owner source
      y = normalizeAtlasElement owner destination
      first = lift x
      second = lift y
      mapped = applyInsertion (mapAtlasData owner arrow) datum
  in normalizeAtlasElementTraceValid owner source `seq`
     normalizeAtlasElementTraceValid owner destination `seq`
     pageLaw (SomePageElement source) (SomePageElement destination) `seq`
     normalizeAtlasElementTraceValid target first `seq`
     normalizeAtlasElementTraceValid target second `seq`
     atlasAcceptsDatumNormalized owner source datum `seq`
     atlasAcceptsDatumNormalized owner destination mapped `seq`
     sequenceMemberApply members i owner target x first datum `seq`
     sequenceMemberApply members i owner target y second mapped `seq`
     let image = applyInsertion (sequenceMemberAt members i owner target x first) datum
     in atlasAcceptsDatumNormalized target first image `seq`
        sequenceMemberSquare members i owner target arrow
          (pageElementArrow (normalizeAtlasElement target first) (normalizeAtlasElement target second)) datum image

{-@ ple assembleMember @-}
{-@ assembleMember :: witness:AtlasObjectMap m
      -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | ActionMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> lift:(forall v. x:PageElement s v
           -> {y:PageElement t (AtlasMappedObject m v) | Extent.cellTraceValid owner x =>
                (Extent.cellTraceValid target y && ActionImage members i x y)})
      -> pageLaw:(first:SomePageElement s
           -> second:{SomePageElement s | somePageElementPrecedes first second && somePageElementTransported first second}
           -> {somePageElementPrecedes (mapPrimitiveElement witness owner target lift first)
                                       (mapPrimitiveElement witness owner target lift second)
                && somePageElementTransported (mapPrimitiveElement witness owner target lift first)
                                             (mapPrimitiveElement witness owner target lift second)})
      -> {action:AtlasMorphismAction m a b s t d AtlasSequenceDatum o f () (ActionFinalCell members) |
           atlasMorphismSource action == owner && atlasMorphismTarget action == target
           && atlasMorphismObjectMapWitness action == witness
           && mapAtlasMorphismActionObject action == lift
           && mapAtlasMorphismActionComponent action == componentFor witness members i owner target lift} @-}
assembleMember :: AtlasObjectMap m -> NonEmpty AtlasSequenceMember -> Natural -> Atlas a s d o f
  -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> (forall v. PageElement s v -> PageElement t (AtlasMappedObject m v))
  -> (SomePageElement s -> SomePageElement s -> ())
  -> AtlasMorphismAction m a b s t d AtlasSequenceDatum o f () AtlasSequencePageCell
assembleMember witness members i owner target lift pageLaw =
  atlasMorphismAction witness owner target lift
    (componentFor witness members i owner target lift)
    pageLaw (memberNaturalityFor witness members i owner target lift pageLaw)

-- ALIGN: SEQUENCE-MEMBER-ALLOCATED-ACTION.
{-@ sequenceMemberAction :: witness:AtlasObjectMap AtlasSequenceObjectMap
      -> members:NonEmpty AtlasSequenceMember -> i:Natural
      -> owner:{Atlas a s d o f | ActionMember members i owner}
      -> target:{Atlas b t AtlasSequenceDatum () (ActionFinalCell members) | SequenceOwner members target}
      -> {action:AtlasMorphismAction AtlasSequenceObjectMap a b s t d AtlasSequenceDatum o f () (ActionFinalCell members) |
           atlasMorphismSource action == owner && atlasMorphismTarget action == target
           && atlasMorphismObjectMapWitness action == witness
           && mapAtlasMorphismActionObject action == sequenceMemberObject members i owner target
           && mapAtlasMorphismActionComponent action == componentFor witness members i owner target (sequenceMemberObject members i owner target)} @-}
sequenceMemberAction :: AtlasObjectMap AtlasSequenceObjectMap -> NonEmpty AtlasSequenceMember -> Natural
  -> Atlas a s d o f -> Atlas b t AtlasSequenceDatum () AtlasSequencePageCell
  -> AtlasMorphismAction AtlasSequenceObjectMap a b s t d AtlasSequenceDatum o f () AtlasSequencePageCell
sequenceMemberAction witness members i owner target =
  assembleMember witness members i owner target
    (sequenceMemberObject members i owner target)
    (sequenceMemberArrow witness members i owner target)
