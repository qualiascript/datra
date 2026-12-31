{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=6" @-}

-- | The two ordered inclusions into the allocated binary merge.
module AtlasMerge.Internal
  ( AtlasMergeDatum, AtlasMergeSide (..), AtlasMergePageCell
  , atlasMergeDatumSide, atlasMergeDatumRank
  , atlasMergeLength, atlasMergeFolio, atlasMerge
  , leftOrderedAction, rightOrderedAction
  , atlasMergeLeftOrderedTransposal, atlasMergeRightOrderedTransposal
  ) where

import Atlas (Atlas, AtlasMappedObject, AtlasObject, AtlasObjectMap, atlasObjectMap, atlasFolio)
import AtlasMerge.Action (atlasMerge)
import AtlasMerge.Assembly (atlasMergeLength, atlasMergeFolio)
import AtlasMerge.Data (AtlasMergeSide (..), AtlasMergeDatum, atlasMergeDatumSide, atlasMergeDatumRank)
import AtlasMerge.Inclusion (rightMergePosition, withMergePageElementAt)
import AtlasMerge.InclusionAction (leftMergeAction, rightMergeAction)
import AtlasMerge.Morphism
  ( LeftAtlasMergeObjectMap, RightAtlasMergeObjectMap, leftMergeObject, rightMergeObject )
import AtlasMerge.Order (leftMergeOrder, rightMergeOrder)
import AtlasMerge.Page (AtlasMergePageCell, mergePageContains)
import AtlasMerge.Preimage
  ( leftMergeObjectPreimage, leftMergeOwnedPreimage, leftMergeInverse
  , rightMergeObjectPreimage, rightMergeOwnedPreimage, rightMergeInverse )
import AtlasMerge.Primitive (mergeImageAt, mergePrimitiveOrder)
import AtlasOrderedInclusion (ownImage, indexOrderedInclusion)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Element (TransposalElementData, withTransposalElementOf)
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, ownedTransposalElementRaw, ownedTransposalElementValidAt )
import OrderedAtlasTransposal (OrderedAtlasTransposal)
import OrderedAtlasTransposal.Action (OrderedMorphismAction, orderedMorphismAction)
import PageElements.Structure (PageElement, pageElementPage, pageElementPosition)

#ifdef DATRA_LIQUID
import Atlas
  ( atlasOwner, atlasWitness, atlasActionMembership, atlasActionMap, atlasMembership, atlasDescription
  , atlasPresentationAction, atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness
  , mapAtlasMorphismActionObject, normalizeAtlasElement, mapPrimitiveElement, atlasPageElements )
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import qualified AtlasExtent as Extent
import AtlasMerge.Action (mergeDataMap)
import AtlasMerge.Resolution (mergeCellContains)
import AtlasMerge.Transport (mergeOccurrenceTraceValid)
import AtlasTransposal
  ( atlasTransposalSourceOwner, atlasTransposalTargetOwner, mapAtlasTransposalObject, atlasTransposalPreimage )
import AtlasTransposal.Element (transposalElementSource)
import AtlasTransposal.Element.Ownership (ownedTransposalElementOwner, ownedTransposalPreimageRaw)
import Folio (folioLength)
import Numeric.Natural (Natural)
import OrderedAtlasTransposal (orderedAtlasTransposalTransposal)
import OrderedAtlasTransposal.Action
  ( orderedMorphism, orderedMorphismActionFor, orderedAtlasTransposalFromAction
  , orderedObjectPreimage, orderedObjectPreimageFor )
import PageElements (pageElementIndex)
import PageElements.Ownership (pageElementLookupResult)
import PageElements.Structure (SomePageElement (..))
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ qualif OrderedAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}
{-@ opaque-reflect pageElementIndex @-}
{-@ opaque-reflect atlasMembership @-}
{-@ opaque-reflect atlasActionMembership @-}
{-@ opaque-reflect atlasActionMap @-}
{-@ opaque-reflect leftMergeAction @-}
{-@ opaque-reflect rightMergeAction @-}
{-@ opaque-reflect leftMergeObject @-}
{-@ opaque-reflect rightMergeObject @-}
{-@ opaque-reflect atlasWitness @-}
{-@ opaque-reflect atlasObjectMap @-}
{-@ opaque-reflect orderedAtlasTransposalFromAction @-}

{-@ type FinalCell L R = {cell:AtlasMergePageCell |
      mergePageContains (atlasFolio L) (atlasFolio R) (atlasMergeLength L R - 2) cell} @-}
{-@ predicate AllocatedMerge L R M =
      (atlasFolio M == atlasMergeFolio L R
       && atlasActionMembership (atlasPresentationAction (atlasDescription M)) == atlasMembership (mergeCellContains L R)
       && atlasActionMap (atlasPresentationAction (atlasDescription M)) == mergeDataMap L R) @-}

-- Index only once when producing an owning image. The proof that this is
-- the very same occurrence as the primitive map stays lazy.
{-@ ple mergeForwardAt @-}
{-@ mergeForwardAt :: witness:AtlasObjectMap m
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (FinalCell left right) | atlasFolio merged == atlasMergeFolio left right}
      -> side:AtlasMergeSide -> owner:{Atlas a s d o f | folioLength (atlasFolio owner) ==
           (if side == AtlasMergeLeft then folioLength (atlasFolio left) else folioLength (atlasFolio right))}
      -> lift:(forall cell. z:PageElement s cell -> {p:PageElement t (AtlasMappedObject m cell) |
           Extent.cellTraceValid owner z => (Extent.cellTraceValid merged p && mergeOccurrenceTraceValid left right p
             && pageElementPage p == pageElementPage z + 1
             && pageElementPosition p == (if side == AtlasMergeLeft then pageElementPosition z else rightMergePosition left z)
             && pageElementLookupResult (pageElementIndex (atlasPageElements merged)
                  (pageElementPage p) (pageElementPosition p)) == Just (SomePageElement p))})
      -> x:{PageElement s u | Extent.cellTraceValid owner x && normalizeAtlasElement owner x == x}
      -> image:{TransposalElementData b t AtlasMergeDatum | transposalElementSource image ==
           mapPrimitiveElement witness owner merged lift (SomePageElement x)}
      -> {result:OwnedTransposalElement b t AtlasMergeDatum |
           ownedTransposalElementOwner result == atlasOwner merged
           && ownedTransposalElementRaw result == image} @-}
mergeForwardAt :: AtlasObjectMap m -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> AtlasMergeSide -> Atlas a s d o f
  -> (forall v. PageElement s v -> PageElement t (AtlasMappedObject m v))
  -> PageElement s u -> TransposalElementData b t AtlasMergeDatum -> OwnedTransposalElement b t AtlasMergeDatum
mergeForwardAt witness left right merged side owner lift x image =
  let proof = mergeImageAt witness left right merged side owner lift x
      position = case side of
        AtlasMergeLeft -> pageElementPosition x
        AtlasMergeRight -> rightMergePosition left x
  in const (withMergePageElementAt merged (pageElementPage x + 1) position (ownImage merged image)) proof

{-@ ple leftBackward @-}
{-@ leftBackward :: left:Atlas la ls ld lo lf
      -> target:OwnedTransposalElement b t AtlasMergeDatum
      -> {result:Maybe ({source:OwnedTransposalElement la ls ld | ownedTransposalElementOwner source == atlasOwner left}) |
           ownedTransposalPreimageRaw result == leftMergeObjectPreimage left (ownedTransposalElementRaw target)} @-}
leftBackward :: Atlas la ls ld lo lf
  -> OwnedTransposalElement b t AtlasMergeDatum -> Maybe (OwnedTransposalElement la ls ld)
leftBackward left target =
  let raw = ownedTransposalElementRaw target
  in const (leftMergeOwnedPreimage left raw) (leftMergeObjectPreimage left raw)

-- ALIGN: MERGE-LEFT-ORDERED-ACTION.
{-@ opaque-reflect leftOrderedAction @-}
{-@ ple leftOrderedAction @-}
{-@ leftOrderedAction :: witness:AtlasObjectMap LeftAtlasMergeObjectMap
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (FinalCell left right) | AllocatedMerge left right merged}
      -> {packet:OrderedMorphismAction LeftAtlasMergeObjectMap la b ls t ld AtlasMergeDatum lo lf () (FinalCell left right) |
           orderedMorphism packet == leftMergeAction witness left right merged
           && atlasMorphismSource (orderedMorphism packet) == left
           && atlasMorphismTarget (orderedMorphism packet) == merged
           && orderedObjectPreimage packet == leftMergeObjectPreimage left} @-}
leftOrderedAction :: AtlasObjectMap LeftAtlasMergeObjectMap
  -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> OrderedMorphismAction LeftAtlasMergeObjectMap la b ls t ld AtlasMergeDatum lo lf () AtlasMergePageCell
leftOrderedAction witness left right merged =
  let action = leftMergeAction witness left right merged
  in orderedMorphismAction action (leftMergeObjectPreimage left)
    (\source ->
      let raw = ownedTransposalElementRaw source
          validity = ownedTransposalElementValidAt left source
      in const (withTransposalElementOf left raw $ \x ->
           mergeForwardAt witness left right merged AtlasMergeLeft left (leftMergeObject left right merged)
             x (mapTransposalMorphismElement action raw)) validity)
    (leftBackward left)
    (\source -> ownedTransposalElementValidAt left source `seq`
      let raw = ownedTransposalElementRaw source
          image = mapTransposalMorphismElement action raw
      in withTransposalElementOf left raw $ \x ->
           mergeImageAt witness left right merged AtlasMergeLeft left (leftMergeObject left right merged) x `seq`
           leftMergeInverse left source image)
    (\a b ->
      let first = mapTransposalMorphismElement action a
          second = mapTransposalMorphismElement action b
      in mergePrimitiveOrder witness left right merged AtlasMergeLeft left (leftMergeObject left right merged)
           a b first second (leftMergeOrder left right a b first second))

-- | Include the left Atlas. Its origin lies at position 0 of merge page one.
-- ALIGN: MERGE-LEFT-OBJECT-INSERTION.
-- ALIGN: MERGE-LEFT-NATURALITY.
-- ALIGN: MERGE-LEFT-INDEXED-MEMBERSHIP.
-- ALIGN: MERGE-LEFT-ARROW.
-- ALIGN: MERGE-LEFT-TRANSPOSAL.
-- ALIGN: MERGE-LEFT-ORDER.
-- ALIGN: MERGE-LEFT-ORDERED-TRANSPOSAL.
-- ALIGN: MERGE-LEFT-MORPHISM-RANK.
-- ALIGN: MERGE-LEFT-MORPHISM-INTERPRETATION.
-- ALIGN: MERGE-LEFT-ORDERED-INTERPRETATION.
-- ALIGN: MERGE-LEFT-NATIVE-ORDERED.
{-@ ple atlasMergeLeftOrderedTransposal @-}
{-@ atlasMergeLeftOrderedTransposal :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (FinalCell left right) | AllocatedMerge left right merged}
      -> {result:OrderedAtlasTransposal (AtlasObject la ls ld) (AtlasObject b t AtlasMergeDatum) |
           result == orderedAtlasTransposalFromAction (atlasWitness left) (atlasWitness merged)
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality
                (leftOrderedAction atlasObjectMap left right merged))
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)
                == mapTransposalMorphismElement (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                     (leftMergeAction atlasObjectMap left right merged))
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result)
                == orderedObjectPreimageFor atlasObjectEquality atlasObjectEquality
                     (leftOrderedAction atlasObjectMap left right merged)
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner left)
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner merged)} @-}
atlasMergeLeftOrderedTransposal :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> OrderedAtlasTransposal (AtlasObject la ls ld) (AtlasObject b t AtlasMergeDatum)
atlasMergeLeftOrderedTransposal left right merged =
  indexOrderedInclusion (mergePageContains (atlasFolio left) (atlasFolio right) (atlasMergeLength left right - 2))
    left merged (leftOrderedAction atlasObjectMap left right merged)

{-@ ple rightBackward @-}
{-@ rightBackward :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> target:OwnedTransposalElement b t AtlasMergeDatum
      -> {result:Maybe ({source:OwnedTransposalElement ra rs rd | ownedTransposalElementOwner source == atlasOwner right}) |
           ownedTransposalPreimageRaw result == rightMergeObjectPreimage left right (ownedTransposalElementRaw target)} @-}
rightBackward :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> OwnedTransposalElement b t AtlasMergeDatum -> Maybe (OwnedTransposalElement ra rs rd)
rightBackward left right target =
  let raw = ownedTransposalElementRaw target
  in const (rightMergeOwnedPreimage left right raw) (rightMergeObjectPreimage left right raw)

-- ALIGN: MERGE-RIGHT-ORDERED-ACTION.
{-@ opaque-reflect rightOrderedAction @-}
{-@ ple rightOrderedAction @-}
{-@ rightOrderedAction :: witness:AtlasObjectMap RightAtlasMergeObjectMap
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (FinalCell left right) | AllocatedMerge left right merged}
      -> {packet:OrderedMorphismAction RightAtlasMergeObjectMap ra b rs t rd AtlasMergeDatum ro rf () (FinalCell left right) |
           orderedMorphism packet == rightMergeAction witness left right merged
           && atlasMorphismSource (orderedMorphism packet) == right
           && atlasMorphismTarget (orderedMorphism packet) == merged
           && orderedObjectPreimage packet == rightMergeObjectPreimage left right} @-}
rightOrderedAction :: AtlasObjectMap RightAtlasMergeObjectMap
  -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> OrderedMorphismAction RightAtlasMergeObjectMap ra b rs t rd AtlasMergeDatum ro rf () AtlasMergePageCell
rightOrderedAction witness left right merged =
  let action = rightMergeAction witness left right merged
  in orderedMorphismAction action (rightMergeObjectPreimage left right)
    (\source ->
      let raw = ownedTransposalElementRaw source
          validity = ownedTransposalElementValidAt right source
      in const (withTransposalElementOf right raw $ \x ->
           mergeForwardAt witness left right merged AtlasMergeRight right (rightMergeObject left right merged)
             x (mapTransposalMorphismElement action raw)) validity)
    (rightBackward left right)
    (\source -> ownedTransposalElementValidAt right source `seq`
      let raw = ownedTransposalElementRaw source
          image = mapTransposalMorphismElement action raw
      in withTransposalElementOf right raw $ \x ->
           mergeImageAt witness left right merged AtlasMergeRight right (rightMergeObject left right merged) x `seq`
           rightMergeInverse left right source image)
    (\a b ->
      let first = mapTransposalMorphismElement action a
          second = mapTransposalMorphismElement action b
      in mergePrimitiveOrder witness left right merged AtlasMergeRight right (rightMergeObject left right merged)
           a b first second (rightMergeOrder left right a b first second))

-- | Include the right Atlas. Its origin lies at position 1 of merge page one.
-- ALIGN: MERGE-RIGHT-OBJECT-INSERTION.
-- ALIGN: MERGE-RIGHT-NATURALITY.
-- ALIGN: MERGE-RIGHT-INDEXED-MEMBERSHIP.
-- ALIGN: MERGE-RIGHT-ARROW.
-- ALIGN: MERGE-RIGHT-TRANSPOSAL.
-- ALIGN: MERGE-RIGHT-ORDER.
-- ALIGN: MERGE-RIGHT-ORDERED-TRANSPOSAL.
-- ALIGN: MERGE-RIGHT-MORPHISM-RANK.
-- ALIGN: MERGE-RIGHT-MORPHISM-INTERPRETATION.
-- ALIGN: MERGE-RIGHT-ORDERED-INTERPRETATION.
-- ALIGN: MERGE-RIGHT-NATIVE-ORDERED.
{-@ ple atlasMergeRightOrderedTransposal @-}
{-@ atlasMergeRightOrderedTransposal :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (FinalCell left right) | AllocatedMerge left right merged}
      -> {result:OrderedAtlasTransposal (AtlasObject ra rs rd) (AtlasObject b t AtlasMergeDatum) |
           result == orderedAtlasTransposalFromAction (atlasWitness right) (atlasWitness merged)
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality
                (rightOrderedAction atlasObjectMap left right merged))
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)
                == mapTransposalMorphismElement (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                     (rightMergeAction atlasObjectMap left right merged))
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result)
                == orderedObjectPreimageFor atlasObjectEquality atlasObjectEquality
                     (rightOrderedAction atlasObjectMap left right merged)
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner right)
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner merged)} @-}
atlasMergeRightOrderedTransposal :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> OrderedAtlasTransposal (AtlasObject ra rs rd) (AtlasObject b t AtlasMergeDatum)
atlasMergeRightOrderedTransposal left right merged =
  indexOrderedInclusion (mergePageContains (atlasFolio left) (atlasFolio right) (atlasMergeLength left right - 2))
    right merged (rightOrderedAction atlasObjectMap left right merged)
