{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ qualif MergeActionAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}

-- | Assemble the two primitive inclusions at the allocated merge.
module AtlasMerge.InclusionAction
  ( mergeComponentFor, leftMergeAction, rightMergeAction ) where

import Atlas
  ( Atlas, AtlasMappedObject, AtlasObjectMap, AtlasMorphismAction, atlasMorphismAction
  , atlasAcceptsDatumNormalized, mapAtlasData, normalizeAtlasElement, normalizeAtlasElementTraceValid )
import AtlasMerge.Component (leftMergeAt, leftMergeApply, rightMergeAt, rightMergeApply)
import AtlasMerge.Data (AtlasMergeDatum, AtlasMergeSide (..))
import AtlasMerge.Morphism
  ( LeftAtlasMergeObjectMap, RightAtlasMergeObjectMap
  , leftMergeObject, rightMergeObject, leftMergeArrow, rightMergeArrow )
import AtlasMerge.Naturality (mergeComponentSquare)
import AtlasMerge.Page (AtlasMergePageCell)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion)
import PageElements.Structure
  ( PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget, pageElementArrow )

#ifdef DATRA_LIQUID
import qualified AtlasExtent as Extent
import Numeric.Natural (Natural)
import Atlas (atlasFolio, atlasDescription, atlasActionMembership, atlasActionMap, atlasMembership
  , atlasPresentationAction, atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent, mapPrimitiveElement, atlasAcceptsDatum )
import AtlasMerge.Action (mergeDataMap)
import AtlasMerge.Assembly (atlasMergeFolio, atlasMergeLength)
import AtlasMerge.Page (mergePageContains)
import AtlasMerge.Resolution (mergeCellContains)
import AtlasMerge.Source (mergeComponent)
import AtlasMerge.Inclusion (rightMergePosition)
import AtlasMerge.Transport (mergeOccurrenceTraceValid)
import PageElements.Structure (pageElementPage, pageElementPosition, somePageElementPrecedes, somePageElementTransported)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect atlasMembership @-}
{-@ opaque-reflect atlasActionMembership @-}
{-@ opaque-reflect atlasActionMap @-}
{-@ type ActionCell L R = {cell:AtlasMergePageCell |
      mergePageContains (atlasFolio L) (atlasFolio R) (atlasMergeLength L R - 2) cell} @-}
{-@ predicate ActionOwner L R M =
      (atlasFolio M == atlasMergeFolio L R
       && atlasActionMembership (atlasPresentationAction (atlasDescription M)) == atlasMembership (mergeCellContains L R)
       && atlasActionMap (atlasPresentationAction (atlasDescription M)) == mergeDataMap L R) @-}
{-@ predicate StoresMerge A W S T F C =
      (atlasMorphismSource A == S && atlasMorphismTarget A == T
       && atlasMorphismObjectMapWitness A == W
       && mapAtlasMorphismActionObject A == F && mapAtlasMorphismActionComponent A == C) @-}

{-@ predicate Selected L R S X Y =
      (mergeOccurrenceTraceValid L R Y && pageElementPage Y == pageElementPage X + 1
       && pageElementPosition Y == (if S == AtlasMergeLeft then pageElementPosition X else rightMergePosition L X)) @-}

-- Keep the dependent result of lift until the actual cell is supplied
-- to the insertion. Both sides then use the same component law.
-- ALIGN: MERGE-LEFT-INDEXED-COMPONENT.
-- ALIGN: MERGE-RIGHT-INDEXED-COMPONENT.
-- ALIGN: MERGE-ALLOCATED-COMPONENT.
{-@ reflect mergeComponentFor @-}
{-@ mergeComponentFor :: witness:AtlasObjectMap m
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ActionCell left right) | ActionOwner left right merged}
      -> side:AtlasMergeSide -> owner:Atlas a s d o f
      -> lift:(forall v. x:PageElement s v -> {y:PageElement t (AtlasMappedObject m v) |
           Extent.cellTraceValid owner x => (Extent.cellTraceValid merged y && Selected left right side x y)})
      -> at:(forall v w. x:{PageElement s v | Extent.cellTraceValid owner x}
           -> y:{PageElement t w | Selected left right side x y}
           -> DomanialInsertion ({datum:d v | atlasAcceptsDatum owner x datum})
                ({image:AtlasMergeDatum w | atlasAcceptsDatum merged y image}))
      -> source:{PageElement s u | Extent.cellTraceValid owner source}
      -> {result:DomanialInsertion ({datum:d u | atlasAcceptsDatum owner source datum})
           ({image:AtlasMergeDatum (AtlasMappedObject m u) | atlasAcceptsDatum merged (lift source) image}) |
            result == at source (lift source)} @-}
mergeComponentFor :: AtlasObjectMap m -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> AtlasMergeSide -> Atlas a s d o f
  -> (forall v. PageElement s v -> PageElement t (AtlasMappedObject m v))
  -> (forall v w. PageElement s v -> PageElement t w -> DomanialInsertion (d v) (AtlasMergeDatum w))
  -> PageElement s u -> DomanialInsertion (d u) (AtlasMergeDatum (AtlasMappedObject m u))
mergeComponentFor _ _ _ _ _ _ lift at source = at source (lift source)

-- The component law relates the actual insertion to the side's origin
-- rank. It is used at both endpoints of the same normalized arrow.
-- ALIGN: MERGE-ALLOCATED-NATURALITY.
{-@ ple mergeNaturalityFor @-}
{-@ mergeNaturalityFor :: witness:AtlasObjectMap m
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ActionCell left right) | ActionOwner left right merged}
      -> side:AtlasMergeSide -> owner:Atlas a s d o f
      -> lift:(forall v. x:PageElement s v -> {y:PageElement t (AtlasMappedObject m v) |
           Extent.cellTraceValid owner x => (Extent.cellTraceValid merged y && Selected left right side x y)})
      -> at:(forall v w. x:{PageElement s v | Extent.cellTraceValid owner x}
           -> y:{PageElement t w | Selected left right side x y}
           -> DomanialInsertion ({datum:d v | atlasAcceptsDatum owner x datum})
                ({image:AtlasMergeDatum w | atlasAcceptsDatum merged y image}))
      -> agrees:(forall v w. x:{PageElement s v | Extent.cellTraceValid owner x}
           -> y:{PageElement t w | Selected left right side x y}
           -> datum:{d v | atlasAcceptsDatum owner x datum}
           -> {applyInsertion (at x y) datum == applyInsertion (mergeComponent side owner x) datum
                && atlasAcceptsDatum merged y (applyInsertion (at x y) datum)})
      -> pageLaw:(first:SomePageElement s
           -> second:{SomePageElement s | somePageElementPrecedes first second && somePageElementTransported first second}
           -> {somePageElementPrecedes (mapPrimitiveElement witness owner merged lift first)
                                       (mapPrimitiveElement witness owner merged lift second)
                && somePageElementTransported (mapPrimitiveElement witness owner merged lift first)
                                             (mapPrimitiveElement witness owner merged lift second)})
      -> arrow:{PageElementArrow s x z | Extent.cellTraceValid owner (arrowSource arrow)
           && Extent.cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d x | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {applyInsertion
            (mergeComponentFor witness left right merged side owner lift at (normalizeAtlasElement owner (arrowTarget arrow)))
            (applyInsertion (mapAtlasData owner arrow) datum)
           == applyInsertion
                (mapAtlasData merged
                  (pageElementArrow
                    (normalizeAtlasElement merged (lift (normalizeAtlasElement owner (arrowSource arrow))))
                    (normalizeAtlasElement merged (lift (normalizeAtlasElement owner (arrowTarget arrow))))))
                (applyInsertion
                  (mergeComponentFor witness left right merged side owner lift at (normalizeAtlasElement owner (arrowSource arrow))) datum)} @-}
mergeNaturalityFor :: AtlasObjectMap m -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> AtlasMergeSide -> Atlas a s d o f
  -> (forall v. PageElement s v -> PageElement t (AtlasMappedObject m v))
  -> (forall v w. PageElement s v -> PageElement t w -> DomanialInsertion (d v) (AtlasMergeDatum w))
  -> (forall v w. PageElement s v -> PageElement t w -> d v -> ())
  -> (SomePageElement s -> SomePageElement s -> ())
  -> PageElementArrow s x z -> d x -> ()
mergeNaturalityFor witness left right merged side owner lift at agrees pageLaw arrow datum =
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
     normalizeAtlasElementTraceValid merged first `seq`
     normalizeAtlasElementTraceValid merged second `seq`
     atlasAcceptsDatumNormalized owner source datum `seq`
     atlasAcceptsDatumNormalized owner destination mapped `seq`
     mergeComponentFor witness left right merged side owner lift at x `seq`
     mergeComponentFor witness left right merged side owner lift at y `seq`
     agrees x first datum `seq`
     agrees y second mapped `seq`
     let image = applyInsertion (at x first) datum
         lifted = pageElementArrow (normalizeAtlasElement merged first) (normalizeAtlasElement merged second)
     in atlasAcceptsDatumNormalized merged first image `seq`
        mergeComponentSquare left right merged side owner arrow lifted datum image

-- ALIGN: MERGE-ALLOCATED-INCLUSION.
{-@ ple assembleMergeAction @-}
{-@ assembleMergeAction :: witness:AtlasObjectMap m
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ActionCell left right) | ActionOwner left right merged}
      -> side:AtlasMergeSide -> owner:Atlas a s d o f
      -> lift:(forall v. x:PageElement s v -> {y:PageElement t (AtlasMappedObject m v) |
           Extent.cellTraceValid owner x => (Extent.cellTraceValid merged y && Selected left right side x y)})
      -> at:(forall v w. x:{PageElement s v | Extent.cellTraceValid owner x}
           -> y:{PageElement t w | Selected left right side x y}
           -> DomanialInsertion ({datum:d v | atlasAcceptsDatum owner x datum})
                ({image:AtlasMergeDatum w | atlasAcceptsDatum merged y image}))
      -> agrees:(forall v w. x:{PageElement s v | Extent.cellTraceValid owner x}
           -> y:{PageElement t w | Selected left right side x y}
           -> datum:{d v | atlasAcceptsDatum owner x datum}
           -> {applyInsertion (at x y) datum == applyInsertion (mergeComponent side owner x) datum
                && atlasAcceptsDatum merged y (applyInsertion (at x y) datum)})
      -> pageLaw:(first:SomePageElement s
           -> second:{SomePageElement s | somePageElementPrecedes first second && somePageElementTransported first second}
           -> {somePageElementPrecedes (mapPrimitiveElement witness owner merged lift first)
                                       (mapPrimitiveElement witness owner merged lift second)
                && somePageElementTransported (mapPrimitiveElement witness owner merged lift first)
                                             (mapPrimitiveElement witness owner merged lift second)})
      -> {action:AtlasMorphismAction m a b s t d AtlasMergeDatum o f () (ActionCell left right) |
           StoresMerge action witness owner merged lift
             (mergeComponentFor witness left right merged side owner lift at)} @-}
assembleMergeAction :: AtlasObjectMap m -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> AtlasMergeSide -> Atlas a s d o f
  -> (forall v. PageElement s v -> PageElement t (AtlasMappedObject m v))
  -> (forall v w. PageElement s v -> PageElement t w -> DomanialInsertion (d v) (AtlasMergeDatum w))
  -> (forall v w. PageElement s v -> PageElement t w -> d v -> ())
  -> (SomePageElement s -> SomePageElement s -> ())
  -> AtlasMorphismAction m a b s t d AtlasMergeDatum o f () AtlasMergePageCell
assembleMergeAction witness left right merged side owner lift at agrees pageLaw =
  atlasMorphismAction witness owner merged lift
    (mergeComponentFor witness left right merged side owner lift at) pageLaw
    (mergeNaturalityFor witness left right merged side owner lift at agrees pageLaw)

-- ALIGN: MERGE-LEFT-MORPHISM.
-- ALIGN: MERGE-LEFT-ALLOCATED-ACTION.
{-@ ple leftMergeAction @-}
{-@ leftMergeAction :: witness:AtlasObjectMap LeftAtlasMergeObjectMap
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ActionCell left right) | ActionOwner left right merged}
      -> {action:AtlasMorphismAction LeftAtlasMergeObjectMap la b ls t ld AtlasMergeDatum lo lf () (ActionCell left right) |
           StoresMerge action witness left merged (leftMergeObject left right merged)
             (mergeComponentFor witness left right merged AtlasMergeLeft left
               (leftMergeObject left right merged) (leftMergeAt left right merged))} @-}
leftMergeAction :: AtlasObjectMap LeftAtlasMergeObjectMap
  -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> AtlasMorphismAction LeftAtlasMergeObjectMap la b ls t ld AtlasMergeDatum lo lf () AtlasMergePageCell
leftMergeAction witness left right merged =
  assembleMergeAction witness left right merged AtlasMergeLeft left
    (leftMergeObject left right merged) (leftMergeAt left right merged)
    (leftMergeApply left right merged)
    (leftMergeArrow witness left right merged)

-- ALIGN: MERGE-RIGHT-MORPHISM.
-- ALIGN: MERGE-RIGHT-ALLOCATED-ACTION.
{-@ ple rightMergeAction @-}
{-@ rightMergeAction :: witness:AtlasObjectMap RightAtlasMergeObjectMap
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ActionCell left right) | ActionOwner left right merged}
      -> {action:AtlasMorphismAction RightAtlasMergeObjectMap ra b rs t rd AtlasMergeDatum ro rf () (ActionCell left right) |
           StoresMerge action witness right merged (rightMergeObject left right merged)
             (mergeComponentFor witness left right merged AtlasMergeRight right
               (rightMergeObject left right merged) (rightMergeAt left right merged))} @-}
rightMergeAction :: AtlasObjectMap RightAtlasMergeObjectMap
  -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> Atlas b t AtlasMergeDatum () AtlasMergePageCell
  -> AtlasMorphismAction RightAtlasMergeObjectMap ra b rs t rd AtlasMergeDatum ro rf () AtlasMergePageCell
rightMergeAction witness left right merged =
  assembleMergeAction witness left right merged AtlasMergeRight right
    (rightMergeObject left right merged) (rightMergeAt left right merged)
    (rightMergeApply left right merged)
    (rightMergeArrow witness left right merged)
