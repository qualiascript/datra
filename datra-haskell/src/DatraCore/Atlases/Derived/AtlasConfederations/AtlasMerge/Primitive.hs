{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=6" @-}

-- | Observe the actual primitive image, with normalization on both sides.
module AtlasMerge.Primitive
  ( mergeImageAt, mergePrimitiveOrder ) where

import Atlas (Atlas, AtlasMappedObject, AtlasObjectMap, atlasFolio)
import AtlasMerge.Assembly (atlasMergeFolio, atlasMergeLength)
import AtlasMerge.Data (AtlasMergeDatum, AtlasMergeSide (..))
import AtlasMerge.Page (AtlasMergePageCell)
import AtlasOrderedInclusion (inclusionNormalized)
import AtlasTransposal.Element (TransposalElementData, withTransposalElementOf)
import Folio (folioLength)
import PageElements.Structure (PageElement)

#ifdef DATRA_LIQUID
import qualified AtlasExtent as Extent
import Atlas (atlasPageElements, normalizeAtlasElement, normalizeSomeAtlasElement, mapPrimitiveElement)
import AtlasMerge.Inclusion (rightMergePosition)
import AtlasMerge.Page (mergePageContains)
import AtlasMerge.Transport (mergeOccurrenceTraceValid)
import AtlasTransposal (atlasTransposalElementLT)
import AtlasTransposal.Element (transposalElementSource, transposalElementValid)
import Numeric.Natural (Natural)
import PageElements (folioTraceLookup, traceLookupPresent, pageElementIndex)
import PageElements.Ownership (pageElementLookupResult)
import PageElements.Structure (SomePageElement (..), pageElementPage, pageElementPosition)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect pageElementIndex @-}
{-@ type PrimitiveFinal L R = {cell:AtlasMergePageCell |
      mergePageContains (atlasFolio L) (atlasFolio R) (atlasMergeLength L R - 2) cell} @-}
{-@ predicate SourceDepth L R S A =
      (folioLength (atlasFolio A) ==
        (if S == AtlasMergeLeft then folioLength (atlasFolio L) else folioLength (atlasFolio R))) @-}
{-@ predicate PrimitiveImage L R S X P =
      (mergeOccurrenceTraceValid L R P && pageElementPage P == pageElementPage X + 1
       && pageElementPosition P == (if S == AtlasMergeLeft then pageElementPosition X else rightMergePosition L X)) @-}
{-@ predicate IndexedImage A P =
      (pageElementLookupResult (pageElementIndex (atlasPageElements A)
         (pageElementPage P) (pageElementPosition P)) == Just (SomePageElement P)) @-}

{-@ ple mergeDepth @-}
{-@ mergeDepth :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> {folioLength (atlasFolio left) < folioLength (atlasMergeFolio left right)
          && folioLength (atlasFolio right) < folioLength (atlasMergeFolio left right)} @-}
mergeDepth :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> ()
mergeDepth left right =
  atlasMergeLength left right `seq`
  atlasMergeFolio left right `seq`
  folioLength (atlasFolio left) `seq`
  folioLength (atlasFolio right) `seq`
  folioLength (atlasMergeFolio left right) `seq` ()

-- ALIGN: MERGE-PRIMITIVE-IMAGE.
{-@ ple mergeImageAt @-}
{-@ mergeImageAt :: witness:AtlasObjectMap m
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (PrimitiveFinal left right) | atlasFolio merged == atlasMergeFolio left right}
      -> side:AtlasMergeSide -> owner:{Atlas a s d o f | SourceDepth left right side owner}
      -> lift:(forall cell. z:PageElement s cell -> {p:PageElement t (AtlasMappedObject m cell) |
           Extent.cellTraceValid owner z => (Extent.cellTraceValid merged p
             && PrimitiveImage left right side z p && IndexedImage merged p)})
      -> x:{PageElement s u | Extent.cellTraceValid owner x && normalizeAtlasElement owner x == x}
      -> {mapPrimitiveElement witness owner merged lift (SomePageElement x) == SomePageElement (lift x)
           && normalizeSomeAtlasElement merged (SomePageElement (lift x)) == SomePageElement (lift x)
           && PrimitiveImage left right side x (lift x)
           && IndexedImage merged (lift x)
           && traceLookupPresent (folioTraceLookup (atlasFolio merged)
                (pageElementPage (lift x)) (pageElementPosition (lift x)))} @-}
mergeImageAt :: AtlasObjectMap m -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> AtlasMergeSide -> Atlas a s d o f
  -> (forall cell. PageElement s cell -> PageElement t (AtlasMappedObject m cell)) -> PageElement s u -> ()
mergeImageAt _ left right merged _ owner lift x =
  mergeDepth left right `seq`
  inclusionNormalized owner merged x (lift x)

-- ALIGN: MERGE-PRIMITIVE-ORDER.
{-@ ple mergePrimitiveOrder @-}
{-@ mergePrimitiveOrder :: witness:AtlasObjectMap m
      -> left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (PrimitiveFinal left right) | atlasFolio merged == atlasMergeFolio left right}
      -> side:AtlasMergeSide -> owner:{Atlas a s d o f | SourceDepth left right side owner}
      -> lift:(forall cell. z:PageElement s cell -> {p:PageElement t (AtlasMappedObject m cell) |
           Extent.cellTraceValid owner z => (Extent.cellTraceValid merged p
             && PrimitiveImage left right side z p && IndexedImage merged p)})
      -> a:{TransposalElementData a s d | transposalElementValid owner a}
      -> b:{TransposalElementData a s d | transposalElementValid owner b}
      -> first:{TransposalElementData b t AtlasMergeDatum | transposalElementSource first ==
           mapPrimitiveElement witness owner merged lift (transposalElementSource a)}
      -> second:{TransposalElementData b t AtlasMergeDatum | transposalElementSource second ==
           mapPrimitiveElement witness owner merged lift (transposalElementSource b)}
      -> prove:(forall u v w z.
            x:{PageElement s u | Extent.cellTraceValid owner x && SomePageElement x == transposalElementSource a}
         -> y:{PageElement s v | Extent.cellTraceValid owner y && SomePageElement y == transposalElementSource b}
         -> p:{PageElement t w | PrimitiveImage left right side x p && SomePageElement p == transposalElementSource first}
         -> q:{PageElement t z | PrimitiveImage left right side y q && SomePageElement q == transposalElementSource second}
         -> {atlasTransposalElementLT a b == atlasTransposalElementLT first second})
      -> {atlasTransposalElementLT a b == atlasTransposalElementLT first second} @-}
mergePrimitiveOrder :: AtlasObjectMap m -> Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> AtlasMergeSide -> Atlas a s d o f
  -> (forall cell. PageElement s cell -> PageElement t (AtlasMappedObject m cell))
  -> TransposalElementData a s d -> TransposalElementData a s d
  -> TransposalElementData b t AtlasMergeDatum -> TransposalElementData b t AtlasMergeDatum
  -> (forall u v w z. PageElement s u -> PageElement s v -> PageElement t w -> PageElement t z -> ())
  -> ()
mergePrimitiveOrder witness left right merged side owner lift a b _ _ prove =
  withTransposalElementOf owner a $ \x ->
  withTransposalElementOf owner b $ \y ->
    mergeImageAt witness left right merged side owner lift x `seq`
    mergeImageAt witness left right merged side owner lift y `seq`
    prove x y (lift x) (lift y)
