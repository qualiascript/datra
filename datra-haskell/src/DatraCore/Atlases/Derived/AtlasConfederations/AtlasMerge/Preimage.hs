{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=6" @-}

-- | Decode a merge occurrence in its original owner. The common root
-- belongs to neither input. The right interval starts at the left width.
module AtlasMerge.Preimage
  ( leftMergeOwnedPreimage, rightMergeOwnedPreimage
  , leftMergeObjectPreimage, rightMergeObjectPreimage
  , leftMergeInverse, rightMergeInverse ) where

import Atlas (Atlas, atlasFolio)
import AtlasMerge.Data (AtlasMergeDatum)
import AtlasTransposal.Element (TransposalElementData, transposalElementSource)
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, indexedOwnedTransposal, ownedTransposalElementRaw, ownedTransposalLookup )
import DatraOrdinal (Ordinal)
import DatraOrdinal.Interval (intervalPreimage, intervalRoundtrip)
import Numeric.Natural (Natural)
import PageElements.Lookup (folioPageOrderType, folioTraceLookupBounded)
import PageElements.Structure (somePageElementPage, somePageElementPosition)

#ifdef DATRA_LIQUID
import Atlas (atlasOwner)
import AtlasTransposal.Element (transposalElementValid)
import AtlasTransposal.Element.Ownership (ownedTransposalElementOwner, ownedTransposalPreimageRaw)
import DatraOrdinal (ordinalLT, addOrdinals)
import PageElements.Lookup (traceLookupPresent)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ opaque-reflect indexedOwnedTransposal @-}

-- Tie the successful native selection to the ordinal bound without
-- enumerating a chain or traversing the folio twice at runtime.
{-@ opaque-reflect indexAt @-}
{-@ ple indexAt @-}
{-@ indexAt :: owner:Atlas a s d o f -> page:Natural -> position:Ordinal
      -> {result:Maybe ({source:OwnedTransposalElement a s d |
           ownedTransposalElementOwner source == atlasOwner owner
           && transposalElementValid owner (ownedTransposalElementRaw source)}) |
           result == indexedOwnedTransposal owner page position
           && traceLookupPresent result == ordinalLT position (folioPageOrderType (atlasFolio owner) page)} @-}
indexAt :: Atlas a s d o f -> Natural -> Ordinal -> Maybe (OwnedTransposalElement a s d)
indexAt owner page position =
  const (indexedOwnedTransposal owner page position)
    (folioTraceLookupBounded (atlasFolio owner) page position)

{-@ predicate MergePage X = (somePageElementPage (transposalElementSource X) > 0) @-}
{-@ predicate LeftPosition L X =
      (ordinalLT (somePageElementPosition (transposalElementSource X))
          (folioPageOrderType (atlasFolio L) (somePageElementPage (transposalElementSource X) - 1))) @-}
{-@ predicate BelowMerge L R X =
      (ordinalLT (somePageElementPosition (transposalElementSource X))
          (addOrdinals (folioPageOrderType (atlasFolio L) (somePageElementPage (transposalElementSource X) - 1))
             (folioPageOrderType (atlasFolio R) (somePageElementPage (transposalElementSource X) - 1)))) @-}

-- ALIGN: MERGE-LEFT-OWNED-PREIMAGE.
{-@ reflect leftMergeOwnedPreimage @-}
{-@ ple leftMergeOwnedPreimage @-}
{-@ leftMergeOwnedPreimage :: left:Atlas la ls ld lo lf -> target:TransposalElementData b t AtlasMergeDatum
      -> {result:Maybe ({source:OwnedTransposalElement la ls ld |
            ownedTransposalElementOwner source == atlasOwner left
            && transposalElementValid left (ownedTransposalElementRaw source)}) |
           traceLookupPresent result == (MergePage target && LeftPosition left target)} @-}
leftMergeOwnedPreimage :: Atlas la ls ld lo lf -> TransposalElementData b t AtlasMergeDatum
  -> Maybe (OwnedTransposalElement la ls ld)
leftMergeOwnedPreimage left target =
  let occurrence = transposalElementSource target
      page = somePageElementPage occurrence
  in if page == 0
    then Nothing
    else indexAt left (page - 1) (somePageElementPosition occurrence)

-- ALIGN: MERGE-LEFT-OBJECT-ROUNDTRIP.
-- ALIGN: MERGE-LEFT-OBJECT-INVERSE-SOUND.
-- ALIGN: MERGE-LEFT-OBJECT-OPPOSITE-REJECT.
-- ALIGN: MERGE-LEFT-NORMALIZED-OBJECT-ROUNDTRIP.
{-@ opaque-reflect leftMergeObjectPreimage @-}
{-@ ple leftMergeObjectPreimage @-}
{-@ leftMergeObjectPreimage :: left:Atlas la ls ld lo lf -> target:TransposalElementData b t AtlasMergeDatum
      -> {result:Maybe ({source:TransposalElementData la ls ld | transposalElementValid left source}) |
           result == ownedTransposalPreimageRaw (leftMergeOwnedPreimage left target)
           && (result /= Nothing <=> (MergePage target && LeftPosition left target))} @-}
leftMergeObjectPreimage :: Atlas la ls ld lo lf -> TransposalElementData b t AtlasMergeDatum
  -> Maybe (TransposalElementData la ls ld)
leftMergeObjectPreimage left target =
  case leftMergeOwnedPreimage left target of
    Nothing -> Nothing
    Just source -> Just (ownedTransposalElementRaw source)

-- ALIGN: MERGE-RIGHT-OWNED-PREIMAGE.
{-@ reflect rightMergeOwnedPreimage @-}
{-@ ple rightMergeOwnedPreimage @-}
{-@ rightMergeOwnedPreimage :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf -> target:TransposalElementData b t AtlasMergeDatum
      -> {result:Maybe ({source:OwnedTransposalElement ra rs rd |
            ownedTransposalElementOwner source == atlasOwner right
            && transposalElementValid right (ownedTransposalElementRaw source)}) |
           traceLookupPresent result == (MergePage target && not (LeftPosition left target) && BelowMerge left right target)} @-}
rightMergeOwnedPreimage :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> TransposalElementData b t AtlasMergeDatum
  -> Maybe (OwnedTransposalElement ra rs rd)
rightMergeOwnedPreimage left right target =
  let occurrence = transposalElementSource target
      page = somePageElementPage occurrence
  in if page == 0
    then Nothing
    else let prev = page - 1
             start = folioPageOrderType (atlasFolio left) prev
             width = folioPageOrderType (atlasFolio right) prev
         in case intervalPreimage start width (somePageElementPosition occurrence) of
           Nothing -> Nothing
           Just position -> indexAt right prev position

-- ALIGN: MERGE-RIGHT-OBJECT-ROUNDTRIP.
-- ALIGN: MERGE-RIGHT-OBJECT-INVERSE-SOUND.
-- ALIGN: MERGE-RIGHT-OBJECT-OPPOSITE-REJECT.
-- ALIGN: MERGE-RIGHT-NORMALIZED-OBJECT-ROUNDTRIP.
{-@ opaque-reflect rightMergeObjectPreimage @-}
{-@ ple rightMergeObjectPreimage @-}
{-@ rightMergeObjectPreimage :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf -> target:TransposalElementData b t AtlasMergeDatum
      -> {result:Maybe ({source:TransposalElementData ra rs rd | transposalElementValid right source}) |
           result == ownedTransposalPreimageRaw (rightMergeOwnedPreimage left right target)
           && (result /= Nothing <=> (MergePage target && not (LeftPosition left target) && BelowMerge left right target))} @-}
rightMergeObjectPreimage :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> TransposalElementData b t AtlasMergeDatum
  -> Maybe (TransposalElementData ra rs rd)
rightMergeObjectPreimage left right target =
  case rightMergeOwnedPreimage left right target of
    Nothing -> Nothing
    Just source -> Just (ownedTransposalElementRaw source)

-- ALIGN: MERGE-LEFT-OWNING-INVERSE.
{-@ ple leftMergeInverse @-}
{-@ leftMergeInverse :: left:Atlas la ls ld lo lf ->
      source:{OwnedTransposalElement la ls ld | ownedTransposalElementOwner source == atlasOwner left}
      -> image:{TransposalElementData b t AtlasMergeDatum |
           somePageElementPage (transposalElementSource image)
             == somePageElementPage (transposalElementSource (ownedTransposalElementRaw source)) + 1
           && somePageElementPosition (transposalElementSource image)
             == (somePageElementPosition (transposalElementSource (ownedTransposalElementRaw source)))}
      -> {leftMergeObjectPreimage left image == Just (ownedTransposalElementRaw source)} @-}
leftMergeInverse :: Atlas la ls ld lo lf -> OwnedTransposalElement la ls ld
  -> TransposalElementData b t AtlasMergeDatum -> ()
leftMergeInverse left source image =
  let occurrence = transposalElementSource (ownedTransposalElementRaw source)
      page = somePageElementPage occurrence
      position = somePageElementPosition occurrence
  in ownedTransposalLookup left source `seq`
     case indexAt left page position of
       Nothing -> ()
       Just _ -> leftMergeObjectPreimage left image `seq` ()

-- ALIGN: MERGE-RIGHT-OWNING-INVERSE.
{-@ ple rightMergeInverse @-}
{-@ rightMergeInverse :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf ->
      source:{OwnedTransposalElement ra rs rd | ownedTransposalElementOwner source == atlasOwner right}
      -> image:{TransposalElementData b t AtlasMergeDatum |
           somePageElementPage (transposalElementSource image)
             == somePageElementPage (transposalElementSource (ownedTransposalElementRaw source)) + 1
           && somePageElementPosition (transposalElementSource image)
             == addOrdinals (folioPageOrderType (atlasFolio left)
                  (somePageElementPage (transposalElementSource (ownedTransposalElementRaw source))))
                  (somePageElementPosition (transposalElementSource (ownedTransposalElementRaw source)))}
      -> {rightMergeObjectPreimage left right image == Just (ownedTransposalElementRaw source)} @-}
rightMergeInverse :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf -> OwnedTransposalElement ra rs rd
  -> TransposalElementData b t AtlasMergeDatum -> ()
rightMergeInverse left right source image =
  let occurrence = transposalElementSource (ownedTransposalElementRaw source)
      page = somePageElementPage occurrence
      position = somePageElementPosition occurrence
  in ownedTransposalLookup right source `seq`
     case indexAt right page position of
       Nothing -> ()
       Just _ -> intervalRoundtrip (folioPageOrderType (atlasFolio left) page)
         (folioPageOrderType (atlasFolio right) page) position `seq`
         rightMergeObjectPreimage left right image `seq` ()
