{-# LANGUAGE CPP #-}
{-# LANGUAGE MonoLocalBinds #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ qualif MergeAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}

-- | Restrict the two tagged insertions to data accepted by the allocated merge.
module AtlasMerge.Component
  ( mergeAtlasAccepts
  , leftMergeAccepted, leftMergeAt, leftMergeApply
  , rightMergeAccepted, rightMergeAt, rightMergeApply ) where

import Atlas
  ( Atlas, atlasAcceptsDatum, atlasDescriptionMembership, atlasMembership
  , atlasNormalizationArrow, normalizeAtlasElement )
import qualified AtlasExtent as Extent
import AtlasMerge.Data (AtlasMergeDatum (..), AtlasMergeSide (..))
import AtlasMerge.Inclusion (leftMergeIncludedImage, rightMergeIncludedImage)
import AtlasMerge.Page (AtlasMergePageCell)
import AtlasMerge.Resolution (mergeCellContains)
import AtlasMerge.Source (mergeComponent)
import AtlasMerge.Transport (mergeCellContainsPreserved)
import DomanialInsertion.Core (DomanialInsertion (..), insertionOn)
import PageElements.Structure (PageElement)

#ifdef DATRA_LIQUID
import Atlas (atlasFolio, atlasDescription, atlasPresentationAction, atlasActionMembership)
import AtlasMerge.Assembly (atlasMergeFolio, atlasMergeLength)
import AtlasMerge.Inclusion (rightMergePosition)
import AtlasMerge.Page (mergePageContains)
import AtlasMerge.Transport (mergeOccurrenceTraceValid)
import PageElements.Structure (pageElementPage, pageElementPosition)
#endif

{-@ opaque-reflect atlasMembership @-}
{-@ opaque-reflect atlasActionMembership @-}
{-@ type ComponentCell L R = {cell:AtlasMergePageCell |
      mergePageContains (atlasFolio L) (atlasFolio R) (atlasMergeLength L R - 2) cell} @-}
{-@ predicate ComponentOwner L R M =
      (atlasFolio M == atlasMergeFolio L R
       && atlasActionMembership (atlasPresentationAction (atlasDescription M)) == atlasMembership (mergeCellContains L R)) @-}
{-@ predicate ComponentImage L R X P Y =
      (mergeOccurrenceTraceValid L R Y
       && pageElementPage Y == pageElementPage X + 1 && pageElementPosition Y == P) @-}

-- ALIGN: MERGE-OWNER-ACCEPTS.
{-@ ple mergeAtlasAccepts @-}
{-@ mergeAtlasAccepts :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum o f | atlasActionMembership (atlasPresentationAction (atlasDescription merged))
           == atlasMembership (mergeCellContains left right)}
      -> value:PageElement t y -> datum:AtlasMergeDatum y
      -> {atlasAcceptsDatum merged value datum == mergeCellContains left right (normalizeAtlasElement merged value) datum} @-}
mergeAtlasAccepts :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum o f -> PageElement t y -> AtlasMergeDatum y -> ()
mergeAtlasAccepts left right merged value datum =
  atlasDescriptionMembership merged value datum `seq`
  atlasMembership (mergeCellContains left right) `seq`
  mergeCellContains left right (normalizeAtlasElement merged value) datum `seq` ()

-- Normalizing a padded occurrence changes its page but preserves the tag and rank.
{-@ ple mergedImageAccepted @-}
{-@ mergedImageAccepted :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> value:{PageElement t y | mergeOccurrenceTraceValid left right value}
      -> image:{AtlasMergeDatum y | mergeCellContains left right value image}
      -> {atlasAcceptsDatum merged value image} @-}
mergedImageAccepted :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement t y -> AtlasMergeDatum y -> ()
mergedImageAccepted left right merged value image =
  mergeCellContainsPreserved left right (atlasNormalizationArrow merged value) image `seq`
  mergeAtlasAccepts left right merged value image `seq`
  case image of
    AtlasMergeLeftDatum _ -> ()
    AtlasMergeRightDatum _ -> ()

-- Keep trace proofs out of the executable forward and inverse callbacks.
{-@ componentOrigin :: owner:Atlas a s d o f
      -> source:{PageElement s x | Extent.cellTraceValid owner source}
      -> {Extent.cellHasOrigin owner source} @-}
componentOrigin :: Atlas a s d o f -> PageElement s x -> ()
componentOrigin owner source = const () (Extent.cellTraceHasOrigin owner source)

-- ALIGN: MERGE-LEFT-ACCEPTED-IMAGE.
{-@ leftMergeAccepted :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> source:{PageElement ls x | Extent.cellTraceValid left source}
      -> value:{PageElement t y | ComponentImage left right source (pageElementPosition source) value}
      -> datum:{ld x | atlasAcceptsDatum left source datum}
      -> image:{AtlasMergeDatum y | image == applyInsertion (mergeComponent AtlasMergeLeft left source) datum}
      -> {atlasAcceptsDatum merged value image} @-}
leftMergeAccepted :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement ls x -> PageElement t y
  -> ld x -> AtlasMergeDatum y -> ()
leftMergeAccepted left right merged source value datum image =
  Extent.cellTraceHasOrigin left source `seq`
  leftMergeIncludedImage left right source value datum image `seq`
  mergedImageAccepted left right merged value image

{-@ opaque-reflect leftMergeForward @-}
{-@ leftMergeForward :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> source:{PageElement ls x | Extent.cellTraceValid left source}
      -> value:{PageElement t y | ComponentImage left right source (pageElementPosition source) value}
      -> original:{DomanialInsertion ({datum:ld x | atlasAcceptsDatum left source datum}) (AtlasMergeDatum y) |
           original == mergeComponent AtlasMergeLeft left source}
      -> datum:{ld x | atlasAcceptsDatum left source datum}
      -> {image:AtlasMergeDatum y | atlasAcceptsDatum merged value image
           && image == applyInsertion (mergeComponent AtlasMergeLeft left source) datum} @-}
leftMergeForward :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement ls x -> PageElement t y
  -> DomanialInsertion (ld x) (AtlasMergeDatum y) -> ld x -> AtlasMergeDatum y
leftMergeForward left right merged source value original datum =
  let image = applyInsertion original datum
  in const image (leftMergeAccepted left right merged source value datum image)

-- ALIGN: MERGE-LEFT-OWNER-INSERTION.
{-@ opaque-reflect leftMergeAt @-}
{-@ ple leftMergeAt @-}
{-@ leftMergeAt :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> source:{PageElement ls x | Extent.cellTraceValid left source}
      -> value:{PageElement t y | ComponentImage left right source (pageElementPosition source) value}
      -> {mapping:DomanialInsertion ({datum:ld x | atlasAcceptsDatum left source datum})
              ({image:AtlasMergeDatum y | atlasAcceptsDatum merged value image}) |
           applyInsertion mapping == leftMergeForward left right merged source value (mergeComponent AtlasMergeLeft left source)
           && preimage mapping == preimage (mergeComponent AtlasMergeLeft left source)} @-}
leftMergeAt :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement ls x -> PageElement t y
  -> DomanialInsertion (ld x) (AtlasMergeDatum y)
leftMergeAt left right merged source value =
  componentOrigin left source `seq`
    let original = mergeComponent AtlasMergeLeft left source
        forward = leftMergeForward left right merged source value original
    in insertionOn (atlasAcceptsDatum left source) (atlasAcceptsDatum merged value)
        forward (preimage original)
        (\datum -> forward datum `seq` insertionLeftInverse original datum)

-- ALIGN: MERGE-LEFT-OWNER-APPLY.
{-@ leftMergeApply :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> source:{PageElement ls x | Extent.cellTraceValid left source}
      -> value:{PageElement t y | ComponentImage left right source (pageElementPosition source) value}
      -> datum:{ld x | atlasAcceptsDatum left source datum}
      -> {applyInsertion (leftMergeAt left right merged source value) datum
            == applyInsertion (mergeComponent AtlasMergeLeft left source) datum
           && atlasAcceptsDatum merged value (applyInsertion (leftMergeAt left right merged source value) datum)} @-}
leftMergeApply :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement ls x -> PageElement t y
  -> ld x -> ()
leftMergeApply left right merged source value datum =
  leftMergeAt left right merged source value `seq`
  componentOrigin left source `seq`
  leftMergeForward left right merged source value (mergeComponent AtlasMergeLeft left source) datum `seq` ()

-- ALIGN: MERGE-RIGHT-ACCEPTED-IMAGE.
{-@ rightMergeAccepted :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> source:{PageElement rs x | Extent.cellTraceValid right source}
      -> value:{PageElement t y | ComponentImage left right source (rightMergePosition left source) value}
      -> datum:{rd x | atlasAcceptsDatum right source datum}
      -> image:{AtlasMergeDatum y | image == applyInsertion (mergeComponent AtlasMergeRight right source) datum}
      -> {atlasAcceptsDatum merged value image} @-}
rightMergeAccepted :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement rs x -> PageElement t y
  -> rd x -> AtlasMergeDatum y -> ()
rightMergeAccepted left right merged source value datum image =
  Extent.cellTraceHasOrigin right source `seq`
  rightMergeIncludedImage left right source value datum image `seq`
  mergedImageAccepted left right merged value image

{-@ opaque-reflect rightMergeForward @-}
{-@ rightMergeForward :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> source:{PageElement rs x | Extent.cellTraceValid right source}
      -> value:{PageElement t y | ComponentImage left right source (rightMergePosition left source) value}
      -> original:{DomanialInsertion ({datum:rd x | atlasAcceptsDatum right source datum}) (AtlasMergeDatum y) |
           original == mergeComponent AtlasMergeRight right source}
      -> datum:{rd x | atlasAcceptsDatum right source datum}
      -> {image:AtlasMergeDatum y | atlasAcceptsDatum merged value image
           && image == applyInsertion (mergeComponent AtlasMergeRight right source) datum} @-}
rightMergeForward :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement rs x -> PageElement t y
  -> DomanialInsertion (rd x) (AtlasMergeDatum y) -> rd x -> AtlasMergeDatum y
rightMergeForward left right merged source value original datum =
  let image = applyInsertion original datum
  in const image (rightMergeAccepted left right merged source value datum image)

-- ALIGN: MERGE-RIGHT-OWNER-INSERTION.
{-@ opaque-reflect rightMergeAt @-}
{-@ ple rightMergeAt @-}
{-@ rightMergeAt :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> source:{PageElement rs x | Extent.cellTraceValid right source}
      -> value:{PageElement t y | ComponentImage left right source (rightMergePosition left source) value}
      -> {mapping:DomanialInsertion ({datum:rd x | atlasAcceptsDatum right source datum})
              ({image:AtlasMergeDatum y | atlasAcceptsDatum merged value image}) |
           applyInsertion mapping == rightMergeForward left right merged source value (mergeComponent AtlasMergeRight right source)
           && preimage mapping == preimage (mergeComponent AtlasMergeRight right source)} @-}
rightMergeAt :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement rs x -> PageElement t y
  -> DomanialInsertion (rd x) (AtlasMergeDatum y)
rightMergeAt left right merged source value =
  componentOrigin right source `seq`
    let original = mergeComponent AtlasMergeRight right source
        forward = rightMergeForward left right merged source value original
    in insertionOn (atlasAcceptsDatum right source) (atlasAcceptsDatum merged value)
        forward (preimage original)
        (\datum -> forward datum `seq` insertionLeftInverse original datum)

-- ALIGN: MERGE-RIGHT-OWNER-APPLY.
{-@ rightMergeApply :: left:Atlas la ls ld lo lf -> right:Atlas ra rs rd ro rf
      -> merged:{Atlas b t AtlasMergeDatum () (ComponentCell left right) | ComponentOwner left right merged}
      -> source:{PageElement rs x | Extent.cellTraceValid right source}
      -> value:{PageElement t y | ComponentImage left right source (rightMergePosition left source) value}
      -> datum:{rd x | atlasAcceptsDatum right source datum}
      -> {applyInsertion (rightMergeAt left right merged source value) datum
            == applyInsertion (mergeComponent AtlasMergeRight right source) datum
           && atlasAcceptsDatum merged value (applyInsertion (rightMergeAt left right merged source value) datum)} @-}
rightMergeApply :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> PageElement rs x -> PageElement t y
  -> rd x -> ()
rightMergeApply left right merged source value datum =
  rightMergeAt left right merged source value `seq`
  componentOrigin right source `seq`
  rightMergeForward left right merged source value (mergeComponent AtlasMergeRight right source) datum `seq` ()
