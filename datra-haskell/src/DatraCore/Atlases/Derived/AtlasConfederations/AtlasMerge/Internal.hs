{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}

-- | Hidden implementation of the object-level Atlas merge.
module AtlasMerge.Internal
  ( AtlasMergeDatum
  , AtlasMergeSide (..)
  , AtlasMergePageCell
  , atlasMergeDatumSide
  , atlasMergeDatumRank
  , atlasMergeLength
  , atlasMergeFolio
  , atlasMerge
  , atlasMergeLeftOrderedTransposal
  , atlasMergeRightOrderedTransposal
  ) where

import Atlas.Witness (AtlasObjectEquality (..))
import Atlas
  ( Atlas
  , AtlasObject
  , AtlasObjectMap
  , atlasHomFor
  , atlasMorphism
  , atlasMorphismAction
  , atlasObjectMap
  , atlasWitness
  , normalizeAtlasElement
  )
import AtlasMerge.Data
  ( AtlasMergeSide (..)
  , AtlasMergeDatum
  , atlasMergeDatumSide
  , atlasMergeDatumRank
  )
import AtlasMerge.Component (leftMergeAt, rightMergeAt)
import AtlasMerge.Inclusion (rightMergePosition, withMergePageElementAt)
import AtlasMerge.Morphism
  ( LeftAtlasMergeObjectMap, RightAtlasMergeObjectMap
  , leftMergeObject, rightMergeObject, leftMergeArrow, rightMergeArrow )
import AtlasMerge.Naturality (mergeComponentSquare)
import AtlasMerge.Order (leftMergeOrder, rightMergeOrder)
import AtlasMerge.Page (AtlasMergePageCell)
import AtlasMerge.Preimage
  ( leftMergeObjectPreimage, leftMergeOwnedPreimage, leftMergeInverse
  , rightMergeObjectPreimage, rightMergeOwnedPreimage, rightMergeInverse )
import AtlasMerge.Assembly (atlasMergeLength, atlasMergeFolio)
import AtlasMerge.Action (atlasMerge)
import AtlasTransposal.Element (TransposalElementData)
import AtlasTransposal.Element.Ownership
  ( ownedTransposalElementAt, ownedTransposalElementRaw )
import AtlasTransposal
  ( atlasTransposal
  , mapAtlasHomObject
  , mapAtlasTransposalObject
  , withAtlasTransposalElement
  )
import DomanialInsertion.Core (DomanialInsertion, applyInsertion)
import PageElements.Structure (PageElement (..), PageElementArrow, arrowSource, arrowTarget, pageElementArrow)
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal
  , orderedAtlasTransposal
  )

-- The primitive action applies its component at the normalized source.
-- Form the lifted arrow using those same occurrences at both endpoints.
mergeNaturalityProof
  :: Atlas la ls ld lo lf -> Atlas ra rs rd ro rf
  -> Atlas b t AtlasMergeDatum () AtlasMergePageCell -> AtlasMergeSide -> Atlas a s d o f
  -> (forall u. PageElement s u -> PageElement t AtlasMergePageCell)
  -> (forall u. PageElement s u -> PageElement t AtlasMergePageCell
      -> DomanialInsertion (d u) (AtlasMergeDatum AtlasMergePageCell))
  -> PageElementArrow s x z -> d x -> ()
mergeNaturalityProof left right merged side owner include component arrow datum =
  let x = normalizeAtlasElement owner (arrowSource arrow)
      y = normalizeAtlasElement owner (arrowTarget arrow)
      first = include x
      second = include y
      lifted = pageElementArrow (normalizeAtlasElement merged first) (normalizeAtlasElement merged second)
      image = applyInsertion (component x first) datum
  in mergeComponentSquare left right merged side owner arrow lifted datum image

-- Expose both source occurrences and the actual images stored by the
-- transposal. Leave the four traces lazy until the order law is requested.
mergeOrderProof
  :: (TransposalElementData a s d -> TransposalElementData b t e)
  -> (forall u v w z.
         TransposalElementData a s d -> TransposalElementData a s d
      -> TransposalElementData b t e -> TransposalElementData b t e
      -> PageElement s u -> PageElement s v -> PageElement t w -> PageElement t z -> ())
  -> TransposalElementData a s d -> TransposalElementData a s d -> ()
mergeOrderProof image prove a b =
  let first = image a
      second = image b
  in withAtlasTransposalElement a $ \x ->
     withAtlasTransposalElement b $ \y ->
     withAtlasTransposalElement first $ \p ->
     withAtlasTransposalElement second $ \q ->
       prove a b first second x y p q

-- | The canonical order-preserving inclusion of the left Atlas into its
-- merge. Its extent is sent to element 0 of merge page 1.
-- ALIGN: MERGE-LEFT-OBJECT-INSERTION.
-- ALIGN: MERGE-LEFT-NATURALITY.
-- ALIGN: MERGE-LEFT-INDEXED-COMPONENT.
-- ALIGN: MERGE-LEFT-INDEXED-MEMBERSHIP.
-- ALIGN: MERGE-LEFT-ARROW.
-- ALIGN: MERGE-LEFT-MORPHISM.
-- ALIGN: MERGE-LEFT-TRANSPOSAL.
-- ALIGN: MERGE-LEFT-ORDER.
-- ALIGN: MERGE-LEFT-ORDERED-TRANSPOSAL.
-- ALIGN: MERGE-LEFT-MORPHISM-RANK.
-- ALIGN: MERGE-LEFT-MORPHISM-INTERPRETATION.
-- ALIGN: MERGE-LEFT-ORDERED-INTERPRETATION.
atlasMergeLeftOrderedTransposal
  :: forall leftAtlasScope leftScope leftData leftOrigin leftFinal
      rightAtlasScope rightScope rightData rightOrigin rightFinal
      mergeAtlasScope mergeScope.
     Atlas leftAtlasScope leftScope leftData leftOrigin leftFinal
  -> Atlas rightAtlasScope rightScope rightData rightOrigin rightFinal
  -> Atlas mergeAtlasScope mergeScope AtlasMergeDatum () AtlasMergePageCell
  -> OrderedAtlasTransposal
       (AtlasObject leftAtlasScope leftScope leftData)
       (AtlasObject mergeAtlasScope mergeScope AtlasMergeDatum)
atlasMergeLeftOrderedTransposal leftAtlas rightAtlas mergedAtlas =
  orderedAtlasTransposal transposal
    (mergeOrderProof (mapAtlasTransposalObject transposal) (leftMergeOrder leftAtlas rightAtlas))
  where
    witness = atlasObjectMap :: AtlasObjectMap LeftAtlasMergeObjectMap

    include :: forall x. PageElement leftScope x -> PageElement mergeScope AtlasMergePageCell
    include = leftMergeObject leftAtlas rightAtlas mergedAtlas

    hom =
      atlasHomFor AtlasObjectEquality AtlasObjectEquality
        (atlasMorphism
          (atlasMorphismAction
            witness
            leftAtlas
            mergedAtlas
            include
            (\source -> leftMergeAt leftAtlas rightAtlas mergedAtlas source (include source))
            (leftMergeArrow witness leftAtlas rightAtlas mergedAtlas)
            (mergeNaturalityProof leftAtlas rightAtlas mergedAtlas AtlasMergeLeft leftAtlas
              include (leftMergeAt leftAtlas rightAtlas mergedAtlas))))

    transposal =
      atlasTransposal
        (atlasWitness leftAtlas)
        hom
        (leftMergeObjectPreimage leftAtlas)
        (\source -> withAtlasTransposalElement (ownedTransposalElementRaw source) $ \occurrence ->
          withMergePageElementAt mergedAtlas (pageElementPage occurrence + 1) (pageElementPosition occurrence)
            (ownedTransposalElementAt mergedAtlas))
        (leftMergeOwnedPreimage leftAtlas . ownedTransposalElementRaw)
        (\source -> leftMergeInverse leftAtlas source
          (mapAtlasHomObject (atlasWitness leftAtlas) hom (ownedTransposalElementRaw source)))

-- | The canonical order-preserving inclusion of the right Atlas into its
-- merge. Its extent is sent to element 1 of merge page 1, after the left
-- extent.
-- ALIGN: MERGE-RIGHT-OBJECT-INSERTION.
-- ALIGN: MERGE-RIGHT-NATURALITY.
-- ALIGN: MERGE-RIGHT-INDEXED-COMPONENT.
-- ALIGN: MERGE-RIGHT-INDEXED-MEMBERSHIP.
-- ALIGN: MERGE-RIGHT-ARROW.
-- ALIGN: MERGE-RIGHT-MORPHISM.
-- ALIGN: MERGE-RIGHT-TRANSPOSAL.
-- ALIGN: MERGE-RIGHT-ORDER.
-- ALIGN: MERGE-RIGHT-ORDERED-TRANSPOSAL.
-- ALIGN: MERGE-RIGHT-MORPHISM-RANK.
-- ALIGN: MERGE-RIGHT-MORPHISM-INTERPRETATION.
-- ALIGN: MERGE-RIGHT-ORDERED-INTERPRETATION.
atlasMergeRightOrderedTransposal
  :: forall leftAtlasScope leftScope leftData leftOrigin leftFinal
      rightAtlasScope rightScope rightData rightOrigin rightFinal
      mergeAtlasScope mergeScope.
     Atlas leftAtlasScope leftScope leftData leftOrigin leftFinal
  -> Atlas rightAtlasScope rightScope rightData rightOrigin rightFinal
  -> Atlas mergeAtlasScope mergeScope AtlasMergeDatum () AtlasMergePageCell
  -> OrderedAtlasTransposal
       (AtlasObject rightAtlasScope rightScope rightData)
       (AtlasObject mergeAtlasScope mergeScope AtlasMergeDatum)
atlasMergeRightOrderedTransposal leftAtlas rightAtlas mergedAtlas =
  orderedAtlasTransposal transposal
    (mergeOrderProof (mapAtlasTransposalObject transposal) (rightMergeOrder leftAtlas rightAtlas))
  where
    witness = atlasObjectMap :: AtlasObjectMap RightAtlasMergeObjectMap

    include :: forall x. PageElement rightScope x -> PageElement mergeScope AtlasMergePageCell
    include = rightMergeObject leftAtlas rightAtlas mergedAtlas

    hom =
      atlasHomFor AtlasObjectEquality AtlasObjectEquality
        (atlasMorphism
          (atlasMorphismAction
            witness
            rightAtlas
            mergedAtlas
            include
            (\source -> rightMergeAt leftAtlas rightAtlas mergedAtlas source (include source))
            (rightMergeArrow witness leftAtlas rightAtlas mergedAtlas)
            (mergeNaturalityProof leftAtlas rightAtlas mergedAtlas AtlasMergeRight rightAtlas
              include (rightMergeAt leftAtlas rightAtlas mergedAtlas))))

    transposal =
      atlasTransposal
        (atlasWitness rightAtlas)
        hom
        (rightMergeObjectPreimage leftAtlas rightAtlas)
        (\source -> withAtlasTransposalElement (ownedTransposalElementRaw source) $ \occurrence ->
          withMergePageElementAt mergedAtlas (pageElementPage occurrence + 1)
            (rightMergePosition leftAtlas occurrence) (ownedTransposalElementAt mergedAtlas))
        (rightMergeOwnedPreimage leftAtlas rightAtlas . ownedTransposalElementRaw)
        (\source -> rightMergeInverse leftAtlas rightAtlas source
          (mapAtlasHomObject (atlasWitness rightAtlas) hom (ownedTransposalElementRaw source)))
