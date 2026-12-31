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
  , AtlasMappedObject
  , AtlasObject
  , AtlasObjectMap
  , atlasFolio
  , atlasHomFor
  , atlasMorphism
  , atlasMorphismAction
  , atlasObjectMap
  , atlasWitness
  )
import AtlasMerge.Data
  ( AtlasMergeSide (..)
  , AtlasMergeDatum
  , atlasMergeDatumSide
  , atlasMergeDatumRank
  )
import AtlasMerge.Source (mergeComponent)
import AtlasMerge.Inclusion (leftMergeElement, rightMergeElement, rightMergePosition, withMergePageElementAt)
import AtlasMerge.Page (AtlasMergePageCell)
import AtlasMerge.Assembly (atlasMergeLength, atlasMergeFolio)
import AtlasMerge.Action (atlasMerge)
import AtlasTransposal.Element.Ownership
  ( OwnedAtlasTransposalElement, ownedTransposalElementAt, ownedTransposalElementRaw
  , indexedOwnedTransposal, ownedTransposalPreimageRaw )
import AtlasTransposal
  ( AtlasTransposalElement
  , atlasTransposal
  , withAtlasTransposalElement
  )
import DatraOrdinal (subtractOrdinal)
import PageElements (folioPageOrderType)
import PageElements.Structure (PageElement (..))
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal
  , orderedAtlasTransposal
  )

-- | Type-level object actions for the two canonical inclusions into an Atlas
-- merge. Every input cell lands on the corresponding non-origin merge cell.
data LeftAtlasMergeObjectMap
data RightAtlasMergeObjectMap

type instance
  AtlasMappedObject LeftAtlasMergeObjectMap sourceObject =
    AtlasMergePageCell

type instance
  AtlasMappedObject RightAtlasMergeObjectMap sourceObject =
    AtlasMergePageCell

-- ALIGN: MERGE-LEFT-OBJECT-ROUNDTRIP.
-- ALIGN: MERGE-LEFT-OBJECT-INVERSE-SOUND.
-- ALIGN: MERGE-LEFT-OBJECT-OPPOSITE-REJECT.
-- ALIGN: MERGE-LEFT-NORMALIZED-OBJECT-ROUNDTRIP.
leftMergeObjectPreimage
  :: Atlas leftAtlasScope leftScope leftData leftOrigin leftFinal
  -> AtlasTransposalElement
       (AtlasObject mergeAtlasScope mergeScope AtlasMergeDatum)
  -> Maybe
       (AtlasTransposalElement
         (AtlasObject leftAtlasScope leftScope leftData))
leftMergeObjectPreimage leftAtlas target =
  ownedTransposalPreimageRaw (leftMergeOwnedPreimage leftAtlas target)

-- ALIGN: MERGE-LEFT-OWNED-PREIMAGE.
leftMergeOwnedPreimage
  :: Atlas leftAtlasScope leftScope leftData leftOrigin leftFinal
  -> AtlasTransposalElement
       (AtlasObject mergeAtlasScope mergeScope AtlasMergeDatum)
  -> Maybe
       (OwnedAtlasTransposalElement
         (AtlasObject leftAtlasScope leftScope leftData))
leftMergeOwnedPreimage leftAtlas target =
  withAtlasTransposalElement target $ \targetElement ->
    if pageElementPage targetElement == 0
      then Nothing
      else indexedOwnedTransposal leftAtlas
        (pageElementPage targetElement - 1) (pageElementPosition targetElement)

-- ALIGN: MERGE-RIGHT-OBJECT-ROUNDTRIP.
-- ALIGN: MERGE-RIGHT-OBJECT-INVERSE-SOUND.
-- ALIGN: MERGE-RIGHT-OBJECT-OPPOSITE-REJECT.
-- ALIGN: MERGE-RIGHT-NORMALIZED-OBJECT-ROUNDTRIP.
rightMergeObjectPreimage
  :: Atlas leftAtlasScope leftScope leftData leftOrigin leftFinal
  -> Atlas rightAtlasScope rightScope rightData rightOrigin rightFinal
  -> AtlasTransposalElement
       (AtlasObject mergeAtlasScope mergeScope AtlasMergeDatum)
  -> Maybe
       (AtlasTransposalElement
         (AtlasObject rightAtlasScope rightScope rightData))
rightMergeObjectPreimage leftAtlas rightAtlas target =
  ownedTransposalPreimageRaw (rightMergeOwnedPreimage leftAtlas rightAtlas target)

-- ALIGN: MERGE-RIGHT-OWNED-PREIMAGE.
rightMergeOwnedPreimage
  :: Atlas leftAtlasScope leftScope leftData leftOrigin leftFinal
  -> Atlas rightAtlasScope rightScope rightData rightOrigin rightFinal
  -> AtlasTransposalElement
       (AtlasObject mergeAtlasScope mergeScope AtlasMergeDatum)
  -> Maybe
       (OwnedAtlasTransposalElement
         (AtlasObject rightAtlasScope rightScope rightData))
rightMergeOwnedPreimage leftAtlas rightAtlas target =
  withAtlasTransposalElement target $ \targetElement ->
    if pageElementPage targetElement == 0
      then Nothing
      else do
        let sourcePage = pageElementPage targetElement - 1
            leftWidth = folioPageOrderType (atlasFolio leftAtlas) sourcePage
        sourcePosition <- subtractOrdinal leftWidth (pageElementPosition targetElement)
        indexedOwnedTransposal rightAtlas sourcePage sourcePosition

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
  orderedAtlasTransposal transposal (\_ _ -> ())
  where
    hom =
      atlasHomFor AtlasObjectEquality AtlasObjectEquality
        (atlasMorphism
          (atlasMorphismAction
            (atlasObjectMap :: AtlasObjectMap LeftAtlasMergeObjectMap)
            leftAtlas
            mergedAtlas
            (leftMergeElement leftAtlas rightAtlas mergedAtlas)
            (mergeComponent AtlasMergeLeft leftAtlas)
            (\_ _ -> ())
            (\_ _ -> ())))

    transposal =
      atlasTransposal
        (atlasWitness leftAtlas)
        hom
        (leftMergeObjectPreimage leftAtlas)
        (\source -> withAtlasTransposalElement (ownedTransposalElementRaw source) $ \occurrence ->
          withMergePageElementAt mergedAtlas (pageElementPage occurrence + 1) (pageElementPosition occurrence)
            (ownedTransposalElementAt mergedAtlas))
        (leftMergeOwnedPreimage leftAtlas . ownedTransposalElementRaw)
        (const ())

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
  orderedAtlasTransposal transposal (\_ _ -> ())
  where
    hom =
      atlasHomFor AtlasObjectEquality AtlasObjectEquality
        (atlasMorphism
          (atlasMorphismAction
            (atlasObjectMap :: AtlasObjectMap RightAtlasMergeObjectMap)
            rightAtlas
            mergedAtlas
            (rightMergeElement leftAtlas rightAtlas mergedAtlas)
            (mergeComponent AtlasMergeRight rightAtlas)
            (\_ _ -> ())
            (\_ _ -> ())))

    transposal =
      atlasTransposal
        (atlasWitness rightAtlas)
        hom
        (rightMergeObjectPreimage leftAtlas rightAtlas)
        (\source -> withAtlasTransposalElement (ownedTransposalElementRaw source) $ \occurrence ->
          withMergePageElementAt mergedAtlas (pageElementPage occurrence + 1)
            (rightMergePosition leftAtlas occurrence) (ownedTransposalElementAt mergedAtlas))
        (rightMergeOwnedPreimage leftAtlas rightAtlas . ownedTransposalElementRaw)
        (const ())
