{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Two-page concatenation of stable-confederal data.
--
-- Concatenation first forms the flattened 'SequentialOperator' presentation,
-- then retains only its extent and final genuine page.  The canonical ordered
-- transposal returned by 'withConcatOrderedTransposal' includes those two
-- surviving pages back into the full sequential presentation.
module MapOperators.ConcatOperator
  ( ConcatOperatorValues
  , ConcatOperatorValue
  , concatValue
  , concatOperator
  , concatToSequential
  , withConcatOrderedTransposal
  , Concat (ConcatResult, concatOperands)
  ) where

import Atlas.Witness (AtlasObjectEquality (..))
import Atlas
  ( Atlas
  , AtlasMappedObject
  , AtlasObject
  , AtlasObjectMap
  , atlas
  , atlasCardinality
  , atlasDataAction
  , atlasDataAt
  , atlasFolio
  , atlasHomFor
  , atlasMorphism
  , atlasMorphismAction
  , atlasObjectMap
  , atlasPageElements
  , atlasWitness
  , mapAtlasData
  )
import AtlasConfederation
  ( AtlasConfederation
  , AtlasConfederationObject
  , MergedAtlasConfederationScope
  )
import AtlasSequence (AtlasSequenceDatum, AtlasSequencePageCell, withSequencePageElementAt)
import AtlasTransposal.Element.Ownership
  (OwnedAtlasTransposalElement, ownedTransposalElementAt, ownedTransposalElementRaw)
import PageElements.Ownership (withIndexedPageElement, ownedPageElement)
import AtlasTransposal
  ( AtlasTransposalElement
  , atlasTransposal
  , withAtlasTransposalElement
  )
import Data.Kind (Type)
import DomanialInsertion (DomanialInsertion, identityInsertion)
import Folio
  ( appendPage
  , folio
  , folioOriginToFinal
  , lastChain
  , originChain
  , originUnique
  , originValue
  )
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal
  , orderedAtlasTransposal
  )
import PageElements
  ( PageElement
  , PageElementArrow
  , arrowSource
  , arrowTarget
  , pageElementArrow
  )
import PageElements.Structure (PageElement (..))
import qualified Pagination
import MapOperators.SequentialOperator
  ( SequentialPresentation
  , SequentialOperatorValue
  , SequentialOperatorValues
  , sequentialOperator
  , sequentialValue
  , withSequentialPresentationAtlas
  , withSequentialAtlasTraversals
  )
import MapOperators.Internal
  ( forgetStableConfederalDataWrapper
  , wrapStableConfederalData
  )
import StableConfederalData
  ( StableConfederalData
  , StableConfederalDataHom
  , StableConfederalDataValue
  )

-- | Defunctionalized carrier for a sequential value whose Atlas presentation
-- is collapsed to its extent and final genuine page.
data ConcatOperatorValues (left :: Type) (right :: Type)

type role ConcatOperatorValue nominal nominal nominal
newtype ConcatOperatorValue left right object =
  ConcatOperatorValue (SequentialOperatorValue left right object)

type instance
  StableConfederalDataValue (ConcatOperatorValues left right) object =
    ConcatOperatorValue left right object

-- | Introduce a concatenation value using the same Day-convolution carrier as
-- the sequential operator.
concatValue
  :: (SequentialPresentation left, SequentialPresentation right)
  => AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> StableConfederalDataValue
       left (AtlasConfederationObject leftScope leftIndex)
  -> StableConfederalDataValue
       right (AtlasConfederationObject rightScope rightIndex)
  -> ConcatOperatorValue
       left
       right
       (AtlasConfederationObject
         (MergedAtlasConfederationScope leftScope rightScope)
         (Either leftIndex rightIndex))
concatValue left right leftValue rightValue =
  ConcatOperatorValue
    (sequentialValue left right leftValue rightValue)

-- | Form concatenated stable-confederal data.  Its presheaf action is exactly
-- the sequential action; only the representing Atlas presentation differs.
concatOperator
  :: (SequentialPresentation left, SequentialPresentation right)
  => StableConfederalData left
  -> StableConfederalData right
  -> StableConfederalData (ConcatOperatorValues left right)
concatOperator left right =
  wrapStableConfederalData sequenced unwrap ConcatOperatorValue
  where
    sequenced = sequentialOperator left right
    unwrap (ConcatOperatorValue value) = value

-- | Forget the two-page presentation and retain the underlying sequential
-- value.
concatToSequential
  :: (SequentialPresentation left, SequentialPresentation right)
  => StableConfederalData left
  -> StableConfederalData right
  -> StableConfederalDataHom
       (ConcatOperatorValues left right)
       (SequentialOperatorValues left right)
concatToSequential left right =
  forgetStableConfederalDataWrapper
    (concatOperator left right)
    (sequentialOperator left right)
    unwrap
  where
    unwrap (ConcatOperatorValue value) = value

-- Restore the full sequential trace at the retained page. A collapsed trace
-- has only two entries, even when the sequential final page is deeper.
-- Rejected raw lookup positions retain the original structural mapping.
sequenceElement
  :: Atlas
       sequenceAtlasScope
       sequenceScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> PageElement concatScope object
  -> PageElement sequenceScope object
sequenceElement sequenceAtlas
    (PageElement sourcePage position trace cell) =
  let sequencePage =
        if sourcePage == 0
          then 0
          else atlasCardinality sequenceAtlas - 1
  in case withIndexedPageElement (atlasPageElements sequenceAtlas) sequencePage position
       (\_ owned -> case ownedPageElement owned of
          PageElement page targetPosition targetTrace targetCell ->
            PageElement page targetPosition targetTrace targetCell) of
       Just target -> target
       Nothing -> PageElement sequencePage position trace cell

concatDataMap
  :: Atlas
       sequenceAtlasScope
       sequenceScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> PageElementArrow concatScope source target
  -> DomanialInsertion
       (AtlasSequenceDatum source)
       (AtlasSequenceDatum target)
concatDataMap sequenceAtlas sourceArrow =
  mapAtlasData sequenceAtlas
    (pageElementArrow
      (sequenceElement sequenceAtlas (arrowSource sourceArrow))
      (sequenceElement sequenceAtlas (arrowTarget sourceArrow)))

withCollapsedSequenceAtlas
  :: Atlas
       sequenceAtlasScope
       sequenceScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> (forall concatAtlasScope concatScope.
       Atlas
         concatAtlasScope
         concatScope
         AtlasSequenceDatum
         ()
         AtlasSequencePageCell
       -> result)
  -> result
withCollapsedSequenceAtlas sequenceAtlas useConcat =
  let pages = atlasFolio sequenceAtlas
      collapsedPages =
        appendPage
          (folio
            (originChain pages)
            (originValue pages)
            (originUnique pages))
          (lastChain pages)
          (folioOriginToFinal pages)
  in Pagination.pagination collapsedPages $ \collapsedPagination ->
      atlas
        collapsedPagination
        (atlasDataAction (Pagination.paginationPageElements collapsedPagination)
          (atlasDataAt sequenceAtlas . sequenceElement sequenceAtlas)
          (concatDataMap sequenceAtlas))
        (\_ _ -> ())
        (\_ _ _ _ -> ())
        (\_ _ _ _ -> ())
        (\_ _ _ _ _ _ _ -> ())
        useConcat

data ConcatSequenceObjectMap

type instance
  AtlasMappedObject ConcatSequenceObjectMap sourceObject = sourceObject

concatObjectPreimage
  :: Atlas
       concatAtlasScope
       concatScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> Atlas
       sequenceAtlasScope
       sequenceScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> AtlasTransposalElement
       (AtlasObject
         sequenceAtlasScope sequenceScope AtlasSequenceDatum)
  -> Maybe
       (AtlasTransposalElement
         (AtlasObject concatAtlasScope concatScope AtlasSequenceDatum))
concatObjectPreimage concatAtlas sequenceAtlas target =
  fmap ownedTransposalElementRaw (concatOwnedObjectPreimage concatAtlas sequenceAtlas target)

concatOwnedObjectPreimage
  :: Atlas
       concatAtlasScope
       concatScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> Atlas
       sequenceAtlasScope
       sequenceScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> AtlasTransposalElement
       (AtlasObject
         sequenceAtlasScope sequenceScope AtlasSequenceDatum)
  -> Maybe
       (OwnedAtlasTransposalElement
         (AtlasObject concatAtlasScope concatScope AtlasSequenceDatum))
concatOwnedObjectPreimage concatAtlas sequenceAtlas target =
  withAtlasTransposalElement target $ \targetElement ->
    let targetPage = pageElementPage targetElement
        finalPage = atlasCardinality sequenceAtlas - 1
        concatPage
          | targetPage == 0 = Just 0
          | targetPage == finalPage = Just 1
          | otherwise = Nothing
    in do
      sourcePage <- concatPage
      withIndexedPageElement (atlasPageElements concatAtlas) sourcePage
        (pageElementPosition targetElement) $ \_ owned ->
          ownedTransposalElementAt concatAtlas owned

concatOrderedTransposal
  :: Atlas
       concatAtlasScope
       concatScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> Atlas
       sequenceAtlasScope
       sequenceScope
       AtlasSequenceDatum
       ()
       AtlasSequencePageCell
  -> OrderedAtlasTransposal
       (AtlasObject concatAtlasScope concatScope AtlasSequenceDatum)
       (AtlasObject sequenceAtlasScope sequenceScope AtlasSequenceDatum)
concatOrderedTransposal concatAtlas sequenceAtlas =
  orderedAtlasTransposal transposal (\_ _ -> ())
  where
    hom =
      atlasHomFor AtlasObjectEquality AtlasObjectEquality
        (atlasMorphism
          (atlasMorphismAction
            (atlasObjectMap :: AtlasObjectMap ConcatSequenceObjectMap)
            concatAtlas
            sequenceAtlas
            (sequenceElement sequenceAtlas)
            (const identityInsertion)
            (\_ _ -> ())
            (\_ _ -> ())))

    transposal =
      atlasTransposal
        (atlasWitness concatAtlas)
        hom
        (concatObjectPreimage concatAtlas sequenceAtlas)
        (\source -> withAtlasTransposalElement (ownedTransposalElementRaw source) $ \element ->
          let targetPage = if pageElementPage element == 0 then 0 else atlasCardinality sequenceAtlas - 1
          in withSequencePageElementAt sequenceAtlas targetPage (pageElementPosition element)
            (ownedTransposalElementAt sequenceAtlas))
        (concatOwnedObjectPreimage concatAtlas sequenceAtlas . ownedTransposalElementRaw)
        (const ())

-- | Evaluate concatenation.  The first Atlas is the full sequential
-- presentation, the second is its two-page collapse, and the arrow includes
-- the collapse into the full presentation by mapping page 1 to the latter's
-- final genuine page.
withConcatOrderedTransposal
  :: (SequentialPresentation left, SequentialPresentation right)
  => ConcatOperatorValue left right object
  -> (forall sequenceAtlasScope sequenceScope
             concatAtlasScope concatScope.
       Atlas
         sequenceAtlasScope
         sequenceScope
         AtlasSequenceDatum
         ()
         AtlasSequencePageCell
       -> Atlas
            concatAtlasScope
            concatScope
            AtlasSequenceDatum
            ()
            AtlasSequencePageCell
       -> OrderedAtlasTransposal
            (AtlasObject concatAtlasScope concatScope AtlasSequenceDatum)
            (AtlasObject
              sequenceAtlasScope sequenceScope AtlasSequenceDatum)
       -> result)
  -> result
withConcatOrderedTransposal (ConcatOperatorValue value) useConcat =
  withSequentialAtlasTraversals value $ \sequenceAtlas _ ->
    withCollapsedSequenceAtlas sequenceAtlas $ \concatAtlas ->
      useConcat
        sequenceAtlas
        concatAtlas
        (concatOrderedTransposal concatAtlas sequenceAtlas)

-- Concatenation is opaque when used as one operand of another sequential
-- expression: its already-collapsed Atlas contributes as a single member.
instance {-# OVERLAPPING #-}
    (SequentialPresentation left, SequentialPresentation right) =>
    SequentialPresentation (ConcatOperatorValues left right) where
  withSequentialPresentationAtlas _ value useAtlas =
    withConcatOrderedTransposal value $ \_ concatAtlas _ ->
      useAtlas concatAtlas

-- | Values that admit ordered concatenation. The associated result lets
-- domain types refine a concat with additional capabilities, while stable-
-- confederal data retains the ordinary map-making result.
class Concat left right where
  type ConcatResult left right :: Type
  concatOperands :: left -> right -> ConcatResult left right

instance
    (SequentialPresentation left, SequentialPresentation right) =>
    Concat
      (StableConfederalData left)
      (StableConfederalData right) where
  type ConcatResult
      (StableConfederalData left)
      (StableConfederalData right) =
        StableConfederalData (ConcatOperatorValues left right)
  concatOperands = concatOperator
