{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden implementation of the category of Atlas transposals.
--
-- This is the Haskell presentation of Lean's @AtlTrap@: objects are unchanged
-- from 'Atlas', while arrows are restricted by an executable left inverse for
-- their action on Atlas elements.
module AtlasTransposal.Internal
  ( AtlasTransposal
  , AtlasTransposalElement
  , atlasTransposalElement
  , atlasTransposalElementValid
  , withAtlasTransposalElement
  , atlasTransposalElementLT
  , atlasTransposalOrderAgrees
  , atlasTransposal
  , atlasTransposalHom, atlasTransposalHomOwned, atlasTransposalHomObjects, identityAtlasTransposalHomObject
  , atlasTransposalSourceValid
  , atlasTransposalPathValid, atlasTransposalPathSource
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasHomSourceOwner, atlasHomTargetOwner
  , atlasHomSourceAgrees, atlasHomTargetAgrees, atlasHomMiddleValid, atlasHomNextSourceValid
  , atlasHomTargetWitness
  , atlasTransposalTargetWitness, atlasTransposalMapValid
  , atlasTransposalOwnedPath, atlasTransposalComposeOwned
  , atlasHomSourceValid, atlasHomTargetValid, mapAtlasHomObject
  , mapAtlasTransposalObject
  , atlasTransposalPreimage
  , atlasTransposalLeftInverse
  , identityAtlasTransposal
  , identityAtlasTransposalRetains
  , composeAtlasTransposals
  , atlasTransposalLeftIdentity, atlasTransposalRightIdentity, atlasTransposalAssociativity
  , composeAtlasTransposalsRetains
  , atlasTransposalPagination
  , mapAtlasTransposalElement
  , mapAtlasTransposalArrow
  , mapAtlasTransposalData
  ) where

import Atlas
  ( AtlasHom
  , AtlasMorphismImage
  , materializedImageSource, materializedImageSourceOwner, materializedImageTargetOwner
  , AtlasObjectAtlasScope
  , AtlasObjectCellData
  , AtlasObjectPaginationScope
  , AtlasWitness
  , atlasHomPagination
  , mapAtlasHomArrow
  , mapAtlasHomData
  , mapAtlasHomElement
  )
import AtlasTransposal.Primitive.Internal (primitiveAtlasTransposal)
import AtlasTransposal.Syntax.Internal
  ( AtlasTransposal
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasTransposalTargetWitness, atlasTransposalComposeOwned
  , atlasTransposalSourceValid, atlasTransposalPathValid, atlasTransposalPathSource
  , mapAtlasTransposalObject, atlasTransposalPreimage
  , atlasTransposalLeftInverse, identityAtlasTransposal, identityAtlasTransposalRetains
  , composeAtlasTransposals, composeAtlasTransposalsRetains
  , atlasTransposalLeftIdentity, atlasTransposalRightIdentity, atlasTransposalAssociativity
  , atlasTransposalHom, atlasTransposalHomOwned, atlasTransposalHomObjects, identityAtlasTransposalHomObject )
import qualified AtlasTransposal.Syntax.Internal as Syntax (atlasTransposalMapValid, atlasTransposalOwnedPath)
import AtlasTransposal.Element.Internal
  (AtlasTransposalElement, TransposalElementData (..))
import AtlasTransposal.Element.Ownership
  (OwnedAtlasTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalPreimageRaw)
import AtlasTransposal.Element (transposalElementSource, transposalWitnessElementValid, transposalWitnessDomainsAgree)
import Atlas.Materialization (sourceAtlasWitness, targetAtlasWitness, materializeAtlasHom, symbolicHomOwners)
import Atlas.Witness (atlasWitnessOwner,
  atlasWitnessElementValid, normalizeAtlasWitnessElement, atlasWitnessNormalizeValid)
import AtlasTransposal.Action (transposalAction)
import AtlasTransposal.Objects
  ( transposalObjectsMap, withTransposalObjects, atlasHomWitnessObjectsAgree
  , atlasHomTargetWitness, homTransposalObjects, homTransposalObjectsRetains
  , atlasHomSourceOwner, atlasHomTargetOwner, atlasHomSourceValid, atlasHomTargetValid, mapAtlasHomObject )
import DatraOrdinal (ordinalLT)
import PageElements
  ( PageElement
  , PageElementArrow
  , pageElementPage
  )
import Pagination (PaginationMorphism, SomePageElementArrow)
import PageElements.Structure (positionAtPage, SomePageElement (..))

-- | Normalize a raw occurrence against the actual witnessed Atlas. The raw
-- result is retained even when the source lies outside that owner's domain.
-- ALIGN: ATLAS-TRANSPOSE-ELEMENT-EQUIVALENCE.
-- ALIGN: ATLAS-TRANSPOSAL-WITNESSED-ELEMENT.
{-@ atlasTransposalElement :: witness:AtlasWitness atlasObject
      -> source:PageElement (AtlasObjectPaginationScope atlasObject) object
      -> {result:AtlasTransposalElement atlasObject |
           transposalElementSource result == SomePageElement (normalizeAtlasWitnessElement witness source)
           && (atlasWitnessElementValid witness source => atlasTransposalElementValid witness result)} @-}
atlasTransposalElement
  :: AtlasWitness atlasObject
  -> PageElement (AtlasObjectPaginationScope atlasObject) object
  -> AtlasTransposalElement atlasObject
atlasTransposalElement witness source =
  atlasWitnessNormalizeValid witness source `seq`
    AtlasTransposalElement (normalizeAtlasWitnessElement witness source)

{-@ reflect atlasTransposalElementValid @-}
atlasTransposalElementValid :: AtlasWitness atlasObject -> AtlasTransposalElement atlasObject -> Bool
atlasTransposalElementValid witness element = transposalWitnessElementValid witness element

-- | Preserve owning membership through an accepted native syntax tree.
{-@ atlasTransposalMapValid :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> element:{AtlasTransposalElement source |
           atlasTransposalElementValid witness element && atlasTransposalPathValid arrow element}
      -> {atlasTransposalElementValid (atlasTransposalTargetWitness witness arrow)
           (mapAtlasTransposalObject arrow element)} @-}
atlasTransposalMapValid :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
atlasTransposalMapValid witness arrow source = Syntax.atlasTransposalMapValid witness arrow source

{-@ atlasTransposalOwnedPath :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> source:{AtlasTransposalElement source | atlasTransposalElementValid witness source}
      -> {atlasTransposalPathValid arrow source} @-}
atlasTransposalOwnedPath :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
atlasTransposalOwnedPath witness arrow source = Syntax.atlasTransposalOwnedPath witness arrow source

-- | Eliminate the existential cell identity of an Atlas element.
withAtlasTransposalElement
  :: TransposalElementData a s d
  -> (forall object.
        PageElement s object
        -> result)
  -> result
withAtlasTransposalElement (AtlasTransposalElement element) useElement =
  useElement element

-- | The strict Atlas order on genuine elements. The elements have already
-- been normalized, so this is Lean's @elementLT@: transport both cells to
-- their common earliest page and compare their positions there.
{-@ reflect atlasTransposalElementLT @-}
-- ALIGN: ATLAS-ORDER-INTERPRETATION.
atlasTransposalElementLT
  :: TransposalElementData a s d
  -> TransposalElementData a s d
  -> Bool
atlasTransposalElementLT
    (AtlasTransposalElement left)
    (AtlasTransposalElement right) =
  let commonPage = min (pageElementPage left) (pageElementPage right)
  in case
      ( positionAtPage commonPage left
      , positionAtPage commonPage right
      ) of
        (Just leftPosition, Just rightPosition) ->
          ordinalLT leftPosition rightPosition
        _ -> False

-- | Changing the Atlas or datum carrier cannot change the order of the same
-- complete page occurrences.
-- ALIGN: ATLAS-TRANSPOSAL-ORDER-OCCURRENCES.
{-@ atlasTransposalOrderAgrees :: left:TransposalElementData a s d
      -> right:TransposalElementData a s d
      -> mappedLeft:{TransposalElementData b s e |
           transposalElementSource mappedLeft == transposalElementSource left}
      -> mappedRight:{TransposalElementData b s e |
           transposalElementSource mappedRight == transposalElementSource right}
      -> {atlasTransposalElementLT left right == atlasTransposalElementLT mappedLeft mappedRight} @-}
atlasTransposalOrderAgrees :: TransposalElementData a s d -> TransposalElementData a s d
  -> TransposalElementData b s e -> TransposalElementData b s e -> ()
atlasTransposalOrderAgrees (AtlasTransposalElement _) (AtlasTransposalElement _)
    (AtlasTransposalElement _) (AtlasTransposalElement _) = ()

-- | Transfer owning membership only after identifying the complete owners.
-- ALIGN: ATLAS-TRANSPOSAL-WITNESSED-SOURCE.
{-@ atlasHomSourceAgrees :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | atlasHomSourceOwner witness hom == atlasWitnessOwner witness}
      -> element:AtlasTransposalElement source
      -> {atlasTransposalElementValid witness element <=> atlasHomSourceValid witness hom element} @-}
atlasHomSourceAgrees :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source -> ()
atlasHomSourceAgrees witness hom _ =
  transposalWitnessDomainsAgree witness (sourceAtlasWitness witness hom)

-- | The materialized target domain is the witnessed middle domain.
{-@ atlasHomTargetAgrees :: sourceWitness:AtlasWitness source -> hom:AtlasHom source target
      -> targetWitness:{AtlasWitness target | atlasWitnessOwner targetWitness == atlasHomTargetOwner sourceWitness hom}
      -> element:AtlasTransposalElement target
      -> {atlasTransposalElementValid targetWitness element <=> atlasHomTargetValid sourceWitness hom element} @-}
atlasHomTargetAgrees :: AtlasWitness source -> AtlasHom source target -> AtlasWitness target
  -> AtlasTransposalElement target -> ()
atlasHomTargetAgrees sourceWitness hom targetWitness _ =
  transposalWitnessDomainsAgree targetWitness (targetAtlasWitness sourceWitness hom)

-- | Propagate source membership across the actual middle allocation.
-- ALIGN: ATLAS-TRANSPOSAL-MIDDLE-DOMAIN.
{-@ atlasHomMiddleValid :: sourceWitness:AtlasWitness source
      -> first:{AtlasHom source middle | HomCompatible sourceWitness first
           && atlasHomSourceOwner sourceWitness first == atlasWitnessOwner sourceWitness}
      -> middleWitness:{AtlasWitness middle | atlasWitnessOwner middleWitness == atlasHomTargetOwner sourceWitness first}
      -> second:{AtlasHom middle target | atlasHomSourceOwner middleWitness second == atlasWitnessOwner middleWitness}
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalElementValid sourceWitness sourceElement}
      -> {atlasHomSourceValid middleWitness second (mapAtlasHomObject sourceWitness first sourceElement)} @-}
atlasHomMiddleValid :: AtlasWitness source -> AtlasHom source middle -> AtlasWitness middle -> AtlasHom middle target
  -> AtlasTransposalElement source -> ()
atlasHomMiddleValid sourceWitness first middleWitness second source =
  atlasHomSourceAgrees sourceWitness first source `seq`
  let middle = mapAtlasHomObject sourceWitness first source
  in atlasHomTargetAgrees sourceWitness first middleWitness middle `seq`
    atlasHomSourceAgrees middleWitness second middle

-- | Obtain the middle witness from the first materialization itself.
-- ALIGN: ATLAS-TRANSPOSAL-DERIVED-MIDDLE-DOMAIN.
{-@ atlasHomNextSourceValid :: sourceWitness:AtlasWitness source
      -> first:{AtlasHom source middle | HomCompatible sourceWitness first
           && atlasHomSourceOwner sourceWitness first == atlasWitnessOwner sourceWitness}
      -> second:{AtlasHom middle target |
           atlasHomSourceOwner (atlasHomTargetWitness sourceWitness first) second == atlasHomTargetOwner sourceWitness first}
      -> sourceElement:{AtlasTransposalElement source | atlasTransposalElementValid sourceWitness sourceElement}
      -> {atlasHomSourceValid (atlasHomTargetWitness sourceWitness first) second
           (mapAtlasHomObject sourceWitness first sourceElement)} @-}
atlasHomNextSourceValid :: AtlasWitness source -> AtlasHom source middle -> AtlasHom middle target
  -> AtlasTransposalElement source -> ()
atlasHomNextSourceValid sourceWitness first second source =
  atlasHomMiddleValid sourceWitness first (atlasHomTargetWitness sourceWitness first) second source

-- | Restrict an Atlas arrow to a transposal.
--
-- The final argument certifies, for every accepted @sourceElement@, that
--
-- @
-- preimage (mapAtlasTransposalObject result sourceElement)
--   == Just sourceElement
-- @
--
-- This is the same proof boundary used by 'DomanialInsertion': the executable
-- preimage makes the injectivity condition compositional and testable.
{-@
atlasTransposal
  :: sourceWitness:AtlasWitness source
  -> hom:{AtlasHom source target | HomCompatible sourceWitness hom
       && atlasHomSourceOwner sourceWitness hom == atlasWitnessOwner sourceWitness}
  -> objectPreimage:(targetElement:AtlasTransposalElement target
       -> Maybe ({sourceElement:AtlasTransposalElement source |
            atlasHomTargetValid sourceWitness hom targetElement => atlasHomSourceValid sourceWitness hom sourceElement}))
  -> ownedForward:(source:{OwnedAtlasTransposalElement source |
         ownedTransposalElementOwner source == atlasWitnessOwner sourceWitness}
       -> {target:OwnedAtlasTransposalElement target |
            ownedTransposalElementOwner target == atlasHomTargetOwner sourceWitness hom
            && ownedTransposalElementRaw target == mapAtlasHomObject sourceWitness hom (ownedTransposalElementRaw source)})
  -> ownedBackward:(target:{OwnedAtlasTransposalElement target |
         ownedTransposalElementOwner target == atlasHomTargetOwner sourceWitness hom}
       -> {result:Maybe ({source:OwnedAtlasTransposalElement source |
            ownedTransposalElementOwner source == atlasWitnessOwner sourceWitness}) |
            ownedTransposalPreimageRaw result == objectPreimage (ownedTransposalElementRaw target)})
  -> (sourceElement:{OwnedAtlasTransposalElement source |
         ownedTransposalElementOwner sourceElement == atlasWitnessOwner sourceWitness}
       -> {objectPreimage (mapAtlasHomObject sourceWitness hom (ownedTransposalElementRaw sourceElement))
            == Just (ownedTransposalElementRaw sourceElement)})
  -> {result:AtlasTransposal source target |
       atlasTransposalOwnersCompatible result
       && atlasTransposalHom result == hom
       && atlasTransposalSourceOwner result == Just (atlasWitnessOwner sourceWitness)
       && atlasTransposalTargetOwner result == Just (atlasHomTargetOwner sourceWitness hom)
       && atlasTransposalSourceValid result == atlasHomSourceValid sourceWitness hom
       && atlasTransposalPathValid result == atlasHomSourceValid sourceWitness hom
       && mapAtlasTransposalObject result == mapAtlasHomObject sourceWitness hom
       && atlasTransposalPreimage result == objectPreimage}
@-}
-- ALIGN: ATLAS-TRANSPOSAL-INJECTIVITY.
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-OWNERS.
atlasTransposal
  :: AtlasWitness source
  -> AtlasHom source target
  -> (AtlasTransposalElement target -> Maybe (AtlasTransposalElement source))
  -> (OwnedAtlasTransposalElement source -> OwnedAtlasTransposalElement target)
  -> (OwnedAtlasTransposalElement target -> Maybe (OwnedAtlasTransposalElement source))
  -> (OwnedAtlasTransposalElement source -> ())
  -> AtlasTransposal source target
atlasTransposal sourceWitness hom objectPreimage ownedForward ownedBackward leftInverse =
  materializeAtlasHom sourceWitness hom `seq` symbolicHomOwners sourceWitness hom `seq`
  let objects = homTransposalObjects sourceWitness hom
  in homTransposalObjectsRetains sourceWitness hom `seq` withTransposalObjects objects $ \sourceOwner targetOwner _ ->
    primitiveAtlasTransposal hom
      (transposalAction sourceOwner targetOwner
        (transposalObjectsMap objects) objectPreimage ownedForward ownedBackward leftInverse)
      (\witness source -> atlasHomWitnessObjectsAgree sourceWitness witness hom source)

-- | Recover the underlying pagination morphism through the inclusion.
-- ALIGN: ATLAS-TRANSPOSAL-PAGINATION.
{-@ opaque-reflect atlasHomPagination @-}
{-@ reflect atlasTransposalPagination @-}
{-@ atlasTransposalPagination :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> {result:PaginationMorphism (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target) |
           result == atlasHomPagination witness (atlasTransposalHom arrow)} @-}
atlasTransposalPagination
  :: AtlasWitness source
  -> AtlasTransposal source target
  -> PaginationMorphism
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
atlasTransposalPagination sourceWitness transposal =
  atlasHomPagination sourceWitness (atlasTransposalHom transposal)

-- | Apply the included Atlas arrow to a padded page element.
-- ALIGN: ATLAS-TRANSPOSAL-PAGE-ELEMENT.
{-@ opaque-reflect mapAtlasHomElement @-}
{-@ reflect mapAtlasTransposalElement @-}
{-@ mapAtlasTransposalElement :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> cell:PageElement (AtlasObjectPaginationScope source) object
      -> {result:SomePageElement (AtlasObjectPaginationScope target) |
           result == mapAtlasHomElement witness (atlasTransposalHom arrow) cell} @-}
mapAtlasTransposalElement
  :: AtlasWitness source
  -> AtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> SomePageElement (AtlasObjectPaginationScope target)
mapAtlasTransposalElement sourceWitness transposal cell =
  mapAtlasHomElement sourceWitness (atlasTransposalHom transposal) cell

-- | Apply the included Atlas arrow to a page-element arrow.
-- ALIGN: ATLAS-TRANSPOSAL-PAGE-ARROW.
{-@ opaque-reflect mapAtlasHomArrow @-}
{-@ reflect mapAtlasTransposalArrow @-}
{-@ mapAtlasTransposalArrow :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> edge:PageElementArrow (AtlasObjectPaginationScope source) left right
      -> {result:SomePageElementArrow (AtlasObjectPaginationScope target) |
           result == mapAtlasHomArrow witness (atlasTransposalHom arrow) edge} @-}
mapAtlasTransposalArrow
  :: AtlasWitness source
  -> AtlasTransposal source target
  -> PageElementArrow
       (AtlasObjectPaginationScope source) sourceObject targetObject
  -> SomePageElementArrow (AtlasObjectPaginationScope target)
mapAtlasTransposalArrow sourceWitness transposal edge =
  mapAtlasHomArrow sourceWitness (atlasTransposalHom transposal) edge

-- | Apply the included Atlas arrow to a cell and its dependent datum.
-- ALIGN: ATLAS-TRANSPOSAL-DATA-IMAGE.
-- ALIGN: ATLAS-TRANSPOSAL-DATA-IMAGE-EXACT.
{-@ opaque-reflect mapAtlasTransposalData @-}
{-@ mapAtlasTransposalData :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner witness
           && materializedImageTargetOwner image
                == atlasWitnessOwner (atlasTransposalTargetWitness witness arrow)
           && image == mapAtlasHomData witness (atlasTransposalHom arrow) occurrence} @-}
mapAtlasTransposalData
  :: AtlasWitness source
  -> AtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) sourceObject
  -> AtlasMorphismImage
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
       sourceObject
mapAtlasTransposalData sourceWitness transposal source =
  atlasTransposalHomOwned sourceWitness transposal `seq`
  mapAtlasHomData sourceWitness (atlasTransposalHom transposal) source
