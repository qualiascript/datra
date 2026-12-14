{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=64" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | Native coalition-to-inclusion assembly under the actual Atlas owners.
module DomanialInclusion.LiquidInternal
  ( onePageCoverage, dominionCoverage, dominionAtlasMap
  , dominionCoalitionElement, coalitionValue, dominionCoalitionUnit
  , dominionCoalitionReconstruct, dominionCoalitionCounit
  , coaDomIncIso, coaDomIncIsoLeftInverse, coaDomIncIsoRightInverse
  , coalitionToDominionTransversal, coalitionToDominionConstruction ) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasPageElements)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Ownership (atlasOwnedElement)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Element (transposalElementsEqual)
import AtlasTransposal.Element.Ownership
  ( ownedTransposalElementAt, ownedTransposalElementRaw
  , ownedTransposalElementValidAt )
import AtlasTransversal (atlasTransversal)
import AtlasExtent (cellTraceValid)
import Coalition.Action (mapCoalitionElement)
import Coalition.Element.Data
  ( CoalitionData, coalitionElementValid, coalitionElementSource
  , coalitionElementAt )
import DomanialInsertion.Core (DomanialInsertion (..))
import DomanialInclusion.Coalition
  ( onePageCoverage, dominionCoverage, dominionAtlasMap
  , dominionCoalitionElement, coalitionValue, dominionCoalitionUnit
  , dominionCoalitionReconstruct, dominionCoalitionCounit
  , coaDomIncIso, coaDomIncIsoLeftInverse, coaDomIncIsoRightInverse
  , coalitionOriginForward, coalitionInsertionPreimage, coalitionInsertionLeftInverse )
import DomanialInclusion.Coverage (coalitionCoveredCoverage)
import DomanialInclusion.Data (DominionCellData)
import DomanialInclusion.Forward
  ( DomanialConstruction (..), dominionCoalitionMap, dominionCoalitionMapAgrees )
import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas)
import DomanialInclusion.Action
  (originObjectMap, constantObject, constantObjectPreservesArrow, constantObjectImage)
import DomanialInclusion.Morphism (coalitionMorphismAction)
import DomanialInclusion.Image (constantComponentImage)
import DomanialInclusion.Map (coalitionForwardImage)
import DomanialInclusion.Stability (constantOriginPreserved)
import DomanialInclusion.Order (singletonObjectOrder)
import DomanialInclusion.Preimage
  ( singletonOriginElement, constantObjectPreimage, constantOwnedObjectPreimage, constantObjectPreimageOwnedLeftInverse )
import PageElements (PageElement, originPageElement, pageElementDomain)
import PageElements.Ownership (OwnedPageElement, ownedPageElement, ownedPageElementDomain)
import PageElements.Structure (SomePageElement (..))
import OrderedAtlasTransposal.Action
  ( orderedMorphismAction, orderedMorphismActionFor, orderedAtlasTransposalFromAction )
import StableAtlasTransversal.Core
  ( StableAtlasTransversal, stableAtlasTransversal
  , stableAtlasTransversalTransversal
  , stableCoalitionSourceOwner, stableCoalitionTargetOwner
  , stableCoalitionRawInverse, coalitionRawPreimageFunction )

-- | Assemble the native inverse hom map under its actual target Atlas. The
-- canonical coalition domain, component inverse and returned image law are explicit.
{-@ opaque-reflect coalitionToDominionConstruction @-}
{-@ coalitionToDominionConstruction
      :: sourceDominion:DominionAtlas owner a
      -> targetAtlas:Atlas atlasScope scope cellData origin final
      -> targetOwned:{OwnedPageElement scope targetObject |
           ownedPageElementDomain targetOwned == pageElementDomain (atlasPageElements targetAtlas)
           && SomePageElement (ownedPageElement targetOwned) == originPageElement (atlasPageElements targetAtlas)}
      -> insertion:DomanialInsertion
           <{\element -> coalitionElementValid targetAtlas element
             && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)}>
           a (CoalitionData atlasScope scope cellData)
      -> backward:(forall object. PageElement scope object -> cellData object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement scope object |
           cellTraceValid targetAtlas occurrence
           && SomePageElement occurrence == originPageElement (atlasPageElements targetAtlas)}
           -> value:a -> {backward occurrence
                (coalitionElementAt targetAtlas occurrence (applyInsertion insertion value)) == Just value})
      -> DomanialConstruction
           <{\arrow value image ->
                image == dominionCoalitionMap sourceDominion (stableAtlasTransversalTransversal arrow) value
                && image == applyInsertion insertion value}>
           ({result:StableAtlasTransversal (DominionAtlasObject owner a)
           (AtlasObject atlasScope scope cellData) |
           StableCoalitionOwned (dominionAtlas sourceDominion) targetAtlas result
           && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
           && stableCoalitionTargetOwner result == Just (atlasOwner targetAtlas)
           && CoveredTransversalOwned (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)
           && coalitionRawPreimageFunction (stableCoalitionRawInverse result)
                == coalitionInsertionPreimage sourceDominion insertion})
           a (CoalitionData atlasScope scope cellData) @-}
coalitionToDominionConstruction
  :: forall owner a atlasScope scope cellData origin final targetObject.
     DominionAtlas owner a
  -> Atlas atlasScope scope cellData origin final
  -> OwnedPageElement scope targetObject
  -> DomanialInsertion a (CoalitionData atlasScope scope cellData)
  -> (forall object. PageElement scope object -> cellData object -> Maybe a)
  -> (forall object. PageElement scope object -> a -> ())
  -> DomanialConstruction
       (StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject atlasScope scope cellData))
       a (CoalitionData atlasScope scope cellData)
coalitionToDominionConstruction sourceDominion targetAtlas targetOwned insertion backward leftInverse =
    let targetOrigin = atlasOwnedElement targetAtlas targetOwned
        sourceAtlas = dominionAtlas sourceDominion
        sourceWitness = atlasWitness sourceAtlas
        targetWitness = atlasWitness targetAtlas
        forward = coalitionOriginForward targetAtlas targetOrigin insertion
        {-@ componentLeftInverse :: forall object.
              occurrence:{PageElement scope object | cellTraceValid targetAtlas occurrence
                && SomePageElement occurrence == SomePageElement targetOrigin}
              -> value:a -> {backward occurrence (coalitionElementAt targetAtlas occurrence (forward value)) == Just value} @-}
        componentLeftInverse :: forall object. PageElement scope object -> a -> ()
        componentLeftInverse occurrence value = forward value `seq` leftInverse occurrence value

        action =
          coalitionMorphismAction
            (originObjectMap @targetObject)
            sourceDominion
            targetAtlas
            targetOrigin
            (constantObject targetAtlas targetOrigin)
            forward
            backward
            componentLeftInverse
            (constantObjectPreservesArrow (originObjectMap @targetObject)
              sourceAtlas targetAtlas targetOrigin)

        sourceOriginOwned = singletonOriginElement sourceAtlas
        targetOriginOwned = ownedTransposalElementAt targetAtlas targetOwned
        sourceOriginElement = ownedTransposalElementRaw sourceOriginOwned
        targetOriginElement = ownedTransposalElementRaw targetOriginOwned

        objectPreimage = constantObjectPreimage sourceOriginElement targetOriginElement

        orderedAction =
          orderedMorphismAction
            action
            objectPreimage
            (\source ->
              constantObjectImage targetAtlas targetOrigin action (ownedTransposalElementRaw source) `seq`
              transposalElementsEqual (ownedTransposalElementRaw targetOriginOwned)
                (mapTransposalMorphismElement action (ownedTransposalElementRaw source)) `seq`
              targetOriginOwned)
            (\target -> constantOwnedObjectPreimage sourceOriginOwned targetOriginElement (ownedTransposalElementRaw target))
            (\source -> ownedTransposalElementValidAt sourceAtlas source `seq`
              constantObjectImage targetAtlas targetOrigin action (ownedTransposalElementRaw source) `seq`
              transposalElementsEqual targetOriginElement
                (mapTransposalMorphismElement action (ownedTransposalElementRaw source)) `seq`
              constantObjectPreimageOwnedLeftInverse source sourceOriginElement targetOriginElement targetOriginElement)
            (\left right -> singletonObjectOrder sourceAtlas left right)

        nativeAction = orderedMorphismActionFor atlasObjectEquality atlasObjectEquality orderedAction
        ordered = atlasMorphismActionFor atlasObjectEquality atlasObjectEquality action `seq`
          orderedAtlasTransposalFromAction sourceWitness targetWitness nativeAction

        transversal =
          atlasTransversal
            sourceAtlas
            targetAtlas
            ordered
            (coalitionCoveredCoverage sourceDominion targetAtlas targetOrigin forward action
              (constantComponentImage (originObjectMap @targetObject) sourceDominion targetAtlas targetOrigin
                forward backward componentLeftInverse)
              ordered)

        {-@ forwardImage :: element:{CoalitionData owner (DominionPaginationScope a) (DominionCellData a) |
              DominionCoalitionValid sourceDominion element}
              -> {mapCoalitionElement sourceAtlas transversal element
                   == applyInsertion insertion (coalitionValue element)} @-}
        forwardImage :: CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> ()
        forwardImage element =
          coalitionForwardImage sourceDominion targetAtlas targetOrigin forward action
            (constantComponentImage (originObjectMap @targetObject) sourceDominion targetAtlas targetOrigin
              forward backward componentLeftInverse)
            transversal element `seq`
          forward (coalitionValue element) `seq` ()
        result = stableAtlasTransversal
          sourceAtlas targetAtlas transversal
          (constantOriginPreserved targetAtlas targetOwned action transversal)
          (coalitionInsertionPreimage sourceDominion insertion)
          (\element ->
            forwardImage element `seq`
            coalitionInsertionLeftInverse sourceDominion insertion element
              (mapCoalitionElement sourceAtlas transversal element))
    in DomanialConstruction result
         (dominionCoalitionMapAgrees sourceDominion transversal (applyInsertion insertion) forwardImage)

-- | Assemble the native inverse hom map under its actual target Atlas. The
-- canonical coalition domain and the component's native inverse are explicit.
-- ALIGN: DOMINC-HOM-FROM-CONSTRUCTION.
{-@ reflect coalitionToDominionTransversal @-}
{-@ coalitionToDominionTransversal
      :: sourceDominion:DominionAtlas owner a
      -> targetAtlas:Atlas atlasScope scope cellData origin final
      -> targetOwned:{OwnedPageElement scope targetObject |
           ownedPageElementDomain targetOwned == pageElementDomain (atlasPageElements targetAtlas)
           && SomePageElement (ownedPageElement targetOwned) == originPageElement (atlasPageElements targetAtlas)}
      -> insertion:DomanialInsertion
           <{\element -> coalitionElementValid targetAtlas element
             && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)}>
           a (CoalitionData atlasScope scope cellData)
      -> backward:(forall object. PageElement scope object -> cellData object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement scope object |
           cellTraceValid targetAtlas occurrence
           && SomePageElement occurrence == originPageElement (atlasPageElements targetAtlas)}
           -> value:a -> {backward occurrence
                (coalitionElementAt targetAtlas occurrence (applyInsertion insertion value)) == Just value})
      -> {result:StableAtlasTransversal (DominionAtlasObject owner a)
           (AtlasObject atlasScope scope cellData) |
           StableCoalitionOwned (dominionAtlas sourceDominion) targetAtlas result
           && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
           && stableCoalitionTargetOwner result == Just (atlasOwner targetAtlas)
           && CoveredTransversalOwned (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)
           && coalitionRawPreimageFunction (stableCoalitionRawInverse result)
                == coalitionInsertionPreimage sourceDominion insertion} @-}
coalitionToDominionTransversal
  :: forall owner a atlasScope scope cellData origin final targetObject.
     DominionAtlas owner a
  -> Atlas atlasScope scope cellData origin final
  -> OwnedPageElement scope targetObject
  -> DomanialInsertion a (CoalitionData atlasScope scope cellData)
  -> (forall object. PageElement scope object -> cellData object -> Maybe a)
  -> (forall object. PageElement scope object -> a -> ())
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject atlasScope scope cellData)
coalitionToDominionTransversal sourceDominion targetAtlas targetOwned insertion backward leftInverse =
  constructionArrow
    (coalitionToDominionConstruction sourceDominion targetAtlas targetOwned insertion backward leftInverse)
