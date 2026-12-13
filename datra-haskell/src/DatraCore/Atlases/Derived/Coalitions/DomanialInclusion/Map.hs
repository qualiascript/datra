{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | The original component witness determines the actual public coalition map.
module DomanialInclusion.Map (coalitionForwardImage) where

import Atlas
  ( Atlas, AtlasObject, AtlasMorphismAction, atlasOwner, atlasWitness, atlasPageElements
  , atlasMorphismSource, atlasMorphismTarget, mapAtlasMorphismActionObject
  , mapAtlasMorphismActionComponent, atlasMorphism, atlasAcceptsDatum )
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Materialization.Primitive (materializeIndexedPrimitive)
import AtlasCoveredPageElement
  ( CoverageWitness, coverageWitnessCovers, atlasCoveredByWitness, withAtlasCoveredPageElementOf )
import AtlasExtent (cellTraceValid)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, atlasTransversalCoveredTargetOwner)
import AtlasTransversal.Image.Payload (TransversalImage (..), coveredTransversalImage)
import AtlasTransversal.Image.Application (coveredMorphismApplication, applicationImageAt)
import AtlasTransversal.Image.Evaluation (actionTransversalImage)
import AtlasTransversal.Image.Materialized.Application (materializedApplicationImage)
import Coalition.Action (mapCoalitionElement)
import Coalition.Action.Image (mappedCoalitionFromImage)
import Coalition.Element.Data
  ( CoalitionData, CoalitionView (..), viewCoalitionElement, coalitionElementValid
  , coalitionElementSource, coalitionElementReaches, coalitionElementAt
  , coalitionElementCoverageAt, coalitionCoveredElement, coalitionTransversalImage )
import DomanialInsertion.Core (applyInsertion)
import DomanialInclusion.Action (OriginObjectMap, constantObject)
import DomanialInclusion.Coalition (coalitionValue)
import DomanialInclusion.Coverage (coalitionActionCoverage)
import DomanialInclusion.Data (DominionCellData, dominionCellDataValue)
import DomanialInclusion.Presentation
  ( DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas )
import PageElements (originPageElement)
import PageElements.Structure (PageElement)

{-@ opaque-reflect coalitionElementCoverageAt @-}

{-@ reflect dominionImageValue @-}
dominionImageValue :: TransversalImage s (DominionCellData a) -> a
dominionImageValue (TransversalImage _ datum) = dominionCellDataValue datum

-- | Extract the value only after identifying the whole original input pair.
{-@ coalitionInputValue :: element:CoalitionData owner s (DominionCellData a)
      -> source:PageElement s object
      -> datum:{DominionCellData a object | TransversalImage source datum == coalitionTransversalImage element}
      -> {dominionCellDataValue datum == coalitionValue element} @-}
coalitionInputValue :: CoalitionData owner s (DominionCellData a)
  -> PageElement s object -> DominionCellData a object -> ()
coalitionInputValue element source datum = case viewCoalitionElement element of
  CoalitionView _ _ ->
    dominionImageValue (coalitionTransversalImage element) `seq`
    dominionImageValue (TransversalImage source datum) `seq`
    coalitionValue element `seq` ()

-- ALIGN: DOMINC-COALITION-FORWARD-IMAGE.
{-@ coalitionForwardImage :: sourceOwner:DominionAtlas owner a
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> forward:(a -> {element:CoalitionData ta ts td |
           coalitionElementValid targetAtlas element
           && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)
           && coalitionElementReaches element target})
      -> action:{AtlasMorphismAction (OriginObjectMap targetObject) owner ta
           (DominionPaginationScope a) ts (DominionCellData a) td () () to tf |
           atlasMorphismSource action == dominionAtlas sourceOwner
           && atlasMorphismTarget action == targetAtlas
           && mapAtlasMorphismActionObject action == constantObject targetAtlas target}
      -> componentImage:(forall object. source:{PageElement (DominionPaginationScope a) object |
           cellTraceValid (dominionAtlas sourceOwner) source}
           -> datum:{DominionCellData a object | atlasAcceptsDatum (dominionAtlas sourceOwner) source datum}
           -> {TransversalImage (mapAtlasMorphismActionObject action source)
                (applyInsertion (mapAtlasMorphismActionComponent action source) datum)
                == TransversalImage target (coalitionElementAt targetAtlas target (forward (dominionCellDataValue datum)))})
      -> transversal:{AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
           CoveredTransversalOwned (dominionAtlas sourceOwner) transversal
           && atlasTransversalCoveredTargetOwner (dominionAtlas sourceOwner) transversal == atlasOwner targetAtlas
           && symbolicHomPrimitiveMorphism (atlasTransversalHom transversal)
                == Just (atlasMorphism (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality action))}
      -> element:{CoalitionData owner (DominionPaginationScope a) (DominionCellData a) |
           coalitionElementValid (dominionAtlas sourceOwner) element
           && coalitionElementSource element == originPageElement (atlasPageElements (dominionAtlas sourceOwner))}
      -> {mapCoalitionElement (dominionAtlas sourceOwner) transversal element
           == forward (coalitionValue element)} @-}
coalitionForwardImage :: forall owner a ta ts td to tf targetObject.
     DominionAtlas owner a -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> (a -> CoalitionData ta ts td)
  -> AtlasMorphismAction (OriginObjectMap targetObject) owner ta (DominionPaginationScope a) ts
       (DominionCellData a) td () () to tf
  -> (forall object. PageElement (DominionPaginationScope a) object -> DominionCellData a object -> ())
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a)
  -> ()
coalitionForwardImage sourceOwner targetAtlas target forward action componentImage transversal element =
  let sourceAtlas = dominionAtlas sourceOwner
      input = coalitionCoveredElement sourceAtlas element
  in withAtlasCoveredPageElementOf sourceAtlas input $ \source datum evidence ->
       atlasCoveredByWitness sourceAtlas source datum evidence `seq`
       coalitionForwardImageAt sourceOwner targetAtlas target forward action componentImage transversal element
         source datum evidence

{-@ coalitionForwardImageAt :: sourceOwner:DominionAtlas owner a
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> forward:(a -> {element:CoalitionData ta ts td |
           coalitionElementValid targetAtlas element
           && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)
           && coalitionElementReaches element target})
      -> action:{AtlasMorphismAction (OriginObjectMap targetObject) owner ta
           (DominionPaginationScope a) ts (DominionCellData a) td () () to tf |
           atlasMorphismSource action == dominionAtlas sourceOwner
           && atlasMorphismTarget action == targetAtlas
           && mapAtlasMorphismActionObject action == constantObject targetAtlas target}
      -> componentImage:(forall object. source:{PageElement (DominionPaginationScope a) object |
           cellTraceValid (dominionAtlas sourceOwner) source}
           -> datum:{DominionCellData a object | atlasAcceptsDatum (dominionAtlas sourceOwner) source datum}
           -> {TransversalImage (mapAtlasMorphismActionObject action source)
                (applyInsertion (mapAtlasMorphismActionComponent action source) datum)
                == TransversalImage target (coalitionElementAt targetAtlas target (forward (dominionCellDataValue datum)))})
      -> transversal:{AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
           CoveredTransversalOwned (dominionAtlas sourceOwner) transversal
           && atlasTransversalCoveredTargetOwner (dominionAtlas sourceOwner) transversal == atlasOwner targetAtlas
           && symbolicHomPrimitiveMorphism (atlasTransversalHom transversal)
                == Just (atlasMorphism (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality action))}
      -> element:{CoalitionData owner (DominionPaginationScope a) (DominionCellData a) |
           coalitionElementValid (dominionAtlas sourceOwner) element
           && coalitionElementSource element == originPageElement (atlasPageElements (dominionAtlas sourceOwner))}
      -> source:{PageElement (DominionPaginationScope a) sourceObject | cellTraceValid (dominionAtlas sourceOwner) source}
      -> datum:{DominionCellData a sourceObject | atlasAcceptsDatum (dominionAtlas sourceOwner) source datum}
      -> evidence:{CoverageWitness owner (DominionPaginationScope a) (DominionCellData a) |
           coverageWitnessCovers (dominionAtlas sourceOwner) source datum evidence
           && atlasCoveredByWitness (dominionAtlas sourceOwner) source datum evidence
                == coalitionCoveredElement (dominionAtlas sourceOwner) element}
      -> {mapCoalitionElement (dominionAtlas sourceOwner) transversal element
           == forward (coalitionValue element)} @-}
coalitionForwardImageAt :: DominionAtlas owner a -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> (a -> CoalitionData ta ts td)
  -> AtlasMorphismAction (OriginObjectMap targetObject) owner ta (DominionPaginationScope a) ts
       (DominionCellData a) td () () to tf
  -> (forall object. PageElement (DominionPaginationScope a) object -> DominionCellData a object -> ())
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a)
  -> PageElement (DominionPaginationScope a) sourceObject -> DominionCellData a sourceObject
  -> CoverageWitness owner (DominionPaginationScope a) (DominionCellData a) -> ()
coalitionForwardImageAt sourceOwner targetAtlas target forward action componentImage transversal element source datum evidence =
  let sourceAtlas = dominionAtlas sourceOwner
      input = coalitionCoveredElement sourceAtlas element
      expected = forward (coalitionValue element)
      witness = coalitionActionCoverage sourceOwner targetAtlas target forward action componentImage source datum
  in atlasCoveredByWitness sourceAtlas source datum evidence `seq`
     coveredTransversalImage input `seq`
     coalitionInputValue element source datum `seq`
     materializeIndexedPrimitive (atlasWitness sourceAtlas) action (atlasTransversalHom transversal) `seq`
     materializedApplicationImage action input `seq`
     applicationImageAt (coveredMorphismApplication action input) source datum evidence `seq`
     actionTransversalImage action source datum `seq`
     coalitionElementCoverageAt targetAtlas target expected `seq`
     mappedCoalitionFromImage sourceAtlas targetAtlas transversal (atlasMorphism action) element expected witness
