{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | The original coalition witness covers the complete constant-action image.
module DomanialInclusion.Coverage (coalitionActionCoverage, coalitionCoveredCoverage) where

import Atlas
  ( Atlas, AtlasObject, AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent, atlasMorphism
  , atlasAcceptsDatum, atlasPageElements, normalizeAtlasElement, normalizeAtlasElementTraceValid
  , atlasAcceptsDatumNormalized )
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessCovers
  , withAtlasCoveredPageElementOf, atlasCoveredByWitness, coverageWitnessNormalized )
import AtlasExtent (cellTraceValid)
import AtlasTransposal (atlasTransposalHom)
import AtlasTransversal.Image
  ( TransversalImage (..), normalizeTransversalImage, transversalImageWitnessCovers
  , transversalImageCovered )
import AtlasTransversal.Image.Action (actionTransversalImageAgrees)
import AtlasTransversal.Image.Application
  ( coveredMorphismApplication, applicationImage, applicationImageAt, primitiveApplicationImageAgrees )
import AtlasTransversal.Image.Evaluation (actionTransversalImage)
import AtlasTransversal.Image.Normalization (normalizedActionPayload)
import Coalition.Element.Data
  ( CoalitionData, coalitionElementValid, coalitionElementSource, coalitionElementReaches
  , coalitionElementAt, coalitionElementCoverageAt )
import DomanialInsertion.Core (applyInsertion)
import DomanialInclusion.Action (OriginObjectMap, constantObject)
import DomanialInclusion.Data (DominionCellData, dominionCellDataValue)
import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas)
import OrderedAtlasTransposal (OrderedAtlasTransposal, orderedAtlasTransposalTransposal)
import PageElements (originPageElement)
import PageElements.Structure (PageElement)

{-@ opaque-reflect coalitionElementCoverageAt @-}

-- | Keep the component's full dependent value in the premise. The normalized
-- image then uses exactly the witness supplied by the original coalition.
-- ALIGN: DOMINC-ACTION-IMAGE-COVERAGE.
{-@ coalitionActionCoverage :: sourceOwner:DominionAtlas owner a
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
      -> source:{PageElement (DominionPaginationScope a) sourceObject | cellTraceValid (dominionAtlas sourceOwner) source}
      -> datum:{DominionCellData a sourceObject | atlasAcceptsDatum (dominionAtlas sourceOwner) source datum}
      -> {witness:CoverageWitness ta ts td |
           witness == coalitionElementCoverageAt targetAtlas target (forward (dominionCellDataValue datum))
           && transversalImageWitnessCovers targetAtlas (actionTransversalImage action source datum) witness} @-}
coalitionActionCoverage :: DominionAtlas owner a -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> (a -> CoalitionData ta ts td)
  -> AtlasMorphismAction (OriginObjectMap targetObject) owner ta (DominionPaginationScope a) ts
       (DominionCellData a) td () () to tf
  -> (forall object. PageElement (DominionPaginationScope a) object -> DominionCellData a object -> ())
  -> PageElement (DominionPaginationScope a) sourceObject -> DominionCellData a sourceObject
  -> CoverageWitness ta ts td
coalitionActionCoverage sourceOwner targetAtlas target forward action componentImage source datum =
  let sourceAtlas = dominionAtlas sourceOwner
      normalizedSource = normalizeAtlasElement sourceAtlas source
      element = forward (dominionCellDataValue datum)
      witness = coalitionElementCoverageAt targetAtlas target element
  in normalizeAtlasElementTraceValid sourceAtlas source `seq`
     atlasAcceptsDatumNormalized sourceAtlas source datum `seq`
     componentImage normalizedSource datum `seq`
     constantObject targetAtlas target normalizedSource `seq`
     actionTransversalImageAgrees action source datum `seq`
     normalizedActionPayload action source datum `seq`
     coverageWitnessNormalized targetAtlas target (coalitionElementAt targetAtlas target element) witness `seq`
     normalizeTransversalImage targetAtlas (TransversalImage target (coalitionElementAt targetAtlas target element)) `seq`
     witness

-- | Open the certified input without losing its reconstruction, so the chosen
-- witness is tied to this application rather than an unrelated source datum.
{-@ coalitionApplicationCoverageAt :: sourceOwner:DominionAtlas owner a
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
      -> input:{CoveredPageElement owner (DominionPaginationScope a) (DominionCellData a) |
           coveredPageElementValid (dominionAtlas sourceOwner) input}
      -> source:{PageElement (DominionPaginationScope a) sourceObject | cellTraceValid (dominionAtlas sourceOwner) source}
      -> datum:{DominionCellData a sourceObject | atlasAcceptsDatum (dominionAtlas sourceOwner) source datum}
      -> evidence:{CoverageWitness owner (DominionPaginationScope a) (DominionCellData a) |
           coverageWitnessCovers (dominionAtlas sourceOwner) source datum evidence
           && atlasCoveredByWitness (dominionAtlas sourceOwner) source datum evidence == input}
      -> {witness:CoverageWitness ta ts td | transversalImageWitnessCovers targetAtlas
           (applicationImage (coveredMorphismApplication action input)) witness} @-}
coalitionApplicationCoverageAt :: DominionAtlas owner a -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> (a -> CoalitionData ta ts td)
  -> AtlasMorphismAction (OriginObjectMap targetObject) owner ta (DominionPaginationScope a) ts
       (DominionCellData a) td () () to tf
  -> (forall object. PageElement (DominionPaginationScope a) object -> DominionCellData a object -> ())
  -> CoveredPageElement owner (DominionPaginationScope a) (DominionCellData a)
  -> PageElement (DominionPaginationScope a) sourceObject -> DominionCellData a sourceObject
  -> CoverageWitness owner (DominionPaginationScope a) (DominionCellData a)
  -> CoverageWitness ta ts td
coalitionApplicationCoverageAt sourceOwner targetAtlas target forward action componentImage input source datum evidence =
  applicationImageAt (coveredMorphismApplication action input) source datum evidence `seq`
  actionTransversalImage action source datum `seq`
  coalitionActionCoverage sourceOwner targetAtlas target forward action componentImage source datum

-- ALIGN: DOMINC-COVERED-IMAGE-COVERAGE.
{-@ coalitionCoveredCoverage :: sourceOwner:DominionAtlas owner a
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
      -> ordered:{OrderedAtlasTransposal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
           TransversalOwners (dominionAtlas sourceOwner) targetAtlas ordered
           && symbolicHomPrimitiveMorphism (atlasTransposalHom (orderedAtlasTransposalTransposal ordered))
                == Just (atlasMorphism (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality action))}
      -> input:{CoveredPageElement owner (DominionPaginationScope a) (DominionCellData a) |
           coveredPageElementValid (dominionAtlas sourceOwner) input}
      -> {witness:CoverageWitness ta ts td |
           transversalImageCovered (dominionAtlas sourceOwner) targetAtlas ordered input witness} @-}
coalitionCoveredCoverage :: forall owner a ta ts td to tf targetObject.
     DominionAtlas owner a -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> (a -> CoalitionData ta ts td)
  -> AtlasMorphismAction (OriginObjectMap targetObject) owner ta (DominionPaginationScope a) ts
       (DominionCellData a) td () () to tf
  -> (forall object. PageElement (DominionPaginationScope a) object -> DominionCellData a object -> ())
  -> OrderedAtlasTransposal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> CoveredPageElement owner (DominionPaginationScope a) (DominionCellData a)
  -> CoverageWitness ta ts td
coalitionCoveredCoverage sourceOwner targetAtlas target forward action componentImage ordered input =
  let sourceAtlas = dominionAtlas sourceOwner
  in primitiveApplicationImageAgrees atlasObjectEquality atlasObjectEquality action ordered input `seq`
     withAtlasCoveredPageElementOf @owner @(DominionPaginationScope a) @(DominionCellData a)
       @() @() @(CoverageWitness ta ts td) sourceAtlas input (\source datum evidence ->
       atlasCoveredByWitness sourceAtlas source datum evidence `seq`
       coalitionApplicationCoverageAt sourceOwner targetAtlas target forward action componentImage input source datum evidence)
