{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
-- GHC does not count names referenced only by LiquidHaskell specifications.
{-# OPTIONS_GHC -Wno-unused-imports #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
-- Explicit contracts avoid inferred predicates on existential GADT type arguments.
{-@ LIQUID "--fast" @-}

-- | Hidden implementation of Atlas transversals using Atlas coverage evidence.
module AtlasTransversal.Internal
  ( AtlasTransversal
  , atlasTransversal
  , withTransversalImage
  , transversalImageCovered
  , atlasTransversalOrderedTransposal
  , atlasTransversalTransposal
  , atlasTransversalHom, atlasTransversalHomOwned, atlasTransversalHomObjects
  , atlasTransversalPreservesCoverage
  , mapAtlasTransversalCoveredPageElement
  , withAtlasTransversalCoveredImage
  , withAtlasTransversalCoveredAction
  , atlasTransversalSize
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner, atlasTransversalCoveredSourceValid
  , atlasTransversalCoveredTargetOwner
  , identityAtlasTransversal
  , composeAtlasTransversals, composeAtlasTransversalsRetains, atlasTransversalComposeOwned
  , atlasTransversalComposeCoverageOwned
  , mapAtlasTransversalObject
  , atlasTransversalPreimage
  , atlasTransversalLeftInverse
  , atlasTransversalPreservesOrder
  , atlasTransversalPagination
  , mapAtlasTransversalElement
  , mapAtlasTransversalArrow
  , mapAtlasTransversalData
  ) where

import Atlas
  ( Atlas
  , AtlasHom
  , AtlasMorphismImage
  , materializedImageSource, materializedImageSourceOwner, materializedImageTargetOwner
  , AtlasObject, AtlasObjectEquality (..)
  , AtlasObjectAtlasScope
  , AtlasObjectCellData
  , AtlasObjectPaginationScope
  , AtlasWitness
  , atlasWitness, atlasWitnessOwner, atlasOwner
  , atlasAcceptsDatum, OwnedAtlasInsertion
  , withAtlasMorphismImage
  , ownedInsertionSourceOwner, ownedInsertionSource, ownedInsertionTarget
  )
import AtlasCoveredPageElement
  ( CoverageWitness
  , CoveredPageElement
  , AtlasCoveredPageElement
  , withAtlasCoveredPageElementOf
  , atlasCoveredByWitness
  , coverageWitnessCovers
  , coveredPageElementValid, coveredPageElementOwnersAgree
  , atlasCoveredPageElementWitness
  )
import Atlas.Materialization (homTargetOwner)
import Atlas.Morphism (applyOwnedInsertion)
import Atlas.Witness (AtlasOwner, atlasOwnersMembershipAgrees)
import AtlasTransposal
  (AtlasTransposal, AtlasTransposalElement, atlasTransposalSourceOwner, atlasTransposalTargetOwner, atlasTransposalTargetWitness,
   mapAtlasHomObject, composeAtlasTransposals, atlasTransposalCompositionOwners,
   atlasTransposalOwnersAssociativity, atlasTransposalComposeOwned, atlasTransposalAssociativity,
   mapAtlasTransposalObject, atlasTransposalPreimage, atlasTransposalPathValid,
   identityAtlasTransposal, identityAtlasTransposalRetains)
import AtlasTransposal.Element (transposalWitnessElementValid)
import Control.Category (Category (..))
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal
  , composeOrderedAtlasTransposals, composeOrderedAtlasTransposalsRetains
  , identityOrderedAtlasTransposal
  , mapOrderedAtlasTransposalArrow
  , mapOrderedAtlasTransposalData
  , mapOrderedAtlasTransposalElement
  , mapOrderedAtlasTransposalObject
  , orderedAtlasTransposalHom, orderedAtlasTransposalHomOwned, orderedAtlasTransposalHomObjects
  , orderedAtlasTransposalLeftInverse
  , orderedAtlasTransposalPagination
  , orderedAtlasTransposalPreimage
  , orderedAtlasTransposalPreservesOrder
  , orderedAtlasTransposalTransposal
  )
import PageElements
  ( PageElement
  , PageElementArrow
  , SomePageElement
  )
import Pagination (PaginationMorphism, SomePageElementArrow)
import Prelude hiding ((.), id)

-- | A transversal is an ordered transposal whose data action maps every covered
-- source datum to coverage evidence for its exact target image. Primitive
-- arrows retain source and target Atlases so this condition can be checked;
-- identities and composites derive it structurally.
type role AtlasTransversal nominal nominal
data AtlasTransversal source target where
  PrimitiveAtlasTransversal
    :: TransversalAction source target sa ss sd so sf ta ts td to tf
    -> AtlasTransversal source target
  IdentityAtlasTransversal
    :: AtlasTransversal object object
  CompositeAtlasTransversal
    :: AtlasTransversal middle target
    -> AtlasTransversal source middle
    -> AtlasTransversal source target

-- | The ordered action belongs to the exact source and target allocations.
{-@ predicate TransversalOwners S T O =
      TransposalCompatible (orderedAtlasTransposalTransposal O)
      && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal O) == Nothing
           || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal O) == Just (atlasOwner S))
      && ((atlasTransposalTargetOwner (orderedAtlasTransposalTransposal O) == Nothing && atlasOwner S == atlasOwner T)
           || atlasTransposalTargetOwner (orderedAtlasTransposalTransposal O) == Just (atlasOwner T)) @-}

-- | A primitive action keeps its exact-image coverage law in the stored
-- field, so the law survives elimination of the outer categorical syntax.
type role TransversalAction nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data TransversalAction source target sa ss sd so sf ta ts td to tf = TransversalAction
      { transversalSourceEquality :: AtlasObjectEquality source sa ss sd
      , transversalTargetEquality :: AtlasObjectEquality target ta ts td
      , transversalSource :: Atlas sa ss sd so sf
      , transversalTarget :: Atlas ta ts td to tf
      , transversalOrdered :: {ordered:OrderedAtlasTransposal source target |
           TransversalOwners transversalSource transversalTarget ordered}
      , transversalCoverage :: covered:{CoveredPageElement sa ss sd | coveredPageElementValid transversalSource covered}
          -> {witness:CoverageWitness ta ts td |
                transversalImageCoveredFor transversalSourceEquality transversalTargetEquality transversalSource transversalTarget transversalOrdered covered witness}
      } @-}
data TransversalAction source target sa ss sd so sf ta ts td to tf = TransversalAction
  { transversalSourceEquality :: AtlasObjectEquality source sa ss sd
  , transversalTargetEquality :: AtlasObjectEquality target ta ts td
  , transversalSource :: Atlas sa ss sd so sf
  , transversalTarget :: Atlas ta ts td to tf
  , transversalOrdered :: OrderedAtlasTransposal source target
  , transversalCoverage :: CoveredPageElement sa ss sd -> CoverageWitness ta ts td
  }

-- | Coverage primitives keep their actual owners even when their native
-- inclusion is an identity. Only a structural identity has no stored owner.
{-@ reflect atlasTransversalCoverageSourceOwner @-}
-- ALIGN: ATLAS-TRANSVERSAL-COVERAGE-SOURCE-OWNER.
atlasTransversalCoverageSourceOwner :: AtlasTransversal source target -> Maybe AtlasOwner
atlasTransversalCoverageSourceOwner (PrimitiveAtlasTransversal action) = Just (atlasOwner (transversalSource action))
atlasTransversalCoverageSourceOwner IdentityAtlasTransversal = Nothing
atlasTransversalCoverageSourceOwner (CompositeAtlasTransversal second first) =
  case atlasTransversalCoverageSourceOwner first of
    Nothing -> atlasTransversalCoverageSourceOwner second
    Just owner -> Just owner

{-@ reflect atlasTransversalCoverageTargetOwner @-}
-- ALIGN: ATLAS-TRANSVERSAL-COVERAGE-TARGET-OWNER.
atlasTransversalCoverageTargetOwner :: AtlasTransversal source target -> Maybe AtlasOwner
atlasTransversalCoverageTargetOwner (PrimitiveAtlasTransversal action) = Just (atlasOwner (transversalTarget action))
atlasTransversalCoverageTargetOwner IdentityAtlasTransversal = Nothing
atlasTransversalCoverageTargetOwner (CompositeAtlasTransversal second first) =
  case atlasTransversalCoverageTargetOwner second of
    Nothing -> atlasTransversalCoverageTargetOwner first
    Just owner -> Just owner

-- | Structural identity uses its caller's allocation; every mapped operation
-- retains the last primitive coverage target, including native identities.
{-@ reflect atlasTransversalCoveredTargetOwner @-}
-- ALIGN: ATLAS-TRANSVERSAL-COVERED-TARGET-OWNER.
atlasTransversalCoveredTargetOwner :: Atlas sa ss sd so sf -> AtlasTransversal source target -> AtlasOwner
atlasTransversalCoveredTargetOwner sourceOwner arrow =
  case atlasTransversalCoverageTargetOwner arrow of
    Nothing -> atlasOwner sourceOwner
    Just owner -> owner

{-@ measure atlasTransversalCoverageCompatible :: AtlasTransversal source target -> Bool
      atlasTransversalCoverageCompatible (PrimitiveAtlasTransversal action) = true
      atlasTransversalCoverageCompatible (IdentityAtlasTransversal) = true
      atlasTransversalCoverageCompatible (CompositeAtlasTransversal second first) =
        atlasTransversalCoverageCompatible first && atlasTransversalCoverageCompatible second
        && (atlasTransversalCoverageTargetOwner first == Nothing || atlasTransversalCoverageSourceOwner second == Nothing
             || atlasTransversalCoverageTargetOwner first == atlasTransversalCoverageSourceOwner second)
  @-}

{-@ predicate CoveredTransversalOwned S A = atlasTransversalCoverageCompatible A
      && (atlasTransversalCoverageSourceOwner A == Nothing
           || atlasTransversalCoverageSourceOwner A == Just (atlasOwner S)) @-}

-- | A materialized dependent image shared by the coverage predicate and
-- the mapper. Its cell index remains existential rather than being erased.
type role TransversalImage nominal nominal
{-@ data TransversalImage scope cellData where
      TransversalImage :: forall scope cellData object.
        occurrence:PageElement scope object -> datum:cellData object -> TransversalImage scope cellData @-}
data TransversalImage scope cellData where
  TransversalImage :: forall scope cellData object.
    PageElement scope object -> cellData object -> TransversalImage scope cellData

{-@ opaque-reflect transversalImage @-}
{-@ transversalImage :: sourceWitness:AtlasWitness source
      -> sourceOwner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner sourceOwner == atlasWitnessOwner sourceWitness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy sourceWitness (orderedAtlasTransposalTransposal ordered)}
      -> {covered:AtlasCoveredPageElement source | coveredPageElementValid sourceOwner covered}
      -> TransversalImage (AtlasObjectPaginationScope target) (AtlasObjectCellData target) @-}
transversalImage
  :: AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> OrderedAtlasTransposal source target
  -> AtlasCoveredPageElement source
  -> TransversalImage (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
transversalImage sourceWitness sourceOwner ordered covered =
  withAtlasCoveredPageElementOf sourceOwner covered $ \sourceOccurrence sourceDatum _ ->
    acceptedTransversalImage sourceOwner sourceOccurrence sourceDatum
      (mapOrderedAtlasTransposalData sourceWitness ordered sourceOccurrence)

{-@ acceptedTransversalImage :: owner:Atlas sa ss sd so sf
      -> occurrence:PageElement ss object
      -> datum:{sd object | atlasAcceptsDatum owner occurrence datum}
      -> image:{AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == occurrence && materializedImageSourceOwner image == atlasOwner owner}
      -> TransversalImage ts td @-}
acceptedTransversalImage :: Atlas sa ss sd so sf -> PageElement ss object -> sd object
  -> AtlasMorphismImage sa ta ss ts sd td object -> TransversalImage ts td
acceptedTransversalImage owner occurrence datum image =
  withAtlasMorphismImage image (acceptedTransversalPayload owner occurrence datum)

{-@ acceptedTransversalPayload :: owner:Atlas sa ss sd so sf
      -> occurrence:PageElement ss object
      -> datum:{sd object | atlasAcceptsDatum owner occurrence datum}
      -> packet:{OwnedAtlasInsertion sa ss sd so2 sf2 ta ts td to tf object target |
           ownedInsertionSource packet == occurrence && atlasOwner (ownedInsertionSourceOwner packet) == atlasOwner owner}
      -> TransversalImage ts td @-}
acceptedTransversalPayload :: Atlas sa ss sd so sf -> PageElement ss object -> sd object
  -> OwnedAtlasInsertion sa ss sd so2 sf2 ta ts td to tf object target -> TransversalImage ts td
acceptedTransversalPayload owner occurrence datum packet =
  atlasOwnersMembershipAgrees owner (ownedInsertionSourceOwner packet) occurrence `seq`
    TransversalImage (ownedInsertionTarget packet)
      (applyOwnedInsertion packet datum)

-- | Preserve ownership and coverage when nominal object indices reduce to
-- their scope and data-family projections.
{-@ reflect transportCoverageOwner @-}
{-@ transportCoverageOwner :: AtlasObjectEquality object a s d -> owner:Atlas a s d o f
      -> {result:Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object) o f |
           atlasOwner result == atlasOwner owner} @-}
transportCoverageOwner :: forall object a s d o f. AtlasObjectEquality object a s d -> Atlas a s d o f
  -> Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object) o f
transportCoverageOwner AtlasObjectEquality owner = (owner :: Atlas a s d o f)

{-@ transportCoverageInput :: equality:AtlasObjectEquality object a s d -> owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> {result:AtlasCoveredPageElement object | coveredPageElementValid (transportCoverageOwner equality owner) result} @-}
transportCoverageInput :: forall object a s d o f. AtlasObjectEquality object a s d -> Atlas a s d o f
  -> CoveredPageElement a s d -> AtlasCoveredPageElement object
transportCoverageInput AtlasObjectEquality _ covered = (covered :: CoveredPageElement a s d)

{-@ transportCoverageOrdered :: AtlasObjectEquality source sa ss sd
      -> ordered:OrderedAtlasTransposal source target
      -> {result:OrderedAtlasTransposal (AtlasObject sa ss sd) target |
           atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result)
             == atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered)
           && (TransposalCompatible (orderedAtlasTransposalTransposal result)
               <=> TransposalCompatible (orderedAtlasTransposalTransposal ordered))} @-}
transportCoverageOrdered :: forall source sa ss sd target. AtlasObjectEquality source sa ss sd
  -> OrderedAtlasTransposal source target -> OrderedAtlasTransposal (AtlasObject sa ss sd) target
transportCoverageOrdered AtlasObjectEquality ordered = (ordered :: OrderedAtlasTransposal source target)

-- | Reindex the same image through the retained object equalities.
{-@ opaque-reflect transversalImageFor @-}
{-@ transversalImageFor :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
      -> sourceAtlas:Atlas sa ss sd so sf
      -> ordered:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal ordered)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasOwner sourceAtlas))}
      -> {covered:CoveredPageElement sa ss sd | coveredPageElementValid sourceAtlas covered}
      -> TransversalImage ts td @-}
transversalImageFor
  :: forall source sa ss sd target ta ts td so sf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> Atlas sa ss sd so sf -> OrderedAtlasTransposal source target
  -> CoveredPageElement sa ss sd -> TransversalImage ts td
transversalImageFor sourceEquality@AtlasObjectEquality AtlasObjectEquality sourceAtlas ordered covered =
  transversalImage (atlasWitness sourceAtlas) (transportCoverageOwner AtlasObjectEquality sourceAtlas)
    (transportCoverageOrdered @source @sa @ss @sd @target sourceEquality ordered)
    (transportCoverageInput AtlasObjectEquality sourceAtlas covered)

-- | Inspect the exact dependent datum produced by an ordered transposal.
-- Both the preservation contract and the runtime mapper use this operation.
{-@ reflect withTransversalImage @-}
{-@ withTransversalImage :: sourceAtlas:Atlas sa ss sd so sf
      -> ordered:{OrderedAtlasTransposal (AtlasObject sa ss sd) target |
           TransposalCompatible (orderedAtlasTransposalTransposal ordered)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasOwner sourceAtlas))}
      -> {covered:CoveredPageElement sa ss sd | coveredPageElementValid sourceAtlas covered}
      -> (forall object. PageElement (AtlasObjectPaginationScope target) object -> AtlasObjectCellData target object -> result)
      -> result @-}
-- ALIGN: ATLAS-TRANSVERSAL-IMAGE.
withTransversalImage
  :: Atlas sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> OrderedAtlasTransposal (AtlasObject sourceAtlasScope sourceScope sourceCellData) target
  -> CoveredPageElement sourceAtlasScope sourceScope sourceCellData
  -> (forall object. PageElement (AtlasObjectPaginationScope target) object
        -> AtlasObjectCellData target object -> result)
  -> result
withTransversalImage sourceAtlas ordered covered useImage =
  case transversalImage (atlasWitness sourceAtlas) (transportCoverageOwner AtlasObjectEquality sourceAtlas) ordered
      (transportCoverageInput AtlasObjectEquality sourceAtlas covered) of
    TransversalImage occurrence datum -> useImage occurrence datum

-- | Coverage is required for the actual image, not arbitrary target data.
{-@ reflect transversalImageCovered @-}
{-@ transversalImageCovered :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> ordered:{OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransversalOwners sourceAtlas targetAtlas ordered}
      -> {covered:CoveredPageElement sa ss sd | coveredPageElementValid sourceAtlas covered}
      -> CoverageWitness ta ts td -> Bool @-}
-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-COVERAGE.
transversalImageCovered
  :: Atlas sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> Atlas targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> OrderedAtlasTransposal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
  -> CoveredPageElement sourceAtlasScope sourceScope sourceCellData
  -> CoverageWitness targetAtlasScope targetScope targetCellData
  -> Bool
transversalImageCovered sourceAtlas targetAtlas ordered covered witness =
  transversalImageCoveredFor AtlasObjectEquality AtlasObjectEquality sourceAtlas targetAtlas ordered covered witness

{-@ reflect transversalImageCoveredFor @-}
{-@ transversalImageCoveredFor :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
      -> sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> ordered:{OrderedAtlasTransposal source target | TransversalOwners sourceAtlas targetAtlas ordered}
      -> {covered:CoveredPageElement sa ss sd | coveredPageElementValid sourceAtlas covered}
      -> CoverageWitness ta ts td -> Bool @-}
transversalImageCoveredFor
  :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> OrderedAtlasTransposal source target -> CoveredPageElement sa ss sd
  -> CoverageWitness ta ts td -> Bool
transversalImageCoveredFor sourceEquality targetEquality sourceAtlas targetAtlas ordered covered witness =
  case transversalImageFor sourceEquality targetEquality sourceAtlas ordered covered of
    TransversalImage occurrence datum -> coverageWitnessCovers targetAtlas occurrence datum witness

-- | Add the covered-page-element clause to an ordered Atlas transposal.
-- The callback supplies evidence for the computed image of each covered source.
{-@
atlasTransversal
  :: sourceAtlas:Atlas
       sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> targetAtlas:Atlas
       targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> ordered:{OrderedAtlasTransposal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData) |
       TransversalOwners sourceAtlas targetAtlas ordered}
  -> preservesCoverage:(covered:{CoveredPageElement sourceAtlasScope sourceScope sourceCellData | coveredPageElementValid sourceAtlas covered}
       -> { witness:CoverageWitness targetAtlasScope targetScope targetCellData |
            transversalImageCovered sourceAtlas targetAtlas ordered covered witness })
  -> {result:AtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData) |
       atlasTransversalOrderedTransposal result == ordered
       && atlasTransversalCoverageSourceOwner result == Just (atlasOwner sourceAtlas)
       && atlasTransversalCoverageTargetOwner result == Just (atlasOwner targetAtlas)
       && atlasTransversalCoverageCompatible result}
@-}
-- ALIGN: ATLAS-TRANSVERSAL-INTERPRETATION.
-- ALIGN: ATLAS-TRANSVERSAL-CONSTRUCTOR-OWNERS.
atlasTransversal
  :: Atlas
       sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> Atlas
       targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> OrderedAtlasTransposal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
  -> (CoveredPageElement sourceAtlasScope sourceScope sourceCellData
       -> CoverageWitness targetAtlasScope targetScope targetCellData)
  -> AtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
atlasTransversal sourceAtlas targetAtlas ordered preservesCoverage =
  PrimitiveAtlasTransversal (TransversalAction AtlasObjectEquality AtlasObjectEquality sourceAtlas targetAtlas ordered preservesCoverage)

-- | Forget the coverage condition while retaining injectivity and order.
{-@ reflect atlasTransversalOrderedTransposal @-}
atlasTransversalOrderedTransposal
  :: AtlasTransversal source target
  -> OrderedAtlasTransposal source target
atlasTransversalOrderedTransposal
  (PrimitiveAtlasTransversal action) = transversalOrdered action
atlasTransversalOrderedTransposal IdentityAtlasTransversal =
  identityOrderedAtlasTransposal
atlasTransversalOrderedTransposal
  (CompositeAtlasTransversal second first) =
    composeOrderedAtlasTransposals
      (atlasTransversalOrderedTransposal second)
      (atlasTransversalOrderedTransposal first)

-- | Include a transversal into the category of Atlas transposals.
{-@ reflect atlasTransversalTransposal @-}
atlasTransversalTransposal
  :: AtlasTransversal source target
  -> AtlasTransposal source target
atlasTransversalTransposal arrow =
  orderedAtlasTransposalTransposal (atlasTransversalOrderedTransposal arrow)

-- | Include a transversal all the way into the Atlas category.
{-@ reflect atlasTransversalHom @-}
atlasTransversalHom
  :: AtlasTransversal source target
  -> AtlasHom source target
atlasTransversalHom arrow =
  orderedAtlasTransposalHom (atlasTransversalOrderedTransposal arrow)

-- ALIGN: ATLAS-TRANSVERSAL-INCLUDED-HOM-OWNERS.
{-@ atlasTransversalHomOwned :: witness:AtlasWitness source
      -> arrow:{AtlasTransversal source target | TransposalOwnedBy witness (atlasTransversalTransposal arrow)}
      -> {SymbolicHomOwned witness (atlasTransversalHom arrow)
           && homTargetOwner witness (atlasTransversalHom arrow)
                == atlasWitnessOwner (atlasTransposalTargetWitness witness (atlasTransversalTransposal arrow))} @-}
atlasTransversalHomOwned :: AtlasWitness source -> AtlasTransversal source target -> ()
atlasTransversalHomOwned witness arrow =
  orderedAtlasTransposalHomOwned witness (atlasTransversalOrderedTransposal arrow)

-- ALIGN: ATLAS-TRANSVERSAL-INCLUDED-HOM-OBJECT.
{-@ atlasTransversalHomObjects :: witness:AtlasWitness source
      -> arrow:{AtlasTransversal source target | TransposalOwnedBy witness (atlasTransversalTransposal arrow)}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapAtlasTransversalObject arrow source == mapAtlasHomObject witness (atlasTransversalHom arrow) source} @-}
atlasTransversalHomObjects :: AtlasWitness source -> AtlasTransversal source target -> AtlasTransposalElement source -> ()
atlasTransversalHomObjects witness arrow source =
  orderedAtlasTransposalHomObjects witness (atlasTransversalOrderedTransposal arrow) source

-- | Package the primitive's exact image with its supplied witness, retaining
-- validity for the target Atlas stored in the same action.
-- ALIGN: ATLAS-TRANSVERSAL-PRIMITIVE-COVERED.
{-@ mapTransversalAction
      :: action:TransversalAction source target sa ss sd so sf ta ts td to tf
      -> covered:{CoveredPageElement sa ss sd | coveredPageElementValid (transversalSource action) covered}
      -> {result:CoveredPageElement ta ts td |
           coveredPageElementValid (transversalTarget action) result
           && atlasCoveredPageElementWitness result == transversalCoverage action covered} @-}
mapTransversalAction
  :: TransversalAction source target sa ss sd so sf ta ts td to tf
  -> CoveredPageElement sa ss sd -> CoveredPageElement ta ts td
mapTransversalAction action covered =
  let witness = transversalCoverage action covered
  in case transversalImageFor (transversalSourceEquality action) (transversalTargetEquality action)
       (transversalSource action) (transversalOrdered action) covered of
    TransversalImage targetOccurrence targetDatum ->
      atlasCoveredByWitness (transversalTarget action) targetOccurrence targetDatum witness

-- | A mapped operation retains both complete owners and maps only covered
-- data certified for its stored source. Structural identity needs no owner.
type role TransversalCoveredAction nominal nominal
data TransversalCoveredAction source target where
  UnchangedTransversalCoveredAction :: TransversalCoveredAction object object
  MappedTransversalCoveredAction
    :: forall sa ss sd so sf ta ts td to tf.
       CoveredActionData sa ss sd so sf ta ts td to tf
    -> TransversalCoveredAction (AtlasObject sa ss sd) (AtlasObject ta ts td)

type role CoveredActionData nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data CoveredActionData sa ss sd so sf ta ts td to tf = CoveredActionData
      { coveredActionSource :: Atlas sa ss sd so sf
      , coveredActionOwner :: Atlas ta ts td to tf
      , coveredActionMap :: {source:CoveredPageElement sa ss sd | coveredPageElementValid coveredActionSource source}
          -> {target:CoveredPageElement ta ts td | coveredPageElementValid coveredActionOwner target}
      } @-}
data CoveredActionData sa ss sd so sf ta ts td to tf = CoveredActionData
  { coveredActionSource :: Atlas sa ss sd so sf
  , coveredActionOwner :: Atlas ta ts td to tf
  , coveredActionMap :: CoveredPageElement sa ss sd -> CoveredPageElement ta ts td
  }

-- | Reindex the operation while preserving its two complete owners.
{-@ transportCoveredActionData
      :: AtlasObjectEquality (AtlasObject sa ss sd) sa2 ss2 sd2
      -> AtlasObjectEquality (AtlasObject ta ts td) ta2 ts2 td2
      -> action:CoveredActionData sa ss sd so sf ta ts td to tf
      -> {result:CoveredActionData sa2 ss2 sd2 so sf ta2 ts2 td2 to tf |
           atlasOwner (coveredActionSource result) == atlasOwner (coveredActionSource action)
           && atlasOwner (coveredActionOwner result) == atlasOwner (coveredActionOwner action)} @-}
transportCoveredActionData
  :: forall sa ss sd so sf ta ts td to tf sa2 ss2 sd2 ta2 ts2 td2.
     AtlasObjectEquality (AtlasObject sa ss sd) sa2 ss2 sd2
  -> AtlasObjectEquality (AtlasObject ta ts td) ta2 ts2 td2
  -> CoveredActionData sa ss sd so sf ta ts td to tf
  -> CoveredActionData sa2 ss2 sd2 so sf ta2 ts2 td2 to tf
transportCoveredActionData AtlasObjectEquality AtlasObjectEquality action =
  (action :: CoveredActionData sa ss sd so sf ta ts td to tf)

{-@ composeCoveredActionData :: second:CoveredActionData ma ms md mo2 mf2 ta ts td to tf
      -> first:{CoveredActionData sa ss sd so sf ma ms md mo mf |
           atlasOwner (coveredActionOwner first) == atlasOwner (coveredActionSource second)}
      -> {result:CoveredActionData sa ss sd so sf ta ts td to tf |
           coveredActionSource result == coveredActionSource first
           && coveredActionOwner result == coveredActionOwner second} @-}
composeCoveredActionData :: CoveredActionData ma ms md mo2 mf2 ta ts td to tf
  -> CoveredActionData sa ss sd so sf ma ms md mo mf
  -> CoveredActionData sa ss sd so sf ta ts td to tf
composeCoveredActionData second first =
  coveredPageElementOwnersAgree (coveredActionOwner first) (coveredActionSource second) `seq`
    CoveredActionData (coveredActionSource first) (coveredActionOwner second)
      (\source -> coveredActionMap second (coveredActionMap first source))

{-@ reflect coveredActionSourceOwner @-}
coveredActionSourceOwner :: TransversalCoveredAction source target -> Maybe AtlasOwner
coveredActionSourceOwner UnchangedTransversalCoveredAction = Nothing
coveredActionSourceOwner (MappedTransversalCoveredAction action) = Just (atlasOwner (coveredActionSource action))

{-@ reflect coveredActionTargetOwner @-}
coveredActionTargetOwner :: TransversalCoveredAction source target -> Maybe AtlasOwner
coveredActionTargetOwner UnchangedTransversalCoveredAction = Nothing
coveredActionTargetOwner (MappedTransversalCoveredAction action) = Just (atlasOwner (coveredActionOwner action))

{-@ measure atlasTransversalSize @-}
{-@ atlasTransversalSize :: AtlasTransversal source target -> {size:Integer | size > 0} @-}
atlasTransversalSize :: AtlasTransversal source target -> Integer
atlasTransversalSize IdentityAtlasTransversal = 1
atlasTransversalSize (PrimitiveAtlasTransversal _) = 1
atlasTransversalSize (CompositeAtlasTransversal second first) =
  1 + atlasTransversalSize second + atlasTransversalSize first

-- ALIGN: ATLAS-TRANSVERSAL-OWNED-ACTION.
{-@ opaque-reflect transversalCoveredAction @-}
{-@ transversalCoveredAction :: transversal:{AtlasTransversal source target | atlasTransversalCoverageCompatible transversal}
      -> {action:TransversalCoveredAction source target |
           coveredActionSourceOwner action == atlasTransversalCoverageSourceOwner transversal
           && coveredActionTargetOwner action == atlasTransversalCoverageTargetOwner transversal}
      / [atlasTransversalSize transversal] @-}
transversalCoveredAction :: AtlasTransversal source target -> TransversalCoveredAction source target
transversalCoveredAction IdentityAtlasTransversal = UnchangedTransversalCoveredAction
transversalCoveredAction (PrimitiveAtlasTransversal action) =
  let mapped = CoveredActionData (transversalSource action) (transversalTarget action) (mapTransversalAction action)
  in case transversalSourceEquality action of
    AtlasObjectEquality -> case transversalTargetEquality action of
      AtlasObjectEquality -> MappedTransversalCoveredAction mapped
transversalCoveredAction (CompositeAtlasTransversal second first) =
  composeTransversalCoveredActions (transversalCoveredAction second) (transversalCoveredAction first)

{-@ composeTransversalCoveredActions :: second:TransversalCoveredAction middle target
      -> first:{TransversalCoveredAction source middle |
           coveredActionTargetOwner first == Nothing || coveredActionSourceOwner second == Nothing
           || coveredActionTargetOwner first == coveredActionSourceOwner second}
      -> {result:TransversalCoveredAction source target |
           coveredActionSourceOwner result == (if coveredActionSourceOwner first == Nothing then coveredActionSourceOwner second else coveredActionSourceOwner first)
           && coveredActionTargetOwner result == (if coveredActionTargetOwner second == Nothing then coveredActionTargetOwner first else coveredActionTargetOwner second)} @-}
composeTransversalCoveredActions :: TransversalCoveredAction middle target
  -> TransversalCoveredAction source middle -> TransversalCoveredAction source target
composeTransversalCoveredActions UnchangedTransversalCoveredAction first = first
composeTransversalCoveredActions (MappedTransversalCoveredAction (second :: CoveredActionData ma ms md mo mf ta ts td to tf)) first =
  case first of
    UnchangedTransversalCoveredAction -> MappedTransversalCoveredAction second
    MappedTransversalCoveredAction (source :: CoveredActionData sa ss sd so sf ma2 ms2 md2 mo2 mf2) ->
      MappedTransversalCoveredAction (composeCoveredActionData second
        (transportCoveredActionData @sa @ss @sd @so @sf @ma2 @ms2 @md2 @mo2 @mf2
          @sa @ss @sd @ma @ms @md AtlasObjectEquality AtlasObjectEquality source))

-- | Retain the source-domain contract while the syntax refines its indices.
type role CoveredActionConsumer nominal nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data CoveredActionConsumer sa ss sd so sf ta ts td result = CoveredActionConsumer
      { coveredConsumerSource :: Atlas sa ss sd so sf
      , coveredConsumerTarget :: AtlasOwner
      , coveredConsumerUse :: forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == coveredConsumerTarget}
          -> ({source:CoveredPageElement sa ss sd | coveredPageElementValid coveredConsumerSource source}
               -> {image:CoveredPageElement ta ts td | coveredPageElementValid owner image})
          -> result
      } @-}
data CoveredActionConsumer sa ss sd so sf ta ts td result = CoveredActionConsumer
  { coveredConsumerSource :: Atlas sa ss sd so sf
  , coveredConsumerTarget :: AtlasOwner
  , coveredConsumerUse :: forall o f. Atlas ta ts td o f
      -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td) -> result
  }

{-@ transportCoveredConsumer :: AtlasObjectEquality (AtlasObject ta ts td) ta2 ts2 td2
      -> consumer:CoveredActionConsumer sa ss sd so sf ta ts td result
      -> {transported:CoveredActionConsumer sa ss sd so sf ta2 ts2 td2 result |
           coveredConsumerSource transported == coveredConsumerSource consumer
           && coveredConsumerTarget transported == coveredConsumerTarget consumer} @-}
transportCoveredConsumer
  :: forall sa ss sd so sf ta ts td result ta2 ts2 td2.
     AtlasObjectEquality (AtlasObject ta ts td) ta2 ts2 td2
  -> CoveredActionConsumer sa ss sd so sf ta ts td result
  -> CoveredActionConsumer sa ss sd so sf ta2 ts2 td2 result
transportCoveredConsumer AtlasObjectEquality consumer =
  (consumer :: CoveredActionConsumer sa ss sd so sf ta ts td result)

{-@ useIdentityCoveredAction :: consumer:{CoveredActionConsumer a s d o f a s d result |
      coveredConsumerTarget consumer == atlasOwner (coveredConsumerSource consumer)} -> result @-}
useIdentityCoveredAction :: CoveredActionConsumer a s d o f a s d result -> result
useIdentityCoveredAction consumer =
  coveredConsumerUse consumer (coveredConsumerSource consumer) (\source -> source)

{-@ useMappedCoveredAction :: consumer:CoveredActionConsumer sa ss sd so sf ta ts td result
      -> action:{CoveredActionData sa ss sd so2 sf2 ta ts td to tf |
           atlasOwner (coveredActionSource action) == atlasOwner (coveredConsumerSource consumer)
           && atlasOwner (coveredActionOwner action) == coveredConsumerTarget consumer}
      -> result @-}
useMappedCoveredAction :: CoveredActionConsumer sa ss sd so sf ta ts td result
  -> CoveredActionData sa ss sd so2 sf2 ta ts td to tf -> result
useMappedCoveredAction consumer action =
  coveredPageElementOwnersAgree (coveredConsumerSource consumer) (coveredActionSource action) `seq`
  coveredConsumerUse consumer (coveredActionOwner action) (coveredActionMap action)

-- | The callback receives one target owner and a map certified for that owner
-- on every accepted source, so downstream assembly can retain the entire map.
-- ALIGN: ATLAS-TRANSVERSAL-OWNED-ACTION-ELIMINATION.
{-@ withAtlasTransversalCoveredAction
      :: sourceOwner:Atlas sa ss sd so sf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned sourceOwner transversal}
      -> (forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == atlasTransversalCoveredTargetOwner sourceOwner transversal}
            -> ({source:CoveredPageElement sa ss sd | coveredPageElementValid sourceOwner source}
                 -> {image:CoveredPageElement ta ts td | coveredPageElementValid owner image})
            -> result)
      -> result @-}
withAtlasTransversalCoveredAction
  :: forall sa ss sd so sf ta ts td result. Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall o f. Atlas ta ts td o f
        -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td) -> result)
  -> result
withAtlasTransversalCoveredAction sourceOwner transversal useAction =
  let consumer = CoveredActionConsumer sourceOwner (atlasTransversalCoveredTargetOwner sourceOwner transversal) useAction
  in case transversalCoveredAction transversal of
    UnchangedTransversalCoveredAction -> useIdentityCoveredAction
      (transportCoveredConsumer @sa @ss @sd @so @sf @ta @ts @td @result @sa @ss @sd AtlasObjectEquality consumer)
    MappedTransversalCoveredAction (action :: CoveredActionData sa2 ss2 sd2 so2 sf2 ta2 ts2 td2 to tf) ->
      useMappedCoveredAction consumer
        (transportCoveredActionData @sa2 @ss2 @sd2 @so2 @sf2 @ta2 @ts2 @td2 @to @tf
          @sa @ss @sd @ta @ts @td AtlasObjectEquality AtlasObjectEquality action)

-- | Inspect an image using the same retained operation and target owner.
-- ALIGN: ATLAS-TRANSVERSAL-OWNED-ELIMINATION.
{-@ withAtlasTransversalCoveredImage
      :: sourceOwner:Atlas sa ss sd so sf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned sourceOwner transversal}
      -> source:{CoveredPageElement sa ss sd | coveredPageElementValid sourceOwner source}
      -> (forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == atlasTransversalCoveredTargetOwner sourceOwner transversal}
            -> {image:CoveredPageElement ta ts td | coveredPageElementValid owner image}
            -> result)
      -> result @-}
withAtlasTransversalCoveredImage
  :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoveredPageElement sa ss sd
  -> (forall o f. Atlas ta ts td o f -> CoveredPageElement ta ts td -> result)
  -> result
withAtlasTransversalCoveredImage sourceOwner transversal covered useImage =
  withAtlasTransversalCoveredAction sourceOwner transversal
    (\owner forward -> useImage owner (forward covered))

-- | The raw mapper's domain is the actual stored source, or every input for
-- structural identity. Public owned elimination discharges this requirement.
{-@ reflect atlasTransversalCoveredSourceValid @-}
{-@ atlasTransversalCoveredSourceValid :: arrow:{AtlasTransversal source target | atlasTransversalCoverageCompatible arrow}
      -> AtlasCoveredPageElement source -> Bool @-}
atlasTransversalCoveredSourceValid :: AtlasTransversal source target -> AtlasCoveredPageElement source -> Bool
atlasTransversalCoveredSourceValid arrow source =
  case transversalCoveredAction arrow of
    UnchangedTransversalCoveredAction -> True
    MappedTransversalCoveredAction action -> coveredPageElementValid (coveredActionSource action) source

-- | Apply the retained operation. Identity returns the exact input record.
-- ALIGN: ATLAS-TRANSVERSAL-COVERED-IMAGE.
{-@ mapAtlasTransversalCoveredPageElement :: arrow:{AtlasTransversal source target | atlasTransversalCoverageCompatible arrow}
      -> source:{AtlasCoveredPageElement source | atlasTransversalCoveredSourceValid arrow source}
      -> AtlasCoveredPageElement target @-}
mapAtlasTransversalCoveredPageElement
  :: AtlasTransversal source target
  -> AtlasCoveredPageElement source
  -> AtlasCoveredPageElement target
mapAtlasTransversalCoveredPageElement transversal covered =
  case transversalCoveredAction transversal of
    UnchangedTransversalCoveredAction -> covered
    MappedTransversalCoveredAction action -> coveredActionMap action covered

-- | The covered-page-element preservation condition of an Atlas transversal.
-- This is named separately from the operational mapper so downstream
-- restrictions can refer directly to the condition they inherit.
-- ALIGN: ATLAS-TRANSVERSAL-COVERAGE.
{-@ atlasTransversalPreservesCoverage :: arrow:{AtlasTransversal source target | atlasTransversalCoverageCompatible arrow}
      -> source:{AtlasCoveredPageElement source | atlasTransversalCoveredSourceValid arrow source}
      -> AtlasCoveredPageElement target @-}
atlasTransversalPreservesCoverage
  :: AtlasTransversal source target
  -> AtlasCoveredPageElement source
  -> AtlasCoveredPageElement target
atlasTransversalPreservesCoverage = mapAtlasTransversalCoveredPageElement

-- | The identity transversal preserves every covered page element unchanged.
-- ALIGN: ATLAS-TRANSVERSAL-IDENTITY.
{-@ identityAtlasTransversal :: {arrow:AtlasTransversal object object |
      atlasTransversalCoverageSourceOwner arrow == Nothing
      && atlasTransversalCoverageTargetOwner arrow == Nothing
      && atlasTransversalCoverageCompatible arrow
      && atlasTransversalTransposal arrow == identityAtlasTransposal
      && atlasTransposalSourceOwner (atlasTransversalTransposal arrow) == Nothing
      && atlasTransposalTargetOwner (atlasTransversalTransposal arrow) == Nothing
      && TransposalCompatible (atlasTransversalTransposal arrow)} @-}
identityAtlasTransversal :: forall object. AtlasTransversal object object
identityAtlasTransversal =
  let identity = IdentityAtlasTransversal
  in transversalIdentityNative (identityOrderedAtlasTransposal @object)
       (identityAtlasTransposal @object) identity `seq` identity

-- | Retain the public identity certificates as arguments instead of forcing
-- a known constructor whose evaluation can disappear before refinement checking.
{-@ opaque-reflect identityOrderedAtlasTransposal @-}
{-@ transversalIdentityNative :: ordered:{OrderedAtlasTransposal object object |
      ordered == identityOrderedAtlasTransposal
      && orderedAtlasTransposalTransposal ordered == identityAtlasTransposal}
      -> native:{AtlasTransposal object object | native == identityAtlasTransposal
           && atlasTransposalSourceOwner native == Nothing
           && atlasTransposalTargetOwner native == Nothing && TransposalCompatible native}
      -> arrow:{AtlasTransversal object object | transversalIsIdentity arrow}
      -> {atlasTransversalTransposal arrow == native
           && atlasTransposalSourceOwner (atlasTransversalTransposal arrow) == Nothing
           && atlasTransposalTargetOwner (atlasTransversalTransposal arrow) == Nothing
           && TransposalCompatible (atlasTransversalTransposal arrow)} @-}
transversalIdentityNative :: OrderedAtlasTransposal object object -> AtlasTransposal object object
  -> AtlasTransversal object object -> ()
transversalIdentityNative _ _ IdentityAtlasTransversal = ()

-- | The raw composite inherits the ordered normalizer's endpoint observations.
{-@ transversalCompositeOwners :: second:AtlasTransversal middle target
      -> first:AtlasTransversal source middle
      -> {atlasTransposalSourceOwner (atlasTransversalTransposal (CompositeAtlasTransversal second first))
             == atlasTransposalSourceOwner (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first))
           && atlasTransposalTargetOwner (atlasTransversalTransposal (CompositeAtlasTransversal second first))
             == atlasTransposalTargetOwner (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first))
           && (TransposalCompatible (atlasTransversalTransposal (CompositeAtlasTransversal second first))
             <=> TransposalCompatible (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first)))} @-}
transversalCompositeOwners :: AtlasTransversal middle target -> AtlasTransversal source middle -> ()
transversalCompositeOwners second first =
  composeOrderedAtlasTransposals (atlasTransversalOrderedTransposal second)
    (atlasTransversalOrderedTransposal first) `seq` ()

-- | Compose Atlas transversals in categorical order.
{-@ transversalCoverageOwnersEmpty :: arrow:AtlasTransversal source target
      -> {(atlasTransversalCoverageSourceOwner arrow == Nothing)
           <=> (atlasTransversalCoverageTargetOwner arrow == Nothing)} / [atlasTransversalSize arrow] @-}
transversalCoverageOwnersEmpty :: AtlasTransversal source target -> ()
transversalCoverageOwnersEmpty (PrimitiveAtlasTransversal _) = ()
transversalCoverageOwnersEmpty IdentityAtlasTransversal = ()
transversalCoverageOwnersEmpty (CompositeAtlasTransversal second first) =
  transversalCoverageOwnersEmpty first `seq` transversalCoverageOwnersEmpty second `seq`
    case (atlasTransversalCoverageSourceOwner first, atlasTransversalCoverageTargetOwner second) of
      (Nothing, Nothing) -> ()
      (Nothing, Just _) -> ()
      (Just _, Nothing) -> ()
      (Just _, Just _) -> ()

{-@ predicate SameCoverageOwners A B =
      atlasTransversalCoverageSourceOwner A == atlasTransversalCoverageSourceOwner B
      && atlasTransversalCoverageTargetOwner A == atlasTransversalCoverageTargetOwner B
      && (atlasTransversalCoverageCompatible A <=> atlasTransversalCoverageCompatible B) @-}

{-@ transversalCoverageCompatibleAssociativity :: third:AtlasTransversal next target
      -> second:AtlasTransversal middle next -> first:AtlasTransversal source middle
      -> {atlasTransversalCoverageCompatible (CompositeAtlasTransversal third (CompositeAtlasTransversal second first))
           <=> atlasTransversalCoverageCompatible (CompositeAtlasTransversal (CompositeAtlasTransversal third second) first)} @-}
transversalCoverageCompatibleAssociativity :: AtlasTransversal next target -> AtlasTransversal middle next
  -> AtlasTransversal source middle -> ()
transversalCoverageCompatibleAssociativity _ second _ =
  transversalCoverageOwnersEmpty second `seq`
    case (atlasTransversalCoverageSourceOwner second, atlasTransversalCoverageTargetOwner second) of
      (Nothing, Nothing) -> ()
      (Nothing, Just _) -> ()
      (Just _, Nothing) -> ()
      (Just _, Just _) -> ()

{-@ transversalCoverageOwnersAssociativity :: third:AtlasTransversal next target
      -> second:AtlasTransversal middle next -> first:AtlasTransversal source middle
      -> {SameCoverageOwners (CompositeAtlasTransversal third (CompositeAtlasTransversal second first))
           (CompositeAtlasTransversal (CompositeAtlasTransversal third second) first)} @-}
transversalCoverageOwnersAssociativity :: AtlasTransversal next target -> AtlasTransversal middle next
  -> AtlasTransversal source middle -> ()
transversalCoverageOwnersAssociativity third second first =
  transversalCoverageCompatibleAssociativity third second first `seq`
    case (atlasTransversalCoverageSourceOwner first, atlasTransversalCoverageTargetOwner third) of
      (Nothing, Nothing) -> ()
      (Nothing, Just _) -> ()
      (Just _, Nothing) -> ()
      (Just _, Just _) -> ()

-- | Normalize native execution and the independent coverage-owner summary.
-- ALIGN: ATLAS-TRANSVERSAL-COMPOSITION.
-- ALIGN: ATLAS-TRANSVERSAL-NORMALIZED-OWNERS.
-- ALIGN: ATLAS-TRANSVERSAL-NORMALIZED-COVERAGE-OWNERS.
{-@ reflect composeAtlasTransversals @-}
{-@ composeAtlasTransversals :: second:AtlasTransversal middle target
      -> first:AtlasTransversal source middle
      -> {result:AtlasTransversal source target |
           SameCoverageOwners result (CompositeAtlasTransversal second first)
           && atlasTransposalSourceOwner (atlasTransversalTransposal result)
             == atlasTransposalSourceOwner (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first))
           && atlasTransposalTargetOwner (atlasTransversalTransposal result)
             == atlasTransposalTargetOwner (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first))
           && (TransposalCompatible (atlasTransversalTransposal result)
             <=> TransposalCompatible (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first)))}
      / [atlasTransversalSize first] @-}
composeAtlasTransversals
  :: AtlasTransversal middle target
  -> AtlasTransversal source middle
  -> AtlasTransversal source target
composeAtlasTransversals second first =
  atlasTransposalCompositionOwners (atlasTransversalTransposal second)
    (atlasTransversalTransposal first) `seq`
  case (second, first) of
    (IdentityAtlasTransversal, _) -> first
    (_, IdentityAtlasTransversal) -> second
    (_, CompositeAtlasTransversal middle initial) ->
      transversalCoverageOwnersAssociativity second middle initial `seq`
      transversalCompositeOwners middle initial `seq`
      atlasTransposalOwnersAssociativity (atlasTransversalTransposal second)
        (atlasTransversalTransposal middle) (atlasTransversalTransposal initial) `seq`
      let reduced = composeAtlasTransversals second middle
      in transversalCompositeOwners reduced initial `seq`
         atlasTransposalCompositionOwners
           (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal middle))
           (atlasTransversalTransposal initial) `seq`
         atlasTransposalCompositionOwners (atlasTransversalTransposal reduced)
           (atlasTransversalTransposal initial) `seq`
         CompositeAtlasTransversal reduced initial
    _ -> transversalCompositeOwners second first `seq` CompositeAtlasTransversal second first

-- | Use the first coverage action's actual target to certify the next stage.
-- ALIGN: ATLAS-TRANSVERSAL-COVERAGE-OWNED-COMPOSITION.
{-@ atlasTransversalComposeCoverageOwned :: owner:Atlas sa ss sd so sf
      -> first:{AtlasTransversal (AtlasObject sa ss sd) middle | CoveredTransversalOwned owner first}
      -> second:{AtlasTransversal middle target | atlasTransversalCoverageCompatible second
           && (atlasTransversalCoverageSourceOwner second == Nothing
                || atlasTransversalCoverageSourceOwner second == Just (atlasTransversalCoveredTargetOwner owner first))}
      -> {CoveredTransversalOwned owner (composeAtlasTransversals second first)} @-}
atlasTransversalComposeCoverageOwned :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) middle -> AtlasTransversal middle target -> ()
atlasTransversalComposeCoverageOwned _ first second =
  transversalCoverageOwnersEmpty first `seq`
  composeAtlasTransversals second first `seq`
    case atlasTransversalCoverageTargetOwner first of
      Nothing -> ()
      Just _ -> ()

{-@ predicate TransversalNativeAction ARROW NATIVE SOURCE TARGET =
      mapAtlasTransversalObject ARROW SOURCE == mapAtlasTransposalObject NATIVE SOURCE
      && atlasTransversalPreimage ARROW TARGET == atlasTransposalPreimage NATIVE TARGET
      && (atlasTransposalPathValid (atlasTransversalTransposal ARROW) SOURCE
           <=> atlasTransposalPathValid NATIVE SOURCE) @-}

-- | The raw transversal composite executes its normalized ordered projection.
{-@ transversalCompositeActions :: second:AtlasTransversal middle target -> first:AtlasTransversal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {TransversalNativeAction (CompositeAtlasTransversal second first)
           (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first)) source target} @-}
transversalCompositeActions :: AtlasTransversal middle target -> AtlasTransversal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
transversalCompositeActions second first source target =
  composeOrderedAtlasTransposalsRetains (atlasTransversalOrderedTransposal second)
    (atlasTransversalOrderedTransposal first) source target

-- | Outer normalization preserves all raw callbacks of sequential native execution.
-- ALIGN: ATLAS-TRANSVERSAL-NORMALIZED-ACTION.
{-@ composeAtlasTransversalsRetains :: second:AtlasTransversal middle target -> first:AtlasTransversal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {TransversalNativeAction (composeAtlasTransversals second first)
           (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first)) source target}
      / [atlasTransversalSize first] @-}
composeAtlasTransversalsRetains :: forall source middle target. AtlasTransversal middle target -> AtlasTransversal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
composeAtlasTransversalsRetains second first source target
  | transversalIsIdentity second = transversalIdentitySecondRetains second first source target
  | transversalIsIdentity first = transversalIdentityFirstRetains second first source target
  | otherwise = case first of
    CompositeAtlasTransversal middle initial ->
      transversalComposeReassociation second middle initial `seq`
      transversalCompositeActions middle initial source (mapAtlasTransversalObject first source) `seq`
      composeAtlasTransversalsRetains second middle (mapAtlasTransversalObject initial source) target `seq`
      transversalCompositeActions (composeAtlasTransversals second middle) initial source target `seq`
      atlasTransposalAssociativity (atlasTransversalTransposal second)
        (atlasTransversalTransposal middle) (atlasTransversalTransposal initial) source target `seq`
      case atlasTransversalPreimage second target of
        Nothing -> ()
        Just value -> transversalCompositeActions middle initial source value `seq`
          case atlasTransversalPreimage middle value of
            Nothing -> ()
            Just _ -> ()
    PrimitiveAtlasTransversal action ->
      transversalComposePrimitive second action `seq` transversalCompositeActions second first source target
    IdentityAtlasTransversal -> ()

-- | Test identity without transporting the caller's indexed inputs.
{-@ measure transversalIsIdentity @-}
transversalIsIdentity :: AtlasTransversal source target -> Bool
transversalIsIdentity IdentityAtlasTransversal = True
transversalIsIdentity (PrimitiveAtlasTransversal _) = False
transversalIsIdentity (CompositeAtlasTransversal _ _) = False

-- | Expose normalization branches without reindexing the caller's elements.
{-@ transversalComposeReassociation :: second:{AtlasTransversal next target | not (transversalIsIdentity second)}
      -> middle:AtlasTransversal middle next -> first:AtlasTransversal source middle
      -> {composeAtlasTransversals second (CompositeAtlasTransversal middle first)
           == CompositeAtlasTransversal (composeAtlasTransversals second middle) first} @-}
transversalComposeReassociation :: AtlasTransversal next target -> AtlasTransversal middle next
  -> AtlasTransversal source middle -> ()
transversalComposeReassociation second@(PrimitiveAtlasTransversal _) middle first =
  composeAtlasTransversals second (CompositeAtlasTransversal middle first) `seq` ()
transversalComposeReassociation second@(CompositeAtlasTransversal _ _) middle first =
  composeAtlasTransversals second (CompositeAtlasTransversal middle first) `seq` ()
transversalComposeReassociation IdentityAtlasTransversal _ _ = ()

{-@ transversalComposePrimitive :: second:{AtlasTransversal middle target | not (transversalIsIdentity second)}
      -> action:TransversalAction source middle sa ss sd so sf ma ms md mo mf
      -> {composeAtlasTransversals second (PrimitiveAtlasTransversal action)
           == CompositeAtlasTransversal second (PrimitiveAtlasTransversal action)} @-}
transversalComposePrimitive :: AtlasTransversal middle target
  -> TransversalAction source middle sa ss sd so sf ma ms md mo mf -> ()
transversalComposePrimitive second@(PrimitiveAtlasTransversal _) action =
  composeAtlasTransversals second (PrimitiveAtlasTransversal action) `seq` ()
transversalComposePrimitive second@(CompositeAtlasTransversal _ _) action =
  composeAtlasTransversals second (PrimitiveAtlasTransversal action) `seq` ()
transversalComposePrimitive IdentityAtlasTransversal _ = ()

{-@ transversalComposeRightIdentity :: second:{AtlasTransversal source target | not (transversalIsIdentity second)}
      -> identity:{AtlasTransversal source source | transversalIsIdentity identity}
      -> {composeAtlasTransversals second identity == second} @-}
transversalComposeRightIdentity :: AtlasTransversal source target -> AtlasTransversal source source -> ()
transversalComposeRightIdentity second@(PrimitiveAtlasTransversal _) identity@IdentityAtlasTransversal =
  composeAtlasTransversals second identity `seq` ()
transversalComposeRightIdentity second@(CompositeAtlasTransversal _ _) identity@IdentityAtlasTransversal =
  composeAtlasTransversals second identity `seq` ()
transversalComposeRightIdentity IdentityAtlasTransversal _ = ()

{-@ type TransversalIdentitySecondLaw source middle target =
      second:{AtlasTransversal middle target | transversalIsIdentity second}
      -> first:AtlasTransversal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {TransversalNativeAction (composeAtlasTransversals second first)
           (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first)) source target} @-}
{-@ data TransversalIdentitySecondProof source middle target = TransversalIdentitySecondProof
      { transversalIdentitySecondLaw :: TransversalIdentitySecondLaw source middle target } @-}
data TransversalIdentitySecondProof source middle target = TransversalIdentitySecondProof
  { transversalIdentitySecondLaw :: AtlasTransversal middle target -> AtlasTransversal source middle
      -> AtlasTransposalElement source -> AtlasTransposalElement target -> () }

{-@ transversalIdentitySecondProof :: {arrow:AtlasTransversal middle target | transversalIsIdentity arrow}
      -> TransversalIdentitySecondProof source middle target @-}
transversalIdentitySecondProof :: forall source middle target.
  AtlasTransversal middle target -> TransversalIdentitySecondProof source middle target
transversalIdentitySecondProof IdentityAtlasTransversal =
  (TransversalIdentitySecondProof rawTransversalIdentitySecond :: TransversalIdentitySecondProof source middle middle)

{-@ transversalIdentitySecondRetains :: TransversalIdentitySecondLaw source middle target @-}
transversalIdentitySecondRetains :: forall source middle target.
  AtlasTransversal middle target -> AtlasTransversal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
transversalIdentitySecondRetains second first source target =
  case transversalIdentitySecondProof @source @middle @target second of
    TransversalIdentitySecondProof law -> law second first source target

{-@ rawTransversalIdentitySecond :: TransversalIdentitySecondLaw source object object @-}
rawTransversalIdentitySecond :: forall source object.
  AtlasTransversal object object -> AtlasTransversal source object
  -> AtlasTransposalElement source -> AtlasTransposalElement object -> ()
rawTransversalIdentitySecond identity@IdentityAtlasTransversal first source target =
  transversalIdentityNative (identityOrderedAtlasTransposal @object)
    (identityAtlasTransposal @object) identity `seq`
  identityAtlasTransposalRetains (identityAtlasTransposal @object) (mapAtlasTransversalObject first source) `seq`
  identityAtlasTransposalRetains (identityAtlasTransposal @object) target

{-@ type TransversalIdentityFirstLaw source middle target =
      second:AtlasTransversal middle target
      -> first:{AtlasTransversal source middle | transversalIsIdentity first}
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {TransversalNativeAction (composeAtlasTransversals second first)
           (composeAtlasTransposals (atlasTransversalTransposal second) (atlasTransversalTransposal first)) source target} @-}
{-@ data TransversalIdentityFirstProof source middle target = TransversalIdentityFirstProof
      { transversalIdentityFirstLaw :: TransversalIdentityFirstLaw source middle target } @-}
data TransversalIdentityFirstProof source middle target = TransversalIdentityFirstProof
  { transversalIdentityFirstLaw :: AtlasTransversal middle target -> AtlasTransversal source middle
      -> AtlasTransposalElement source -> AtlasTransposalElement target -> () }

{-@ transversalIdentityFirstProof :: {arrow:AtlasTransversal source middle | transversalIsIdentity arrow}
      -> TransversalIdentityFirstProof source middle target @-}
transversalIdentityFirstProof :: forall source middle target.
  AtlasTransversal source middle -> TransversalIdentityFirstProof source middle target
transversalIdentityFirstProof IdentityAtlasTransversal =
  (TransversalIdentityFirstProof rawTransversalIdentityFirst :: TransversalIdentityFirstProof source source target)

{-@ transversalIdentityFirstRetains :: TransversalIdentityFirstLaw source middle target @-}
transversalIdentityFirstRetains :: forall source middle target.
  AtlasTransversal middle target -> AtlasTransversal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
transversalIdentityFirstRetains second first source target =
  case transversalIdentityFirstProof @source @middle @target first of
    TransversalIdentityFirstProof law -> law second first source target

{-@ rawTransversalIdentityFirst :: TransversalIdentityFirstLaw object object target @-}
rawTransversalIdentityFirst :: forall object target.
  AtlasTransversal object target -> AtlasTransversal object object
  -> AtlasTransposalElement object -> AtlasTransposalElement target -> ()
rawTransversalIdentityFirst second first source target
  | transversalIsIdentity second = transversalIdentitySecondRetains second first source target
rawTransversalIdentityFirst second first@IdentityAtlasTransversal source target =
  transversalComposeRightIdentity second first `seq`
  transversalIdentityNative (identityOrderedAtlasTransposal @object)
    (identityAtlasTransposal @object) first `seq`
  identityAtlasTransposalRetains (identityAtlasTransposal @object) source `seq`
  case atlasTransversalPreimage second target of
    Nothing -> ()
    Just value -> identityAtlasTransposalRetains (identityAtlasTransposal @object) value

-- | Composition retains ownership at the recovered intermediate owner.
-- ALIGN: ATLAS-TRANSVERSAL-COMPOSE-OWNED.
{-@ atlasTransversalComposeOwned :: witness:AtlasWitness source
      -> first:{AtlasTransversal source middle | TransposalOwnedBy witness (atlasTransversalTransposal first)}
      -> second:{AtlasTransversal middle target |
           TransposalOwnedBy (atlasTransposalTargetWitness witness (atlasTransversalTransposal first)) (atlasTransversalTransposal second)}
      -> {TransposalOwnedBy witness (atlasTransversalTransposal (composeAtlasTransversals second first))} @-}
atlasTransversalComposeOwned :: AtlasWitness source -> AtlasTransversal source middle
  -> AtlasTransversal middle target -> ()
atlasTransversalComposeOwned witness first second =
  atlasTransposalComposeOwned witness (atlasTransversalTransposal first) (atlasTransversalTransposal second) `seq`
    composeAtlasTransversals second first `seq` ()

-- | Atlas transversals form the next wide subcategory in the restriction
-- chain.
instance Category AtlasTransversal where
  id = identityAtlasTransversal
  (.) = composeAtlasTransversals

-- | Apply the inherited injective, order-preserving object map.
{-@ reflect mapAtlasTransversalObject @-}
mapAtlasTransversalObject
  :: AtlasTransversal source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement target
mapAtlasTransversalObject transversal =
  mapOrderedAtlasTransposalObject
    (atlasTransversalOrderedTransposal transversal)

-- | Try to recover an element under the inherited injective object map.
{-@ reflect atlasTransversalPreimage @-}
atlasTransversalPreimage
  :: AtlasTransversal source target
  -> AtlasTransposalElement target
  -> Maybe (AtlasTransposalElement source)
atlasTransversalPreimage transversal =
  orderedAtlasTransposalPreimage
    (atlasTransversalOrderedTransposal transversal)

-- | Invoke the inherited injectivity certificate.
atlasTransversalLeftInverse
  :: AtlasTransversal source target
  -> AtlasTransposalElement source
  -> ()
atlasTransversalLeftInverse transversal =
  orderedAtlasTransposalLeftInverse
    (atlasTransversalOrderedTransposal transversal)

-- | Invoke the inherited strict-order preservation certificate.
atlasTransversalPreservesOrder
  :: AtlasTransversal source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement source
  -> ()
atlasTransversalPreservesOrder transversal =
  orderedAtlasTransposalPreservesOrder
    (atlasTransversalOrderedTransposal transversal)

-- | Recover the underlying pagination morphism.
atlasTransversalPagination
  :: AtlasWitness source
  -> AtlasTransversal source target
  -> PaginationMorphism
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
atlasTransversalPagination sourceWitness transversal =
  orderedAtlasTransposalPagination
    sourceWitness
    (atlasTransversalOrderedTransposal transversal)

-- | Apply the included arrow to a padded page element.
mapAtlasTransversalElement
  :: AtlasWitness source
  -> AtlasTransversal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> SomePageElement (AtlasObjectPaginationScope target)
mapAtlasTransversalElement sourceWitness transversal =
  mapOrderedAtlasTransposalElement
    sourceWitness
    (atlasTransversalOrderedTransposal transversal)

-- | Apply the included arrow to a page-element arrow.
mapAtlasTransversalArrow
  :: AtlasWitness source
  -> AtlasTransversal source target
  -> PageElementArrow
       (AtlasObjectPaginationScope source) sourceObject targetObject
  -> SomePageElementArrow (AtlasObjectPaginationScope target)
mapAtlasTransversalArrow sourceWitness transversal =
  mapOrderedAtlasTransposalArrow
    sourceWitness
    (atlasTransversalOrderedTransposal transversal)

-- | Apply the included arrow to a cell and its dependent datum.
{-@ mapAtlasTransversalData :: witness:AtlasWitness source
      -> arrow:{AtlasTransversal source target | TransposalOwnedBy witness (atlasTransversalTransposal arrow)}
      -> occurrence:PageElement (AtlasObjectPaginationScope source) object
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner witness
           && materializedImageTargetOwner image
                == atlasWitnessOwner (atlasTransposalTargetWitness witness (atlasTransversalTransposal arrow))} @-}
mapAtlasTransversalData
  :: AtlasWitness source
  -> AtlasTransversal source target
  -> PageElement (AtlasObjectPaginationScope source) sourceObject
  -> AtlasMorphismImage
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
       sourceObject
mapAtlasTransversalData sourceWitness transversal =
  mapOrderedAtlasTransposalData
    sourceWitness
    (atlasTransversalOrderedTransposal transversal)
