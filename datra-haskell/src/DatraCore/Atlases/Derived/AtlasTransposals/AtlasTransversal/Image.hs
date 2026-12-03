{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Exact dependent images and coverage obligations for ordered transposals.
module AtlasTransversal.Image
  ( TransversalImage (..), TransversalImageIdentity
  , transversalImageIdentity, transversalImageIdentityAgrees
  , transversalImage, transversalImageFor, withTransversalImage
  , transversalImageCovered, transversalImageCoveredFor, transversalImageWitnessCovers
  , acceptedTransversalImage, acceptedTransversalPayload, normalizeTransversalImage
  , transportCoverageOwner, transportCoverageInput, coverageSourceWitness
  , CoveredMorphismApplication, coveredMorphismApplication
  , applicationAction, applicationInput, applicationImage
  , CoveredMorphismApplicationIdentity, coveredMorphismApplicationIdentity
  , applicationIdentityImage, transportCoveredMorphismApplication
  , orderedApplicationImageAgrees
  ) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality (..)
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , AtlasWitness, atlasWitness, atlasWitnessOwner, atlasOwner, atlasAcceptsDatum, normalizeAtlasElement
  , AtlasMorphismImage, materializedImageSource, materializedImageSourceOwner
  , OwnedAtlasInsertion, withAtlasMorphismImage
  , ownedInsertionSourceOwner, ownedInsertionSource, ownedInsertionTarget )
import Atlas.Morphism (applyOwnedInsertion, AtlasMorphismAction, atlasMorphismSource)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasMorphismActionIdentity)
import Atlas.Witness (atlasWitnessFor, atlasOwnersMembershipAgrees)
import AtlasCoveredPageElement
  ( CoverageWitness, CoveredPageElement, AtlasCoveredPageElement
  , withAtlasCoveredPageElementOf, coverageWitnessCovers, coveredPageElementValid
  , coveredPageElementIdentity, coveredObservationAt, atlasCoveredByWitness )
import AtlasExtent (cellTraceValid)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal, mapOrderedAtlasTransposalData, orderedAtlasTransposalTransposal )
import PageElements.Structure (PageElement)

-- | The ordered action belongs to the exact source and target allocations.
{-@ predicate TransversalOwners S T O =
      TransposalCompatible (orderedAtlasTransposalTransposal O)
      && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal O) == Nothing
           || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal O) == Just (atlasOwner S))
      && ((atlasTransposalTargetOwner (orderedAtlasTransposalTransposal O) == Nothing && atlasOwner S == atlasOwner T)
           || atlasTransposalTargetOwner (orderedAtlasTransposalTransposal O) == Just (atlasOwner T)) @-}

-- | A materialized dependent image shared by the coverage predicate and
-- the mapper. Its cell index remains existential rather than being erased.
type role TransversalImage nominal nominal
{-@ data TransversalImage scope cellData where
      TransversalImage :: forall scope cellData object.
        occurrence:PageElement scope object -> datum:cellData object -> TransversalImage scope cellData @-}
data TransversalImage scope cellData where
  TransversalImage :: forall scope cellData object.
    PageElement scope object -> cellData object -> TransversalImage scope cellData

-- | Normalize the occurrence while retaining the complete dependent datum.
-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-NORMALIZATION.
{-@ reflect normalizeTransversalImage @-}
normalizeTransversalImage :: Atlas a s d o f -> TransversalImage s d -> TransversalImage s d
normalizeTransversalImage owner (TransversalImage occurrence datum) =
  TransversalImage (normalizeAtlasElement owner occurrence) datum

data TransversalImageIdentity where
  TransversalImageIdentity :: TransversalImage scope cellData -> TransversalImageIdentity

-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-IDENTITY.
{-@ reflect transversalImageIdentity @-}
transversalImageIdentity :: TransversalImage scope cellData -> TransversalImageIdentity
transversalImageIdentity = TransversalImageIdentity

-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-IDENTITY-AGREES.
{-@ transversalImageIdentityAgrees :: first:TransversalImage s d
      -> second:{TransversalImage s d | transversalImageIdentity second == transversalImageIdentity first}
      -> {first == second} @-}
transversalImageIdentityAgrees :: TransversalImage s d -> TransversalImage s d -> ()
transversalImageIdentityAgrees _ _ = ()

-- | Keep the action and its accepted covered input together while changing
-- object indices. An observer of this package never needs to apply an erased
-- action to an independently cast datum.
{-@ data CoveredMorphismApplication m sa ta ss ts sd td so sf to tf = CoveredMorphismApplication
      { applicationAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      , applicationInput :: {input:CoveredPageElement sa ss sd |
           coveredPageElementValid (atlasMorphismSource applicationAction) input}
      } @-}
data CoveredMorphismApplication m sa ta ss ts sd td so sf to tf = CoveredMorphismApplication
  { applicationAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  , applicationInput :: CoveredPageElement sa ss sd
  }

-- ALIGN: ATLAS-COVERED-APPLICATION.
{-@ reflect coveredMorphismApplication @-}
{-@ coveredMorphismApplication :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> input:{CoveredPageElement sa ss sd | coveredPageElementValid (atlasMorphismSource action) input}
      -> {result:CoveredMorphismApplication m sa ta ss ts sd td so sf to tf |
           applicationAction result == action && applicationInput result == input} @-}
coveredMorphismApplication :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> CoveredPageElement sa ss sd -> CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
coveredMorphismApplication = CoveredMorphismApplication

-- ALIGN: ATLAS-COVERED-APPLICATION-IMAGE.
{-@ reflect applicationImage @-}
applicationImage :: CoveredMorphismApplication m sa ta ss ts sd td so sf to tf -> TransversalImage ts td
applicationImage (CoveredMorphismApplication action input) =
  withAtlasCoveredPageElementOf (atlasMorphismSource action) input (applicationDatumImage action)

{-@ reflect applicationDatumImage @-}
{-@ applicationDatumImage :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:PageElement ss object
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> CoverageWitness sa ss sd -> TransversalImage ts td @-}
applicationDatumImage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> CoverageWitness sa ss sd -> TransversalImage ts td
applicationDatumImage action source datum _ =
  acceptedTransversalImage (atlasMorphismSource action) source datum (mapAtlasMorphismActionData action source)

-- | Retain the complete dependent image when the ordered and primitive
-- evaluators agree at every occurrence.
-- ALIGN: ATLAS-ORDERED-COVERED-APPLICATION.
{-@ orderedApplicationImageAgrees :: witness:AtlasWitness source
      -> application:{CoveredMorphismApplication m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           atlasOwner (atlasMorphismSource (applicationAction application)) == atlasWitnessOwner witness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> (forall object. occurrence:PageElement (AtlasObjectPaginationScope source) object
           -> {mapOrderedAtlasTransposalData witness ordered occurrence
                == mapAtlasMorphismActionData (applicationAction application) occurrence})
      -> {transversalImage witness (atlasMorphismSource (applicationAction application)) ordered (applicationInput application)
           == applicationImage application} @-}
orderedApplicationImageAgrees :: AtlasWitness source
  -> CoveredMorphismApplication m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> OrderedAtlasTransposal source target
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object -> ()) -> ()
orderedApplicationImageAgrees witness application ordered agrees =
  let owner = atlasMorphismSource (applicationAction application)
  in withAtlasCoveredPageElementOf owner (applicationInput application) $ \source datum coverage ->
       atlasCoveredByWitness owner source datum coverage `seq`
       orderedApplicationImageAt witness application ordered agrees source datum coverage

{-@ orderedApplicationImageAt :: witness:AtlasWitness source
      -> application:{CoveredMorphismApplication m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           atlasOwner (atlasMorphismSource (applicationAction application)) == atlasWitnessOwner witness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> (forall cell. occurrence:PageElement (AtlasObjectPaginationScope source) cell
           -> {mapOrderedAtlasTransposalData witness ordered occurrence
                == mapAtlasMorphismActionData (applicationAction application) occurrence})
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object |
           cellTraceValid (atlasMorphismSource (applicationAction application)) occurrence}
      -> datum:{AtlasObjectCellData source object |
           atlasAcceptsDatum (atlasMorphismSource (applicationAction application)) occurrence datum}
      -> coverage:{CoverageWitness (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           coverageWitnessCovers (atlasMorphismSource (applicationAction application)) occurrence datum coverage
           && atlasCoveredByWitness (atlasMorphismSource (applicationAction application)) occurrence datum coverage
                == applicationInput application}
      -> {transversalImage witness (atlasMorphismSource (applicationAction application)) ordered (applicationInput application)
           == applicationImage application} @-}
orderedApplicationImageAt :: AtlasWitness source
  -> CoveredMorphismApplication m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> OrderedAtlasTransposal source target
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell -> ())
  -> PageElement (AtlasObjectPaginationScope source) object -> AtlasObjectCellData source object
  -> CoverageWitness (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
orderedApplicationImageAt witness application@(CoveredMorphismApplication action input) ordered agrees source datum coverage =
  let owner = atlasMorphismSource action
  in agrees source `seq`
     coveredObservationAt owner source datum coverage (applicationDatumImage action) `seq`
     coveredObservationAt owner source datum coverage (transversalDatumImage witness owner ordered) `seq`
     applicationDatumImage action source datum coverage `seq`
     transversalDatumImage witness owner ordered source datum coverage `seq`
     applicationImage application `seq`
     transversalImage witness owner ordered input `seq` ()

data CoveredMorphismApplicationIdentity where
  CoveredMorphismApplicationIdentity :: CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
    -> CoveredMorphismApplicationIdentity

-- ALIGN: ATLAS-COVERED-APPLICATION-IDENTITY.
{-@ reflect coveredMorphismApplicationIdentity @-}
coveredMorphismApplicationIdentity :: CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
  -> CoveredMorphismApplicationIdentity
coveredMorphismApplicationIdentity = CoveredMorphismApplicationIdentity

-- ALIGN: ATLAS-COVERED-APPLICATION-OBSERVATION.
{-@ reflect applicationIdentityImage @-}
applicationIdentityImage :: CoveredMorphismApplicationIdentity -> TransversalImageIdentity
applicationIdentityImage (CoveredMorphismApplicationIdentity application) =
  transversalImageIdentity (applicationImage application)

-- ALIGN: ATLAS-COVERED-APPLICATION-INDEX.
{-@ opaque-reflect transportCoveredMorphismApplication @-}
{-@ transportCoveredMorphismApplication :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
      -> application:CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
      -> {native:CoveredMorphismApplication m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           coveredMorphismApplicationIdentity native == coveredMorphismApplicationIdentity application
           && atlasMorphismActionIdentity (applicationAction native) == atlasMorphismActionIdentity (applicationAction application)
           && coveredPageElementIdentity (applicationInput native) == coveredPageElementIdentity (applicationInput application)
           && transversalImageIdentity (applicationImage native) == transversalImageIdentity (applicationImage application)} @-}
transportCoveredMorphismApplication :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
  -> CoveredMorphismApplication m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
transportCoveredMorphismApplication AtlasObjectEquality AtlasObjectEquality application =
  applicationIdentityImage (coveredMorphismApplicationIdentity application) `seq`
    (application :: CoveredMorphismApplication m sa ta ss ts sd td so sf to tf)

-- ALIGN: ATLAS-TRANSVERSAL-ACCEPTED-IMAGE.
{-@ reflect transversalImage @-}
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
  withAtlasCoveredPageElementOf sourceOwner covered (transversalDatumImage sourceWitness sourceOwner ordered)

{-@ reflect transversalDatumImage @-}
{-@ transversalDatumImage :: witness:AtlasWitness source
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner owner == atlasWitnessOwner witness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> occurrence:PageElement (AtlasObjectPaginationScope source) object
      -> datum:{AtlasObjectCellData source object | atlasAcceptsDatum owner occurrence datum}
      -> coverage:{CoverageWitness (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           coverageWitnessCovers owner occurrence datum coverage}
      -> TransversalImage (AtlasObjectPaginationScope target) (AtlasObjectCellData target) @-}
transversalDatumImage :: AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> OrderedAtlasTransposal source target -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasObjectCellData source object
  -> CoverageWitness (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> TransversalImage (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
transversalDatumImage witness owner ordered occurrence datum _ =
  acceptedTransversalImage owner occurrence datum (mapOrderedAtlasTransposalData witness ordered occurrence)

-- ALIGN: ATLAS-TRANSVERSAL-ACCEPTED-PAYLOAD.
{-@ reflect acceptedTransversalImage @-}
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

{-@ reflect acceptedTransversalPayload @-}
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

-- ALIGN: ATLAS-COVERED-INDEX-PAYLOAD.
{-@ opaque-reflect transportCoverageInput @-}
{-@ transportCoverageInput :: equality:AtlasObjectEquality object a s d -> owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> {result:AtlasCoveredPageElement object |
           coveredPageElementValid (transportCoverageOwner equality owner) result
           && coveredPageElementIdentity result == coveredPageElementIdentity covered} @-}
transportCoverageInput :: forall object a s d o f. AtlasObjectEquality object a s d -> Atlas a s d o f
  -> CoveredPageElement a s d -> AtlasCoveredPageElement object
transportCoverageInput AtlasObjectEquality _ covered = (covered :: CoveredPageElement a s d)

-- | Construct the witness at native carrier types before evaluating an arrow.
nativeCoverageEquality :: AtlasObjectEquality source a s d -> AtlasObjectEquality source
    (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
nativeCoverageEquality AtlasObjectEquality = AtlasObjectEquality

{-@ opaque-reflect coverageSourceWitness @-}
{-@ coverageSourceWitness :: AtlasObjectEquality source a s d
      -> owner:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) o f
      -> {witness:AtlasWitness source | atlasWitnessOwner witness == atlasOwner owner} @-}
coverageSourceWitness :: AtlasObjectEquality source a s d
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) o f
  -> AtlasWitness source
coverageSourceWitness equality owner = atlasWitnessFor (nativeCoverageEquality equality) owner

-- | Reindex the same image through the retained object equalities.
-- ALIGN: ATLAS-TRANSVERSAL-INDEX-IMAGE.
{-@ opaque-reflect transversalImageFor @-}
{-@ transversalImageFor :: sourceEquality:AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
      -> sourceAtlas:Atlas sa ss sd so sf
      -> ordered:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal ordered)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasOwner sourceAtlas))}
      -> covered:{CoveredPageElement sa ss sd | coveredPageElementValid sourceAtlas covered}
      -> {result:TransversalImage ts td | transversalImageIdentity result == transversalImageIdentity
           (transversalImage
             (coverageSourceWitness sourceEquality (transportCoverageOwner sourceEquality sourceAtlas))
             (transportCoverageOwner sourceEquality sourceAtlas) ordered
             (transportCoverageInput sourceEquality sourceAtlas covered))} @-}
transversalImageFor
  :: forall source sa ss sd target ta ts td so sf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> Atlas sa ss sd so sf -> OrderedAtlasTransposal source target
  -> CoveredPageElement sa ss sd -> TransversalImage ts td
transversalImageFor sourceEquality AtlasObjectEquality sourceAtlas ordered covered =
  let nativeOwner = transportCoverageOwner sourceEquality sourceAtlas
  in transversalImage (coverageSourceWitness sourceEquality nativeOwner) nativeOwner
       ordered (transportCoverageInput sourceEquality sourceAtlas covered)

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

-- | Check a witness against the occurrence and datum of one complete image.
-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-WITNESS.
{-@ reflect transversalImageWitnessCovers @-}
transversalImageWitnessCovers :: Atlas a s d o f -> TransversalImage s d -> CoverageWitness a s d -> Bool
transversalImageWitnessCovers owner (TransversalImage occurrence datum) witness =
  coverageWitnessCovers owner occurrence datum witness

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
  transversalImageWitnessCovers targetAtlas
    (transversalImageFor sourceEquality targetEquality sourceAtlas ordered covered) witness

