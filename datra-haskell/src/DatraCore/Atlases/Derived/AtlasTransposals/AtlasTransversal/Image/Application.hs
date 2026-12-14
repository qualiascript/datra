{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Application observations are separate from runtime image operations, so
-- extending these proofs does not invalidate the transversal implementation.
module AtlasTransversal.Image.Application
  ( CoveredMorphismApplication, coveredMorphismApplication
  , applicationAction, applicationInput, applicationImage, applicationImageAt
  , CoveredMorphismApplicationIdentity, coveredMorphismApplicationIdentity
  , applicationIdentityImage, transportCoveredMorphismApplication
  , orderedApplicationImageAgrees, primitiveApplicationImageAgrees ) where

import Atlas
  ( Atlas, AtlasObjectEquality (..), AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , AtlasWitness, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum, atlasMorphism )
import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource )
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasMorphismActionIdentity, atlasMorphismActionFor)
import Atlas.Witness (atlasWitnessOwnerAgrees)
import AtlasTransposal (atlasTransposalHom, atlasTransposalSourceOwner)
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessCovers
  , coveredPageElementIdentity, withAtlasCoveredPageElementOf, atlasCoveredByWitness, coveredObservationAt )
import AtlasExtent (cellTraceValid)
import AtlasTransversal.Image.Evaluation (acceptedTransversalImage, actionTransversalImage)
import AtlasTransversal.Image
  ( TransversalImage (..), TransversalImageIdentity, transversalImageIdentity
  , transportCoverageOwner, transportCoverageInput, coverageSourceWitness
  , transversalImage, transversalImageFor, transversalDatumImage, transversalImageIdentityAgrees )
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal, orderedAtlasTransposalTransposal, mapOrderedAtlasTransposalData )
import OrderedAtlasTransposal.Action (orderedAtlasTransposalActionDataAgrees)
import PageElements.Structure (PageElement)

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
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> CoverageWitness sa ss sd -> TransversalImage ts td @-}
applicationDatumImage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> CoverageWitness sa ss sd -> TransversalImage ts td
applicationDatumImage action source datum _ = actionTransversalImage action source datum

-- | Evaluate a complete application at the certified dependent input that
-- reconstructs it. The cell index is kept local to the observation.
-- ALIGN: ATLAS-COVERED-APPLICATION-AT.
{-@ applicationImageAt :: application:CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource (applicationAction application)) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource (applicationAction application)) source datum}
      -> witness:{CoverageWitness sa ss sd |
           coverageWitnessCovers (atlasMorphismSource (applicationAction application)) source datum witness
           && atlasCoveredByWitness (atlasMorphismSource (applicationAction application)) source datum witness
                == applicationInput application}
      -> {applicationImage application == acceptedTransversalImage
           (atlasMorphismSource (applicationAction application)) source datum
           (mapAtlasMorphismActionData (applicationAction application) source)} @-}
applicationImageAt :: CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> CoverageWitness sa ss sd -> ()
applicationImageAt application@(CoveredMorphismApplication action _) source datum witness =
  coveredObservationAt (atlasMorphismSource action) source datum witness (applicationDatumImage action) `seq`
  applicationDatumImage action source datum witness `seq`
  applicationImage application `seq` ()

-- | Retain the complete dependent image when the ordered and primitive
-- evaluators agree at every valid owning occurrence.
-- ALIGN: ATLAS-ORDERED-COVERED-APPLICATION.
{-@ orderedApplicationImageAgrees :: witness:AtlasWitness source
      -> application:{CoveredMorphismApplication m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           atlasOwner (atlasMorphismSource (applicationAction application)) == atlasWitnessOwner witness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> (forall object. occurrence:{PageElement (AtlasObjectPaginationScope source) object |
           cellTraceValid (atlasMorphismSource (applicationAction application)) occurrence}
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
      -> (forall cell. occurrence:{PageElement (AtlasObjectPaginationScope source) cell |
           cellTraceValid (atlasMorphismSource (applicationAction application)) occurrence}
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
{-@ transportCoveredMorphismApplication :: sourceEquality:AtlasObjectEquality source sa ss sd -> targetEquality:AtlasObjectEquality target ta ts td
      -> application:CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
      -> {native:CoveredMorphismApplication m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           coveredMorphismApplicationIdentity native == coveredMorphismApplicationIdentity application
           && atlasMorphismActionIdentity (applicationAction native) == atlasMorphismActionIdentity (applicationAction application)
           && coveredPageElementIdentity (applicationInput native) == coveredPageElementIdentity (applicationInput application)
           && transversalImageIdentity (applicationImage native) == transversalImageIdentity (applicationImage application)
           && applicationAction native == atlasMorphismActionFor sourceEquality targetEquality (applicationAction application)
           && atlasMorphismSource (applicationAction native) == transportCoverageOwner sourceEquality
                (atlasMorphismSource (applicationAction application))
           && applicationInput native == transportCoverageInput sourceEquality
                (atlasMorphismSource (applicationAction application)) (applicationInput application)} @-}
transportCoveredMorphismApplication :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> CoveredMorphismApplication m sa ta ss ts sd td so sf to tf
  -> CoveredMorphismApplication m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
transportCoveredMorphismApplication sourceEquality@AtlasObjectEquality targetEquality@AtlasObjectEquality application =
  atlasMorphismActionFor sourceEquality targetEquality (applicationAction application) `seq`
  transportCoverageOwner sourceEquality (atlasMorphismSource (applicationAction application)) `seq`
  transportCoverageInput sourceEquality (atlasMorphismSource (applicationAction application)) (applicationInput application) `seq`
  applicationIdentityImage (coveredMorphismApplicationIdentity application) `seq`
    (application :: CoveredMorphismApplication m sa ta ss ts sd td so sf to tf)

-- | Transport the complete application before comparing the native ordered
-- evaluator with the exact primitive action stored in its symbolic hom.
-- ALIGN: ATLAS-PRIMITIVE-COVERED-APPLICATION.
{-@ primitiveApplicationImageAgrees :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> ordered:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal ordered)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered)
                     == Just (atlasOwner (atlasMorphismSource action)))
           && symbolicHomPrimitiveMorphism (atlasTransposalHom (orderedAtlasTransposalTransposal ordered))
                == Just (atlasMorphism (atlasMorphismActionFor sourceEquality targetEquality action))}
      -> input:{CoveredPageElement sa ss sd | coveredPageElementValid (atlasMorphismSource action) input}
      -> {transversalImageFor sourceEquality targetEquality (atlasMorphismSource action) ordered input
           == applicationImage (coveredMorphismApplication action input)} @-}
primitiveApplicationImageAgrees :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> OrderedAtlasTransposal source target -> CoveredPageElement sa ss sd -> ()
primitiveApplicationImageAgrees sourceEquality targetEquality action ordered input =
  let application = coveredMorphismApplication action input
      native = transportCoveredMorphismApplication sourceEquality targetEquality application
      nativeOwner = transportCoverageOwner sourceEquality (atlasMorphismSource action)
      witness = coverageSourceWitness sourceEquality nativeOwner
      image = transversalImageFor sourceEquality targetEquality (atlasMorphismSource action) ordered input
  in orderedApplicationImageAgrees witness native ordered
       (\occurrence ->
         atlasWitnessOwnerAgrees witness nativeOwner occurrence `seq`
         orderedAtlasTransposalActionDataAgrees witness (applicationAction native) ordered occurrence) `seq`
     transversalImage witness nativeOwner ordered
       (transportCoverageInput sourceEquality (atlasMorphismSource action) input) `seq`
     transversalImageIdentityAgrees @ts @td (applicationImage application) image
