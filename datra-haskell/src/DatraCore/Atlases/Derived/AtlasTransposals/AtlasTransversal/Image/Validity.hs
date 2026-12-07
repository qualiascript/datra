{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Owning validity of the exact dependent image evaluated by a native arrow.
module AtlasTransversal.Image.Validity
  ( transversalImageValidAtTarget, transversalImageForValid ) where

import Atlas
  ( Atlas, AtlasObjectEquality (..), AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , AtlasWitness, atlasWitnessOwner, atlasOwner )
import AtlasCoveredPageElement
  ( AtlasCoveredPageElement, CoveredPageElement, coveredPageElementValid )
import AtlasTransposal (atlasTransposalTargetWitness)
import AtlasTransversal.Image
  ( transversalImage, transversalImageFor
  , transportCoverageOwner, transportCoverageInput, coverageSourceWitness, transversalImageIdentityAgrees )
import AtlasTransversal.Image.Native (orderedMaterializedImage)
import AtlasTransversal.Image.Payload (TransversalImage, transversalImageIdentity, transversalImageValid)
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal, orderedAtlasTransposalTransposal, orderedAtlasTransposalHom
  , orderedAtlasTransposalHomOwned )

-- ALIGN: ATLAS-NATIVE-COVERED-IMAGE-VALIDITY.
{-@ transversalImageValidAtTarget :: witness:AtlasWitness source
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner owner == atlasWitnessOwner witness}
      -> targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> ordered:{OrderedAtlasTransposal source target | TransversalOwners owner targetOwner ordered}
      -> input:{AtlasCoveredPageElement source | coveredPageElementValid owner input}
      -> {transversalImageValid targetOwner (transversalImage witness owner ordered input)} @-}
transversalImageValidAtTarget :: AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> OrderedAtlasTransposal source target -> AtlasCoveredPageElement source -> ()
transversalImageValidAtTarget witness owner targetOwner ordered input =
  atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal ordered) `seq`
  orderedAtlasTransposalHomOwned witness ordered `seq`
  orderedMaterializedImage witness owner ordered targetOwner input

-- | Genuine carrier equalities retain the same complete valid output.
-- ALIGN: ATLAS-NATIVE-INDEX-IMAGE-VALIDITY.
{-@ transversalImageForValid :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> owner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> ordered:{OrderedAtlasTransposal source target | TransversalOwners owner targetOwner ordered}
      -> input:{CoveredPageElement sa ss sd | coveredPageElementValid owner input}
      -> {transversalImageValid targetOwner
           (transversalImageFor sourceEquality targetEquality owner ordered input)} @-}
transversalImageForValid :: forall source sa ss sd target ta ts td so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> OrderedAtlasTransposal source target -> CoveredPageElement sa ss sd -> ()
transversalImageForValid sourceEquality targetEquality owner targetOwner ordered input =
  let nativeOwner = transportCoverageOwner sourceEquality owner
      nativeTarget = transportCoverageOwner targetEquality targetOwner
      witness = coverageSourceWitness sourceEquality nativeOwner
      covered = transportCoverageInput sourceEquality owner input
      nativeImage = transversalImage witness nativeOwner ordered covered
      image = transversalImageFor sourceEquality targetEquality owner ordered input
  in transversalImageValidAtTarget witness nativeOwner nativeTarget ordered covered `seq`
     transversalImageIdentityAgrees @ts @td
       (unindexValidTransversalImage targetEquality targetOwner nativeImage) image

-- | Preserve the complete image and its domain before hiding native projections.
-- ALIGN: ATLAS-NATIVE-IMAGE-UNINDEX.
{-@ opaque-reflect unindexValidTransversalImage @-}
{-@ unindexValidTransversalImage :: equality:AtlasObjectEquality object a s d
      -> owner:Atlas a s d o f
      -> image:{TransversalImage (AtlasObjectPaginationScope object) (AtlasObjectCellData object) |
           transversalImageValid (transportCoverageOwner equality owner) image}
      -> {result:TransversalImage s d | transversalImageValid owner result
           && transversalImageIdentity result == transversalImageIdentity image} @-}
unindexValidTransversalImage :: forall object a s d o f. AtlasObjectEquality object a s d
  -> Atlas a s d o f
  -> TransversalImage (AtlasObjectPaginationScope object) (AtlasObjectCellData object)
  -> TransversalImage s d
unindexValidTransversalImage AtlasObjectEquality _ image =
  (image :: TransversalImage (AtlasObjectPaginationScope object) (AtlasObjectCellData object))
