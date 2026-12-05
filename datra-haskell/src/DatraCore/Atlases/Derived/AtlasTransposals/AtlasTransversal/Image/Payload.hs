{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Package and observe an exact dependent image with its coverage witness.
module AtlasTransversal.Image.Payload
  ( TransversalImage (..), TransversalImageIdentity, normalizeTransversalImage
  , transversalImageValid
  , transversalImageIdentity, transversalImageIdentityAgrees, transversalImageWitnessCovers
  , coveredTransversalImage
  , coverTransversalImage
  , coveredTransversalImageWitness
  ) where

import Atlas (Atlas, normalizeAtlasElement, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement
  ( CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessCovers
  , atlasCoveredByWitness, atlasCoveredPageElementWitness
  , coverageWitnessNormalized
  , withAtlasCoveredPageElement, withAtlasCoveredPageElementOf )
import PageElements.Structure (PageElement)

-- | A materialized dependent image shared by the coverage predicate and
-- the mapper. Its cell index remains existential rather than being erased.
type role TransversalImage nominal nominal
{-@ data TransversalImage scope cellData where
      TransversalImage :: forall scope cellData object.
        occurrence:PageElement scope object -> datum:cellData object -> TransversalImage scope cellData @-}
data TransversalImage scope cellData where
  TransversalImage :: forall scope cellData object.
    PageElement scope object -> cellData object -> TransversalImage scope cellData

-- | Admit both fields of the dependent image at the same actual owner.
-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-VALIDITY.
{-@ reflect transversalImageValid @-}
transversalImageValid :: Atlas a s d o f -> TransversalImage s d -> Bool
transversalImageValid owner (TransversalImage occurrence datum) =
  cellTraceValid owner occurrence && atlasAcceptsDatum owner occurrence datum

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

-- | Check a witness against the occurrence and datum of one complete image.
-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-WITNESS.
{-@ reflect transversalImageWitnessCovers @-}
transversalImageWitnessCovers :: Atlas a s d o f -> TransversalImage s d -> CoverageWitness a s d -> Bool
transversalImageWitnessCovers owner (TransversalImage occurrence datum) witness =
  coverageWitnessCovers owner occurrence datum witness

-- | Forget only the witness, preserving the occurrence and dependent datum.
-- ALIGN: ATLAS-COVERED-TRANSVERSAL-IMAGE.
{-@ reflect coveredTransversalImage @-}
coveredTransversalImage :: CoveredPageElement a s d -> TransversalImage s d
coveredTransversalImage covered = withAtlasCoveredPageElement covered coveredDatumImage

{-@ reflect coveredDatumImage @-}
coveredDatumImage :: PageElement s object -> d object -> TransversalImage s d
coveredDatumImage occurrence datum = TransversalImage occurrence datum

-- | The public constructor preserves the whole image and the chosen witness.
-- ALIGN: ATLAS-COVER-TRANSVERSAL-IMAGE.
{-@ coverTransversalImage :: owner:Atlas a s d o f -> image:TransversalImage s d
      -> witness:{CoverageWitness a s d | transversalImageWitnessCovers owner image witness}
      -> {covered:CoveredPageElement a s d | coveredPageElementValid owner covered
           && coveredTransversalImage covered == image
           && atlasCoveredPageElementWitness covered == witness} @-}
coverTransversalImage :: Atlas a s d o f -> TransversalImage s d
  -> CoverageWitness a s d -> CoveredPageElement a s d
coverTransversalImage owner (TransversalImage occurrence datum) witness =
  atlasCoveredByWitness owner occurrence datum witness

-- | Recover evidence for the exact image and its normalized occurrence,
-- retaining the same dependent datum and chosen witness in both cases.
-- ALIGN: ATLAS-COVERED-TRANSVERSAL-IMAGE-WITNESS.
{-@ coveredTransversalImageWitness :: owner:Atlas a s d o f
      -> covered:{CoveredPageElement a s d | coveredPageElementValid owner covered}
      -> {transversalImageWitnessCovers owner (coveredTransversalImage covered)
           (atlasCoveredPageElementWitness covered)
           && transversalImageWitnessCovers owner (normalizeTransversalImage owner (coveredTransversalImage covered))
                (atlasCoveredPageElementWitness covered)} @-}
coveredTransversalImageWitness :: Atlas a s d o f -> CoveredPageElement a s d -> ()
coveredTransversalImageWitness owner covered =
  withAtlasCoveredPageElementOf owner covered (coveredWitnessAt owner covered)

{-@ coveredWitnessAt :: owner:Atlas a s d o f -> covered:CoveredPageElement a s d
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d | coverageWitnessCovers owner source datum witness
           && coveredTransversalImage covered == TransversalImage source datum
           && witness == atlasCoveredPageElementWitness covered}
      -> {transversalImageWitnessCovers owner (coveredTransversalImage covered)
           (atlasCoveredPageElementWitness covered)
           && transversalImageWitnessCovers owner (normalizeTransversalImage owner (coveredTransversalImage covered))
                (atlasCoveredPageElementWitness covered)} @-}
coveredWitnessAt :: Atlas a s d o f -> CoveredPageElement a s d
  -> PageElement s object -> d object -> CoverageWitness a s d -> ()
coveredWitnessAt owner _ source datum witness =
  coverageWitnessNormalized owner source datum witness `seq`
  normalizeTransversalImage owner (TransversalImage source datum) `seq` ()
