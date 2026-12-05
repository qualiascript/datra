{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Covered operations retain the actual symbolic arrow and its whole image.
-- Composition uses the same materializer as native evaluation.
module AtlasTransversal.CoveredAction
  ( CoveredActionData (..), composeCoveredActionData, coveredTransversalImageValid ) where

import Atlas
  ( Atlas, AtlasHom, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasOwner
  , composeAtlasHoms, materializeAtlasHom )
import Atlas.Materialization
  ( homTargetOwner, targetAtlasWitness, symbolicHomComposeOwned, symbolicHomComposeTarget
  , morphismSourceOwner, morphismTargetOwner )
import Atlas.Witness (AtlasWitness, atlasWitnessOwner, atlasWitnessOwnersEqual)
import AtlasCoveredPageElement
  ( CoveredPageElement, coveredPageElementValid, coveredPageElementOwnersAgree
  , withAtlasCoveredPageElementOf )
import AtlasTransversal.Image.Payload
  ( TransversalImage, coveredTransversalImage, normalizeTransversalImage, transversalImageValid )
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, materializedTransversalImageOwners
  , mapMaterializedTransversalImageNormalizedInput )
import AtlasTransversal.Image.Symbolic (symbolicCompositeTransversalImage)

-- ALIGN: ATLAS-COVERED-IMAGE-VALIDITY.
{-@ coveredTransversalImageValid :: owner:Atlas a s d o f
      -> source:{CoveredPageElement a s d | coveredPageElementValid owner source}
      -> {transversalImageValid owner (coveredTransversalImage source)} @-}
coveredTransversalImageValid :: Atlas a s d o f -> CoveredPageElement a s d -> ()
coveredTransversalImageValid owner source =
  withAtlasCoveredPageElementOf owner source (\_ _ _ -> ())

type role CoveredActionData nominal nominal nominal nominal nominal nominal
{-@ data CoveredActionData source target so sf to tf = CoveredActionData
      { coveredActionSource :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      , coveredActionOwner :: Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      , coveredActionWitness :: {witness:AtlasWitness source | atlasWitnessOwner witness == atlasOwner coveredActionSource}
      , coveredActionHom :: {hom:AtlasHom source target |
           SymbolicHomOwned coveredActionWitness hom
           && homTargetOwner coveredActionWitness hom == atlasOwner coveredActionOwner}
      , coveredActionMap :: source:{CoveredPageElement (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) | coveredPageElementValid coveredActionSource source}
          -> {target:CoveredPageElement (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) | coveredPageElementValid coveredActionOwner target
               && normalizeTransversalImage coveredActionOwner (coveredTransversalImage target)
                    == mapMaterializedTransversalImage coveredActionSource coveredActionOwner
                         (materializeAtlasHom coveredActionWitness coveredActionHom) (coveredTransversalImage source)}
      } @-}
data CoveredActionData source target so sf to tf = CoveredActionData
  { coveredActionSource :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  , coveredActionOwner :: Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  , coveredActionWitness :: AtlasWitness source
  , coveredActionHom :: AtlasHom source target
  , coveredActionMap :: CoveredPageElement (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> CoveredPageElement (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  }

-- ALIGN: ATLAS-COVERED-ACTION-COMPOSITION.
{-@ composeCoveredActionData :: second:CoveredActionData middle target mo2 mf2 to tf
      -> first:{CoveredActionData source middle so sf mo mf |
           atlasOwner (coveredActionOwner first) == atlasOwner (coveredActionSource second)}
      -> {result:CoveredActionData source target so sf to tf |
           coveredActionSource result == coveredActionSource first
           && coveredActionOwner result == coveredActionOwner second
           && coveredActionWitness result == coveredActionWitness first
           && coveredActionHom result == composeAtlasHoms (coveredActionHom second) (coveredActionHom first)} @-}
composeCoveredActionData :: CoveredActionData middle target mo2 mf2 to tf
  -> CoveredActionData source middle so sf mo mf
  -> CoveredActionData source target so sf to tf
composeCoveredActionData second first =
  let witness = coveredActionWitness first
      firstHom = coveredActionHom first
      secondHom = coveredActionHom second
      intermediate = targetAtlasWitness witness firstHom
  in atlasWitnessOwnersEqual intermediate (coveredActionWitness second) `seq`
     symbolicHomComposeOwned witness firstHom secondHom `seq`
     symbolicHomComposeTarget witness secondHom firstHom `seq`
     targetAtlasWitness witness (composeAtlasHoms secondHom firstHom) `seq`
     targetAtlasWitness intermediate secondHom `seq`
     CoveredActionData (coveredActionSource first) (coveredActionOwner second) witness
       (composeAtlasHoms secondHom firstHom) (composeCoveredMap second first)

{-@ composeCoveredMap :: second:CoveredActionData middle target mo2 mf2 to tf
      -> first:{CoveredActionData source middle so sf mo mf |
           atlasOwner (coveredActionOwner first) == atlasOwner (coveredActionSource second)}
      -> source:{CoveredPageElement (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) | coveredPageElementValid (coveredActionSource first) source}
      -> {target:CoveredPageElement (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) | coveredPageElementValid (coveredActionOwner second) target
           && normalizeTransversalImage (coveredActionOwner second) (coveredTransversalImage target)
                == mapMaterializedTransversalImage (coveredActionSource first) (coveredActionOwner second)
                     (materializeAtlasHom (coveredActionWitness first)
                       (composeAtlasHoms (coveredActionHom second) (coveredActionHom first))) (coveredTransversalImage source)} @-}
composeCoveredMap :: CoveredActionData middle target mo2 mf2 to tf
  -> CoveredActionData source middle so sf mo mf
  -> CoveredPageElement (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> CoveredPageElement (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
composeCoveredMap second first source =
  let owner = coveredActionSource first
      middle = coveredActionOwner first
      otherMiddle = coveredActionSource second
      target = coveredActionOwner second
      witness = coveredActionWitness first
      firstHom = coveredActionHom first
      secondHom = coveredActionHom second
      middleWitness = targetAtlasWitness witness firstHom
      secondMorphism = materializeAtlasHom middleWitness secondHom
      image = coveredActionMap first source
  in coveredPageElementOwnersAgree middle otherMiddle `seq`
     atlasWitnessOwnersEqual middleWitness (coveredActionWitness second) `seq`
     coveredTransversalImageValid owner source `seq`
     coveredTransversalImageValid middle image `seq`
     materializedTransversalImageOwners middle otherMiddle target target secondMorphism (coveredTransversalImage image) `seq`
     mapMaterializedTransversalImageNormalizedInput otherMiddle target secondMorphism (coveredTransversalImage image) `seq`
     materializedTransversalImageOwners middle otherMiddle target target secondMorphism
       (normalizeTransversalImage middle (coveredTransversalImage image)) `seq`
     symbolicCompositeTransversalImage firstHom secondHom witness owner middle target (coveredTransversalImage source) `seq`
     coveredActionMap second image
