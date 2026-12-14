{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Recover the actual coalition map from evidence for its complete image.
module Coalition.Action.Image (mappedCoalitionFromImage) where

import Atlas (Atlas, AtlasObject, AtlasMorphism, atlasOwner, atlasPageElements, atlasWitness)
import Atlas.Materialization (morphismSourceOwner, morphismTargetOwner)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Witness (atlasWitnessData, atlasWitnessOwnerAgrees)
import AtlasCoveredPageElement (CoveredPageElement, CoverageWitness, coveredPageElementValid, coverageWitnessOriginRank)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, atlasTransversalCoveredTargetOwner)
import AtlasTransversal.CoveredAction (coveredTransversalImageValid)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage, materializedTransversalImageOwners)
import AtlasTransversal.Image.Payload
  ( TransversalImage (..), coveredTransversalImage, normalizeTransversalImage, transversalImageWitnessCovers )
import Coalition.Action (mapCoalitionElement, withMappedCoalitionCoveredImage)
import Coalition.Element.Data
  ( CoalitionData, coalitionElementValid, coalitionElementSource, coalitionElementRank
  , coalitionCoveredElement, coalitionFromCovered )
import Coalition.Element.Image (coalitionFromCoveredImage, coalitionFromCoveredOwners)
import PageElements (originPageElement)

-- | Complete owner equality preserves normalization of every dependent pair.
{-@ normalizedImageOwners :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> image:TransversalImage s d
      -> {normalizeTransversalImage first image == normalizeTransversalImage second image} @-}
normalizedImageOwners :: Atlas a s d o f -> Atlas a s d o2 f2 -> TransversalImage s d -> ()
normalizedImageOwners first second (TransversalImage occurrence _) =
  let witness = atlasWitnessData first
  in atlasWitnessOwnerAgrees witness first occurrence `seq`
     atlasWitnessOwnerAgrees witness second occurrence

-- | The witness must cover the actual materialized image at the supplied
-- owner. Only then does canonical extensionality identify the public map.
-- ALIGN: COALITION-MAPPED-FROM-IMAGE.
{-@ mappedCoalitionFromImage :: sourceOwner:Atlas sa ss sd so sf
      -> targetOwner:Atlas ta ts td to tf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CoveredTransversalOwned sourceOwner transversal
           && atlasTransversalCoveredTargetOwner sourceOwner transversal == atlasOwner targetOwner}
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner sourceOwner
           && morphismTargetOwner morphism == atlasOwner targetOwner
           && morphism == materializeAtlasObjectHom (atlasWitness sourceOwner) (atlasTransversalHom transversal)}
      -> source:{CoalitionData sa ss sd | coalitionElementValid sourceOwner source
           && coalitionElementSource source == originPageElement (atlasPageElements sourceOwner)}
      -> expected:{CoalitionData ta ts td | coalitionElementValid targetOwner expected
           && coalitionElementSource expected == originPageElement (atlasPageElements targetOwner)}
      -> witness:{CoverageWitness ta ts td | transversalImageWitnessCovers targetOwner
           (mapMaterializedTransversalImage sourceOwner targetOwner morphism
             (coveredTransversalImage (coalitionCoveredElement sourceOwner source))) witness
           && coverageWitnessOriginRank witness == coalitionElementRank expected}
      -> {mapCoalitionElement sourceOwner transversal source == expected} @-}
mappedCoalitionFromImage :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> AtlasMorphism sa ta ss ts sd td -> CoalitionData sa ss sd
  -> CoalitionData ta ts td -> CoverageWitness ta ts td -> ()
mappedCoalitionFromImage sourceOwner targetOwner transversal morphism source expected witness =
  withMappedCoalitionCoveredImage sourceOwner transversal source
    (mappedCoalitionImageAt sourceOwner targetOwner transversal morphism source expected witness)

{-@ mappedCoalitionImageAt :: sourceOwner:Atlas sa ss sd so sf
      -> targetOwner:Atlas ta ts td to tf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CoveredTransversalOwned sourceOwner transversal
           && atlasTransversalCoveredTargetOwner sourceOwner transversal == atlasOwner targetOwner}
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner sourceOwner
           && morphismTargetOwner morphism == atlasOwner targetOwner
           && morphism == materializeAtlasObjectHom (atlasWitness sourceOwner) (atlasTransversalHom transversal)}
      -> source:{CoalitionData sa ss sd | coalitionElementValid sourceOwner source
           && coalitionElementSource source == originPageElement (atlasPageElements sourceOwner)}
      -> expected:{CoalitionData ta ts td | coalitionElementValid targetOwner expected
           && coalitionElementSource expected == originPageElement (atlasPageElements targetOwner)}
      -> witness:{CoverageWitness ta ts td | transversalImageWitnessCovers targetOwner
           (mapMaterializedTransversalImage sourceOwner targetOwner morphism
             (coveredTransversalImage (coalitionCoveredElement sourceOwner source))) witness
           && coverageWitnessOriginRank witness == coalitionElementRank expected}
      -> actualOwner:{Atlas ta ts td o f | atlasOwner actualOwner == atlasOwner targetOwner}
      -> image:{CoveredPageElement ta ts td | coveredPageElementValid actualOwner image
           && CoveredImageAgrees sourceOwner actualOwner morphism (coalitionCoveredElement sourceOwner source) image
           && coalitionFromCovered actualOwner image == mapCoalitionElement sourceOwner transversal source}
      -> {mapCoalitionElement sourceOwner transversal source == expected} @-}
mappedCoalitionImageAt :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> AtlasMorphism sa ta ss ts sd td -> CoalitionData sa ss sd
  -> CoalitionData ta ts td -> CoverageWitness ta ts td
  -> Atlas ta ts td o f -> CoveredPageElement ta ts td -> ()
mappedCoalitionImageAt sourceOwner targetOwner _ morphism source expected witness actualOwner image =
  let input = coalitionCoveredElement sourceOwner source
  in coveredTransversalImageValid sourceOwner input `seq`
     materializedTransversalImageOwners sourceOwner sourceOwner targetOwner actualOwner morphism
       (coveredTransversalImage input) `seq`
     normalizedImageOwners actualOwner targetOwner (coveredTransversalImage image) `seq`
     coalitionFromCoveredOwners actualOwner targetOwner image `seq`
     coalitionFromCoveredImage targetOwner image expected witness
