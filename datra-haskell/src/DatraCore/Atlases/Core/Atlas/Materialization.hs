{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | Endpoint observations of the actual symbolic materialization. These retain
-- complete owners even when nominal object indices alone do not identify them.
module Atlas.Materialization
  ( AtlasEquality (..), atlasHomSize, withAtlasHomSyntax
  , atlasMorphism, identityAtlasMorphism, composeAtlasMorphisms, mapSymbolicHomElement, morphismSourceOwner, morphismTargetOwner, homSourceOwner, homTargetOwner
  , atlasMorphismTargetWitness, targetAtlasWitness, materializeAtlasHom, materializeAtlasHomObjects
  , atlasMorphismSourceWitness, sourceAtlasWitness
  , symbolicHomSourceOwner, symbolicHomTargetOwner
  , symbolicHomSourceMatches, symbolicHomTargetMatches
  , symbolicHomComposeOwned, symbolicHomComposeTarget, symbolicHomComposeObjects, materializedHomComposeObjects, symbolicHomOwners, atlasHomFor, identityMorphismObjects, morphismObjectsNormalized, symbolicHomObjectsNormalized
  ) where

import Atlas.Morphism (AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, mapAtlasMorphismActionElement)
import Atlas.Witness (atlasOwner)
import Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasEquality (..), atlasHomSize, withAtlasHomSyntax, mapAtlasMorphismObject, mapSymbolicHomElement, morphismSourceOwner, morphismTargetOwner, homSourceOwner, homTargetOwner
  , atlasMorphismTargetWitness, targetAtlasWitness, identityAtlasMorphism, composeAtlasMorphisms, materializeAtlasHom, materializeAtlasHomObjects
  , atlasMorphismSourceWitness, sourceAtlasWitness
  , symbolicHomSourceOwner, symbolicHomTargetOwner
  , symbolicHomSourceMatches, symbolicHomTargetMatches
  , symbolicHomComposeOwned, symbolicHomComposeTarget, symbolicHomComposeObjects, materializedHomComposeObjects, symbolicHomOwners, atlasHomFor, identityMorphismObjects, morphismObjectsNormalized, symbolicHomObjectsNormalized )

-- | Promote the checked action, retaining its owners and complete raw object map.
-- ALIGN: ATLAS-PRIMITIVE-MATERIALIZED-OBJECT.
{-@ opaque-reflect atlasMorphism @-}
{-@ atlasMorphism :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {morphism:AtlasMorphism sa ta ss ts sd td |
           morphism == PrimitiveAtlasMorphism action
           && morphismSourceOwner morphism == atlasOwner (atlasMorphismSource action)
           && morphismTargetOwner morphism == atlasOwner (atlasMorphismTarget action)
           && morphismOwnersCompatible morphism && not (morphismIsIdentity morphism)
           && mapAtlasMorphismObject morphism == mapAtlasMorphismActionElement action} @-}
atlasMorphism :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> AtlasMorphism sa ta ss ts sd td
atlasMorphism action = PrimitiveAtlasMorphism action

