{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | Finitely presented Atlas confederations and their stable component maps.
module AtlasConfederation
  ( AtlasMergePresentation (EmptyAtlasMergePresentation)
  , atlasMergeAtom
  , mergeAtlasPresentations
  , atlasMergePresentationComponent
  , reindexAtlasMergePresentation
  , atlasMergePresentationSize
  , withAtlasMergePresentationAtlas
  , AtlasConfederationComponent
  , atlasConfederationComponentWitness
  , withAtlasConfederationComponent
  , AtlasConfederation
  , EmptyAtlasConfederationScope
  , emptyAtlasConfederation
  , atlasConfederation
  , atlasConfederationIndexDominion
  , atlasConfederationComponent
  , atlasConfederationPresentation
  , withAtlasConfederationResultingAtlas
  , forgetAtlasConfederationTags
  , AtlasConfederationObject
  , AtlasConfederationObjectIndex
  , AtlasConfederationWitness
  , atlasConfederationWitness
  , AtlasConfederationOwner
  , atlasConfederationOwner
  , atlasConfederationWitnessComponent
  , AtlasConfederationComponentHom
  , atlasConfederationComponentHom
  , identityAtlasConfederationComponentHom
  , composeAtlasConfederationComponentHoms
  , atlasConfederationComponentSource
  , atlasConfederationComponentTarget
  , foldAtlasConfederationComponentHom
  , atlasConfederationComponentHomStable
  , AtlasConfederationHom
  , atlasConfederationHom
  , identityAtlasConfederationHom
  , composeAtlasConfederationHoms
  , atlasConfederationHomLeftIdentity
  , atlasConfederationHomRightIdentity
  , atlasConfederationHomAssociativity
  , mapAtlasConfederationIndex
  , mapAtlasConfederationComponent
  , targetAtlasConfederationWitness
  , SingletonAtlasConfederationScope
  , MergedAtlasConfederationScope
  , singletonAtlasConfederation
  , singletonAtlasConfederationHom
  , mergeAtlasConfederations
  , leftAtlasConfederationInclusion
  , rightAtlasConfederationInclusion
  , mergeAtlasConfederationHoms
  ) where

import AtlasConfederation.Component
import AtlasConfederation.Hom
import AtlasConfederation.Internal
import AtlasConfederation.Presentation
import AtlasConfederation.Result
