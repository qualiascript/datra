{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--reflection" @-}

-- | Evaluate the stored binary tree without choosing or enumerating tags.
module AtlasConfederation.Result
  ( atlasMergePresentationResult
  , withAtlasMergePresentationAtlas
  , withAtlasConfederationResultingAtlas
  , forgetAtlasConfederationTags
  ) where

import Atlas (Atlas, atlasWitness, withAtlasWitness)
import AtlasConfederation.Presentation
import AtlasMerge.Action (atlasMerge)
import EmptyAtlas (emptyAtlas)
#ifdef DATRA_LIQUID
import Atlas (atlasOwner)
#endif

-- A witness already hides the indices introduced by each allocation.
{-@ reflect resultWitness @-}
{-@ resultWitness :: owner:Atlas a s d o f
      -> {component:AtlasConfederationComponent |
          atlasConfederationComponentOwner component == atlasOwner owner} @-}
resultWitness :: Atlas a s d o f -> AtlasConfederationComponent
resultWitness owner = atlasConfederationComponentWitness (atlasWitness owner)

{-@ reflect withResultWitness @-}
{-@ withResultWitness :: forall <p :: result -> Bool>.
      component:AtlasConfederationComponent
      -> (forall a s d o f. owner:{Atlas a s d o f |
           atlasOwner owner == atlasConfederationComponentOwner component} -> result<p>)
      -> result<p> @-}
withResultWitness :: AtlasConfederationComponent
  -> (forall a s d o f. Atlas a s d o f -> result) -> result
withResultWitness component use =
  withAtlasConfederationComponent component $ \witness ->
    withAtlasWitness witness $ \_ owner -> use owner

{-@ opaque-reflect emptyAtlas @-}
{-@ reflect emptyResult @-}
emptyResult :: AtlasConfederationComponent
emptyResult = emptyAtlas resultWitness

{-@ opaque-reflect atlasMerge @-}
{-@ reflect mergeResults @-}
mergeResults :: AtlasConfederationComponent -> AtlasConfederationComponent -> AtlasConfederationComponent
mergeResults left right =
  withResultWitness left $ \x ->
    withResultWitness right $ \y ->
      atlasMerge x y resultWitness

-- ALIGN: ATLAS-CONFEDERATION-TAGGED-RESULT.
{-@ reflect atlasMergePresentationResult @-}
atlasMergePresentationResult :: AtlasMergePresentation index -> AtlasConfederationComponent
atlasMergePresentationResult tree =
  foldAtlasMergePresentation emptyResult atlasConfederationComponentWitness mergeResults tree

-- | Open the exact owner allocated by the stored tree.
-- ALIGN: ATLAS-CONFEDERATION-RESULT.
-- ALIGN: ATLAS-CONFEDERATION-RESULT-ISO.
-- ALIGN: ATLAS-CONFEDERATION-RESULT-RANK.
{-@ withAtlasMergePresentationAtlas :: forall <p :: result -> Bool>.
      tree:AtlasMergePresentation index
      -> (forall a s d o f. owner:{Atlas a s d o f | atlasOwner owner ==
           atlasConfederationComponentOwner (atlasMergePresentationResult tree)} -> result<p>)
      -> result<p> @-}
withAtlasMergePresentationAtlas :: AtlasMergePresentation index
  -> (forall a s d o f. Atlas a s d o f -> result) -> result
withAtlasMergePresentationAtlas tree = withResultWitness (atlasMergePresentationResult tree)

-- | Discard the family tags while retaining the original tree.
-- ALIGN: ATLAS-CONFEDERATION-RESULT-LENGTH.
{-@ withAtlasConfederationResultingAtlas :: forall <p :: result -> Bool>.
      family:AtlasConfederation scope index
      -> (forall a s d o f. owner:{Atlas a s d o f | atlasOwner owner ==
           atlasConfederationComponentOwner
             (atlasMergePresentationResult (atlasConfederationPresentation family))} -> result<p>)
      -> result<p> @-}
withAtlasConfederationResultingAtlas :: AtlasConfederation scope index
  -> (forall a s d o f. Atlas a s d o f -> result) -> result
withAtlasConfederationResultingAtlas family =
  withAtlasMergePresentationAtlas (atlasConfederationPresentation family)

-- ALIGN: ATLAS-CONFEDERATION-FORGET-TAGS.
{-@ forgetAtlasConfederationTags :: forall <p :: result -> Bool>.
      family:AtlasConfederation scope index
      -> (forall a s d o f. owner:{Atlas a s d o f | atlasOwner owner ==
           atlasConfederationComponentOwner
             (atlasMergePresentationResult (atlasConfederationPresentation family))} -> result<p>)
      -> result<p> @-}
forgetAtlasConfederationTags :: AtlasConfederation scope index
  -> (forall a s d o f. Atlas a s d o f -> result) -> result
forgetAtlasConfederationTags = withAtlasConfederationResultingAtlas
