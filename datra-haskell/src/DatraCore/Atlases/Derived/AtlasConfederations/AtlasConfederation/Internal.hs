{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--ple" @-}

-- | Assemble the canonical arrows between tagged families.
module AtlasConfederation.Internal
  ( singletonAtlasConfederationHom
  , leftAtlasConfederationInclusion
  , rightAtlasConfederationInclusion
  , mergeAtlasConfederationHoms
  ) where

import Atlas (Atlas, AtlasObject, atlasWitness)
import AtlasConfederation.Component
import AtlasConfederation.Hom
import AtlasConfederation.Presentation
import StableAtlasTransversal.Core (StableAtlasTransversal)

{-@ opaque-reflect singletonAtlasConfederation @-}
{-@ opaque-reflect mergeAtlasConfederations @-}
{-@ predicate FamilyPrimitive S T A =
      confederationCompatible A &&
      confederationSource A == Just (atlasConfederationOwner (atlasConfederationWitness S)) &&
      confederationTarget A == Just (atlasConfederationOwner (atlasConfederationWitness T)) @-}

-- | The arrow action of the singleton-confederation embedding.
-- ALIGN: ATLAS-CONFEDERATION-SINGLETON-ARROW.
{-@ singletonAtlasConfederationHom :: source:Atlas a s d o f -> target:Atlas b t e p g
      -> {arrow:StableAtlasTransversal (AtlasObject a s d) (AtlasObject b t e) |
           StableComponentOwners (atlasWitness source) (atlasWitness target) arrow}
      -> {h:AtlasConfederationHom
             (AtlasConfederationObject (SingletonAtlasConfederationScope (AtlasObject a s d)) ())
             (AtlasConfederationObject (SingletonAtlasConfederationScope (AtlasObject b t e)) ()) |
           FamilyPrimitive (singletonAtlasConfederation source) (singletonAtlasConfederation target) h} @-}
singletonAtlasConfederationHom
  :: Atlas
       sourceAtlasScope sourcePaginationScope sourceCellData
       sourceOrigin sourceFinal
  -> Atlas
       targetAtlasScope targetPaginationScope targetCellData
       targetOrigin targetFinal
  -> StableAtlasTransversal
       (AtlasObject
         sourceAtlasScope sourcePaginationScope sourceCellData)
       (AtlasObject
         targetAtlasScope targetPaginationScope targetCellData)
  -> AtlasConfederationHom
       (AtlasConfederationObject
         (SingletonAtlasConfederationScope
           (AtlasObject
             sourceAtlasScope sourcePaginationScope sourceCellData))
         ())
       (AtlasConfederationObject
         (SingletonAtlasConfederationScope
           (AtlasObject
             targetAtlasScope targetPaginationScope targetCellData))
         ())
singletonAtlasConfederationHom sourceAtlas targetAtlas transversal =
  atlasConfederationHom
    (singletonAtlasConfederation sourceAtlas)
    (singletonAtlasConfederation targetAtlas)
    id
    (const (atlasConfederationComponentHom
      (atlasWitness sourceAtlas)
      (atlasWitness targetAtlas)
      transversal))

-- | Include the left family into a tagged merge using identity component
-- arrows.
-- ALIGN: ATLAS-CONFEDERATION-LEFT-ARROW.
{-@ leftAtlasConfederationInclusion :: left:AtlasConfederation a i -> right:AtlasConfederation b j
      -> {h:AtlasConfederationHom (AtlasConfederationObject a i)
             (AtlasConfederationObject (MergedAtlasConfederationScope a b) (Either i j)) |
           FamilyPrimitive left (mergeAtlasConfederations left right) h} @-}
leftAtlasConfederationInclusion
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederationHom
       (AtlasConfederationObject leftScope leftIndex)
       (AtlasConfederationObject
         (MergedAtlasConfederationScope leftScope rightScope)
         (Either leftIndex rightIndex))
leftAtlasConfederationInclusion left right =
  atlasConfederationHom
    left
    (mergeAtlasConfederations left right)
    Left
    (identityAtlasConfederationComponentHom
      . atlasConfederationComponent left)

-- | Include the right family into a tagged merge using identity component
-- arrows.
-- ALIGN: ATLAS-CONFEDERATION-RIGHT-ARROW.
{-@ rightAtlasConfederationInclusion :: left:AtlasConfederation a i -> right:AtlasConfederation b j
      -> {h:AtlasConfederationHom (AtlasConfederationObject b j)
             (AtlasConfederationObject (MergedAtlasConfederationScope a b) (Either i j)) |
           FamilyPrimitive right (mergeAtlasConfederations left right) h} @-}
rightAtlasConfederationInclusion
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederationHom
       (AtlasConfederationObject rightScope rightIndex)
       (AtlasConfederationObject
         (MergedAtlasConfederationScope leftScope rightScope)
         (Either leftIndex rightIndex))
rightAtlasConfederationInclusion left right =
  atlasConfederationHom
    right
    (mergeAtlasConfederations left right)
    Right
    (identityAtlasConfederationComponentHom
      . atlasConfederationComponent right)

-- | Apply two confederation morphisms componentwise to merged
-- confederations.  The tag map is 'Either'-functorial and each branch retains
-- the corresponding stable component path.
-- ALIGN: ATLAS-CONFEDERATION-PAIRED-ARROWS.
-- ALIGN: ATLAS-CONFEDERATION-PAIRED-TARGETS.
-- The caller supplies the target families separately. Match their witnesses
-- against the actual target of each branch, including identity-only paths.
{-@ predicate FamilyBetween S T A =
      FamilyOwnedBy (atlasConfederationWitness S) A &&
      targetAtlasConfederationWitness (atlasConfederationWitness S) A == atlasConfederationWitness T @-}
{-@ mergeAtlasConfederationHoms ::
         ls:AtlasConfederation a i -> rs:AtlasConfederation b j
      -> lt:AtlasConfederation c k -> rt:AtlasConfederation d l
      -> {left:AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject c k) |
           FamilyBetween ls lt left}
      -> {right:AtlasConfederationHom (AtlasConfederationObject b j) (AtlasConfederationObject d l) |
           FamilyBetween rs rt right}
      -> {h:AtlasConfederationHom
             (AtlasConfederationObject (MergedAtlasConfederationScope a b) (Either i j))
             (AtlasConfederationObject (MergedAtlasConfederationScope c d) (Either k l)) |
           FamilyPrimitive (mergeAtlasConfederations ls rs) (mergeAtlasConfederations lt rt) h} @-}
mergeAtlasConfederationHoms
  :: AtlasConfederation leftSourceScope leftSourceIndex
  -> AtlasConfederation rightSourceScope rightSourceIndex
  -> AtlasConfederation leftTargetScope leftTargetIndex
  -> AtlasConfederation rightTargetScope rightTargetIndex
  -> AtlasConfederationHom
       (AtlasConfederationObject leftSourceScope leftSourceIndex)
       (AtlasConfederationObject leftTargetScope leftTargetIndex)
  -> AtlasConfederationHom
       (AtlasConfederationObject rightSourceScope rightSourceIndex)
       (AtlasConfederationObject rightTargetScope rightTargetIndex)
  -> AtlasConfederationHom
       (AtlasConfederationObject
         (MergedAtlasConfederationScope
           leftSourceScope rightSourceScope)
         (Either leftSourceIndex rightSourceIndex))
       (AtlasConfederationObject
         (MergedAtlasConfederationScope
           leftTargetScope rightTargetScope)
         (Either leftTargetIndex rightTargetIndex))
mergeAtlasConfederationHoms
  leftSource rightSource leftTarget rightTarget leftHom rightHom =
    atlasConfederationHom
      (mergeAtlasConfederations leftSource rightSource)
      (mergeAtlasConfederations leftTarget rightTarget)
      (either
        (Left . mapAtlasConfederationIndex leftSourceWitness leftHom)
        (Right . mapAtlasConfederationIndex rightSourceWitness rightHom))
      (either
        (mapAtlasConfederationComponent leftSourceWitness leftHom)
        (mapAtlasConfederationComponent rightSourceWitness rightHom))
  where
    leftSourceWitness = atlasConfederationWitness leftSource
    rightSourceWitness = atlasConfederationWitness rightSource
