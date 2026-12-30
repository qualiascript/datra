{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}

-- | Evaluate a stored tree and assemble the canonical family arrows.
module AtlasConfederation.Internal
  ( withAtlasMergePresentationAtlas
  , withAtlasConfederationResultingAtlas
  , forgetAtlasConfederationTags
  , singletonAtlasConfederationHom
  , leftAtlasConfederationInclusion
  , rightAtlasConfederationInclusion
  , mergeAtlasConfederationHoms
  ) where

import Atlas
  ( AtlasObjectEquality (..)
  , Atlas
  , AtlasObject
  , atlasWitness
  )
import Atlas (withAtlasWitness)
import AtlasMerge.Action (atlasMerge)
import AtlasConfederation.Component
import AtlasConfederation.Hom
import AtlasConfederation.Presentation
import EmptyAtlas (emptyAtlas)
import StableAtlasTransversal (StableAtlasTransversal)

-- Keep the hidden owner and its dependent family scoped to the callback.
newtype PresentedAtlas result = PresentedAtlas
  { openPresentedAtlas ::
      (forall owner scope d origin final. Atlas owner scope d origin final -> result) -> result
  }

-- | Evaluate a presentation to its concrete Atlas.  The rank-polymorphic
-- continuation hides the different dependent data family introduced by each
-- node of the tree.
-- ALIGN: ATLAS-CONFEDERATION-RESULT.
-- ALIGN: ATLAS-CONFEDERATION-RESULT-ISO.
-- ALIGN: ATLAS-CONFEDERATION-RESULT-RANK.
withAtlasMergePresentationAtlas
  :: AtlasMergePresentation index
  -> (forall atlasScope paginationScope cellData origin final.
       Atlas atlasScope paginationScope cellData origin final
       -> result)
  -> result
withAtlasMergePresentationAtlas tree =
  openPresentedAtlas (foldAtlasMergePresentation empty atom merge tree)
  where
    empty = PresentedAtlas $ \useAtlas -> emptyAtlas useAtlas
    atom witness = PresentedAtlas $ \useAtlas ->
      withAtlasWitness witness (\AtlasObjectEquality owner -> useAtlas owner)
    merge left right = PresentedAtlas $ \useAtlas ->
      openPresentedAtlas left $ \leftAtlas ->
        openPresentedAtlas right $ \rightAtlas ->
          atlasMerge leftAtlas rightAtlas useAtlas

-- | Evaluate the stored presentation and forget the component tags.
-- ALIGN: ATLAS-CONFEDERATION-RESULT-LENGTH.
withAtlasConfederationResultingAtlas
  :: AtlasConfederation confederationScope index
  -> (forall atlasScope paginationScope cellData origin final.
       Atlas atlasScope paginationScope cellData origin final
       -> result)
  -> result
withAtlasConfederationResultingAtlas confederation =
  withAtlasMergePresentationAtlas
    (atlasConfederationPresentation confederation)

-- | Semantic alias emphasizing that presentation evaluation discards tags.
-- ALIGN: ATLAS-CONFEDERATION-FORGET-TAGS.
forgetAtlasConfederationTags
  :: AtlasConfederation confederationScope index
  -> (forall atlasScope paginationScope cellData origin final.
       Atlas atlasScope paginationScope cellData origin final
       -> result)
  -> result
forgetAtlasConfederationTags = withAtlasConfederationResultingAtlas

-- | The arrow action of the singleton-confederation embedding.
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
