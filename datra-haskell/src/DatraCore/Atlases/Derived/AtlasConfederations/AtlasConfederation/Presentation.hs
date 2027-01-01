{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--reflection" @-}

-- | Leaf occurrences are typed by their paths through the binary presentation.
module AtlasConfederation.Presentation
  ( AtlasMergePresentation (EmptyAtlasMergePresentation)
  , reindexAtlasMergePresentation
  , mergeAtlasPresentations
  , atlasMergeAtom
  , presentationNodes
  , foldAtlasMergePresentation
  , foldAtlasMergePresentationFusion
  , atlasMergePresentationSize
  , atlasMergePresentationComponent
  , AtlasConfederationComponent
  , atlasConfederationComponentWitness
  , atlasConfederationComponentOwner
  , withAtlasConfederationComponent
  , AtlasConfederation
  , EmptyAtlasConfederationScope
  , emptyAtlasConfederation
  , atlasConfederation
  , atlasConfederationIndexDominion
  , atlasConfederationComponent
  , atlasConfederationPresentation
  , SingletonAtlasConfederationScope
  , MergedAtlasConfederationScope
  , singletonAtlasConfederation
  , mergeAtlasConfederations
  ) where

import Atlas (Atlas, AtlasObject, AtlasOwner, AtlasWitness, atlasWitness, atlasWitnessOwner)
import Dominion (Dominion)
import Dominion.Tags (emptyDominion, unitDominion, sumDominions)
import Data.Kind (Type)
import Data.Void (Void, absurd)
import Numeric.Natural (Natural)

{-@ embed Natural as int @-}
{-@ invariant {n:Natural | n >= 0} @-}
-- Match the exported selectors in Dominion.Tags across reflected branches.
{-@ data Either a b = Left { leftTag :: a } | Right { rightTag :: b } @-}

type role AtlasMergePresentation nominal
data AtlasMergePresentation index where
  EmptyAtlasMergePresentation :: AtlasMergePresentation Void
  AtlasMergeAtom :: AtlasWitness object -> AtlasMergePresentation ()
  AtlasMergeNode :: TagBijection index (Either left right)
    -> AtlasMergePresentation left -> AtlasMergePresentation right
    -> AtlasMergePresentation index
  Reindexed :: TagBijection index path -> AtlasMergePresentation path
    -> AtlasMergePresentation index

-- Name the indexed constructor at its result type so refinement clients
-- refer to the same operation across GADT coercions.
{-@ reflect mergeAtlasPresentations @-}
mergeAtlasPresentations :: AtlasMergePresentation l -> AtlasMergePresentation r
  -> AtlasMergePresentation (Either l r)
mergeAtlasPresentations left right =
  AtlasMergeNode (TagBijection sameTag sameTag (\_ -> ()) (\_ -> ())) left right

-- Make the canonical path explicit at the branch boundary. A GADT cast
-- from an abstract index to Either is opaque to refinement clients.
{-@ reflect sameTag @-}
sameTag :: Either l r -> Either l r
sameTag tag = tag

{-@ reflect atlasMergeAtom @-}
atlasMergeAtom :: AtlasWitness object -> AtlasMergePresentation ()
atlasMergeAtom witness = AtlasMergeAtom witness

-- The two inverse equations rule out both omitted and duplicated occurrences.
{-@ data TagBijection index path = TagBijection
      { pathAt :: index -> path
      , indexAt :: path -> index
      , indexLaw :: i:index -> {indexAt (pathAt i) == i}
      , pathLaw :: p:path -> {pathAt (indexAt p) == p} } @-}
data TagBijection index path = TagBijection
  (index -> path) (path -> index) (index -> ()) (path -> ())

-- ALIGN: ATLAS-CONFEDERATION-REINDEX.
{-@ reflect reindexAtlasMergePresentation @-}
{-@ reindexAtlasMergePresentation :: toPath:(index -> path) -> toIndex:(path -> index)
      -> (i:index -> {toIndex (toPath i) == i})
      -> (p:path -> {toPath (toIndex p) == p})
      -> original:AtlasMergePresentation path
      -> {result:AtlasMergePresentation index |
           atlasMergePresentationSize result == atlasMergePresentationSize original} @-}
reindexAtlasMergePresentation :: (index -> path) -> (path -> index)
  -> (index -> ()) -> (path -> ())
  -> AtlasMergePresentation path -> AtlasMergePresentation index
reindexAtlasMergePresentation toPath toIndex indexLaw pathLaw original =
  Reindexed (TagBijection toPath toIndex indexLaw pathLaw) original

-- Count internal nodes too, since an empty branch contributes no leaves.
{-@ measure presentationNodes @-}
{-@ presentationNodes :: AtlasMergePresentation i -> {n:Integer | n > 0} @-}
presentationNodes :: AtlasMergePresentation i -> Integer
presentationNodes EmptyAtlasMergePresentation = 1
presentationNodes (AtlasMergeAtom _) = 1
presentationNodes (AtlasMergeNode _ l r) = 1 + presentationNodes l + presentationNodes r
presentationNodes (Reindexed _ t) = 1 + presentationNodes t

-- ALIGN: ATLAS-CONFEDERATION-FOLD.
-- ALIGN: ATLAS-CONFEDERATION-TAGGED-FOLD.
{-@ reflect foldAtlasMergePresentation @-}
{-@ foldAtlasMergePresentation :: a -> (forall object. AtlasWitness object -> a)
      -> (a -> a -> a) -> t:AtlasMergePresentation index -> a / [presentationNodes t] @-}
foldAtlasMergePresentation
  :: a -> (forall object. AtlasWitness object -> a)
  -> (a -> a -> a) -> AtlasMergePresentation index -> a
foldAtlasMergePresentation empty atom join tree = case tree of
  EmptyAtlasMergePresentation -> empty
  AtlasMergeAtom witness -> atom witness
  AtlasMergeNode _ left right ->
    join (foldAtlasMergePresentation empty atom join left)
         (foldAtlasMergePresentation empty atom join right)
  Reindexed _ original -> foldAtlasMergePresentation empty atom join original

-- The observer can forget information, provided it agrees at the empty
-- presentation, on every actual witness, and at each binary node. A
-- reindex changes only the path to a leaf.
-- ALIGN: ATLAS-CONFEDERATION-TAGGED-FUSION.
{-@ foldAtlasMergePresentationFusion :: observe:(a -> b)
      -> empty:a -> atom:(forall object. AtlasWitness object -> a) -> join:(a -> a -> a)
      -> base:{b | base == observe empty}
      -> leaf:(forall object. AtlasWitness object -> b)
      -> combine:(b -> b -> b)
      -> (forall object. w:AtlasWitness object -> {observe (atom w) == leaf w})
      -> (x:a -> y:a -> {observe (join x y) == combine (observe x) (observe y)})
      -> tree:AtlasMergePresentation index
      -> {observe (foldAtlasMergePresentation empty atom join tree)
          == foldAtlasMergePresentation base leaf combine tree} / [presentationNodes tree] @-}
foldAtlasMergePresentationFusion
  :: (a -> b)
  -> a -> (forall object. AtlasWitness object -> a) -> (a -> a -> a)
  -> b -> (forall object. AtlasWitness object -> b) -> (b -> b -> b)
  -> (forall object. AtlasWitness object -> ()) -> (a -> a -> ())
  -> AtlasMergePresentation index -> ()
foldAtlasMergePresentationFusion observe empty atom join base leaf combine onLeaf onJoin tree =
  case tree of
    EmptyAtlasMergePresentation -> ()
    AtlasMergeAtom witness -> onLeaf witness
    AtlasMergeNode _ left right ->
      foldAtlasMergePresentationFusion observe empty atom join base leaf combine onLeaf onJoin left `seq`
      foldAtlasMergePresentationFusion observe empty atom join base leaf combine onLeaf onJoin right `seq`
      onJoin (foldAtlasMergePresentation empty atom join left)
             (foldAtlasMergePresentation empty atom join right)
    Reindexed _ original ->
      foldAtlasMergePresentationFusion observe empty atom join base leaf combine onLeaf onJoin original

{-@ reflect atomSize @-}
atomSize :: AtlasWitness object -> Natural
atomSize _ = 1

{-@ reflect sumSizes @-}
sumSizes :: Natural -> Natural -> Natural
sumSizes l r = l + r

-- ALIGN: ATLAS-CONFEDERATION-SIZE.
-- ALIGN: ATLAS-CONFEDERATION-TAGGED-SIZE.
{-@ reflect atlasMergePresentationSize @-}
atlasMergePresentationSize :: AtlasMergePresentation index -> Natural
atlasMergePresentationSize tree = foldAtlasMergePresentation 0 atomSize sumSizes tree

data AtlasConfederationComponent where
  AtlasConfederationComponent :: AtlasWitness object -> AtlasConfederationComponent

{-@ reflect atlasConfederationComponentWitness @-}
atlasConfederationComponentWitness :: AtlasWitness object -> AtlasConfederationComponent
atlasConfederationComponentWitness = AtlasConfederationComponent

{-@ reflect atlasConfederationComponentOwner @-}
atlasConfederationComponentOwner :: AtlasConfederationComponent -> AtlasOwner
atlasConfederationComponentOwner (AtlasConfederationComponent witness) = atlasWitnessOwner witness

{-@ withAtlasConfederationComponent :: forall <p :: result -> Bool>.
      component:AtlasConfederationComponent
      -> (forall object. witness:{AtlasWitness object |
           atlasConfederationComponentWitness witness == component
           && atlasWitnessOwner witness == atlasConfederationComponentOwner component} -> result<p>)
      -> result<p> @-}
withAtlasConfederationComponent
  :: AtlasConfederationComponent
  -> (forall object. AtlasWitness object -> result) -> result
withAtlasConfederationComponent (AtlasConfederationComponent witness) use = use witness

-- ALIGN: ATLAS-CONFEDERATION-SELECTED.
{-@ reflect atlasMergePresentationComponent @-}
{-@ atlasMergePresentationComponent :: t:AtlasMergePresentation index -> index
      -> AtlasConfederationComponent / [presentationNodes t] @-}
atlasMergePresentationComponent :: AtlasMergePresentation index -> index -> AtlasConfederationComponent
atlasMergePresentationComponent EmptyAtlasMergePresentation tag = absurd tag
atlasMergePresentationComponent (AtlasMergeAtom witness) _ = AtlasConfederationComponent witness
atlasMergePresentationComponent (AtlasMergeNode (TagBijection toPath _ _ _) l r) tag =
  case toPath tag of
    Left i -> atlasMergePresentationComponent l i
    Right j -> atlasMergePresentationComponent r j
atlasMergePresentationComponent (Reindexed (TagBijection toPath _ _ _) original) tag =
  atlasMergePresentationComponent original (toPath tag)

-- | A finitely presented family of stable Atlas objects together with the merge
-- presentation producing its resulting Atlas.  @confederationScope@ is a
-- nominal token naming this category object independently of its index carrier.
type role AtlasConfederation nominal nominal
data AtlasConfederation (confederationScope :: Type) index = AtlasConfederation
  (Dominion index)
  (AtlasMergePresentation index)

-- | Type-level name for the canonical empty confederation.
data EmptyAtlasConfederationScope

-- | The confederation with no tagged components and an 'EmptyAtlas' result.
{-@ opaque-reflect emptyDominion @-}
{-@ emptyAtlasConfederation :: {family:AtlasConfederation EmptyAtlasConfederationScope Void |
      atlasConfederationIndexDominion family == emptyDominion &&
      atlasMergePresentationSize (atlasConfederationPresentation family) == 0} @-}
emptyAtlasConfederation
  :: AtlasConfederation EmptyAtlasConfederationScope Void
emptyAtlasConfederation =
  AtlasConfederation
    emptyDominion
    EmptyAtlasMergePresentation

-- | Tags select occurrences of the supplied tree. The Dominion may choose
-- its own coding, including off-image decoder aliases.
-- ALIGN: ATLAS-CONFEDERATION-TAGGED-FAMILY.
{-@ atlasConfederation :: forall <p :: result -> Bool>.
      indices:Dominion index -> tree:AtlasMergePresentation index
      -> (forall s. family:{AtlasConfederation s index |
           atlasConfederationIndexDominion family == indices
           && atlasConfederationPresentation family == tree}
           -> result<p>) -> result<p> @-}
atlasConfederation
  :: Dominion index
  -> AtlasMergePresentation index
  -> (forall confederationScope.
       AtlasConfederation confederationScope index -> result)
  -> result
atlasConfederation indices tree use = use (AtlasConfederation indices tree)

{-@ reflect atlasConfederationIndexDominion @-}
atlasConfederationIndexDominion
  :: AtlasConfederation confederationScope index
  -> Dominion index
atlasConfederationIndexDominion
  (AtlasConfederation indexDominion _) = indexDominion

{-@ reflect atlasConfederationComponent @-}
{-@ atlasConfederationComponent :: family:AtlasConfederation s i -> tag:i
      -> {result:AtlasConfederationComponent |
            result == atlasMergePresentationComponent (atlasConfederationPresentation family) tag} @-}
atlasConfederationComponent
  :: AtlasConfederation confederationScope index
  -> index
  -> AtlasConfederationComponent
atlasConfederationComponent (AtlasConfederation _ tree) tag = atlasMergePresentationComponent tree tag

{-@ reflect atlasConfederationPresentation @-}
atlasConfederationPresentation
  :: AtlasConfederation confederationScope index
  -> AtlasMergePresentation index
atlasConfederationPresentation
  (AtlasConfederation _ presentation) = presentation

-- | Type-level names for the canonical confederation constructors.
data SingletonAtlasConfederationScope (atlasObject :: Type)
data MergedAtlasConfederationScope (leftScope :: Type) (rightScope :: Type)

-- | Regard one Atlas as a singleton confederation.
{-@ opaque-reflect unitDominion @-}
{-@ opaque-reflect atlasWitness @-}
{-@ singletonAtlasConfederation :: value:Atlas a s d o f
      -> {family:AtlasConfederation (SingletonAtlasConfederationScope (AtlasObject a s d)) () |
            atlasConfederationIndexDominion family == unitDominion
            && atlasConfederationPresentation family == atlasMergeAtom (atlasWitness value)
            && atlasMergePresentationSize (atlasConfederationPresentation family) == 1} @-}
singletonAtlasConfederation
  :: Atlas atlasScope paginationScope cellData origin final
  -> AtlasConfederation
       (SingletonAtlasConfederationScope
         (AtlasObject atlasScope paginationScope cellData))
       ()
singletonAtlasConfederation valueAtlas =
  AtlasConfederation unitDominion (atlasMergeAtom (atlasWitness valueAtlas))

-- | Retain the disjoint tags of two confederations and merge their stored
-- presentations.  This is an object operation, not a categorical coproduct.
-- ALIGN: ATLAS-CONFEDERATION-TAGGED-MERGE.
{-@ opaque-reflect sumDominions @-}
{-@ mergeAtlasConfederations :: left:AtlasConfederation ls li -> right:AtlasConfederation rs ri
      -> {family:AtlasConfederation (MergedAtlasConfederationScope ls rs) (Either li ri) |
           atlasConfederationIndexDominion family ==
             sumDominions (atlasConfederationIndexDominion left) (atlasConfederationIndexDominion right)
           && atlasConfederationPresentation family ==
             mergeAtlasPresentations (atlasConfederationPresentation left) (atlasConfederationPresentation right)
           && atlasMergePresentationSize (atlasConfederationPresentation family) ==
             atlasMergePresentationSize (atlasConfederationPresentation left)
             + atlasMergePresentationSize (atlasConfederationPresentation right)} @-}
mergeAtlasConfederations
  :: AtlasConfederation leftFamily leftIndex
  -> AtlasConfederation rightFamily rightIndex
  -> AtlasConfederation
       (MergedAtlasConfederationScope leftFamily rightFamily)
       (Either leftIndex rightIndex)
mergeAtlasConfederations left right =
  AtlasConfederation
    (sumDominions
      (atlasConfederationIndexDominion left)
      (atlasConfederationIndexDominion right))
    (mergeAtlasPresentations
      (atlasConfederationPresentation left)
      (atlasConfederationPresentation right))
