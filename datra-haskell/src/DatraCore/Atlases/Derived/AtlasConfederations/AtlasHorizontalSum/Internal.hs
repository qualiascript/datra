{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--ple" @-}

-- | Hidden implementation of the Atlas horizontal sum.
module AtlasHorizontalSum.Internal
  ( AtlasConfederationIsomorphism
  , atlasHorizontalSum
  , atlasHorizontalSumHom
  , horizontalLemma
  , atlasBraiderHom
  , atlasBraider
  , atlasAssociatorHom
  , atlasAssociatorInv
  , atlasAssociator
  , atlasLeftUnitorHom
  , atlasLeftUnitorInv
  , atlasLeftUnitor
  , atlasRightUnitorHom
  , atlasRightUnitorInv
  , atlasRightUnitor
  ) where

import AtlasConfederation
  ( AtlasConfederation
  , AtlasConfederationComponentHom
  , AtlasConfederationHom
  , AtlasConfederationObject
  , EmptyAtlasConfederationScope
  , MergedAtlasConfederationScope
  , atlasConfederationComponent
  , atlasConfederationHom
#ifdef DATRA_LIQUID
  , atlasConfederationComponentSource, atlasConfederationComponentTarget
  , atlasConfederationPresentation, mergeAtlasPresentations, atlasMergePresentationComponent
#endif
  , emptyAtlasConfederation
  , identityAtlasConfederationComponentHom
  , leftAtlasConfederationInclusion, rightAtlasConfederationInclusion
  , mergeAtlasConfederationHoms
  , mergeAtlasConfederations
  )
import Data.Void (Void, absurd)

-- | A confederation isomorphism represented by its forward and inverse
-- morphisms, following the pair convention used by the other Haskell APIs.
type AtlasConfederationIsomorphism source target =
  ( AtlasConfederationHom source target
  , AtlasConfederationHom target source
  )

type HorizontalSumObject leftScope leftIndex rightScope rightIndex =
  AtlasConfederationObject
    (MergedAtlasConfederationScope leftScope rightScope)
    (Either leftIndex rightIndex)

type LeftAssociatedObject
    leftScope leftIndex middleScope middleIndex rightScope rightIndex =
  HorizontalSumObject
    (MergedAtlasConfederationScope leftScope middleScope)
    (Either leftIndex middleIndex)
    rightScope
    rightIndex

type RightAssociatedObject
    leftScope leftIndex middleScope middleIndex rightScope rightIndex =
  HorizontalSumObject
    leftScope
    leftIndex
    (MergedAtlasConfederationScope middleScope rightScope)
    (Either middleIndex rightIndex)

{-@ data Either a b = Left { leftTag :: a } | Right { rightTag :: b } @-}
{-@ opaque-reflect emptyAtlasConfederation @-}
{-@ opaque-reflect mergeAtlasConfederations @-}

-- A tag function may only select the same component in the new presentation.
{-@ type Retag i j S T = tag:i ->
      {dest:j | atlasMergePresentationComponent S tag == atlasMergePresentationComponent T dest} @-}

{-@ reflect identityComponentAt @-}
{-@ identityComponentAt :: s:AtlasConfederation a i -> t:AtlasConfederation b j
      -> tag:i -> {dest:j | atlasConfederationComponent s tag == atlasConfederationComponent t dest}
      -> {p:AtlasConfederationComponentHom |
           atlasConfederationComponentSource p == atlasConfederationComponent s tag &&
           atlasConfederationComponentTarget p == atlasConfederationComponent t dest &&
           p == identityAtlasConfederationComponentHom (atlasConfederationComponent s tag)} @-}
identityComponentAt :: AtlasConfederation a i -> AtlasConfederation b j
  -> i -> j -> AtlasConfederationComponentHom
identityComponentAt source _ tag _ =
  identityAtlasConfederationComponentHom (atlasConfederationComponent source tag)

-- The stored path and tag function share the same occurrence.
{-@ reflect retagPath @-}
{-@ retagPath :: s:AtlasConfederation a i -> t:AtlasConfederation b j
      -> tags:Retag i j (atlasConfederationPresentation s) (atlasConfederationPresentation t) -> tag:i
      -> {p:AtlasConfederationComponentHom |
           atlasConfederationComponentSource p == atlasConfederationComponent s tag &&
           atlasConfederationComponentTarget p == atlasConfederationComponent t (tags tag) &&
           p == identityAtlasConfederationComponentHom (atlasConfederationComponent s tag)} @-}
retagPath :: AtlasConfederation a i -> AtlasConfederation b j -> (i -> j)
  -> i -> AtlasConfederationComponentHom
retagPath source target tags tag = identityComponentAt source target tag (tags tag)

{-@ predicate Retagged S T F H =
      FamilyPrimitive S T H && PacksFamilyAction S T F (retagPath S T F) H @-}
{-@ predicate RetaggedAt S T F H I J P =
      FamilyActionAt S T F (retagPath S T F) H I J P @-}

-- ALIGN: ATLAS-HORIZONTAL-SUM-SELECTION.
-- ALIGN: ATLAS-HORIZONTAL-SUM-FORWARD-INVERSE.
-- ALIGN: ATLAS-HORIZONTAL-SUM-INVERSE-FORWARD.
-- ALIGN: ATLAS-HORIZONTAL-SUM-REINDEXING.
{-@ reflect reindexingHom @-}
{-@ reindexingHom :: s:AtlasConfederation a i -> t:AtlasConfederation b j
      -> tags:Retag i j (atlasConfederationPresentation s) (atlasConfederationPresentation t)
      -> {h:AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject b j) |
           Retagged s t tags h} @-}
reindexingHom
  :: AtlasConfederation sourceScope sourceIndex
  -> AtlasConfederation targetScope targetIndex
  -> (sourceIndex -> targetIndex)
  -> AtlasConfederationHom
       (AtlasConfederationObject sourceScope sourceIndex)
       (AtlasConfederationObject targetScope targetIndex)
reindexingHom source target indexMap =
  atlasConfederationHom source target indexMap (retagPath source target indexMap)

-- | The object action of the Atlas horizontal-sum bifunctor. It preserves the
-- left and right tags and merges their stored Atlas presentations.
-- ALIGN: ATLAS-HORIZONTAL-SUM-OBJECT.
{-@ reflect atlasHorizontalSum @-}
{-@ atlasHorizontalSum :: l:AtlasConfederation a i -> r:AtlasConfederation b j
      -> {s:AtlasConfederation (MergedAtlasConfederationScope a b) (Either i j) |
           s == mergeAtlasConfederations l r &&
           atlasConfederationPresentation s ==
             mergeAtlasPresentations (atlasConfederationPresentation l) (atlasConfederationPresentation r)} @-}
atlasHorizontalSum
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederation
       (MergedAtlasConfederationScope leftScope rightScope)
       (Either leftIndex rightIndex)
atlasHorizontalSum left right = mergeAtlasConfederations left right

-- | The arrow action of the Atlas horizontal-sum bifunctor. Each component
-- morphism is applied independently on its side of the disjoint tag union.
-- ALIGN: ATLAS-HORIZONTAL-SUM-IDENTITY.
-- ALIGN: ATLAS-HORIZONTAL-SUM-COMPOSITION.
-- ALIGN: ATLAS-HORIZONTAL-SUM-INTERPRETATION.
-- ALIGN: ATLAS-HORIZONTAL-SUM-NORMALIZED-COMPOSITION.
{-@ reflect atlasHorizontalSumHom @-}
{-@ atlasHorizontalSumHom ::
      ls:AtlasConfederation a i -> rs:AtlasConfederation b j
      -> lt:AtlasConfederation c k -> rt:AtlasConfederation d l
      -> x:{AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject c k) |
           FamilyBetween ls lt x}
      -> y:{AtlasConfederationHom (AtlasConfederationObject b j) (AtlasConfederationObject d l) |
           FamilyBetween rs rt y}
      -> {h:AtlasConfederationHom
             (AtlasConfederationObject (MergedAtlasConfederationScope a b) (Either i j))
             (AtlasConfederationObject (MergedAtlasConfederationScope c d) (Either k l)) |
           FamilyPrimitive (atlasHorizontalSum ls rs) (atlasHorizontalSum lt rt) h &&
           h == mergeAtlasConfederationHoms ls rs lt rt x y} @-}
atlasHorizontalSumHom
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
atlasHorizontalSumHom ls rs lt rt x y = mergeAtlasConfederationHoms ls rs lt rt x y

-- | The horizontal lemma gives the same merged object as 'atlasHorizontalSum'.
{-@ horizontalLemma :: l:AtlasConfederation a i -> r:AtlasConfederation b j
      -> {s:AtlasConfederation (MergedAtlasConfederationScope a b) (Either i j) | s == atlasHorizontalSum l r} @-}
horizontalLemma
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederation
       (MergedAtlasConfederationScope leftScope rightScope)
       (Either leftIndex rightIndex)
horizontalLemma left right = atlasHorizontalSum left right

{-@ reflect braidTags @-}
{-@ braidTags :: l:AtlasConfederation a i -> r:AtlasConfederation b j
      -> Retag (Either i j) (Either j i)
           (mergeAtlasPresentations (atlasConfederationPresentation l) (atlasConfederationPresentation r))
           (mergeAtlasPresentations (atlasConfederationPresentation r) (atlasConfederationPresentation l)) @-}
braidTags :: AtlasConfederation a i -> AtlasConfederation b j
  -> Either i j -> Either j i
braidTags _ _ (Left index) = Right index
braidTags _ _ (Right index) = Left index

{-@ predicate BraidAt L R H I J P =
      RetaggedAt (atlasHorizontalSum L R)
        (atlasHorizontalSum R L) (braidTags L R) H I J P @-}

-- | Swap the left and right tags of a horizontal sum.
-- ALIGN: ATLAS-HORIZONTAL-SUM-BRAIDER.
-- ALIGN: ATLAS-HORIZONTAL-SUM-BRAIDER-NATURALITY.
{-@ reflect atlasBraiderHom @-}
{-@ atlasBraiderHom :: l:AtlasConfederation a i -> r:AtlasConfederation b j
      -> {h:AtlasConfederationHom (HorizontalSumObject a i b j) (HorizontalSumObject b j a i) |
           Retagged (atlasHorizontalSum l r) (atlasHorizontalSum r l) (braidTags l r) h} @-}
atlasBraiderHom
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederationHom
       (HorizontalSumObject leftScope leftIndex rightScope rightIndex)
       (HorizontalSumObject rightScope rightIndex leftScope leftIndex)
atlasBraiderHom left right =
  reindexingHom
    (atlasHorizontalSum left right)
    (atlasHorizontalSum right left)
    (braidTags left right)

-- | The symmetric braider and its inverse.
-- ALIGN: ATLAS-HORIZONTAL-SUM-SYMMETRY.
{-@ atlasBraider :: l:AtlasConfederation a i -> r:AtlasConfederation b j
      -> ({h:AtlasConfederationHom (HorizontalSumObject a i b j) (HorizontalSumObject b j a i) |
             h == atlasBraiderHom l r},
          {h:AtlasConfederationHom (HorizontalSumObject b j a i) (HorizontalSumObject a i b j) |
             h == atlasBraiderHom r l}) @-}
atlasBraider
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederationIsomorphism
       (HorizontalSumObject leftScope leftIndex rightScope rightIndex)
       (HorizontalSumObject rightScope rightIndex leftScope leftIndex)
atlasBraider left right =
  (atlasBraiderHom left right, atlasBraiderHom right left)

{-@ reflect associateTags @-}
{-@ associateTags :: l:AtlasConfederation a i -> m:AtlasConfederation b j -> r:AtlasConfederation c k
      -> Retag (Either (Either i j) k) (Either i (Either j k))
           (mergeAtlasPresentations
             (mergeAtlasPresentations (atlasConfederationPresentation l) (atlasConfederationPresentation m))
             (atlasConfederationPresentation r))
           (mergeAtlasPresentations
             (atlasConfederationPresentation l)
             (mergeAtlasPresentations (atlasConfederationPresentation m)
             (atlasConfederationPresentation r))) @-}
associateTags :: AtlasConfederation a i -> AtlasConfederation b j -> AtlasConfederation c k
  -> Either (Either i j) k -> Either i (Either j k)
associateTags _ _ _ (Left (Left index)) = Left index
associateTags _ _ _ (Left (Right index)) = Right (Left index)
associateTags _ _ _ (Right index) = Right (Right index)

{-@ predicate AssociateAt L M R H I J P =
      RetaggedAt (atlasHorizontalSum (atlasHorizontalSum L M) R)
        (atlasHorizontalSum L (atlasHorizontalSum M R)) (associateTags L M R) H I J P @-}

-- | Reassociate tags from @((left + middle) + right)@ to
-- @(left + (middle + right))@.
-- ALIGN: ATLAS-HORIZONTAL-SUM-ASSOCIATOR-NATURALITY.
-- ALIGN: ATLAS-HORIZONTAL-SUM-PENTAGON.
-- ALIGN: ATLAS-HORIZONTAL-SUM-TRIANGLE.
-- ALIGN: ATLAS-HORIZONTAL-SUM-FORWARD-HEXAGON.
{-@ reflect atlasAssociatorHom @-}
{-@ atlasAssociatorHom :: l:AtlasConfederation a i -> m:AtlasConfederation b j -> r:AtlasConfederation c k
      -> {h:AtlasConfederationHom (LeftAssociatedObject a i b j c k) (RightAssociatedObject a i b j c k) |
           Retagged (atlasHorizontalSum (atlasHorizontalSum l m) r)
             (atlasHorizontalSum l (atlasHorizontalSum m r)) (associateTags l m r) h} @-}
atlasAssociatorHom
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation middleScope middleIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederationHom
       (LeftAssociatedObject
         leftScope leftIndex middleScope middleIndex rightScope rightIndex)
       (RightAssociatedObject
         leftScope leftIndex middleScope middleIndex rightScope rightIndex)
atlasAssociatorHom left middle right =
  reindexingHom
    (atlasHorizontalSum (atlasHorizontalSum left middle) right)
    (atlasHorizontalSum left (atlasHorizontalSum middle right))
    (associateTags left middle right)

{-@ reflect unassociateTags @-}
{-@ unassociateTags :: l:AtlasConfederation a i -> m:AtlasConfederation b j -> r:AtlasConfederation c k
      -> Retag (Either i (Either j k)) (Either (Either i j) k)
           (mergeAtlasPresentations
             (atlasConfederationPresentation l)
             (mergeAtlasPresentations (atlasConfederationPresentation m)
             (atlasConfederationPresentation r)))
           (mergeAtlasPresentations
             (mergeAtlasPresentations (atlasConfederationPresentation l) (atlasConfederationPresentation m))
             (atlasConfederationPresentation r)) @-}
unassociateTags :: AtlasConfederation a i -> AtlasConfederation b j -> AtlasConfederation c k
  -> Either i (Either j k) -> Either (Either i j) k
unassociateTags _ _ _ (Left index) = Left (Left index)
unassociateTags _ _ _ (Right (Left index)) = Left (Right index)
unassociateTags _ _ _ (Right (Right index)) = Right index

{-@ predicate UnassociateAt L M R H I J P =
      RetaggedAt (atlasHorizontalSum L (atlasHorizontalSum M R))
        (atlasHorizontalSum (atlasHorizontalSum L M) R) (unassociateTags L M R) H I J P @-}

-- | Inverse reassociation of three horizontal-sum tag families.
-- ALIGN: ATLAS-HORIZONTAL-SUM-REVERSE-HEXAGON.
{-@ reflect atlasAssociatorInv @-}
{-@ atlasAssociatorInv :: l:AtlasConfederation a i -> m:AtlasConfederation b j -> r:AtlasConfederation c k
      -> {h:AtlasConfederationHom (RightAssociatedObject a i b j c k) (LeftAssociatedObject a i b j c k) |
           Retagged (atlasHorizontalSum l (atlasHorizontalSum m r))
             (atlasHorizontalSum (atlasHorizontalSum l m) r) (unassociateTags l m r) h} @-}
atlasAssociatorInv
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation middleScope middleIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederationHom
       (RightAssociatedObject
         leftScope leftIndex middleScope middleIndex rightScope rightIndex)
       (LeftAssociatedObject
         leftScope leftIndex middleScope middleIndex rightScope rightIndex)
atlasAssociatorInv left middle right =
  reindexingHom
    (atlasHorizontalSum left (atlasHorizontalSum middle right))
    (atlasHorizontalSum (atlasHorizontalSum left middle) right)
    (unassociateTags left middle right)

-- | The horizontal-sum associator and its inverse.
-- ALIGN: ATLAS-HORIZONTAL-SUM-ASSOCIATOR.
{-@ atlasAssociator :: l:AtlasConfederation a i -> m:AtlasConfederation b j -> r:AtlasConfederation c k
      -> ({h:AtlasConfederationHom (LeftAssociatedObject a i b j c k) (RightAssociatedObject a i b j c k) |
             h == atlasAssociatorHom l m r},
          {h:AtlasConfederationHom (RightAssociatedObject a i b j c k) (LeftAssociatedObject a i b j c k) |
             h == atlasAssociatorInv l m r}) @-}
atlasAssociator
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation middleScope middleIndex
  -> AtlasConfederation rightScope rightIndex
  -> AtlasConfederationIsomorphism
       (LeftAssociatedObject
         leftScope leftIndex middleScope middleIndex rightScope rightIndex)
       (RightAssociatedObject
         leftScope leftIndex middleScope middleIndex rightScope rightIndex)
atlasAssociator left middle right =
  ( atlasAssociatorHom left middle right
  , atlasAssociatorInv left middle right
  )

{-@ reflect leftUnitTags @-}
{-@ leftUnitTags :: f:AtlasConfederation a i
      -> Retag (Either Void i) i
           (mergeAtlasPresentations (atlasConfederationPresentation emptyAtlasConfederation) (atlasConfederationPresentation f))
           (atlasConfederationPresentation f) @-}
leftUnitTags :: AtlasConfederation a i
  -> Either Void i -> i
leftUnitTags _ (Left impossible) = absurd impossible
leftUnitTags _ (Right index) = index

{-@ predicate LeftUnitAt F H I J P =
      RetaggedAt (atlasHorizontalSum emptyAtlasConfederation F)
        F (leftUnitTags F) H I J P @-}

-- | Delete the impossible left tag of @empty + value@.
-- ALIGN: ATLAS-HORIZONTAL-SUM-LEFT-NATURALITY.
{-@ reflect atlasLeftUnitorHom @-}
{-@ atlasLeftUnitorHom :: f:AtlasConfederation a i
      -> {h:AtlasConfederationHom (HorizontalSumObject EmptyAtlasConfederationScope Void a i) (AtlasConfederationObject a i) |
           Retagged (atlasHorizontalSum emptyAtlasConfederation f) f (leftUnitTags f) h} @-}
atlasLeftUnitorHom
  :: AtlasConfederation scope index
  -> AtlasConfederationHom
       (HorizontalSumObject
         EmptyAtlasConfederationScope Void scope index)
       (AtlasConfederationObject scope index)
atlasLeftUnitorHom value =
  reindexingHom
    (atlasHorizontalSum emptyAtlasConfederation value)
    value
    (leftUnitTags value)

-- | Insert a value tag into the right side of @empty + value@.
{-@ reflect atlasLeftUnitorInv @-}
{-@ atlasLeftUnitorInv :: f:AtlasConfederation a i
      -> {h:AtlasConfederationHom (AtlasConfederationObject a i) (HorizontalSumObject EmptyAtlasConfederationScope Void a i) |
           FamilyPrimitive f (atlasHorizontalSum emptyAtlasConfederation f) h} @-}
atlasLeftUnitorInv
  :: AtlasConfederation scope index
  -> AtlasConfederationHom
       (AtlasConfederationObject scope index)
       (HorizontalSumObject
         EmptyAtlasConfederationScope Void scope index)
atlasLeftUnitorInv value =
  rightAtlasConfederationInclusion emptyAtlasConfederation value

-- | The left unitor and its inverse.
-- ALIGN: ATLAS-HORIZONTAL-SUM-LEFT-UNIT.
{-@ atlasLeftUnitor :: f:AtlasConfederation a i
      -> ({h:AtlasConfederationHom (HorizontalSumObject EmptyAtlasConfederationScope Void a i) (AtlasConfederationObject a i) |
             h == atlasLeftUnitorHom f},
          {h:AtlasConfederationHom (AtlasConfederationObject a i) (HorizontalSumObject EmptyAtlasConfederationScope Void a i) |
             h == atlasLeftUnitorInv f}) @-}
atlasLeftUnitor
  :: AtlasConfederation scope index
  -> AtlasConfederationIsomorphism
       (HorizontalSumObject
         EmptyAtlasConfederationScope Void scope index)
       (AtlasConfederationObject scope index)
atlasLeftUnitor value =
  (atlasLeftUnitorHom value, atlasLeftUnitorInv value)

{-@ reflect rightUnitTags @-}
{-@ rightUnitTags :: f:AtlasConfederation a i
      -> Retag (Either i Void) i
           (mergeAtlasPresentations (atlasConfederationPresentation f) (atlasConfederationPresentation emptyAtlasConfederation))
           (atlasConfederationPresentation f) @-}
rightUnitTags :: AtlasConfederation a i
  -> Either i Void -> i
rightUnitTags _ (Left index) = index
rightUnitTags _ (Right impossible) = absurd impossible

{-@ predicate RightUnitAt F H I J P =
      RetaggedAt (atlasHorizontalSum F emptyAtlasConfederation)
        F (rightUnitTags F) H I J P @-}

-- | Delete the impossible right tag of @value + empty@.
-- ALIGN: ATLAS-HORIZONTAL-SUM-RIGHT-NATURALITY.
{-@ reflect atlasRightUnitorHom @-}
{-@ atlasRightUnitorHom :: f:AtlasConfederation a i
      -> {h:AtlasConfederationHom (HorizontalSumObject a i EmptyAtlasConfederationScope Void) (AtlasConfederationObject a i) |
           Retagged (atlasHorizontalSum f emptyAtlasConfederation) f (rightUnitTags f) h} @-}
atlasRightUnitorHom
  :: AtlasConfederation scope index
  -> AtlasConfederationHom
       (HorizontalSumObject
         scope index EmptyAtlasConfederationScope Void)
       (AtlasConfederationObject scope index)
atlasRightUnitorHom value =
  reindexingHom
    (atlasHorizontalSum value emptyAtlasConfederation)
    value
    (rightUnitTags value)

-- | Insert a value tag into the left side of @value + empty@.
{-@ reflect atlasRightUnitorInv @-}
{-@ atlasRightUnitorInv :: f:AtlasConfederation a i
      -> {h:AtlasConfederationHom (AtlasConfederationObject a i) (HorizontalSumObject a i EmptyAtlasConfederationScope Void) |
           FamilyPrimitive f (atlasHorizontalSum f emptyAtlasConfederation) h} @-}
atlasRightUnitorInv
  :: AtlasConfederation scope index
  -> AtlasConfederationHom
       (AtlasConfederationObject scope index)
       (HorizontalSumObject
         scope index EmptyAtlasConfederationScope Void)
atlasRightUnitorInv value =
  leftAtlasConfederationInclusion value emptyAtlasConfederation

-- | The right unitor and its inverse.
-- ALIGN: ATLAS-HORIZONTAL-SUM-RIGHT-UNIT.
{-@ atlasRightUnitor :: f:AtlasConfederation a i
      -> ({h:AtlasConfederationHom (HorizontalSumObject a i EmptyAtlasConfederationScope Void) (AtlasConfederationObject a i) |
             h == atlasRightUnitorHom f},
          {h:AtlasConfederationHom (AtlasConfederationObject a i) (HorizontalSumObject a i EmptyAtlasConfederationScope Void) |
             h == atlasRightUnitorInv f}) @-}
atlasRightUnitor
  :: AtlasConfederation scope index
  -> AtlasConfederationIsomorphism
       (HorizontalSumObject
         scope index EmptyAtlasConfederationScope Void)
       (AtlasConfederationObject scope index)
atlasRightUnitor value =
  (atlasRightUnitorHom value, atlasRightUnitorInv value)
