{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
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

-- Keep the selectors of reflected pair branches consistent with
-- AtlasConfederation.Presentation and Dominion.Tags in downstream clients.
{-@ data Either a b = Left { leftTag :: a } | Right { rightTag :: b } @-}
{-@ opaque-reflect singletonAtlasConfederation @-}
{-@ opaque-reflect mergeAtlasConfederations @-}
{-@ predicate FamilyPrimitive S T A =
      confederationCompatible A &&
      confederationSource A == Just (atlasConfederationOwner (atlasConfederationWitness S)) &&
      confederationTarget A == Just (atlasConfederationOwner (atlasConfederationWitness T)) &&
      targetAtlasConfederationWitness (atlasConfederationWitness S) A == atlasConfederationWitness T @-}

-- State which functions enter the primitive, and what each returns at
-- the supplied occurrence, while both indices still have concrete types.
{-@ predicate FamilyActionAt S T F G H I J P =
      PacksFamilyAction S T F G H && F I == J && G I == P @-}

{-@ predicate SingletonActionAt S T A H I J P =
      FamilyActionAt (singletonAtlasConfederation S) (singletonAtlasConfederation T)
        singletonTag (singletonPath S T A) H I J P @-}

{-@ reflect singletonTag @-}
singletonTag :: () -> ()
singletonTag tag = tag

{-@ reflect singletonPath @-}
{-@ singletonPath :: source:Atlas a s d o f -> target:Atlas b t e p g
      -> {arrow:StableAtlasTransversal (AtlasObject a s d) (AtlasObject b t e) |
           StableComponentOwners (atlasWitness source) (atlasWitness target) arrow}
      -> tag:() -> {path:AtlasConfederationComponentHom |
           atlasConfederationComponentSource path == atlasConfederationComponentWitness (atlasWitness source)
        && atlasConfederationComponentTarget path == atlasConfederationComponentWitness (atlasWitness target)} @-}
singletonPath :: Atlas a s d o f -> Atlas b t e p g
  -> StableAtlasTransversal (AtlasObject a s d) (AtlasObject b t e)
  -> () -> AtlasConfederationComponentHom
singletonPath source target arrow _ =
  atlasConfederationComponentHom (atlasWitness source) (atlasWitness target) arrow

-- | The arrow action of the singleton-confederation embedding.
-- ALIGN: ATLAS-CONFEDERATION-SINGLETON-ARROW.
{-@ reflect singletonAtlasConfederationHom @-}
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
    singletonTag
    (singletonPath sourceAtlas targetAtlas transversal)

-- Pass named injections so the dependent path sees the same tag as the
-- public index projection when the constructor is partially applied.
{-@ reflect injectLeft @-}
injectLeft :: AtlasConfederation s j -> i -> Either i j
injectLeft _ i = Left i

{-@ reflect injectRight @-}
injectRight :: AtlasConfederation s i -> j -> Either i j
injectRight _ j = Right j

-- Both inclusions retain the entire identity path at the original occurrence.
{-@ reflect inclusionPath @-}
{-@ inclusionPath :: family:AtlasConfederation a i -> tag:i
      -> {p:AtlasConfederationComponentHom |
            atlasConfederationComponentSource p == atlasConfederationComponent family tag
         && atlasConfederationComponentTarget p == atlasConfederationComponent family tag} @-}
inclusionPath :: AtlasConfederation a i -> i -> AtlasConfederationComponentHom
inclusionPath family tag =
  identityAtlasConfederationComponentHom (atlasConfederationComponent family tag)

{-@ predicate MergedMember L R I P =
      P == atlasMergePresentationComponent
             (mergeAtlasPresentations (atlasConfederationPresentation L) (atlasConfederationPresentation R)) I @-}

{-@ reflect leftInclusionPath @-}
{-@ leftInclusionPath :: left:AtlasConfederation a i -> right:AtlasConfederation b j
      -> tag:i -> {p:AtlasConfederationComponentHom |
           atlasConfederationComponentSource p == atlasConfederationComponent left tag &&
           MergedMember left right (injectLeft right tag) (atlasConfederationComponentTarget p)} @-}
leftInclusionPath :: AtlasConfederation a i -> AtlasConfederation b j
  -> i -> AtlasConfederationComponentHom
leftInclusionPath left _ tag = inclusionPath left tag

{-@ reflect rightInclusionPath @-}
{-@ rightInclusionPath :: left:AtlasConfederation a i -> right:AtlasConfederation b j
      -> tag:j -> {p:AtlasConfederationComponentHom |
           atlasConfederationComponentSource p == atlasConfederationComponent right tag &&
           MergedMember left right (injectRight left tag) (atlasConfederationComponentTarget p)} @-}
rightInclusionPath :: AtlasConfederation a i -> AtlasConfederation b j
  -> j -> AtlasConfederationComponentHom
rightInclusionPath _ right tag = inclusionPath right tag

{-@ predicate LeftActionAt L R H I J P =
      FamilyActionAt L (mergeAtlasConfederations L R)
        (injectLeft R) (leftInclusionPath L R) H I J P @-}
{-@ predicate RightActionAt L R H I J P =
      FamilyActionAt R (mergeAtlasConfederations L R)
        (injectRight L) (rightInclusionPath L R) H I J P @-}

-- | Include the left family into a tagged merge using identity component
-- arrows.
-- ALIGN: ATLAS-CONFEDERATION-LEFT-ARROW.
{-@ reflect leftAtlasConfederationInclusion @-}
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
    (injectLeft right)
    (leftInclusionPath left right)

-- | Include the right family into a tagged merge using identity component
-- arrows.
-- ALIGN: ATLAS-CONFEDERATION-RIGHT-ARROW.
{-@ reflect rightAtlasConfederationInclusion @-}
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
    (injectRight left)
    (rightInclusionPath left right)

-- The caller supplies the target families separately. Match their witnesses
-- against the actual target of each branch, including identity-only paths.
{-@ predicate FamilyBetween S T A =
      FamilyOwnedBy (atlasConfederationWitness S) A &&
      targetAtlasConfederationWitness (atlasConfederationWitness S) A == atlasConfederationWitness T @-}

-- Transport a complete tag value across the object-index projection.
-- Keeping the outer type constructor preserves the selection equation when
-- the checker reduces the associated index at a concrete family.
data Occurrence i = Occurrence i

{-@ reflect occurrenceTag @-}
occurrenceTag :: forall i. Occurrence i -> i
occurrenceTag (Occurrence tag) = tag

{-@ reflect indexedOccurrence @-}
{-@ indexedOccurrence :: s:AtlasConfederation a i -> tag:i
      -> {p:Occurrence (AtlasConfederationObjectIndex (AtlasConfederationObject a i)) |
           atlasConfederationWitnessComponent (atlasConfederationWitness s) (occurrenceTag p)
             == atlasConfederationComponent s tag} @-}
indexedOccurrence :: forall a i. AtlasConfederation a i -> i
  -> Occurrence (AtlasConfederationObjectIndex (AtlasConfederationObject a i))
indexedOccurrence source tag =
  atlasConfederationWitness source `seq` (Occurrence tag :: Occurrence i)

{-@ reflect concreteTag @-}
{-@ concreteTag :: t:AtlasConfederation b j
      -> tag:AtlasConfederationObjectIndex (AtlasConfederationObject b j)
      -> {v:j | atlasConfederationComponent t v ==
           atlasConfederationWitnessComponent (atlasConfederationWitness t) tag} @-}
concreteTag :: AtlasConfederation b j
  -> AtlasConfederationObjectIndex (AtlasConfederationObject b j) -> j
concreteTag target tag = atlasConfederationWitness target `seq` tag

{-@ reflect branchIndex @-}
{-@ branchIndex :: s:AtlasConfederation a i -> t:AtlasConfederation b j
      -> arrow:AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject b j)
      -> tag:i -> {k:j | atlasConfederationComponent t k ==
           atlasConfederationWitnessComponent (atlasConfederationWitness t)
             (mapAtlasConfederationIndex (atlasConfederationWitness s) arrow (occurrenceTag (indexedOccurrence s tag)))} @-}
branchIndex :: forall a i b j. AtlasConfederation a i -> AtlasConfederation b j
  -> AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject b j)
  -> i -> j
branchIndex source target arrow tag =
  concreteTag target
    (mapAtlasConfederationIndex (atlasConfederationWitness source) arrow
      (occurrenceTag @(AtlasConfederationObjectIndex (AtlasConfederationObject a i))
        (indexedOccurrence source tag)))

-- Use the concrete tag's selection law without forcing the tag itself.
{-@ atTarget :: t:AtlasConfederation b j -> tag:j
      -> {p:AtlasConfederationComponentHom |
            atlasConfederationComponentTarget p == atlasConfederationComponent t tag}
      -> {q:AtlasConfederationComponentHom | q == p} @-}
{-@ reflect atTarget @-}
atTarget :: AtlasConfederation b j -> j -> AtlasConfederationComponentHom
  -> AtlasConfederationComponentHom
atTarget _ _ path = path

{-@ reflect branchPath @-}
{-@ branchPath :: s:AtlasConfederation a i -> t:AtlasConfederation b j
      -> {arrow:AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject b j) |
            FamilyBetween s t arrow}
      -> tag:i -> {p:AtlasConfederationComponentHom |
           atlasConfederationComponentSource p == atlasConfederationComponent s tag
        && atlasConfederationComponentTarget p == atlasConfederationComponent t (branchIndex s t arrow tag)} @-}
branchPath :: forall a i b j. AtlasConfederation a i -> AtlasConfederation b j
  -> AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject b j)
  -> i -> AtlasConfederationComponentHom
branchPath source target arrow tag =
  atTarget target (branchIndex source target arrow tag)
    (mapAtlasConfederationComponent (atlasConfederationWitness source) arrow
      (occurrenceTag @(AtlasConfederationObjectIndex (AtlasConfederationObject a i))
        (indexedOccurrence source tag)))

-- The two projections must agree on the same source occurrence.
{-@ reflect pairedIndex @-}
pairedIndex :: AtlasConfederation a i -> AtlasConfederation b j
  -> AtlasConfederation c k -> AtlasConfederation d l
  -> AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject c k)
  -> AtlasConfederationHom (AtlasConfederationObject b j) (AtlasConfederationObject d l)
  -> Either i j -> Either k l
pairedIndex ls rs lt rt left right tag = case tag of
  Left i -> Left (branchIndex ls lt left i)
  Right j -> Right (branchIndex rs rt right j)

{-@ reflect pairedPath @-}
{-@ pairedPath ::
         ls:AtlasConfederation a i -> rs:AtlasConfederation b j
      -> lt:AtlasConfederation c k -> rt:AtlasConfederation d l
      -> {left:AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject c k) |
           FamilyBetween ls lt left}
      -> {right:AtlasConfederationHom (AtlasConfederationObject b j) (AtlasConfederationObject d l) |
           FamilyBetween rs rt right}
      -> tag:Either i j
      -> {p:AtlasConfederationComponentHom |
           MergedMember ls rs tag (atlasConfederationComponentSource p) &&
           MergedMember lt rt (pairedIndex ls rs lt rt left right tag) (atlasConfederationComponentTarget p)} @-}
pairedPath :: AtlasConfederation a i -> AtlasConfederation b j
  -> AtlasConfederation c k -> AtlasConfederation d l
  -> AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject c k)
  -> AtlasConfederationHom (AtlasConfederationObject b j) (AtlasConfederationObject d l)
  -> Either i j -> AtlasConfederationComponentHom
pairedPath ls rs lt rt left right tag = case tag of
  Left i -> branchPath ls lt left i
  Right j -> branchPath rs rt right j

-- Compare the selected branch with the two projections of its input arrow.
{-@ predicate BranchTagIs S T H I J =
      J == concreteTag T (mapAtlasConfederationIndex (atlasConfederationWitness S) H
                              (occurrenceTag (indexedOccurrence S I))) @-}
{-@ predicate BranchPathIs S H I P =
      P == mapAtlasConfederationComponent (atlasConfederationWitness S) H
               (occurrenceTag (indexedOccurrence S I)) @-}

{-@ predicate PairedActionAt LS RS LT RT A B H I J P =
      FamilyActionAt (mergeAtlasConfederations LS RS) (mergeAtlasConfederations LT RT)
        (pairedIndex LS RS LT RT A B) (pairedPath LS RS LT RT A B) H I J P @-}

-- | Apply two confederation morphisms componentwise to merged
-- confederations.  The tag map is 'Either'-functorial and each branch retains
-- the corresponding stable component path.
-- ALIGN: ATLAS-CONFEDERATION-PAIRED-ARROWS.
-- ALIGN: ATLAS-CONFEDERATION-PAIRED-TARGETS.
{-@ reflect mergeAtlasConfederationHoms @-}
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
      (pairedIndex leftSource rightSource leftTarget rightTarget leftHom rightHom)
      (pairedPath leftSource rightSource leftTarget rightTarget leftHom rightHom)
