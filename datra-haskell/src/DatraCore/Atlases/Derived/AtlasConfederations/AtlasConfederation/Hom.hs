{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--fuel=12" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | A primitive maps a tag and supplies a stable path between the two
-- selected components. A composite uses the same intermediate tag for both.
module AtlasConfederation.Hom
  ( AtlasConfederationObject
  , AtlasConfederationObjectIndex
  , AtlasConfederationWitness
  , atlasConfederationWitness
  , AtlasConfederationOwner
  , atlasConfederationOwner
  , atlasConfederationWitnessComponent
  , AtlasConfederationHom
  , atlasConfederationHom
  , identityAtlasConfederationHom
  , composeAtlasConfederationHoms
  , mapAtlasConfederationIndex
  , mapAtlasConfederationComponent
  , targetAtlasConfederationWitness
  ) where

import AtlasConfederation.Component
import AtlasConfederation.Presentation
import Control.Category (Category (..))
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Prelude hiding ((.), id)

data AtlasConfederationObject (scope :: Type) (index :: Type)

type family AtlasConfederationObjectIndex object :: Type where
  AtlasConfederationObjectIndex (AtlasConfederationObject scope index) = index

type family AtlasConfederationObjectScope object :: Type where
  AtlasConfederationObjectScope (AtlasConfederationObject scope index) = scope

type role AtlasConfederationWitness nominal
data AtlasConfederationWitness object = AtlasConfederationWitness
  (AtlasConfederation (AtlasConfederationObjectScope object) (AtlasConfederationObjectIndex object))

-- Expose the owner equation at the change of index, before packing the
-- witness. The object projections leave the entire family unchanged.
{-@ reflect indexedFamily @-}
{-@ indexedFamily :: family:AtlasConfederation a i
      -> {v:AtlasConfederation
           (AtlasConfederationObjectScope (AtlasConfederationObject a i))
           (AtlasConfederationObjectIndex (AtlasConfederationObject a i)) |
           AtlasConfederationOwner v == AtlasConfederationOwner family} @-}
indexedFamily :: AtlasConfederation a i
  -> AtlasConfederation
       (AtlasConfederationObjectScope (AtlasConfederationObject a i))
       (AtlasConfederationObjectIndex (AtlasConfederationObject a i))
indexedFamily family = family

{-@ reflect atlasConfederationWitness @-}
{-@ atlasConfederationWitness :: family:AtlasConfederation a i
      -> {w:AtlasConfederationWitness (AtlasConfederationObject a i) |
           atlasConfederationOwner w == AtlasConfederationOwner family} @-}
atlasConfederationWitness
  :: AtlasConfederation scope index
  -> AtlasConfederationWitness (AtlasConfederationObject scope index)
atlasConfederationWitness family = AtlasConfederationWitness (indexedFamily family)

-- A symbolic identity can span two abstract indices. Compare the complete
-- retained witnesses at a common type, including the original tag coding.
data AtlasConfederationOwner where
  AtlasConfederationOwner :: AtlasConfederation scope index -> AtlasConfederationOwner

{-@ reflect atlasConfederationOwner @-}
atlasConfederationOwner :: AtlasConfederationWitness object -> AtlasConfederationOwner
atlasConfederationOwner (AtlasConfederationWitness family) = AtlasConfederationOwner family

{-@ reflect atlasConfederationWitnessComponent @-}
atlasConfederationWitnessComponent
  :: AtlasConfederationWitness object
  -> AtlasConfederationObjectIndex object -> AtlasConfederationComponent
atlasConfederationWitnessComponent (AtlasConfederationWitness family) tag =
  atlasConfederationComponent family tag

{-@ predicate SelectedPath S T I J P =
      atlasConfederationComponentSource P == atlasConfederationWitnessComponent S I &&
      atlasConfederationComponentTarget P == atlasConfederationWitnessComponent T J @-}

{-@ data AtlasConfederationAction a i b j = AtlasConfederationAction
      { actionSource :: AtlasConfederation a i
      , actionTarget :: AtlasConfederation b j
      , actionIndex :: i -> j
      , actionPath :: tag:i -> {p:AtlasConfederationComponentHom |
           atlasConfederationComponentSource p == atlasConfederationComponent actionSource tag
        && atlasConfederationComponentTarget p == atlasConfederationComponent actionTarget (actionIndex tag)}
      } @-}
data AtlasConfederationAction a i b j = AtlasConfederationAction
  (AtlasConfederation a i) (AtlasConfederation b j)
  (i -> j) (i -> AtlasConfederationComponentHom)

-- Keep the identity transport visible to the recursive interpreter at
-- abstract source and target indices.
{-@ data FamilyIdentity s t = FamilyIdentity
      { keepWitness :: w:AtlasConfederationWitness s -> {v:AtlasConfederationWitness t |
          atlasConfederationOwner v == atlasConfederationOwner w}
      , keepTag :: AtlasConfederationObjectIndex s -> AtlasConfederationObjectIndex t
      , keepComponent :: w:AtlasConfederationWitness s -> i:AtlasConfederationObjectIndex s
          -> {atlasConfederationWitnessComponent (keepWitness w) (keepTag i)
               == atlasConfederationWitnessComponent w i} } @-}
data FamilyIdentity s t = FamilyIdentity
  { keepWitness :: AtlasConfederationWitness s -> AtlasConfederationWitness t
  , keepTag :: AtlasConfederationObjectIndex s -> AtlasConfederationObjectIndex t
  , keepComponent :: AtlasConfederationWitness s -> AtlasConfederationObjectIndex s -> ()
  }

type role AtlasConfederationHom nominal nominal
data AtlasConfederationHom source target where
  PrimitiveAtlasConfederationHom
    :: AtlasConfederationAction
         (AtlasConfederationObjectScope source) (AtlasConfederationObjectIndex source)
         (AtlasConfederationObjectScope target) (AtlasConfederationObjectIndex target)
    -> AtlasConfederationHom source target
  IdentityAtlasConfederationHom
    :: (source :~: target) -> FamilyIdentity source target -> AtlasConfederationHom source target
  CompositeAtlasConfederationHom
    :: AtlasConfederationHom middle target -> AtlasConfederationHom source middle
    -> AtlasConfederationHom source target

{-@ measure confederationSource :: AtlasConfederationHom source target -> Maybe AtlasConfederationOwner
      confederationSource (PrimitiveAtlasConfederationHom action) = Just (AtlasConfederationOwner (actionSource action))
      confederationSource (IdentityAtlasConfederationHom eq transport) = Nothing
      confederationSource (CompositeAtlasConfederationHom g f) =
        if confederationSource f == Nothing then confederationSource g else confederationSource f @-}
{-@ measure confederationTarget :: AtlasConfederationHom source target -> Maybe AtlasConfederationOwner
      confederationTarget (PrimitiveAtlasConfederationHom action) = Just (AtlasConfederationOwner (actionTarget action))
      confederationTarget (IdentityAtlasConfederationHom eq transport) = Nothing
      confederationTarget (CompositeAtlasConfederationHom g f) =
        if confederationTarget g == Nothing then confederationTarget f else confederationTarget g @-}
{-@ measure confederationCompatible :: AtlasConfederationHom source target -> Bool
      confederationCompatible (PrimitiveAtlasConfederationHom action) = true
      confederationCompatible (IdentityAtlasConfederationHom eq transport) = true
      confederationCompatible (CompositeAtlasConfederationHom g f) =
        confederationCompatible f && confederationCompatible g &&
        (confederationTarget f == Nothing || confederationSource g == Nothing
          || confederationTarget f == confederationSource g) @-}
{-@ predicate FamilyOwnedBy S A = confederationCompatible A &&
      (confederationSource A == Nothing || confederationSource A == Just (atlasConfederationOwner S)) @-}

-- The two object projections reduce to the four indices of the action.
-- Transport it as a whole so the tag and its dependent path stay together.
{-@ reflect indexedAction @-}
{-@ indexedAction :: action:AtlasConfederationAction a i b j
      -> {v:AtlasConfederationAction
           (AtlasConfederationObjectScope (AtlasConfederationObject a i))
           (AtlasConfederationObjectIndex (AtlasConfederationObject a i))
           (AtlasConfederationObjectScope (AtlasConfederationObject b j))
           (AtlasConfederationObjectIndex (AtlasConfederationObject b j)) |
          AtlasConfederationOwner (actionSource v) == AtlasConfederationOwner (actionSource action)
       && AtlasConfederationOwner (actionTarget v) == AtlasConfederationOwner (actionTarget action)} @-}
indexedAction :: AtlasConfederationAction a i b j
  -> AtlasConfederationAction
       (AtlasConfederationObjectScope (AtlasConfederationObject a i))
       (AtlasConfederationObjectIndex (AtlasConfederationObject a i))
       (AtlasConfederationObjectScope (AtlasConfederationObject b j))
       (AtlasConfederationObjectIndex (AtlasConfederationObject b j))
indexedAction action = action

-- The public projections apply the very functions packed by the
-- constructor, at a tag of the indexed source object.
{-@ predicate PacksFamilyAction S T F G H =
      H == PrimitiveAtlasConfederationHom (indexedAction (AtlasConfederationAction S T F G)) @-}
{-@ predicate StoredFamilyIndex S T F G I J =
      J == actionIndex (indexedAction (AtlasConfederationAction S T F G)) I @-}
{-@ predicate StoredFamilyPath S T F G I P =
      P == actionPath (indexedAction (AtlasConfederationAction S T F G)) I @-}

-- ALIGN: ATLAS-CONFEDERATION-SELECTED-PATHS.
{-@ reflect atlasConfederationHom @-}
{-@ atlasConfederationHom :: s:AtlasConfederation a i -> t:AtlasConfederation b j
      -> tags:(i -> j)
      -> (tag:i -> {p:AtlasConfederationComponentHom |
            atlasConfederationComponentSource p == atlasConfederationComponent s tag
         && atlasConfederationComponentTarget p == atlasConfederationComponent t (tags tag)})
      -> {h:AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject b j) |
            confederationCompatible h
         && confederationSource h == Just (atlasConfederationOwner (atlasConfederationWitness s))
         && confederationTarget h == Just (atlasConfederationOwner (atlasConfederationWitness t))
         && targetAtlasConfederationWitness (atlasConfederationWitness s) h == atlasConfederationWitness t} @-}
atlasConfederationHom
  :: AtlasConfederation a i -> AtlasConfederation b j
  -> (i -> j) -> (i -> AtlasConfederationComponentHom)
  -> AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject b j)
atlasConfederationHom source target tags paths =
  atlasConfederationWitness source `seq`
  atlasConfederationWitness target `seq`
  PrimitiveAtlasConfederationHom (indexedAction (AtlasConfederationAction source target tags paths))

-- ALIGN: ATLAS-CONFEDERATION-HOM-IDENTITY.
{-@ reflect identityAtlasConfederationHom @-}
{-@ identityAtlasConfederationHom :: {a:AtlasConfederationHom object object |
      confederationCompatible a && confederationSource a == Nothing && confederationTarget a == Nothing} @-}
identityAtlasConfederationHom :: AtlasConfederationHom object object
identityAtlasConfederationHom =
  IdentityAtlasConfederationHom Refl (FamilyIdentity (\w -> w) (\i -> i) (\_ _ -> ()))

-- Identities have no stored endpoints. Every other native path keeps
-- both endpoints together, including when it contains identity steps.
{-@ invariant {p:AtlasConfederationHom s t |
      (confederationSource p == Nothing) <=> (confederationTarget p == Nothing)} @-}

-- ALIGN: ATLAS-CONFEDERATION-HOM-COMPOSITION.
{-@ composeAtlasConfederationHoms :: g:AtlasConfederationHom m t -> f:AtlasConfederationHom s m
      -> {p:AtlasConfederationHom s t |
           confederationSource p == (if confederationSource f == Nothing
             then confederationSource g else confederationSource f)
        && confederationTarget p == (if confederationTarget g == Nothing
             then confederationTarget f else confederationTarget g)
        && (confederationCompatible p <=> (confederationCompatible f && confederationCompatible g &&
          (confederationTarget f == Nothing || confederationSource g == Nothing
           || confederationTarget f == confederationSource g)))} @-}
composeAtlasConfederationHoms
  :: AtlasConfederationHom middle target
  -> AtlasConfederationHom source middle
  -> AtlasConfederationHom source target
composeAtlasConfederationHoms (IdentityAtlasConfederationHom Refl _) first = first
composeAtlasConfederationHoms second (IdentityAtlasConfederationHom Refl _) = second
composeAtlasConfederationHoms second (CompositeAtlasConfederationHom middle first) =
  CompositeAtlasConfederationHom (composeAtlasConfederationHoms second middle) first
composeAtlasConfederationHoms second first = CompositeAtlasConfederationHom second first

instance Category AtlasConfederationHom where
  id = identityAtlasConfederationHom
  (.) = composeAtlasConfederationHoms

{-@ reflect targetAtlasConfederationWitness @-}
{-@ targetAtlasConfederationWitness :: w:AtlasConfederationWitness s -> a:AtlasConfederationHom s t
      -> {result:AtlasConfederationWitness t |
            (confederationTarget a == Nothing && atlasConfederationOwner result == atlasConfederationOwner w)
         || confederationTarget a == Just (atlasConfederationOwner result)} @-}
targetAtlasConfederationWitness
  :: AtlasConfederationWitness source
  -> AtlasConfederationHom source target
  -> AtlasConfederationWitness target
targetAtlasConfederationWitness sourceWitness (IdentityAtlasConfederationHom _ transport) =
  keepWitness transport sourceWitness
targetAtlasConfederationWitness _
  (PrimitiveAtlasConfederationHom (AtlasConfederationAction _ target _ _)) =
    AtlasConfederationWitness target
targetAtlasConfederationWitness sourceWitness (CompositeAtlasConfederationHom second first) =
  targetAtlasConfederationWitness (targetAtlasConfederationWitness sourceWitness first) second

{-@ reflect mapAtlasConfederationIndex @-}
mapAtlasConfederationIndex
  :: AtlasConfederationWitness source -> AtlasConfederationHom source target
  -> AtlasConfederationObjectIndex source -> AtlasConfederationObjectIndex target
mapAtlasConfederationIndex _ (IdentityAtlasConfederationHom _ transport) tag = keepTag transport tag
mapAtlasConfederationIndex _
  (PrimitiveAtlasConfederationHom (AtlasConfederationAction _ _ tags _)) tag = tags tag
mapAtlasConfederationIndex source (CompositeAtlasConfederationHom second first) tag =
  mapAtlasConfederationIndex (targetAtlasConfederationWitness source first) second
    (mapAtlasConfederationIndex source first tag)

-- ALIGN: ATLAS-CONFEDERATION-SELECTED-COMPOSITION.
-- ALIGN: ATLAS-CONFEDERATION-SELECTED-INTERPRETATION.
{-@ opaque-reflect identityAtlasConfederationComponentHom @-}
{-@ reflect mapAtlasConfederationComponent @-}
{-@ mapAtlasConfederationComponent :: source:AtlasConfederationWitness s
      -> a:{AtlasConfederationHom s t | FamilyOwnedBy source a}
      -> tag:AtlasConfederationObjectIndex s
      -> {p:AtlasConfederationComponentHom |
           SelectedPath source (targetAtlasConfederationWitness source a)
             tag (mapAtlasConfederationIndex source a tag) p} @-}
mapAtlasConfederationComponent
  :: AtlasConfederationWitness source -> AtlasConfederationHom source target
  -> AtlasConfederationObjectIndex source -> AtlasConfederationComponentHom
mapAtlasConfederationComponent source (IdentityAtlasConfederationHom _ transport) tag =
  keepComponent transport source tag `seq`
  identityAtlasConfederationComponentHom (atlasConfederationWitnessComponent source tag)
mapAtlasConfederationComponent _
  (PrimitiveAtlasConfederationHom (AtlasConfederationAction _ _ _ paths)) tag = paths tag
mapAtlasConfederationComponent source (CompositeAtlasConfederationHom second first) tag =
  let middle = targetAtlasConfederationWitness source first
      selected = mapAtlasConfederationIndex source first tag
  in composeAtlasConfederationComponentHoms
       (mapAtlasConfederationComponent middle second selected)
       (mapAtlasConfederationComponent source first tag)
