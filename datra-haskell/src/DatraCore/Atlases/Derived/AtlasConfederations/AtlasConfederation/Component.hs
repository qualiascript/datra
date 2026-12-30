{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Stable paths between the witnesses selected by two family tags.
module AtlasConfederation.Component
  ( AtlasConfederationComponentHom
  , atlasConfederationComponentHom
  , identityAtlasConfederationComponentHom
  , composeAtlasConfederationComponentHoms
  , atlasConfederationComponentSource
  , atlasConfederationComponentTarget
  , foldAtlasConfederationComponentHom
  , atlasConfederationComponentHomStable
  ) where

import Atlas.Witness (AtlasWitness)
import AtlasConfederation.Presentation
  ( AtlasConfederationComponent, atlasConfederationComponentWitness
  , withAtlasConfederationComponent )
import StableAtlasTransversal.Core (StableAtlasTransversal, stableAtlasTransversalPreservesExtent)
#ifdef DATRA_LIQUID
import Atlas.Witness (atlasWitnessOwner)
import StableAtlasTransversal.Core (stableCoalitionSourceOwner, stableCoalitionTargetOwner)
#endif

-- A stable identity carries no stored owners. Its supplied witnesses
-- must still name the same Atlas. A nonempty path must own both ends.
{-@ predicate StableComponentOwners S T A =
      stableCoalitionOwnersCompatible A &&
      ((stableCoalitionSourceOwner A == Nothing && stableCoalitionTargetOwner A == Nothing
          && atlasWitnessOwner S == atlasWitnessOwner T)
       || (stableCoalitionSourceOwner A == Just (atlasWitnessOwner S)
          && stableCoalitionTargetOwner A == Just (atlasWitnessOwner T))) @-}

{-@ data AtlasConfederationComponentHom where
      PrimitiveAtlasConfederationComponentHom :: forall s t.
        source:AtlasWitness s -> target:AtlasWitness t
        -> {arrow:StableAtlasTransversal s t | StableComponentOwners source target arrow}
        -> AtlasConfederationComponentHom
      IdentityAtlasConfederationComponentHom :: forall object.
        AtlasWitness object -> AtlasConfederationComponentHom
      CompositeAtlasConfederationComponentHom ::
        second:AtlasConfederationComponentHom
        -> {first:AtlasConfederationComponentHom |
              atlasConfederationComponentTarget first == atlasConfederationComponentSource second}
        -> AtlasConfederationComponentHom @-}
data AtlasConfederationComponentHom where
  PrimitiveAtlasConfederationComponentHom
    :: AtlasWitness source
    -> AtlasWitness target
    -> StableAtlasTransversal source target
    -> AtlasConfederationComponentHom
  IdentityAtlasConfederationComponentHom
    :: AtlasWitness object -> AtlasConfederationComponentHom
  CompositeAtlasConfederationComponentHom
    :: AtlasConfederationComponentHom
    -> AtlasConfederationComponentHom
    -> AtlasConfederationComponentHom

{-@ measure atlasConfederationComponentSource @-}
atlasConfederationComponentSource :: AtlasConfederationComponentHom -> AtlasConfederationComponent
atlasConfederationComponentSource (PrimitiveAtlasConfederationComponentHom source _ _) =
  atlasConfederationComponentWitness source
atlasConfederationComponentSource (IdentityAtlasConfederationComponentHom witness) =
  atlasConfederationComponentWitness witness
atlasConfederationComponentSource (CompositeAtlasConfederationComponentHom _ first) =
  atlasConfederationComponentSource first

{-@ measure atlasConfederationComponentTarget @-}
atlasConfederationComponentTarget :: AtlasConfederationComponentHom -> AtlasConfederationComponent
atlasConfederationComponentTarget (PrimitiveAtlasConfederationComponentHom _ target _) =
  atlasConfederationComponentWitness target
atlasConfederationComponentTarget (IdentityAtlasConfederationComponentHom witness) =
  atlasConfederationComponentWitness witness
atlasConfederationComponentTarget (CompositeAtlasConfederationComponentHom second _) =
  atlasConfederationComponentTarget second

-- Primitive syntax remains observable even for a stable identity.
{-@ measure componentPrimitives :: AtlasConfederationComponentHom -> Int
      componentPrimitives (PrimitiveAtlasConfederationComponentHom s t a) = 1
      componentPrimitives (IdentityAtlasConfederationComponentHom w) = 0
      componentPrimitives (CompositeAtlasConfederationComponentHom g f) =
        componentPrimitives g + componentPrimitives f @-}

-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-PRIMITIVE.
{-@ reflect atlasConfederationComponentHom @-}
{-@ atlasConfederationComponentHom :: source:AtlasWitness s -> target:AtlasWitness t
      -> {arrow:StableAtlasTransversal s t | StableComponentOwners source target arrow}
      -> {path:AtlasConfederationComponentHom |
            atlasConfederationComponentSource path == atlasConfederationComponentWitness source
         && atlasConfederationComponentTarget path == atlasConfederationComponentWitness target
         && componentPrimitives path == 1} @-}
atlasConfederationComponentHom
  :: AtlasWitness source -> AtlasWitness target -> StableAtlasTransversal source target
  -> AtlasConfederationComponentHom
atlasConfederationComponentHom source target arrow =
  PrimitiveAtlasConfederationComponentHom source target arrow

-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-IDENTITY.
{-@ identityAtlasConfederationComponentHom :: component:AtlasConfederationComponent
      -> {path:AtlasConfederationComponentHom |
            atlasConfederationComponentSource path == component
         && atlasConfederationComponentTarget path == component
         && isComponentIdentity path
         && componentPrimitives path == 0} @-}
identityAtlasConfederationComponentHom
  :: AtlasConfederationComponent -> AtlasConfederationComponentHom
identityAtlasConfederationComponentHom component =
  withAtlasConfederationComponent component IdentityAtlasConfederationComponentHom

{-@ measure isComponentIdentity :: AtlasConfederationComponentHom -> Bool
      isComponentIdentity (PrimitiveAtlasConfederationComponentHom s t a) = false
      isComponentIdentity (IdentityAtlasConfederationComponentHom w) = true
      isComponentIdentity (CompositeAtlasConfederationComponentHom g f) = false @-}

-- Require the common witness before eliminating either identity.
-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-COMPOSE.
-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-INTERPRET.
{-@ reflect composeAtlasConfederationComponentHoms @-}
{-@ composeAtlasConfederationComponentHoms :: second:AtlasConfederationComponentHom
      -> first:{AtlasConfederationComponentHom |
           atlasConfederationComponentTarget first == atlasConfederationComponentSource second}
      -> {path:AtlasConfederationComponentHom |
            atlasConfederationComponentSource path == atlasConfederationComponentSource first
         && atlasConfederationComponentTarget path == atlasConfederationComponentTarget second
         && (isComponentIdentity second => path == first)
         && (isComponentIdentity first && not (isComponentIdentity second) => path == second)
         && componentPrimitives path == componentPrimitives second + componentPrimitives first} @-}
composeAtlasConfederationComponentHoms
  :: AtlasConfederationComponentHom
  -> AtlasConfederationComponentHom
  -> AtlasConfederationComponentHom
composeAtlasConfederationComponentHoms
  (IdentityAtlasConfederationComponentHom _) first = first
composeAtlasConfederationComponentHoms
  second (IdentityAtlasConfederationComponentHom _) = second
composeAtlasConfederationComponentHoms second first =
  CompositeAtlasConfederationComponentHom second first

-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-FOLD.
{-@ reflect foldAtlasConfederationComponentHom @-}
{-@ foldAtlasConfederationComponentHom :: (forall object. AtlasWitness object -> result)
      -> (forall s t. source:AtlasWitness s -> target:AtlasWitness t
          -> {arrow:StableAtlasTransversal s t | StableComponentOwners source target arrow}
          -> result)
      -> (result -> result -> result) -> AtlasConfederationComponentHom -> result @-}
foldAtlasConfederationComponentHom
  :: (forall object. AtlasWitness object -> result)
  -> (forall source target.
       AtlasWitness source -> AtlasWitness target
       -> StableAtlasTransversal source target -> result)
  -> (result -> result -> result)
  -> AtlasConfederationComponentHom
  -> result
foldAtlasConfederationComponentHom onIdentity _ _
  (IdentityAtlasConfederationComponentHom witness) =
    onIdentity witness
foldAtlasConfederationComponentHom _ onPrimitive _
  (PrimitiveAtlasConfederationComponentHom source target transversal) =
    onPrimitive source target transversal
foldAtlasConfederationComponentHom onIdentity onPrimitive onComposition
  (CompositeAtlasConfederationComponentHom second first) =
    onComposition
      (foldAtlasConfederationComponentHom onIdentity onPrimitive onComposition second)
      (foldAtlasConfederationComponentHom onIdentity onPrimitive onComposition first)

-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-STABLE.
atlasConfederationComponentHomStable :: AtlasConfederationComponentHom -> ()
atlasConfederationComponentHomStable =
  foldAtlasConfederationComponentHom
    (const ())
    (\_ _ transversal -> stableAtlasTransversalPreservesExtent transversal)
    seq
