{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE RankNTypes #-}
-- GHC does not count names referenced only by LiquidHaskell specifications.
{-# OPTIONS_GHC -Wno-unused-imports #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Checked coalition actions retain the mapped image's certifying owner.
module Coalition.Action
  ( mapCoalitionElement, withMappedCoalitionAction, withMappedCoalitionElement
  , withMappedCoalitionCoveredImage ) where

import Atlas (Atlas, AtlasObject, AtlasMorphism, atlasPageElements, atlasWitness)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Witness (AtlasOwner, atlasOwner)
import AtlasCoveredPageElement (CoveredPageElement, coveredPageElementValid)
import AtlasTransversal
  ( AtlasTransversal, withAtlasTransversalCoveredAction, atlasTransversalCoveredTargetOwner
  , atlasTransversalHom )
import AtlasTransversal.Image.Payload (coveredTransversalImage, normalizeTransversalImage)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import Coalition.Element.Data
  ( CoalitionData, coalitionCoveredElement, coalitionFromCovered
  , coalitionElementValid, coalitionElementSource )
import PageElements (originPageElement)

{-@ predicate MappedCoalitionValid A E = coalitionElementValid A E
      && coalitionElementSource E == originPageElement (atlasPageElements A) @-}

{-@ opaque-reflect mapCanonicalCoalition @-}
{-@ mapCanonicalCoalition :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> forward:({source:CoveredPageElement sa ss sd | coveredPageElementValid sourceOwner source}
           -> {image:CoveredPageElement ta ts td | coveredPageElementValid targetOwner image})
      -> source:{CoalitionData sa ss sd | MappedCoalitionValid sourceOwner source}
      -> {target:CoalitionData ta ts td | MappedCoalitionValid targetOwner target
           && target == coalitionFromCovered targetOwner (forward (coalitionCoveredElement sourceOwner source))} @-}
mapCanonicalCoalition :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
mapCanonicalCoalition sourceOwner targetOwner forward source =
  coalitionFromCovered targetOwner (forward (coalitionCoveredElement sourceOwner source))

-- | Retain the original covered mapper and its complete materialized operation.
-- Canonical mapping is derived from this one operation at the stored owners.
type role CoalitionActionData nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data CoalitionActionData sa ss sd so sf ta ts td to tf = CoalitionActionData
      { coalitionStoredSource :: Atlas sa ss sd so sf
      , coalitionStoredTarget :: Atlas ta ts td to tf
      , coalitionStoredMorphism :: AtlasMorphism sa ta ss ts sd td
      , coalitionStoredCoveredMap :: source:{CoveredPageElement sa ss sd | coveredPageElementValid coalitionStoredSource source}
          -> {target:CoveredPageElement ta ts td | coveredPageElementValid coalitionStoredTarget target
               && CoveredImageAgrees coalitionStoredSource coalitionStoredTarget coalitionStoredMorphism source target}
      } @-}
data CoalitionActionData sa ss sd so sf ta ts td to tf = CoalitionActionData
  { coalitionStoredSource :: Atlas sa ss sd so sf
  , coalitionStoredTarget :: Atlas ta ts td to tf
  , coalitionStoredMorphism :: AtlasMorphism sa ta ss ts sd td
  , coalitionStoredCoveredMap :: CoveredPageElement sa ss sd -> CoveredPageElement ta ts td
  }

type role CoalitionAction nominal nominal nominal nominal nominal nominal nominal nominal
data CoalitionAction sa ss sd so sf ta ts td where
  CoalitionAction :: CoalitionActionData sa ss sd so sf ta ts td to tf
    -> CoalitionAction sa ss sd so sf ta ts td

{-@ measure coalitionActionSource @-}
coalitionActionSource :: CoalitionAction sa ss sd so sf ta ts td -> Atlas sa ss sd so sf
coalitionActionSource (CoalitionAction action) = coalitionStoredSource action

{-@ measure coalitionActionMorphism @-}
coalitionActionMorphism :: CoalitionAction sa ss sd so sf ta ts td -> AtlasMorphism sa ta ss ts sd td
coalitionActionMorphism (CoalitionAction action) = coalitionStoredMorphism action

{-@ reflect coalitionActionTargetOwner @-}
coalitionActionTargetOwner :: CoalitionAction sa ss sd so sf ta ts td -> AtlasOwner
coalitionActionTargetOwner (CoalitionAction action) = atlasOwner (coalitionStoredTarget action)

{-@ reflect coalitionActionMap @-}
{-@ coalitionActionMap :: action:CoalitionAction sa ss sd so sf ta ts td
      -> ({source:CoalitionData sa ss sd | MappedCoalitionValid (coalitionActionSource action) source}
           -> CoalitionData ta ts td) @-}
coalitionActionMap :: CoalitionAction sa ss sd so sf ta ts td
  -> (CoalitionData sa ss sd -> CoalitionData ta ts td)
coalitionActionMap (CoalitionAction action) source =
  mapCanonicalCoalition (coalitionStoredSource action) (coalitionStoredTarget action)
    (coalitionStoredCoveredMap action) source

{-@ opaque-reflect coalitionAction @-}
{-@ coalitionAction :: owner:Atlas sa ss sd so sf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner transversal}
      -> {action:CoalitionAction sa ss sd so sf ta ts td | coalitionActionSource action == owner
           && coalitionActionTargetOwner action == atlasTransversalCoveredTargetOwner owner transversal
           && coalitionActionMorphism action == materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom transversal)} @-}
coalitionAction :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionAction sa ss sd so sf ta ts td
coalitionAction sourceOwner transversal =
  withAtlasTransversalCoveredAction sourceOwner transversal
    (mappedCoalitionAction sourceOwner
      (materializeAtlasObjectHom (atlasWitness sourceOwner) (atlasTransversalHom transversal)))

{-@ mappedCoalitionAction :: sourceOwner:Atlas sa ss sd so sf -> morphism:AtlasMorphism sa ta ss ts sd td
      -> targetOwner:Atlas ta ts td to tf
      -> (source:{CoveredPageElement sa ss sd | coveredPageElementValid sourceOwner source}
           -> {target:CoveredPageElement ta ts td | coveredPageElementValid targetOwner target
                && CoveredImageAgrees sourceOwner targetOwner morphism source target})
      -> {action:CoalitionAction sa ss sd so sf ta ts td | coalitionActionSource action == sourceOwner
           && coalitionActionTargetOwner action == atlasOwner targetOwner
           && coalitionActionMorphism action == morphism} @-}
mappedCoalitionAction :: Atlas sa ss sd so sf -> AtlasMorphism sa ta ss ts sd td -> Atlas ta ts td to tf
  -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td)
  -> CoalitionAction sa ss sd so sf ta ts td
mappedCoalitionAction sourceOwner morphism targetOwner forward =
  CoalitionAction (CoalitionActionData sourceOwner targetOwner morphism forward)

{-@ withCoalitionAction :: action:CoalitionAction sa ss sd so sf ta ts td
      -> (forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == coalitionActionTargetOwner action}
            -> ({source:CoalitionData sa ss sd | MappedCoalitionValid (coalitionActionSource action) source}
                 -> {target:CoalitionData ta ts td | MappedCoalitionValid owner target
                      && target == coalitionActionMap action source})
            -> result)
      -> result @-}
withCoalitionAction :: CoalitionAction sa ss sd so sf ta ts td
  -> (forall o f. Atlas ta ts td o f
        -> (CoalitionData sa ss sd -> CoalitionData ta ts td) -> result)
  -> result
withCoalitionAction (CoalitionAction action) useAction =
  useAction (coalitionStoredTarget action)
    (mapCanonicalCoalition (coalitionStoredSource action) (coalitionStoredTarget action)
      (coalitionStoredCoveredMap action))

{-@ withCoalitionCoveredImage :: forall <p :: result -> Bool>.
      action:CoalitionAction sa ss sd so sf ta ts td
      -> source:{CoalitionData sa ss sd | MappedCoalitionValid (coalitionActionSource action) source}
      -> (forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == coalitionActionTargetOwner action}
           -> {image:CoveredPageElement ta ts td | coveredPageElementValid owner image
                && CoveredImageAgrees (coalitionActionSource action) owner (coalitionActionMorphism action)
                     (coalitionCoveredElement (coalitionActionSource action) source) image
                && coalitionFromCovered owner image == coalitionActionMap action source}
           -> result<p>)
      -> result<p> @-}
withCoalitionCoveredImage :: CoalitionAction sa ss sd so sf ta ts td -> CoalitionData sa ss sd
  -> (forall o f. Atlas ta ts td o f -> CoveredPageElement ta ts td -> result) -> result
withCoalitionCoveredImage packet@(CoalitionAction action) source useImage =
  let owner = coalitionStoredSource action
      target = coalitionStoredTarget action
      forward = coalitionStoredCoveredMap action
      image = forward (coalitionCoveredElement owner source)
  in mapCanonicalCoalition owner target forward source `seq`
     coalitionActionMap packet source `seq` useImage target image

-- | Expose the actual covered image and its complete canonical result together.
-- ALIGN: COALITION-FORWARD-COVERED-IMAGE.
{-@ withMappedCoalitionCoveredImage :: forall <p :: result -> Bool>.
      sourceOwner:Atlas sa ss sd so sf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned sourceOwner transversal}
      -> source:{CoalitionData sa ss sd | MappedCoalitionValid sourceOwner source}
      -> (forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == atlasTransversalCoveredTargetOwner sourceOwner transversal}
           -> {image:CoveredPageElement ta ts td | coveredPageElementValid owner image
                && CoveredImageAgrees sourceOwner owner
                     (materializeAtlasObjectHom (atlasWitness sourceOwner) (atlasTransversalHom transversal))
                     (coalitionCoveredElement sourceOwner source) image
                && coalitionFromCovered owner image == mapCoalitionElement sourceOwner transversal source}
           -> result<p>)
      -> result<p> @-}
withMappedCoalitionCoveredImage :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd
  -> (forall o f. Atlas ta ts td o f -> CoveredPageElement ta ts td -> result) -> result
withMappedCoalitionCoveredImage sourceOwner transversal source useImage =
  withCoalitionCoveredImage (coalitionAction sourceOwner transversal) source useImage

-- | Erase the target owner while retaining the exact stored function.
-- ALIGN: COALITION-FORWARD-CARRIER.
-- ALIGN: COALITION-FORWARD-INTERPRETATION.
{-@ reflect mapCoalitionElement @-}
{-@ mapCoalitionElement :: owner:Atlas sa ss sd so sf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned owner transversal}
      -> source:{CoalitionData sa ss sd | MappedCoalitionValid owner source}
      -> CoalitionData ta ts td @-}
mapCoalitionElement :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> CoalitionData ta ts td
mapCoalitionElement sourceOwner transversal source =
  coalitionActionMap (coalitionAction sourceOwner transversal) source

-- | Retain one target owner and the raw mapper's exact result for every source.
-- ALIGN: COALITION-FORWARD-OWNED-ACTION.
-- ALIGN: COALITION-FORWARD-ACTION-RETENTION.
{-@ withMappedCoalitionAction
      :: sourceOwner:Atlas sa ss sd so sf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned sourceOwner transversal}
      -> (forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == atlasTransversalCoveredTargetOwner sourceOwner transversal}
            -> ({source:CoalitionData sa ss sd | MappedCoalitionValid sourceOwner source}
                 -> {target:CoalitionData ta ts td | MappedCoalitionValid owner target
                      && target == mapCoalitionElement sourceOwner transversal source})
            -> result)
      -> result @-}
withMappedCoalitionAction
  :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall o f. Atlas ta ts td o f
        -> (CoalitionData sa ss sd -> CoalitionData ta ts td) -> result)
  -> result
withMappedCoalitionAction sourceOwner transversal useAction =
  withCoalitionAction (coalitionAction sourceOwner transversal) useAction

-- | Map and canonicalize using the Atlas retained by the transversal. The
-- callback receives a valid canonical coalition for that exact target owner.
-- ALIGN: COALITION-FORWARD-OWNED-ELIMINATION.
-- ALIGN: COALITION-FORWARD-IMAGE-RETENTION.
{-@ withMappedCoalitionElement
      :: sourceOwner:Atlas sa ss sd so sf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CoveredTransversalOwned sourceOwner transversal}
      -> source:{CoalitionData sa ss sd | MappedCoalitionValid sourceOwner source}
      -> (forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == atlasTransversalCoveredTargetOwner sourceOwner transversal}
            -> {element:CoalitionData ta ts td | MappedCoalitionValid owner element
                 && element == mapCoalitionElement sourceOwner transversal source}
            -> result)
      -> result @-}
withMappedCoalitionElement
  :: Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd
  -> (forall o f. Atlas ta ts td o f -> CoalitionData ta ts td -> result)
  -> result
withMappedCoalitionElement sourceOwner transversal source useElement =
  withMappedCoalitionAction sourceOwner transversal
    (\owner forward -> useElement owner (forward source))
