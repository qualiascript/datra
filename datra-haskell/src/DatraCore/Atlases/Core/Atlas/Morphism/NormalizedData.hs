{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Normalizing a retained action preserves its entire dependent data image.
module Atlas.Morphism.NormalizedData (normalizedMorphismDataAgrees) where

import Atlas (normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasCoherenceIdempotent)
import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, mapAtlasMorphismActionObject
  , normalizeAtlasMorphismAction, normalizeAtlasMorphismActionRetains )
import Atlas.Morphism.ActionData (mapAtlasMorphismActionData)
import PageElements.Structure (PageElement)

-- ALIGN: ATLAS-NORMALIZED-DATA-IMAGE.
{-@ normalizedMorphismDataAgrees :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {mapAtlasMorphismActionData (normalizeAtlasMorphismAction action) source
           == mapAtlasMorphismActionData action source} @-}
normalizedMorphismDataAgrees :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> ()
normalizedMorphismDataAgrees action source =
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      normalizedSource = normalizeAtlasElement sourceOwner source
      target = mapAtlasMorphismActionObject action normalizedSource
      normalized = normalizeAtlasMorphismAction action
  in normalizeAtlasElementTraceValid sourceOwner source `seq`
     atlasCoherenceIdempotent sourceOwner source `seq`
     atlasCoherenceIdempotent targetOwner target `seq`
     normalizeAtlasMorphismActionRetains action source `seq`
     normalizeAtlasMorphismActionRetains action normalizedSource `seq`
     normalizeAtlasMorphismActionRetains normalized source `seq`
     mapAtlasMorphismActionData action source `seq`
     mapAtlasMorphismActionData normalized source `seq` ()
