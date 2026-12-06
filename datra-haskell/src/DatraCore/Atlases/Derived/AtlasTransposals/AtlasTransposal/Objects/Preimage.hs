{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect atlasWitness @-}

-- | Retain the native object's complete inverse at explicit carrier indices.
module AtlasTransposal.Objects.Preimage
  ( atlasObjectPreimage, atlasObjectTransposalMapValid, atlasObjectTransposalLeftInverse ) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness)
import Atlas.Witness (AtlasObjectEquality (..), atlasWitnessData, atlasWitnessOwner)
import AtlasTransposal
  ( AtlasTransposal, atlasTransposalTargetWitness, atlasTransposalPreimage, atlasTransposalOwnedPreimage
  , atlasTransposalOwnedPath, atlasTransposalLeftInverse, mapAtlasTransposalObject )
import AtlasTransposal.Element (TransposalElementData, transposalElementValid)
import AtlasTransposal.Element.Index
  ( indexedElementWitnessAgrees, unindexTransposalElement, indexedTransposalElementsEqual
  , transposalElementIdentityAgrees, transposalPreimageIdentity )
import AtlasTransposal.Objects.Index
  ( indexAtlasObjectElement, mapAtlasObjectTransposal, atlasObjectTransposalMapValid )

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-PREIMAGE.
{-@ opaque-reflect atlasObjectPreimage @-}
{-@ atlasObjectPreimage :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> target:TransposalElementData ta ts td
      -> {result:Maybe ({source:TransposalElementData sa ss sd |
           transposalElementValid targetOwner target => transposalElementValid sourceOwner source}) |
           transposalPreimageIdentity result == transposalPreimageIdentity
             (atlasTransposalPreimage arrow (indexAtlasObjectElement targetOwner target))} @-}
atlasObjectPreimage :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> Atlas ta ts td to tf -> TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd)
atlasObjectPreimage sourceOwner arrow targetOwner target =
  let witness = atlasWitness sourceOwner
      targetWitness = atlasTransposalTargetWitness witness arrow
      rawTargetWitness = atlasWitnessData targetOwner
      indexedTarget = indexAtlasObjectElement targetOwner target
  in indexedElementWitnessAgrees AtlasObjectEquality rawTargetWitness targetWitness `seq`
     indexedElementWitnessAgrees AtlasObjectEquality rawTargetWitness (atlasWitness targetOwner) `seq`
     case atlasTransposalOwnedPreimage witness arrow indexedTarget of
       Nothing -> Nothing
       Just indexedSource ->
         let source = unindexTransposalElement AtlasObjectEquality indexedSource
             restored = indexAtlasObjectElement sourceOwner source
         in indexedTransposalElementsEqual AtlasObjectEquality indexedSource restored `seq` Just source

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-LEFT-INVERSE.
{-@ atlasObjectTransposalLeftInverse :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> source:{TransposalElementData sa ss sd | transposalElementValid sourceOwner source}
      -> {atlasObjectPreimage sourceOwner arrow targetOwner
           (mapAtlasObjectTransposal sourceOwner arrow source) == Just source} @-}
atlasObjectTransposalLeftInverse :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> Atlas ta ts td to tf -> TransposalElementData sa ss sd -> ()
atlasObjectTransposalLeftInverse sourceOwner arrow targetOwner source =
  let witness = atlasWitness sourceOwner
      indexedSource = indexAtlasObjectElement sourceOwner source
      indexedTarget = mapAtlasTransposalObject arrow indexedSource
      target = mapAtlasObjectTransposal sourceOwner arrow source
      restored = indexAtlasObjectElement targetOwner target
  in atlasTransposalOwnedPath witness arrow indexedSource `seq`
     indexedTransposalElementsEqual AtlasObjectEquality indexedTarget restored `seq`
     atlasTransposalLeftInverse arrow indexedSource `seq`
     case atlasObjectPreimage sourceOwner arrow targetOwner target of
       Nothing -> ()
       Just candidate -> transposalElementIdentityAgrees candidate source
