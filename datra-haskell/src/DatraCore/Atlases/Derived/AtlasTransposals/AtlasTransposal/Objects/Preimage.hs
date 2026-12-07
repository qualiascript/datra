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
  ( atlasObjectOwnedPreimage, atlasObjectPreimage, atlasObjectTransposalMapValid, atlasObjectTransposalLeftInverse ) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness)
import Atlas.Witness (AtlasObjectEquality (..), atlasWitnessData, atlasWitnessOwner)
import AtlasTransposal
  ( AtlasTransposal, atlasTransposalTargetWitness, atlasTransposalPreimage, atlasTransposalOwnedPreimage
  , ownedAtlasTransposalPreimage, atlasTransposalOwnedPath, atlasTransposalLeftInverse, mapAtlasTransposalObject )
import AtlasTransposal.Syntax.Internal (atlasTransposalOwnersEmpty)
import AtlasTransposal.Element.Ownership
  (OwnedTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalElementValidAt, ownedTransposalPreimageRaw)
import AtlasTransposal.Element (TransposalElementData, transposalElementValid)
import AtlasTransposal.Element.Index
  ( indexedOwnedTransposalRaw, indexOwnedTransposalElement, unindexOwnedTransposalElement, indexedElementWitnessAgrees, unindexTransposalElement, indexedTransposalElementsEqual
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
      -> source:{OwnedTransposalElement sa ss sd | ownedTransposalElementOwner source == atlasOwner sourceOwner}
      -> {atlasObjectPreimage sourceOwner arrow targetOwner
           (mapAtlasObjectTransposal sourceOwner arrow (ownedTransposalElementRaw source)) == Just (ownedTransposalElementRaw source)} @-}
atlasObjectTransposalLeftInverse :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> Atlas ta ts td to tf -> OwnedTransposalElement sa ss sd -> ()
atlasObjectTransposalLeftInverse sourceOwner arrow targetOwner owning =
  ownedTransposalElementValidAt sourceOwner owning `seq`
  atlasWitness sourceOwner `seq`
  let source = ownedTransposalElementRaw owning
      indexedOwning = indexOwnedTransposalElement AtlasObjectEquality owning
      witness = atlasWitness sourceOwner
      indexedSource = indexAtlasObjectElement sourceOwner source
      indexedTarget = mapAtlasTransposalObject arrow indexedSource
      target = mapAtlasObjectTransposal sourceOwner arrow source
      restored = indexAtlasObjectElement targetOwner target
  in ownedTransposalElementValidAt sourceOwner owning `seq`
     indexedTransposalElementsEqual AtlasObjectEquality (indexedOwnedTransposalRaw AtlasObjectEquality indexedOwning) indexedSource `seq`
     atlasTransposalOwnedPath witness arrow indexedSource `seq`
     indexedTransposalElementsEqual AtlasObjectEquality indexedTarget restored `seq`
     atlasTransposalLeftInverse arrow indexedOwning `seq`
     case atlasObjectPreimage sourceOwner arrow targetOwner target of
       Nothing -> ()
       Just candidate -> transposalElementIdentityAgrees candidate source

-- | Preserve the whole native lookup while transporting owning candidates.
{-@ atlasObjectOwnedPreimage :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> target:{OwnedTransposalElement ta ts td | ownedTransposalElementOwner target == atlasOwner targetOwner}
      -> {result:Maybe ({source:OwnedTransposalElement sa ss sd | ownedTransposalElementOwner source == atlasOwner sourceOwner}) |
           ownedTransposalPreimageRaw result == atlasObjectPreimage sourceOwner arrow targetOwner (ownedTransposalElementRaw target)} @-}
atlasObjectOwnedPreimage :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> Atlas ta ts td to tf
  -> OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd)
atlasObjectOwnedPreimage sourceOwner arrow targetOwner target =
  atlasWitness sourceOwner `seq`
  atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow `seq`
  let indexed = indexOwnedTransposalElement AtlasObjectEquality target
      indexedRaw = indexAtlasObjectElement targetOwner (ownedTransposalElementRaw target)
      rawResult = atlasObjectPreimage sourceOwner arrow targetOwner (ownedTransposalElementRaw target)
  in atlasTransposalOwnersEmpty arrow `seq`
     atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow `seq`
     indexedTransposalElementsEqual AtlasObjectEquality (indexedOwnedTransposalRaw AtlasObjectEquality indexed) indexedRaw `seq`
     case ownedAtlasTransposalPreimage arrow indexed of
       Nothing -> case rawResult of
         Nothing -> Nothing
         Just _ -> Nothing
       Just candidate ->
         let source = unindexOwnedTransposalElement AtlasObjectEquality candidate
         in case rawResult of
           Nothing -> Just source
           Just original -> transposalElementIdentityAgrees (ownedTransposalElementRaw source) original `seq` Just source
