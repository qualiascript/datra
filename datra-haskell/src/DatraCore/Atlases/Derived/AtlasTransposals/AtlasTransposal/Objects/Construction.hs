{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ opaque-reflect atlasWitness @-}

-- | Build the existing native transposal from checked explicit-carrier callbacks.
module AtlasTransposal.Objects.Construction
  ( indexAtlasObjectPreimage, indexedHomLeftInverse, atlasObjectTransposal
  , mapAtlasObjectHom, unindexAtlasObjectElement, atlasObjectHomIdentity ) where

import Atlas (Atlas, AtlasHom, AtlasObject, AtlasWitness, atlasOwner, atlasWitness, materializeAtlasHom)
import Atlas.Witness (AtlasObjectEquality (..), atlasWitnessData)
import Atlas.Materialization
  ( sourceAtlasWitness, targetAtlasWitness, symbolicHomSourceMatches, homTargetOwner )
import AtlasTransposal
  ( AtlasTransposal, atlasTransposal, atlasTransposalHom, atlasTransposalPreimage
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner, atlasTransposalSourceValid
  , atlasTransposalPathValid, mapAtlasTransposalObject )
import AtlasTransposal.Element
  ( AtlasTransposalElement, TransposalElementData, transposalElementValid, transposalWitnessElementValid )
import AtlasTransposal.Element.Index
  ( transposalElementIdentity, transposalElementIdentityAgrees, transposalPreimageIdentity
  , indexedTransposalElementsEqual, indexedElementWitnessAgrees )
import AtlasTransposal.Objects (mapAtlasHomObject)
import AtlasTransposal.Objects.Index
  ( indexAtlasObjectElement, unindexAtlasObjectElement, mapAtlasObjectHom, atlasObjectHomIdentity )

{-@ type ObjectPreimage sa ss sd ta ts td S T =
      target:TransposalElementData ta ts td
      -> Maybe ({source:TransposalElementData sa ss sd |
           transposalElementValid T target => transposalElementValid S source}) @-}

{-@ type ObjectLeftInverse sa ss sd ta ts td S H B =
      source:{TransposalElementData sa ss sd | transposalElementValid S source}
      -> {B (mapAtlasObjectHom (atlasWitness S) H source) == Just source} @-}

-- Keep the empty branch at its owning index without a raw-carrier coercion.
{-@ emptyPreimage :: AtlasWitness object
      -> {result:Maybe ({source:AtlasTransposalElement object | False}) | result == Nothing} @-}
emptyPreimage :: AtlasWitness object -> Maybe (AtlasTransposalElement object)
emptyPreimage _ = Nothing

{-@ singletonPreimage :: AtlasWitness object -> source:AtlasTransposalElement object
      -> {result:Maybe ({candidate:AtlasTransposalElement object | candidate == source}) |
           result == Just source} @-}
singletonPreimage :: AtlasWitness object -> AtlasTransposalElement object -> Maybe (AtlasTransposalElement object)
singletonPreimage _ source = Just source

-- | Change only genuine indices, retaining every raw lookup result.
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-PREIMAGE-CALLBACK.
{-@ opaque-reflect indexAtlasObjectPreimage @-}
{-@ indexAtlasObjectPreimage :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> backward:ObjectPreimage sa ss sd ta ts td sourceOwner targetOwner
      -> target:AtlasTransposalElement (AtlasObject ta ts td)
      -> {result:Maybe ({source:AtlasTransposalElement (AtlasObject sa ss sd) |
           transposalWitnessElementValid (atlasWitness targetOwner) target =>
             transposalWitnessElementValid (atlasWitness sourceOwner) source}) |
           transposalPreimageIdentity result == transposalPreimageIdentity
             (backward (unindexAtlasObjectElement targetOwner target))} @-}
indexAtlasObjectPreimage :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> AtlasTransposalElement (AtlasObject ta ts td) -> Maybe (AtlasTransposalElement (AtlasObject sa ss sd))
indexAtlasObjectPreimage sourceOwner targetOwner backward target =
  case backward (unindexAtlasObjectElement targetOwner target) of
    Nothing -> emptyPreimage (atlasWitness sourceOwner)
    Just source -> singletonPreimage (atlasWitness sourceOwner) (indexAtlasObjectElement sourceOwner source)

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-LEFT-INVERSE-CALLBACK.
{-@ indexedHomLeftInverse :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> hom:{AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           HomCompatible (atlasWitness sourceOwner) hom}
      -> backward:ObjectPreimage sa ss sd ta ts td sourceOwner targetOwner
      -> leftInverse:ObjectLeftInverse sa ss sd ta ts td sourceOwner hom backward
      -> source:{AtlasTransposalElement (AtlasObject sa ss sd) |
           transposalWitnessElementValid (atlasWitness sourceOwner) source}
      -> {indexAtlasObjectPreimage sourceOwner targetOwner backward
            (mapAtlasHomObject (atlasWitness sourceOwner) hom source) == Just source} @-}
indexedHomLeftInverse :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (TransposalElementData sa ss sd -> ())
  -> AtlasTransposalElement (AtlasObject sa ss sd) -> ()
indexedHomLeftInverse sourceOwner targetOwner hom backward leftInverse source =
  let raw = unindexAtlasObjectElement sourceOwner source
      target = mapAtlasHomObject (atlasWitness sourceOwner) hom source
      rawTarget = unindexAtlasObjectElement targetOwner target
  in atlasObjectHomIdentity sourceOwner hom raw source `seq`
     transposalElementIdentityAgrees (mapAtlasObjectHom (atlasWitness sourceOwner) hom raw) rawTarget `seq`
     leftInverse raw `seq`
     case indexAtlasObjectPreimage sourceOwner targetOwner backward target of
       Nothing -> ()
       Just recovered -> indexedTransposalElementsEqual AtlasObjectEquality source recovered

-- | The constructed arrow retains the supplied Hom and indexed raw inverse.
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-CONSTRUCTION.
{-@ opaque-reflect atlasObjectTransposal @-}
{-@ atlasObjectTransposal :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> hom:{AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           SymbolicHomOwned (atlasWitness sourceOwner) hom
           && homTargetOwner (atlasWitness sourceOwner) hom == atlasOwner targetOwner}
      -> backward:ObjectPreimage sa ss sd ta ts td sourceOwner targetOwner
      -> leftInverse:ObjectLeftInverse sa ss sd ta ts td sourceOwner hom backward
      -> {result:AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) result
           && atlasTransposalHom result == hom
           && atlasTransposalSourceOwner result == Just (atlasOwner sourceOwner)
           && atlasTransposalTargetOwner result == Just (atlasOwner targetOwner)
           && atlasTransposalSourceValid result == transposalWitnessElementValid (atlasWitness sourceOwner)
           && atlasTransposalPathValid result == transposalWitnessElementValid (atlasWitness sourceOwner)
           && mapAtlasTransposalObject result == mapAtlasHomObject (atlasWitness sourceOwner) hom
           && atlasTransposalPreimage result == indexAtlasObjectPreimage sourceOwner targetOwner backward} @-}
atlasObjectTransposal :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (TransposalElementData sa ss sd -> ())
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
atlasObjectTransposal sourceOwner targetOwner hom backward leftInverse =
  let witness = atlasWitness sourceOwner
      rawSourceWitness = atlasWitnessData sourceOwner
      rawTargetWitness = atlasWitnessData targetOwner
  in materializeAtlasHom witness hom `seq`
     symbolicHomSourceMatches witness hom `seq`
     indexedElementWitnessAgrees AtlasObjectEquality rawSourceWitness (sourceAtlasWitness witness hom) `seq`
     indexedElementWitnessAgrees AtlasObjectEquality rawSourceWitness witness `seq`
     indexedElementWitnessAgrees AtlasObjectEquality rawTargetWitness (targetAtlasWitness witness hom) `seq`
     indexedElementWitnessAgrees AtlasObjectEquality rawTargetWitness (atlasWitness targetOwner) `seq`
     atlasTransposal witness hom (indexAtlasObjectPreimage sourceOwner targetOwner backward)
       (indexedHomLeftInverse sourceOwner targetOwner hom backward leftInverse)
