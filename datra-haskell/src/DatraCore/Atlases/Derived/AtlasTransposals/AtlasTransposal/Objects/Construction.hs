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
import Atlas.Witness (AtlasObjectEquality (..), atlasWitnessData, atlasWitnessOwner)
import Atlas.Materialization
  ( sourceAtlasWitness, targetAtlasWitness, symbolicHomSourceMatches, homTargetOwner )
import AtlasTransposal
  ( AtlasTransposal, atlasTransposal, atlasTransposalHom, atlasTransposalPreimage
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner, atlasTransposalSourceValid
  , atlasTransposalPathValid, mapAtlasTransposalObject )
import AtlasTransposal.Element.Ownership
  (OwnedTransposalElement, OwnedAtlasTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalPreimageRaw, ownedTransposalElementValidAt)
import AtlasTransposal.Element
  ( AtlasTransposalElement, TransposalElementData, transposalElementValid, transposalWitnessElementValid )
import AtlasTransposal.Element.Index
  ( indexedOwnedTransposalRaw, indexOwnedTransposalElement, unindexOwnedTransposalElement, transposalElementIdentity, transposalElementIdentityAgrees, transposalPreimageIdentity
  , indexedTransposalElementsEqual, indexedElementWitnessAgrees )
import AtlasTransposal.Objects (mapAtlasHomObject)
import AtlasTransposal.Objects.Index
  ( indexAtlasObjectElement, unindexAtlasObjectElement, mapAtlasObjectHom, atlasObjectHomIdentity )

{-@ qualif OwningCandidate(v:OwnedTransposalElement a s d, owner:Atlas aa ss dd oo ff) {
      ownedTransposalElementOwner v == atlasOwner owner } @-}

{-@ type ObjectPreimage sa ss sd ta ts td S T =
      target:TransposalElementData ta ts td
      -> Maybe ({source:TransposalElementData sa ss sd |
           transposalElementValid T target => transposalElementValid S source}) @-}

{-@ type ObjectLeftInverse sa ss sd ta ts td S H B =
      source:{OwnedTransposalElement sa ss sd | ownedTransposalElementOwner source == atlasOwner S}
      -> {B (mapAtlasObjectHom (atlasWitness S) H (ownedTransposalElementRaw source)) == Just (ownedTransposalElementRaw source)} @-}

{-@ type ObjectOwnedMap sa ss sd ta ts td S T H =
      source:{OwnedTransposalElement sa ss sd | ownedTransposalElementOwner source == atlasOwner S}
      -> {target:OwnedTransposalElement ta ts td |
           ownedTransposalElementOwner target == atlasOwner T
           && ownedTransposalElementRaw target == mapAtlasObjectHom (atlasWitness S) H (ownedTransposalElementRaw source)} @-}

{-@ type ObjectOwnedPreimage sa ss sd ta ts td S T B =
      target:{OwnedTransposalElement ta ts td | ownedTransposalElementOwner target == atlasOwner T}
      -> {result:Maybe ({source:OwnedTransposalElement sa ss sd | ownedTransposalElementOwner source == atlasOwner S}) |
           ownedTransposalPreimageRaw result == B (ownedTransposalElementRaw target)} @-}

{-@ indexAtlasObjectOwnedMap :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> hom:{AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) | HomCompatible (atlasWitness sourceOwner) hom}
      -> forward:ObjectOwnedMap sa ss sd ta ts td sourceOwner targetOwner hom
      -> source:{OwnedAtlasTransposalElement (AtlasObject sa ss sd) | ownedTransposalElementOwner source == atlasOwner sourceOwner}
      -> {target:OwnedAtlasTransposalElement (AtlasObject ta ts td) |
           ownedTransposalElementOwner target == atlasOwner targetOwner
           && ownedTransposalElementRaw target == mapAtlasHomObject (atlasWitness sourceOwner) hom (ownedTransposalElementRaw source)} @-}
indexAtlasObjectOwnedMap :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td)
  -> OwnedAtlasTransposalElement (AtlasObject sa ss sd) -> OwnedAtlasTransposalElement (AtlasObject ta ts td)
indexAtlasObjectOwnedMap sourceOwner _ hom forward source =
  let original = unindexOwnedTransposalElement AtlasObjectEquality source
      target = forward original
      indexed = indexOwnedTransposalElement AtlasObjectEquality target
  in ownedTransposalElementValidAt sourceOwner original `seq`
     atlasObjectHomIdentity sourceOwner hom (ownedTransposalElementRaw original) (indexedOwnedTransposalRaw AtlasObjectEquality source) `seq`
     indexedTransposalElementsEqual AtlasObjectEquality (indexedOwnedTransposalRaw AtlasObjectEquality indexed)
       (mapAtlasHomObject (atlasWitness sourceOwner) hom (indexedOwnedTransposalRaw AtlasObjectEquality source)) `seq` indexed

{-@ indexAtlasObjectOwnedPreimage :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> backward:ObjectPreimage sa ss sd ta ts td sourceOwner targetOwner
      -> ownedBackward:ObjectOwnedPreimage sa ss sd ta ts td sourceOwner targetOwner backward
      -> target:{OwnedAtlasTransposalElement (AtlasObject ta ts td) | ownedTransposalElementOwner target == atlasOwner targetOwner}
      -> {result:Maybe ({source:OwnedAtlasTransposalElement (AtlasObject sa ss sd) | ownedTransposalElementOwner source == atlasOwner sourceOwner}) |
           ownedTransposalPreimageRaw result == indexAtlasObjectPreimage sourceOwner targetOwner backward (ownedTransposalElementRaw target)} @-}
indexAtlasObjectOwnedPreimage :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd))
  -> OwnedAtlasTransposalElement (AtlasObject ta ts td) -> Maybe (OwnedAtlasTransposalElement (AtlasObject sa ss sd))
indexAtlasObjectOwnedPreimage sourceOwner targetOwner backward ownedBackward target =
  let original = unindexOwnedTransposalElement AtlasObjectEquality target
      rawTarget = unindexAtlasObjectElement targetOwner (indexedOwnedTransposalRaw AtlasObjectEquality target)
      witness = atlasWitness sourceOwner
  in case transposalElementIdentityAgrees (ownedTransposalElementRaw original) rawTarget of
    () ->
      let result = indexOwnedPreimage AtlasObjectEquality witness (ownedBackward original)
          rawResult = indexAtlasObjectPreimage sourceOwner targetOwner backward (indexedOwnedTransposalRaw AtlasObjectEquality target)
      in case indexedPreimagesEqual AtlasObjectEquality (indexedOwnedPreimageRaw witness result) rawResult of
        () -> case result of
          Nothing -> emptyOwnedPreimage witness
          Just candidate -> singletonOwnedPreimage witness candidate

-- Eliminate genuine equality before changing the optional result's carrier.
{-@ indexOwnedPreimage :: equality:AtlasObjectEquality object a s d -> witness:AtlasWitness object
      -> result:Maybe ({source:OwnedTransposalElement a s d | ownedTransposalElementOwner source == atlasWitnessOwner witness})
      -> {indexed:Maybe ({source:OwnedAtlasTransposalElement object | ownedTransposalElementOwner source == atlasWitnessOwner witness}) |
           transposalPreimageIdentity (ownedTransposalPreimageRaw indexed)
             == transposalPreimageIdentity (ownedTransposalPreimageRaw result)} @-}
indexOwnedPreimage :: AtlasObjectEquality object a s d -> AtlasWitness object
  -> Maybe (OwnedTransposalElement a s d) -> Maybe (OwnedAtlasTransposalElement object)
indexOwnedPreimage _ witness Nothing = emptyOwnedPreimage witness
indexOwnedPreimage equality witness (Just source) =
  let indexed = indexOwnedTransposalElement equality source
  in indexedOwnedTransposalRaw equality indexed `seq` singletonOwnedPreimage witness indexed

{-@ opaque-reflect indexedOwnedPreimageRaw @-}
{-@ indexedOwnedPreimageRaw :: AtlasWitness object
      -> result:Maybe (OwnedAtlasTransposalElement object)
      -> {raw:Maybe (AtlasTransposalElement object) | raw == ownedTransposalPreimageRaw result} @-}
indexedOwnedPreimageRaw :: AtlasWitness object -> Maybe (OwnedAtlasTransposalElement object)
  -> Maybe (AtlasTransposalElement object)
indexedOwnedPreimageRaw _ result = ownedTransposalPreimageRaw result

{-@ indexedPreimagesEqual :: AtlasObjectEquality object a s d
      -> first:Maybe (AtlasTransposalElement object)
      -> second:{Maybe (AtlasTransposalElement object) |
           transposalPreimageIdentity second == transposalPreimageIdentity first}
      -> {first == second} @-}
indexedPreimagesEqual :: AtlasObjectEquality object a s d
  -> Maybe (AtlasTransposalElement object) -> Maybe (AtlasTransposalElement object) -> ()
indexedPreimagesEqual equality first second = case first of
  Nothing -> case second of Nothing -> (); Just _ -> ()
  Just source -> case second of
    Nothing -> ()
    Just target -> indexedTransposalElementsEqual equality source target

-- Preserve the indexed owning carrier in both optional-result constructors.
{-@ emptyOwnedPreimage :: witness:AtlasWitness object
      -> {result:Maybe ({source:OwnedAtlasTransposalElement object | ownedTransposalElementOwner source == atlasWitnessOwner witness}) | result == Nothing} @-}
emptyOwnedPreimage :: AtlasWitness object -> Maybe (OwnedAtlasTransposalElement object)
emptyOwnedPreimage _ = Nothing

{-@ singletonOwnedPreimage :: witness:AtlasWitness object
      -> source:{OwnedAtlasTransposalElement object | ownedTransposalElementOwner source == atlasWitnessOwner witness}
      -> {result:Maybe ({candidate:OwnedAtlasTransposalElement object | candidate == source && ownedTransposalElementOwner candidate == atlasWitnessOwner witness}) |
           result == Just source} @-}
singletonOwnedPreimage :: AtlasWitness object -> OwnedAtlasTransposalElement object
  -> Maybe (OwnedAtlasTransposalElement object)
singletonOwnedPreimage _ source = Just source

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
      -> source:{OwnedAtlasTransposalElement (AtlasObject sa ss sd) |
           ownedTransposalElementOwner source == atlasOwner sourceOwner}
      -> {indexAtlasObjectPreimage sourceOwner targetOwner backward
            (mapAtlasHomObject (atlasWitness sourceOwner) hom (ownedTransposalElementRaw source)) == Just (ownedTransposalElementRaw source)} @-}
indexedHomLeftInverse :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (OwnedTransposalElement sa ss sd -> ())
  -> OwnedAtlasTransposalElement (AtlasObject sa ss sd) -> ()
indexedHomLeftInverse sourceOwner targetOwner hom backward leftInverse owning =
  let original = unindexOwnedTransposalElement AtlasObjectEquality owning
      source = indexedOwnedTransposalRaw AtlasObjectEquality owning
      raw = ownedTransposalElementRaw original
      target = mapAtlasHomObject (atlasWitness sourceOwner) hom source
      rawTarget = unindexAtlasObjectElement targetOwner target
  in ownedTransposalElementValidAt sourceOwner original `seq`
     atlasObjectHomIdentity sourceOwner hom raw source `seq`
     transposalElementIdentityAgrees (mapAtlasObjectHom (atlasWitness sourceOwner) hom raw) rawTarget `seq`
     leftInverse original `seq`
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
      -> ownedForward:ObjectOwnedMap sa ss sd ta ts td sourceOwner targetOwner hom
      -> ownedBackward:ObjectOwnedPreimage sa ss sd ta ts td sourceOwner targetOwner backward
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
  -> (OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td)
  -> (OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd))
  -> (OwnedTransposalElement sa ss sd -> ())
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
atlasObjectTransposal sourceOwner targetOwner hom backward ownedForward ownedBackward leftInverse =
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
       (indexAtlasObjectOwnedMap sourceOwner targetOwner hom ownedForward)
       (indexAtlasObjectOwnedPreimage sourceOwner targetOwner backward ownedBackward)
       (indexedHomLeftInverse sourceOwner targetOwner hom backward leftInverse)
