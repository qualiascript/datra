{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect atlasWitness @-}

-- | Observe existing native object actions at explicit carrier indices.
module AtlasTransposal.Objects.Index
  ( indexAtlasObjectElement, unindexAtlasObjectElement
  , mapAtlasObjectHom, atlasObjectHomIdentity, mapAtlasObjectTransposal
  , atlasObjectTransposalMapValid, mapOwnedAtlasObjectTransposal ) where

import Atlas (Atlas, AtlasHom, AtlasMorphism, AtlasObject, AtlasWitness, atlasWitness, mapAtlasMorphismObject, materializeAtlasHom)
import Atlas.Materialization.Index
  ( materializeAtlasObjectHom, transportMaterializedMorphism
  , materializedMorphismIdentity, materializedMorphismIdentityAgrees )
import Atlas.Witness (AtlasObjectEquality (..), atlasOwner, atlasWitnessData, atlasWitnessOwner)
import AtlasTransposal
  ( AtlasTransposal, atlasTransposalHom, atlasTransposalHomOwned
  , atlasTransposalHomObjects, mapAtlasTransposalObject, mapOwnedAtlasTransposalObject
  , atlasTransposalOwnedPath, atlasTransposalMapValid, atlasTransposalTargetWitness )
import AtlasTransposal.Element.Ownership
  (OwnedTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalElementValidAt)
import AtlasTransposal.Element
  ( AtlasTransposalElement, TransposalElementData, transposalElementSource, transposalElementValid
  , transposalWitnessElementValid, transposalElementsEqual
  , transposalWitnessOwnerAgrees )
import AtlasTransposal.Element.Index
  ( indexedOwnedTransposalRaw, indexOwnedTransposalElement, unindexOwnedTransposalElement, indexedElementWitnessAgrees, indexTransposalElement, unindexTransposalElement
  , transposalElementIdentity, transposalElementIdentityAgrees, indexedTransposalElementsEqual )
import AtlasTransposal.Objects (mapAtlasHomObject)

{-@ reflect indexAtlasObjectElement @-}
{-@ indexAtlasObjectElement :: owner:Atlas a s d o f -> source:TransposalElementData a s d
      -> {indexed:AtlasTransposalElement (AtlasObject a s d) |
           transposalElementIdentity indexed == transposalElementIdentity source
           && (transposalWitnessElementValid (atlasWitness owner) indexed
                <=> transposalElementValid owner source)} @-}
indexAtlasObjectElement :: Atlas a s d o f -> TransposalElementData a s d
  -> AtlasTransposalElement (AtlasObject a s d)
indexAtlasObjectElement owner source =
  let rawWitness = atlasWitnessData owner
  in transposalWitnessOwnerAgrees rawWitness owner source `seq`
     indexedElementWitnessAgrees AtlasObjectEquality rawWitness (atlasWitness owner) `seq`
     indexTransposalElement AtlasObjectEquality rawWitness source

-- ALIGN: ATLAS-TRANSPOSAL-UNINDEXED-OWNING-ELEMENT.
{-@ reflect unindexAtlasObjectElement @-}
{-@ unindexAtlasObjectElement :: owner:Atlas a s d o f
      -> indexed:AtlasTransposalElement (AtlasObject a s d)
      -> {raw:TransposalElementData a s d |
           transposalElementIdentity raw == transposalElementIdentity indexed
           && (transposalElementValid owner raw
                <=> transposalWitnessElementValid (atlasWitness owner) indexed)} @-}
unindexAtlasObjectElement :: Atlas a s d o f -> AtlasTransposalElement (AtlasObject a s d)
  -> TransposalElementData a s d
unindexAtlasObjectElement owner indexed =
  let raw = unindexTransposalElement AtlasObjectEquality indexed
      restored = indexAtlasObjectElement owner raw
  in indexedTransposalElementsEqual AtlasObjectEquality indexed restored `seq` raw

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-HOM-OBJECT.
{-@ reflect mapAtlasObjectHom @-}
{-@ mapAtlasObjectHom :: witness:AtlasWitness (AtlasObject sa ss sd)
      -> hom:{AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) | HomCompatible witness hom}
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           transposalElementSource target == mapAtlasMorphismObject
             (materializeAtlasObjectHom witness hom) (transposalElementSource source)} @-}
mapAtlasObjectHom :: AtlasWitness (AtlasObject sa ss sd)
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
mapAtlasObjectHom witness hom source = mapAtlasHomObject witness hom source

-- | Transport an evaluated Hom action using its complete materialization and input.
{-@ unindexHomObject :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom}
      -> morphism:{AtlasMorphism sa ta ss ts sd td |
           materializedMorphismIdentity morphism == materializedMorphismIdentity (materializeAtlasHom witness hom)}
      -> raw:TransposalElementData sa ss sd
      -> indexed:{AtlasTransposalElement source |
           transposalElementIdentity indexed == transposalElementIdentity raw}
      -> {result:TransposalElementData ta ts td |
           transposalElementSource result == mapAtlasMorphismObject morphism (transposalElementSource raw)
           && transposalElementIdentity result == transposalElementIdentity (mapAtlasHomObject witness hom indexed)} @-}
unindexHomObject :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasWitness source -> AtlasHom source target -> AtlasMorphism sa ta ss ts sd td
  -> TransposalElementData sa ss sd -> AtlasTransposalElement source -> TransposalElementData ta ts td
unindexHomObject sourceEquality targetEquality witness hom morphism raw indexed =
  materializedMorphismIdentityAgrees morphism
    (transportMaterializedMorphism sourceEquality targetEquality (materializeAtlasHom witness hom)) `seq`
  transposalElementIdentityAgrees raw (unindexTransposalElement sourceEquality indexed) `seq`
  unindexTransposalElement targetEquality (mapAtlasHomObject witness hom indexed)

-- | The raw and indexed observations retain the same complete Hom result.
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-HOM-IDENTITY.
{-@ atlasObjectHomIdentity :: owner:Atlas sa ss sd so sf
      -> hom:{AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           HomCompatible (atlasWitness owner) hom}
      -> raw:TransposalElementData sa ss sd
      -> indexed:{AtlasTransposalElement (AtlasObject sa ss sd) |
           transposalElementIdentity indexed == transposalElementIdentity raw}
      -> {transposalElementIdentity (mapAtlasObjectHom (atlasWitness owner) hom raw)
           == transposalElementIdentity (mapAtlasHomObject (atlasWitness owner) hom indexed)} @-}
atlasObjectHomIdentity :: Atlas sa ss sd so sf
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> TransposalElementData sa ss sd -> AtlasTransposalElement (AtlasObject sa ss sd) -> ()
atlasObjectHomIdentity owner hom raw indexed =
  let witness = atlasWitness owner
      result = unindexHomObject AtlasObjectEquality AtlasObjectEquality witness hom
        (materializeAtlasObjectHom witness hom) raw indexed
  in transposalElementsEqual (mapAtlasObjectHom witness hom raw) result

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-NATIVE-OBJECT.
{-@ opaque-reflect mapAtlasObjectTransposal @-}
{-@ mapAtlasObjectTransposal :: owner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness owner) arrow}
      -> source:{TransposalElementData sa ss sd | transposalElementValid owner source}
      -> {target:TransposalElementData ta ts td |
           transposalElementSource target == mapAtlasMorphismObject
             (materializeAtlasObjectHom (atlasWitness owner) (atlasTransposalHom arrow))
             (transposalElementSource source)
           && transposalElementIdentity target == transposalElementIdentity
                (mapAtlasTransposalObject arrow (indexAtlasObjectElement owner source))} @-}
mapAtlasObjectTransposal :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
mapAtlasObjectTransposal owner arrow source =
  let witness = atlasWitness owner
      indexed = indexAtlasObjectElement owner source
  in atlasTransposalHomOwned witness arrow `seq`
     materializeAtlasHom witness (atlasTransposalHom arrow) `seq`
     atlasTransposalHomObjects witness arrow indexed `seq`
     unindexHomObject AtlasObjectEquality AtlasObjectEquality witness (atlasTransposalHom arrow)
       (materializeAtlasObjectHom witness (atlasTransposalHom arrow)) source indexed

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-NATIVE-VALID.
{-@ atlasObjectTransposalMapValid :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> source:{TransposalElementData sa ss sd | transposalElementValid sourceOwner source}
      -> {transposalElementValid targetOwner (mapAtlasObjectTransposal sourceOwner arrow source)} @-}
atlasObjectTransposalMapValid :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> Atlas ta ts td to tf -> TransposalElementData sa ss sd -> ()
atlasObjectTransposalMapValid sourceOwner arrow targetOwner source =
  let witness = atlasWitness sourceOwner
      indexedSource = indexAtlasObjectElement sourceOwner source
      indexedTarget = mapAtlasTransposalObject arrow indexedSource
      target = mapAtlasObjectTransposal sourceOwner arrow source
      restored = indexAtlasObjectElement targetOwner target
      rawTargetWitness = atlasWitnessData targetOwner
  in atlasTransposalOwnedPath witness arrow indexedSource `seq`
     atlasTransposalMapValid witness arrow indexedSource `seq`
     indexedElementWitnessAgrees AtlasObjectEquality rawTargetWitness
       (atlasTransposalTargetWitness witness arrow) `seq`
     indexedElementWitnessAgrees AtlasObjectEquality rawTargetWitness (atlasWitness targetOwner) `seq`
     indexedTransposalElementsEqual AtlasObjectEquality indexedTarget restored

-- | Retain the original owning image across genuine object indices.
{-@ mapOwnedAtlasObjectTransposal :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> source:{OwnedTransposalElement sa ss sd | ownedTransposalElementOwner source == atlasOwner sourceOwner}
      -> {target:OwnedTransposalElement ta ts td |
           ownedTransposalElementOwner target == atlasOwner targetOwner
           && ownedTransposalElementRaw target == mapAtlasObjectTransposal sourceOwner arrow (ownedTransposalElementRaw source)} @-}
mapOwnedAtlasObjectTransposal :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> Atlas ta ts td to tf
  -> OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td
mapOwnedAtlasObjectTransposal sourceOwner arrow _ source =
  ownedTransposalElementValidAt sourceOwner source `seq`
  atlasWitness sourceOwner `seq`
  let indexed = indexOwnedTransposalElement AtlasObjectEquality source
      indexedRaw = indexAtlasObjectElement sourceOwner (ownedTransposalElementRaw source)
      target = unindexOwnedTransposalElement AtlasObjectEquality (mapOwnedAtlasTransposalObject arrow indexed)
      rawTarget = mapAtlasObjectTransposal sourceOwner arrow (ownedTransposalElementRaw source)
  in ownedTransposalElementValidAt sourceOwner source `seq`
     atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow `seq`
     indexedTransposalElementsEqual AtlasObjectEquality (indexedOwnedTransposalRaw AtlasObjectEquality indexed) indexedRaw `seq`
     transposalElementIdentityAgrees (ownedTransposalElementRaw target) rawTarget `seq` target
