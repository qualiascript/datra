{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Retain complete elements and their owning domain across genuine indices.
module AtlasTransposal.Element.Index
  ( indexedElementWitness, indexedElementWitnessAgrees
  , indexTransposalElement, unindexTransposalElement
  , indexOwnedTransposalElement, unindexOwnedTransposalElement, indexedOwnedTransposalRaw
  , transposalElementIdentity, transposalElementIdentityAgrees
  , transposalPreimageIdentity, indexedTransposalElementsEqual ) where

import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasWitness, AtlasWitnessData, atlasWitnessOwner, atlasWitnessOwnersEqual )
import AtlasTransposal.Element.Ownership
  (OwnedTransposalElement, OwnedAtlasTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw)
import AtlasTransposal.Element
  ( AtlasTransposalElement, TransposalElementData, transposalWitnessElementValid )

data TransposalElementIdentity where
  TransposalElementIdentity :: TransposalElementData a s d -> TransposalElementIdentity

{-@ reflect transposalElementIdentity @-}
transposalElementIdentity :: TransposalElementData a s d -> TransposalElementIdentity
transposalElementIdentity = TransposalElementIdentity

{-@ transposalElementIdentityAgrees :: first:TransposalElementData a s d
      -> second:{TransposalElementData a s d |
           transposalElementIdentity second == transposalElementIdentity first}
      -> {first == second} @-}
transposalElementIdentityAgrees :: TransposalElementData a s d -> TransposalElementData a s d -> ()
transposalElementIdentityAgrees _ _ = ()

{-@ reflect transposalPreimageIdentity @-}
transposalPreimageIdentity :: Maybe (TransposalElementData a s d) -> Maybe TransposalElementIdentity
transposalPreimageIdentity Nothing = Nothing
transposalPreimageIdentity (Just source) = Just (transposalElementIdentity source)

{-@ indexedTransposalElementsEqual :: AtlasObjectEquality object a s d
      -> first:AtlasTransposalElement object
      -> second:{AtlasTransposalElement object |
           transposalElementIdentity second == transposalElementIdentity first}
      -> {first == second} @-}
indexedTransposalElementsEqual :: AtlasObjectEquality object a s d
  -> AtlasTransposalElement object -> AtlasTransposalElement object -> ()
indexedTransposalElementsEqual _ first second = transposalElementIdentityAgrees first second

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-WITNESS.
{-@ reflect indexedElementWitness @-}
{-@ indexedElementWitness :: equality:AtlasObjectEquality object a s d
      -> witness:AtlasWitnessData object a s d
      -> {indexed:AtlasWitness object | atlasWitnessOwner indexed == atlasWitnessOwner witness} @-}
indexedElementWitness :: forall object a s d. AtlasObjectEquality object a s d
  -> AtlasWitnessData object a s d -> AtlasWitness object
indexedElementWitness AtlasObjectEquality witness =
  (witness :: AtlasWitnessData object a s d)

{-@ indexedElementWitnessAgrees :: equality:AtlasObjectEquality object a s d
      -> witness:AtlasWitnessData object a s d
      -> other:{AtlasWitness object | atlasWitnessOwner other == atlasWitnessOwner witness}
      -> {indexedElementWitness equality witness == other} @-}
indexedElementWitnessAgrees :: AtlasObjectEquality object a s d
  -> AtlasWitnessData object a s d -> AtlasWitness object -> ()
indexedElementWitnessAgrees equality witness other =
  atlasWitnessOwnersEqual (indexedElementWitness equality witness) other

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-ELEMENT.
{-@ reflect indexTransposalElement @-}
{-@ indexTransposalElement :: equality:AtlasObjectEquality object a s d
      -> witness:AtlasWitnessData object a s d
      -> source:TransposalElementData a s d
      -> {indexed:AtlasTransposalElement object |
           transposalElementIdentity indexed == transposalElementIdentity source
           && (transposalWitnessElementValid (indexedElementWitness equality witness) indexed
                <=> transposalWitnessElementValid witness source)} @-}
indexTransposalElement :: forall object a s d. AtlasObjectEquality object a s d
  -> AtlasWitnessData object a s d -> TransposalElementData a s d -> AtlasTransposalElement object
indexTransposalElement AtlasObjectEquality _ source =
  (source :: TransposalElementData a s d)

-- ALIGN: ATLAS-TRANSPOSAL-UNINDEXED-ELEMENT.
{-@ reflect unindexTransposalElement @-}
{-@ unindexTransposalElement :: AtlasObjectEquality object a s d
      -> indexed:AtlasTransposalElement object
      -> {source:TransposalElementData a s d |
           transposalElementIdentity source == transposalElementIdentity indexed} @-}
unindexTransposalElement :: forall object a s d. AtlasObjectEquality object a s d
  -> AtlasTransposalElement object -> TransposalElementData a s d
unindexTransposalElement AtlasObjectEquality indexed =
  (indexed :: AtlasTransposalElement object)

-- | Genuine object equality changes the index without reconstructing evidence.
{-@ opaque-reflect indexOwnedTransposalElement @-}
{-@ indexOwnedTransposalElement :: AtlasObjectEquality object a s d
      -> source:OwnedTransposalElement a s d
      -> {result:OwnedAtlasTransposalElement object |
           ownedTransposalElementOwner result == ownedTransposalElementOwner source
           && transposalElementIdentity (ownedTransposalElementRaw result)
                == transposalElementIdentity (ownedTransposalElementRaw source)} @-}
indexOwnedTransposalElement :: forall object a s d. AtlasObjectEquality object a s d
  -> OwnedTransposalElement a s d -> OwnedAtlasTransposalElement object
indexOwnedTransposalElement AtlasObjectEquality source = (source :: OwnedTransposalElement a s d)

{-@ opaque-reflect unindexOwnedTransposalElement @-}
{-@ unindexOwnedTransposalElement :: AtlasObjectEquality object a s d
      -> source:OwnedAtlasTransposalElement object
      -> {result:OwnedTransposalElement a s d |
           ownedTransposalElementOwner result == ownedTransposalElementOwner source
           && transposalElementIdentity (ownedTransposalElementRaw result)
                == transposalElementIdentity (ownedTransposalElementRaw source)} @-}
unindexOwnedTransposalElement :: forall object a s d. AtlasObjectEquality object a s d
  -> OwnedAtlasTransposalElement object -> OwnedTransposalElement a s d
unindexOwnedTransposalElement AtlasObjectEquality source = (source :: OwnedAtlasTransposalElement object)

-- | Observe the raw occurrence without forgetting its genuine object index.
{-@ opaque-reflect indexedOwnedTransposalRaw @-}
{-@ indexedOwnedTransposalRaw :: AtlasObjectEquality object a s d
      -> source:OwnedAtlasTransposalElement object
      -> {raw:AtlasTransposalElement object | raw == ownedTransposalElementRaw source} @-}
indexedOwnedTransposalRaw :: forall object a s d. AtlasObjectEquality object a s d
  -> OwnedAtlasTransposalElement object -> AtlasTransposalElement object
indexedOwnedTransposalRaw AtlasObjectEquality source = ownedTransposalElementRaw source
