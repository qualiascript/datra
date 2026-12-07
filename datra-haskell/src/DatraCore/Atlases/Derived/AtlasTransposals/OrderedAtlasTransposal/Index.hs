{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect atlasWitness @-}

-- | Install explicit-carrier order evidence on the same native Hom and inverse.
module OrderedAtlasTransposal.Index
  ( indexedHomOrder, orderedAtlasObjectTransposal
  , OrderedAtlasTransposal, orderedAtlasTransposalTransposal, orderedAtlasTransposalHom
  , atlasTransposalHom, atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasTransposalTargetWitness, atlasTransposalSourceValid, atlasTransposalPathValid
  , atlasTransposalPreimage, mapAtlasTransposalObject, mapAtlasHomObject
  , indexAtlasObjectPreimage ) where

import Atlas (Atlas, AtlasHom, AtlasObject, atlasOwner, atlasWitness, materializeAtlasHom)
import Atlas.Materialization (homTargetOwner)
import Atlas.Witness (AtlasObjectEquality (..))
import AtlasTransposal
  ( atlasTransposalHom, atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasTransposalTargetWitness, atlasTransposalSourceValid, atlasTransposalPathValid, atlasTransposalPreimage
  , atlasTransposalElementLT, mapAtlasTransposalObject )
import AtlasTransposal.Element.Ownership (OwnedTransposalElement)
import AtlasTransposal.Element
  ( AtlasTransposalElement, TransposalElementData, transposalElementValid, transposalWitnessElementValid )
import AtlasTransposal.Objects (mapAtlasHomObject)
import AtlasTransposal.Objects.Construction
  ( atlasObjectTransposal, indexAtlasObjectPreimage, unindexAtlasObjectElement
  , mapAtlasObjectHom, atlasObjectHomIdentity )
import AtlasTransposal.Objects.Order (indexedElementOrder)
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal, orderedAtlasTransposal, orderedAtlasTransposalTransposal, orderedAtlasTransposalHom )

{-@ type ObjectOrder sa ss sd ta ts td S H =
      left:{TransposalElementData sa ss sd | transposalElementValid S left}
      -> right:{TransposalElementData sa ss sd |
           transposalElementValid S right && atlasTransposalElementLT left right}
      -> {atlasTransposalElementLT (mapAtlasObjectHom (atlasWitness S) H left)
            (mapAtlasObjectHom (atlasWitness S) H right)} @-}

-- ALIGN: ATLAS-ORDERED-INDEXED-HOM-CALLBACK.
{-@ indexedHomOrder :: sourceOwner:Atlas sa ss sd so sf
      -> hom:{AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           HomCompatible (atlasWitness sourceOwner) hom}
      -> preserves:ObjectOrder sa ss sd ta ts td sourceOwner hom
      -> left:{AtlasTransposalElement (AtlasObject sa ss sd) |
           transposalWitnessElementValid (atlasWitness sourceOwner) left}
      -> right:{AtlasTransposalElement (AtlasObject sa ss sd) |
           transposalWitnessElementValid (atlasWitness sourceOwner) right
           && atlasTransposalElementLT left right}
      -> {atlasTransposalElementLT (mapAtlasHomObject (atlasWitness sourceOwner) hom left)
            (mapAtlasHomObject (atlasWitness sourceOwner) hom right)} @-}
indexedHomOrder :: Atlas sa ss sd so sf
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (TransposalElementData sa ss sd -> TransposalElementData sa ss sd -> ())
  -> AtlasTransposalElement (AtlasObject sa ss sd) -> AtlasTransposalElement (AtlasObject sa ss sd) -> ()
indexedHomOrder sourceOwner hom preserves left right =
  let witness = atlasWitness sourceOwner
      rawLeft = unindexAtlasObjectElement sourceOwner left
      rawRight = unindexAtlasObjectElement sourceOwner right
  in indexedElementOrder AtlasObjectEquality left right rawLeft rawRight `seq`
     preserves rawLeft rawRight `seq`
     atlasObjectHomIdentity sourceOwner hom rawLeft left `seq`
     atlasObjectHomIdentity sourceOwner hom rawRight right `seq`
     indexedElementOrder AtlasObjectEquality
       (mapAtlasHomObject witness hom left) (mapAtlasHomObject witness hom right)
       (mapAtlasObjectHom witness hom rawLeft) (mapAtlasObjectHom witness hom rawRight)

-- ALIGN: ATLAS-ORDERED-INDEXED-CONSTRUCTION.
{-@ opaque-reflect orderedAtlasObjectTransposal @-}
{-@ orderedAtlasObjectTransposal :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> hom:{AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           SymbolicHomOwned (atlasWitness sourceOwner) hom
           && homTargetOwner (atlasWitness sourceOwner) hom == atlasOwner targetOwner}
      -> backward:ObjectPreimage sa ss sd ta ts td sourceOwner targetOwner
      -> ownedForward:ObjectOwnedMap sa ss sd ta ts td sourceOwner targetOwner hom
      -> ownedBackward:ObjectOwnedPreimage sa ss sd ta ts td sourceOwner targetOwner backward
      -> leftInverse:ObjectLeftInverse sa ss sd ta ts td sourceOwner hom backward
      -> preserves:ObjectOrder sa ss sd ta ts td sourceOwner hom
      -> {result:OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           orderedAtlasTransposalTransposal result == atlasObjectTransposal sourceOwner targetOwner hom backward ownedForward ownedBackward leftInverse
           && TransposalOwnedBy (atlasWitness sourceOwner) (orderedAtlasTransposalTransposal result)
           && atlasTransposalHom (orderedAtlasTransposalTransposal result) == hom
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner sourceOwner)
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner targetOwner)
           && atlasTransposalSourceValid (orderedAtlasTransposalTransposal result) == transposalWitnessElementValid (atlasWitness sourceOwner)
           && atlasTransposalPathValid (orderedAtlasTransposalTransposal result) == transposalWitnessElementValid (atlasWitness sourceOwner)
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result) == mapAtlasHomObject (atlasWitness sourceOwner) hom
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result) == indexAtlasObjectPreimage sourceOwner targetOwner backward} @-}
orderedAtlasObjectTransposal :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td)
  -> (OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd))
  -> (OwnedTransposalElement sa ss sd -> ())
  -> (TransposalElementData sa ss sd -> TransposalElementData sa ss sd -> ())
  -> OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
orderedAtlasObjectTransposal sourceOwner targetOwner hom backward ownedForward ownedBackward leftInverse preserves =
  materializeAtlasHom (atlasWitness sourceOwner) hom `seq`
  orderedAtlasTransposal (atlasObjectTransposal sourceOwner targetOwner hom backward ownedForward ownedBackward leftInverse)
    (indexedHomOrder sourceOwner hom preserves)
