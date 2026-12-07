{-# LANGUAGE CPP #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Object insertions retain the actual owners of both accepted carriers.
module AtlasTransposal.Action
  ( TransposalAction, transposalAction
  , transposalActionSource, transposalActionTarget
  , mapTransposalAction, transposalActionPreimage, transposalActionLeftInverse
  , mapOwnedTransposalAction, ownedTransposalActionPreimage
  , identityTransposalAction, composeTransposalActions
  , identityTransposalActionRetains, composeTransposalActionsMap, composeTransposalActionsPreimage
  , mapTransposalMorphismElement
  ) where

import Atlas (Atlas, AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget,
  mapAtlasMorphismActionObject, mapAtlasMorphismActionElement, normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasCoherenceIdempotent)
import AtlasTransposal.Element
  (transposalElementValid, transposalOwnersAgree, transposalElementSource)
import Atlas.Witness (atlasOwner)
import AtlasTransposal.Element.Internal (TransposalElementData (..))
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw
  , ownedTransposalPreimageRaw )
import DomanialInsertion.Core (composePartialInverses)

{-@ type OwnedTransposalAt a s d Owner = {source:OwnedTransposalElement a s d |
      ownedTransposalElementOwner source == atlasOwner Owner} @-}

type role TransposalAction nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data TransposalAction sa ss sd so sf ta ts td to tf = TransposalAction
      { transposalActionSource :: Atlas sa ss sd so sf
      , transposalActionTarget :: Atlas ta ts td to tf
      , mapTransposalAction :: source:TransposalElementData sa ss sd
          -> {target:TransposalElementData ta ts td | transposalElementValid transposalActionSource source
               => transposalElementValid transposalActionTarget target}
      , transposalActionPreimage :: target:TransposalElementData ta ts td
          -> Maybe ({source:TransposalElementData sa ss sd | transposalElementValid transposalActionTarget target
               => transposalElementValid transposalActionSource source})
      , mapOwnedTransposalAction :: source:OwnedTransposalAt sa ss sd transposalActionSource
          -> {target:OwnedTransposalAt ta ts td transposalActionTarget |
               ownedTransposalElementRaw target == mapTransposalAction (ownedTransposalElementRaw source)}
      , ownedTransposalActionPreimage :: target:OwnedTransposalAt ta ts td transposalActionTarget
          -> {result:Maybe (OwnedTransposalAt sa ss sd transposalActionSource) |
               ownedTransposalPreimageRaw result == transposalActionPreimage (ownedTransposalElementRaw target)}
      , storedTransposalLeftInverse :: source:OwnedTransposalAt sa ss sd transposalActionSource
          -> {transposalActionPreimage (mapTransposalAction (ownedTransposalElementRaw source))
               == Just (ownedTransposalElementRaw source)}
      } @-}
data TransposalAction sa ss sd so sf ta ts td to tf = TransposalAction
  { transposalActionSource :: Atlas sa ss sd so sf
  , transposalActionTarget :: Atlas ta ts td to tf
  , mapTransposalAction :: TransposalElementData sa ss sd -> TransposalElementData ta ts td
  , transposalActionPreimage :: TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd)
  , mapOwnedTransposalAction :: OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td
  , ownedTransposalActionPreimage :: OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd)
  , storedTransposalLeftInverse :: OwnedTransposalElement sa ss sd -> ()
  }

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-ACTION.
{-@ transposalAction :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> forward:(source:TransposalElementData sa ss sd
           -> {target:TransposalElementData ta ts td | transposalElementValid sourceOwner source => transposalElementValid targetOwner target})
      -> backward:(target:TransposalElementData ta ts td
           -> Maybe ({source:TransposalElementData sa ss sd | transposalElementValid targetOwner target => transposalElementValid sourceOwner source}))
      -> owningForward:(source:OwnedTransposalAt sa ss sd sourceOwner
           -> {target:OwnedTransposalAt ta ts td targetOwner |
                ownedTransposalElementRaw target == forward (ownedTransposalElementRaw source)})
      -> owningBackward:(target:OwnedTransposalAt ta ts td targetOwner
           -> {result:Maybe (OwnedTransposalAt sa ss sd sourceOwner) |
                ownedTransposalPreimageRaw result == backward (ownedTransposalElementRaw target)})
      -> (source:OwnedTransposalAt sa ss sd sourceOwner
           -> {backward (forward (ownedTransposalElementRaw source)) == Just (ownedTransposalElementRaw source)})
      -> {action:TransposalAction sa ss sd so sf ta ts td to tf |
           transposalActionSource action == sourceOwner && transposalActionTarget action == targetOwner
           && mapTransposalAction action == forward
           && transposalActionPreimage action == backward
           && mapOwnedTransposalAction action == owningForward
           && ownedTransposalActionPreimage action == owningBackward} @-}
transposalAction :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (TransposalElementData sa ss sd -> TransposalElementData ta ts td)
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td)
  -> (OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd))
  -> (OwnedTransposalElement sa ss sd -> ())
  -> TransposalAction sa ss sd so sf ta ts td to tf
transposalAction sourceOwner targetOwner forward backward owningForward owningBackward leftInverse =
  TransposalAction sourceOwner targetOwner forward backward owningForward owningBackward leftInverse

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-LEFT-INVERSE.
{-@ transposalActionLeftInverse :: action:TransposalAction sa ss sd so sf ta ts td to tf
      -> source:OwnedTransposalAt sa ss sd (transposalActionSource action)
      -> {transposalActionPreimage action (mapTransposalAction action (ownedTransposalElementRaw source))
           == Just (ownedTransposalElementRaw source)} @-}
transposalActionLeftInverse :: TransposalAction sa ss sd so sf ta ts td to tf
  -> OwnedTransposalElement sa ss sd -> ()
transposalActionLeftInverse action = storedTransposalLeftInverse action

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-IDENTITY.
{-@ opaque-reflect identityTransposalAction @-}
{-@ identityTransposalAction :: owner:Atlas a s d o f
      -> {action:TransposalAction a s d o f a s d o f |
           transposalActionSource action == owner && transposalActionTarget action == owner
           && mapTransposalAction action == identityMap owner && transposalActionPreimage action == identityPreimage owner} @-}
identityTransposalAction :: Atlas a s d o f -> TransposalAction a s d o f a s d o f
identityTransposalAction owner = TransposalAction owner owner (identityMap owner) (identityPreimage owner)
  (identityOwnedMap owner) (identityOwnedPreimage owner) (identityRoundTrip owner)

{-@ reflect identityMap @-}
{-@ identityMap :: owner:Atlas a s d o f -> value:TransposalElementData a s d
      -> {result:TransposalElementData a s d | result == value
           && (transposalElementValid owner value => transposalElementValid owner result)} @-}
identityMap :: Atlas a s d o f -> TransposalElementData a s d -> TransposalElementData a s d
identityMap _ value = value

{-@ reflect identityPreimage @-}
{-@ identityPreimage :: owner:Atlas a s d o f -> value:TransposalElementData a s d
      -> {result:Maybe ({source:TransposalElementData a s d |
           transposalElementValid owner value => transposalElementValid owner source}) | result == Just value} @-}
identityPreimage :: Atlas a s d o f -> TransposalElementData a s d -> Maybe (TransposalElementData a s d)
identityPreimage _ value = Just value

{-@ reflect identityOwnedMap @-}
{-@ identityOwnedMap :: owner:Atlas a s d o f -> value:OwnedTransposalAt a s d owner
      -> {result:OwnedTransposalAt a s d owner | result == value
           && ownedTransposalElementRaw result == identityMap owner (ownedTransposalElementRaw value)} @-}
identityOwnedMap :: Atlas a s d o f -> OwnedTransposalElement a s d -> OwnedTransposalElement a s d
identityOwnedMap _ value = value

{-@ reflect identityOwnedPreimage @-}
{-@ identityOwnedPreimage :: owner:Atlas a s d o f -> value:OwnedTransposalAt a s d owner
      -> {result:Maybe (OwnedTransposalAt a s d owner) | result == Just value
           && ownedTransposalPreimageRaw result == identityPreimage owner (ownedTransposalElementRaw value)} @-}
identityOwnedPreimage :: Atlas a s d o f -> OwnedTransposalElement a s d -> Maybe (OwnedTransposalElement a s d)
identityOwnedPreimage _ value = Just value

{-@ identityRoundTrip :: owner:Atlas a s d o f -> value:OwnedTransposalAt a s d owner
      -> {identityPreimage owner (identityMap owner (ownedTransposalElementRaw value))
           == Just (ownedTransposalElementRaw value)} @-}
identityRoundTrip :: Atlas a s d o f -> OwnedTransposalElement a s d -> ()
identityRoundTrip _ _ = ()

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-IDENTITY-CALLBACKS.
{-@ identityTransposalActionRetains :: owner:Atlas a s d o f -> source:TransposalElementData a s d
      -> {mapTransposalAction (identityTransposalAction owner) source == source
           && transposalActionPreimage (identityTransposalAction owner) source == Just source} @-}
identityTransposalActionRetains :: Atlas a s d o f -> TransposalElementData a s d -> ()
identityTransposalActionRetains owner source =
  identityTransposalAction owner `seq` identityMap owner source `seq` identityPreimage owner source `seq` ()

-- | Matching nominal scopes alone cannot substitute for this owner equation.
-- ALIGN: ATLAS-TRANSPOSAL-OWNED-COMPOSITION.
{-@ opaque-reflect composeTransposalActions @-}
{-@ composeTransposalActions :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> {action:TransposalAction sa ss sd so sf ta ts td to tf |
           transposalActionSource action == transposalActionSource first
           && transposalActionTarget action == transposalActionTarget second
           && mapTransposalAction action == composedMap second first
           && transposalActionPreimage action == composedPreimage second first} @-}
composeTransposalActions :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1
  -> TransposalAction sa ss sd so sf ta ts td to tf
composeTransposalActions second first =
  TransposalAction (transposalActionSource first) (transposalActionTarget second)
    (composedMap second first)
    (composedPreimage second first) (composedOwnedMap second first)
    (composedOwnedPreimage second first) (composedRoundTrip second first)

{-@ reflect composedMap @-}
{-@ composedMap :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           transposalElementValid (transposalActionSource first) source => transposalElementValid (transposalActionTarget second) target} @-}
composedMap :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
composedMap second first source =
  let middle = mapTransposalAction first source
  in transposalOwnersAgree (transposalActionTarget first) (transposalActionSource second) middle `seq`
    mapTransposalAction second middle

{-@ reflect composedPreimage @-}
{-@ composedPreimage :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> target:TransposalElementData ta ts td
      -> {result:Maybe ({source:TransposalElementData sa ss sd |
           transposalElementValid (transposalActionTarget second) target => transposalElementValid (transposalActionSource first) source}) |
           result == composePartialInverses (transposalActionPreimage first) (transposalActionPreimage second) target} @-}
composedPreimage :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1
  -> TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd)
composedPreimage second first target = case transposalActionPreimage second target of
  Nothing -> Nothing
  Just middle ->
    transposalOwnersAgree (transposalActionSource second) (transposalActionTarget first) middle `seq`
      transposalActionPreimage first middle

{-@ reflect composedOwnedMap @-}
{-@ composedOwnedMap :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> source:OwnedTransposalAt sa ss sd (transposalActionSource first)
      -> {target:OwnedTransposalAt ta ts td (transposalActionTarget second) |
           ownedTransposalElementRaw target == composedMap second first (ownedTransposalElementRaw source)} @-}
composedOwnedMap :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1
  -> OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td
composedOwnedMap second first source = mapOwnedTransposalAction second (mapOwnedTransposalAction first source)

{-@ reflect composedOwnedPreimage @-}
{-@ composedOwnedPreimage :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> target:OwnedTransposalAt ta ts td (transposalActionTarget second)
      -> {result:Maybe (OwnedTransposalAt sa ss sd (transposalActionSource first)) |
           ownedTransposalPreimageRaw result == composedPreimage second first (ownedTransposalElementRaw target)} @-}
composedOwnedPreimage :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1
  -> OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd)
composedOwnedPreimage second first target = case ownedTransposalActionPreimage second target of
  Nothing -> Nothing
  Just middle -> ownedTransposalActionPreimage first middle

{-@ composedRoundTrip :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> source:OwnedTransposalAt sa ss sd (transposalActionSource first)
      -> {composedPreimage second first (composedMap second first (ownedTransposalElementRaw source))
           == Just (ownedTransposalElementRaw source)} @-}
composedRoundTrip :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> OwnedTransposalElement sa ss sd -> ()
composedRoundTrip second first source =
  storedTransposalLeftInverse second (mapOwnedTransposalAction first source) `seq`
    storedTransposalLeftInverse first source

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-COMPOSITION-MAP.
{-@ composeTransposalActionsMap :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> source:TransposalElementData sa ss sd
      -> {mapTransposalAction (composeTransposalActions second first) source
           == mapTransposalAction second (mapTransposalAction first source)} @-}
composeTransposalActionsMap :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> TransposalElementData sa ss sd -> ()
composeTransposalActionsMap second first source =
  composeTransposalActions second first `seq` composedMap second first source `seq` ()

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-COMPOSITION-PREIMAGE.
{-@ composeTransposalActionsPreimage :: second:TransposalAction ma ms md mo mf ta ts td to tf
      -> first:{TransposalAction sa ss sd so sf ma ms md mo1 mf1 |
           atlasOwner (transposalActionTarget first) == atlasOwner (transposalActionSource second)}
      -> target:TransposalElementData ta ts td
      -> {transposalActionPreimage (composeTransposalActions second first) target
           == composePartialInverses (transposalActionPreimage first) (transposalActionPreimage second) target} @-}
composeTransposalActionsPreimage :: TransposalAction ma ms md mo mf ta ts td to tf
  -> TransposalAction sa ss sd so sf ma ms md mo1 mf1 -> TransposalElementData ta ts td -> ()
composeTransposalActionsPreimage second first target =
  composeTransposalActions second first `seq` composedPreimage second first target `seq` ()

-- | The primitive morphism's object map preserves owning trace validity;
-- transposal construction then takes its genuine normalized representative.
-- ALIGN: ATLAS-TRANSPOSAL-MORPHISM-ELEMENT.
-- ALIGN: ATLAS-TRANSPOSAL-MORPHISM-ELEMENT-SOURCE.
{-@ reflect mapTransposalMorphismElement @-}
{-@ mapTransposalMorphismElement :: morphism:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           (transposalElementValid (atlasMorphismSource morphism) source => transposalElementValid (atlasMorphismTarget morphism) target)
           && transposalElementSource target == mapAtlasMorphismActionElement morphism (transposalElementSource source)} @-}
mapTransposalMorphismElement :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
mapTransposalMorphismElement morphism source@(AtlasTransposalElement occurrence) =
  let sourceOwner = atlasMorphismSource morphism
      normalizedSource = normalizeAtlasElement sourceOwner occurrence
      target = mapAtlasMorphismActionObject morphism normalizedSource
      targetOwner = atlasMorphismTarget morphism
      validity = if transposalElementValid sourceOwner source
        then normalizeAtlasElementTraceValid sourceOwner occurrence `seq`
          normalizeAtlasElementTraceValid targetOwner target else ()
  in validity `seq` atlasCoherenceIdempotent targetOwner target `seq`
     AtlasTransposalElement (normalizeAtlasElement targetOwner target)
