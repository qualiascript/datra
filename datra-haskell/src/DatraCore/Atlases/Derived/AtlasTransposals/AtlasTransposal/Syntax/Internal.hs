{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Raw transposal syntax and observations of its stored actions.
module AtlasTransposal.Syntax.Internal
  ( AtlasTransposal (..)
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasTransposalTargetWitness, atlasTransposalMapValid
  , atlasTransposalOwnedPath, atlasTransposalComposeOwned
  , atlasTransposalOwnersEmpty, atlasTransposalCompositionOwners, atlasTransposalOwnersAssociativity
  , atlasTransposalSourceValid, atlasTransposalPathValid, atlasTransposalPathSource
  , mapAtlasTransposalObject, atlasTransposalPreimage
  , mapOwnedAtlasTransposalObject, ownedAtlasTransposalPreimage
  , atlasTransposalPreimageValid, atlasTransposalOwnedPreimage
  , atlasTransposalLeftInverse, identityAtlasTransposal, identityAtlasTransposalRetains
  , composeAtlasTransposals, composeAtlasTransposalsRetains
  , atlasTransposalLeftIdentity, atlasTransposalRightIdentity, atlasTransposalAssociativity
  , atlasTransposalHom, atlasTransposalHomOwned, atlasTransposalHomObjects, identityAtlasTransposalHomObject
  ) where

import Atlas (atlasHomTargetObjectEquality, identityAtlasHom, composeAtlasHoms, AtlasHom, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData)
import Atlas.Materialization (symbolicHomSourceOwner, symbolicHomTargetOwner,
  symbolicHomTargetMatches, symbolicHomComposeOwned, targetAtlasWitness, homTargetOwner, materializeAtlasHom)
import Atlas.Witness (AtlasWitness, AtlasOwner, atlasOwner, atlasWitnessOwner, atlasWitnessFor, atlasWitnessOwnersEqual)
import AtlasTransposal.Element (AtlasTransposalElement, transposalElementValid,
  transposalWitnessElementValid, transposalWitnessOwnerAgrees, transposalElementSource, transposalElementsEqual)
import AtlasTransposal.Objects (identityAtlasHomObject, mapAtlasHomObject, atlasHomCompositionObjects)
import AtlasTransposal.Action
  (TransposalAction, transposalActionSource, transposalActionTarget,
   mapTransposalAction, transposalActionPreimage, transposalActionLeftInverse,
   mapOwnedTransposalAction, ownedTransposalActionPreimage)
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, OwnedAtlasTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw
  , ownedTransposalPreimageRaw )
import DomanialInsertion (DomanialInsertion, applyInsertion, preimage, insertionLeftInverse, identityInsertion)
import DomanialInsertion.Core (identityInsertionApply, composePartialInverses)
import Control.Category (Category (..))
import Prelude hiding ((.), id)

-- | An arrow in the wide subcategory of Atlas transposals.
--
-- Besides the included Atlas arrow, an arrow stores a partial inverse to its
-- object action and a certificate that it succeeds on every accepted source image.
-- The certificate is the constructive form of @Function.Injective F.Pa.obj@.
-- Keeping the constructor private ensures identities and composites cannot
-- enter the subcategory without their derived certificates.
type role AtlasTransposal nominal nominal
{-@ data AtlasTransposal source target where
      PrimitiveAtlasTransposal :: forall source target so sf to tf.
        hom:AtlasHom source target
        -> action:{TransposalAction
             (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
             (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
             HomOwners hom (atlasOwner (transposalActionSource action)) (atlasOwner (transposalActionTarget action))}
        -> (witness:{AtlasWitness source | atlasWitnessOwner witness == atlasOwner (transposalActionSource action)}
              -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
              -> {mapTransposalAction action source == mapAtlasHomObject witness hom source})
        -> AtlasTransposal source target
      IdentityAtlasTransposal :: forall source target.
        TransposalIdentity source target -> AtlasTransposal source target
      CompositeAtlasTransposal :: forall source target middle.
        AtlasTransposal middle target -> AtlasTransposal source middle -> AtlasTransposal source target @-}
data AtlasTransposal source target where
  PrimitiveAtlasTransposal
    :: AtlasHom source target
    -> TransposalAction
         (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
         (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
    -> (AtlasWitness source -> AtlasTransposalElement source -> ())
    -> AtlasTransposal source target
  IdentityAtlasTransposal
    :: TransposalIdentity source target -> AtlasTransposal source target
  CompositeAtlasTransposal :: AtlasTransposal middle target -> AtlasTransposal source middle
    -> AtlasTransposal source target

-- | Forget injectivity while retaining the original included symbolic arrows.
-- ALIGN: ATLAS-TRANSPOSAL-INCLUDED-HOM.
{-@ reflect atlasTransposalHom @-}
atlasTransposalHom :: AtlasTransposal source target -> AtlasHom source target
atlasTransposalHom (PrimitiveAtlasTransposal hom _ _) = hom
atlasTransposalHom (IdentityAtlasTransposal identity) = storedIdentityHom identity
atlasTransposalHom (CompositeAtlasTransposal second first) =
  composeAtlasHoms (atlasTransposalHom second) (atlasTransposalHom first)

-- | Native compatibility supplies the Hom's complete owner certificate and
-- identifies the included Hom's target with the native target witness.
-- ALIGN: ATLAS-TRANSPOSAL-INCLUDED-HOM-OWNERS.
{-@ atlasTransposalHomOwned :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> {SymbolicHomOwned witness (atlasTransposalHom arrow)
           && homTargetOwner witness (atlasTransposalHom arrow)
                == atlasWitnessOwner (atlasTransposalTargetWitness witness arrow)} @-}
atlasTransposalHomOwned :: AtlasWitness source -> AtlasTransposal source target -> ()
atlasTransposalHomOwned witness arrow@(PrimitiveAtlasTransposal hom _ _) =
  symbolicHomTargetMatches witness hom `seq` atlasTransposalTargetWitness witness arrow `seq` ()
atlasTransposalHomOwned witness arrow@(IdentityAtlasTransposal identity) =
  symbolicHomTargetMatches witness (storedIdentityHom identity) `seq` atlasTransposalTargetWitness witness arrow `seq` ()
atlasTransposalHomOwned witness arrow@(CompositeAtlasTransposal second first) =
  atlasTransposalOwnersEmpty first `seq`
  atlasTransposalHomOwned witness first `seq`
  let middle = targetAtlasWitness witness (atlasTransposalHom first)
  in atlasTransposalTargetWitness witness first `seq`
     atlasTransposalHomOwned middle second `seq`
     symbolicHomComposeOwned witness (atlasTransposalHom first) (atlasTransposalHom second) `seq`
     composeAtlasHoms (atlasTransposalHom second) (atlasTransposalHom first) `seq`
     symbolicHomTargetMatches witness (atlasTransposalHom first) `seq`
     symbolicHomTargetMatches witness (atlasTransposalHom arrow) `seq`
     symbolicHomTargetMatches middle (atlasTransposalHom second) `seq`
     atlasTransposalTargetWitness middle second `seq`
     atlasTransposalTargetWitness witness arrow `seq`
     case symbolicHomTargetOwner (atlasTransposalHom second) of
       Nothing -> ()
       Just _ -> ()

-- | A symbolic identity transports a supplied owner along with its raw action.
-- Keeping the transport law here avoids specializing object-indexed carriers
-- when the recursive interpreter eliminates the syntax node.
{-@ data TransposalIdentity source target = TransposalIdentity
      { storedIdentityHom :: {hom:AtlasHom source target | symbolicHomCompatible hom
            && symbolicHomSourceOwner hom == Nothing && symbolicHomTargetOwner hom == Nothing}
      , storedIdentityInsertion :: DomanialInsertion (AtlasTransposalElement source) (AtlasTransposalElement target)
      , identityOwnedMap :: element:OwnedAtlasTransposalElement source
          -> {result:OwnedAtlasTransposalElement target |
               ownedTransposalElementOwner result == ownedTransposalElementOwner element
               && ownedTransposalElementRaw result == applyInsertion storedIdentityInsertion (ownedTransposalElementRaw element)}
      , identityOwnedPreimage :: element:OwnedAtlasTransposalElement target
          -> {result:Maybe ({source:OwnedAtlasTransposalElement source |
               ownedTransposalElementOwner source == ownedTransposalElementOwner element}) |
               ownedTransposalPreimageRaw result == preimage storedIdentityInsertion (ownedTransposalElementRaw element)}
      , identityTargetWitness :: witness:AtlasWitness source
          -> {result:AtlasWitness target | atlasWitnessOwner result == atlasWitnessOwner witness}
      , identityMapValid :: witness:AtlasWitness source
          -> element:{AtlasTransposalElement source | transposalWitnessElementValid witness element}
          -> {transposalWitnessElementValid (identityTargetWitness witness)
                (applyInsertion storedIdentityInsertion element)}
      , identityMapAgrees :: witness:AtlasWitness source
          -> element:{AtlasTransposalElement source | transposalWitnessElementValid witness element}
          -> {applyInsertion storedIdentityInsertion element == mapAtlasHomObject witness storedIdentityHom element}
      , identityPreimageValid :: witness:AtlasWitness source
          -> target:AtlasTransposalElement target
          -> source:{AtlasTransposalElement source | preimage storedIdentityInsertion target == Just source}
          -> {transposalWitnessElementValid (identityTargetWitness witness) target
               => transposalWitnessElementValid witness source}
      } @-}
data TransposalIdentity source target = TransposalIdentity
  { storedIdentityHom :: AtlasHom source target
  , storedIdentityInsertion :: DomanialInsertion (AtlasTransposalElement source) (AtlasTransposalElement target)
  , identityOwnedMap :: OwnedAtlasTransposalElement source -> OwnedAtlasTransposalElement target
  , identityOwnedPreimage :: OwnedAtlasTransposalElement target -> Maybe (OwnedAtlasTransposalElement source)
  , identityTargetWitness :: AtlasWitness source -> AtlasWitness target
  , identityMapValid :: AtlasWitness source -> AtlasTransposalElement source -> ()
  , identityMapAgrees :: AtlasWitness source -> AtlasTransposalElement source -> ()
  , identityPreimageValid :: AtlasWitness source -> AtlasTransposalElement target -> AtlasTransposalElement source -> ()
  }

-- | Recover the last stored target, or preserve the supplied owner through an
-- identity-only tree. No runtime equality test on Atlas owners is needed.
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-TARGET-WITNESS.
{-@ opaque-reflect atlasHomTargetObjectEquality @-}
{-@ reflect atlasTransposalTargetWitness @-}
{-@ atlasTransposalTargetWitness :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> {result:AtlasWitness target |
           atlasTransposalTargetOwner arrow == Just (atlasWitnessOwner result)
           || (atlasTransposalTargetOwner arrow == Nothing
                && atlasWitnessOwner result == atlasWitnessOwner witness)} @-}
atlasTransposalTargetWitness :: AtlasWitness source -> AtlasTransposal source target -> AtlasWitness target
atlasTransposalTargetWitness witness (PrimitiveAtlasTransposal hom action _) =
  atlasWitnessFor (atlasHomTargetObjectEquality witness hom) (transposalActionTarget action)
atlasTransposalTargetWitness witness (IdentityAtlasTransposal identity) = identityTargetWitness identity witness
atlasTransposalTargetWitness witness (CompositeAtlasTransposal second first) =
  atlasTransposalTargetWitness (atlasTransposalTargetWitness witness first) second

-- | An accepted execution ends in its recovered target's owning domain.
-- The path premise is needed independently of witnessed source membership.
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-TARGET-VALID.
{-@ atlasTransposalMapValid :: witness:AtlasWitness source -> arrow:AtlasTransposal source target
      -> element:{AtlasTransposalElement source |
           transposalWitnessElementValid witness element && atlasTransposalPathValid arrow element}
      -> {transposalWitnessElementValid (atlasTransposalTargetWitness witness arrow)
           (mapAtlasTransposalObject arrow element)} @-}
atlasTransposalMapValid :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
atlasTransposalMapValid witness arrow@(PrimitiveAtlasTransposal _ action _) source =
  let target = mapTransposalAction action source
  in transposalWitnessOwnerAgrees (atlasTransposalTargetWitness witness arrow) (transposalActionTarget action) target
atlasTransposalMapValid witness (IdentityAtlasTransposal identity) source = identityMapValid identity witness source
atlasTransposalMapValid witness (CompositeAtlasTransposal second first) source =
  atlasTransposalMapValid witness first source `seq`
    atlasTransposalMapValid (atlasTransposalTargetWitness witness first) second (mapAtlasTransposalObject first source)

-- | Symbolic identities carry no fixed owner. A composite retains its first
-- and last materialized owners, skipping identity-only subtrees.
{-@ reflect atlasTransposalSourceOwner @-}
atlasTransposalSourceOwner :: AtlasTransposal source target -> Maybe AtlasOwner
atlasTransposalSourceOwner (PrimitiveAtlasTransposal _ action _) =
  Just (atlasOwner (transposalActionSource action))
atlasTransposalSourceOwner (IdentityAtlasTransposal _) = Nothing
atlasTransposalSourceOwner (CompositeAtlasTransposal second first) =
  case atlasTransposalSourceOwner first of
    Nothing -> atlasTransposalSourceOwner second
    owner -> owner

{-@ reflect atlasTransposalTargetOwner @-}
atlasTransposalTargetOwner :: AtlasTransposal source target -> Maybe AtlasOwner
atlasTransposalTargetOwner (PrimitiveAtlasTransposal _ action _) =
  Just (atlasOwner (transposalActionTarget action))
atlasTransposalTargetOwner (IdentityAtlasTransposal _) = Nothing
atlasTransposalTargetOwner (CompositeAtlasTransposal second first) =
  case atlasTransposalTargetOwner second of
    Nothing -> atlasTransposalTargetOwner first
    owner -> owner


-- | A logical compatibility condition, not an executable owner comparison.
-- Identity-only subtrees have no fixed endpoints; materialized joins must
-- equate the complete owners, independently of their nominal object indices.
{-@ measure atlasTransposalOwnersCompatible :: AtlasTransposal source target -> Bool
      atlasTransposalOwnersCompatible (PrimitiveAtlasTransposal hom action _) = true
      atlasTransposalOwnersCompatible (IdentityAtlasTransposal identity) = true
      atlasTransposalOwnersCompatible (CompositeAtlasTransposal second first) =
        atlasTransposalOwnersCompatible first && atlasTransposalOwnersCompatible second
        && (atlasTransposalTargetOwner first == Nothing
             || atlasTransposalSourceOwner second == Nothing
             || atlasTransposalTargetOwner first == atlasTransposalSourceOwner second)
  @-}

-- | A subtree has no stored source precisely when it has no stored target.
{-@ atlasTransposalOwnersEmpty :: arrow:AtlasTransposal source target
      -> {(atlasTransposalSourceOwner arrow == Nothing) <=> (atlasTransposalTargetOwner arrow == Nothing)} @-}
atlasTransposalOwnersEmpty :: AtlasTransposal source target -> ()
atlasTransposalOwnersEmpty (PrimitiveAtlasTransposal _ _ _) = ()
atlasTransposalOwnersEmpty (IdentityAtlasTransposal _) = ()
atlasTransposalOwnersEmpty (CompositeAtlasTransposal second first) =
  atlasTransposalOwnersEmpty first `seq` atlasTransposalOwnersEmpty second `seq`
    case atlasTransposalSourceOwner first of
      Nothing -> case atlasTransposalTargetOwner second of
        Nothing -> ()
        Just _ -> ()
      Just _ -> case atlasTransposalTargetOwner second of
        Nothing -> ()
        Just _ -> ()

-- | Compatible complete owners propagate witnessed membership through every
-- stage, even when the first subtree is a symbolic identity.
-- ALIGN: ATLAS-TRANSPOSAL-OWNER-COMPATIBLE-PATH.
{-@ atlasTransposalOwnedPath :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {atlasTransposalPathValid arrow source} @-}
atlasTransposalOwnedPath :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
atlasTransposalOwnedPath witness (PrimitiveAtlasTransposal _ action _) source =
  transposalWitnessOwnerAgrees witness (transposalActionSource action) source
atlasTransposalOwnedPath _ (IdentityAtlasTransposal _) _ = ()
atlasTransposalOwnedPath witness (CompositeAtlasTransposal second first) source =
  atlasTransposalOwnersEmpty first `seq`
  atlasTransposalOwnedPath witness first source `seq`
  atlasTransposalMapValid witness first source `seq`
  atlasTransposalOwnedPath (atlasTransposalTargetWitness witness first) second (mapAtlasTransposalObject first source)

-- | The source domain retained by a primitive, or inherited from the first
-- arrow of a composite. Symbolic identity has a total raw identity action.
{-@ reflect atlasTransposalSourceValid @-}
atlasTransposalSourceValid :: AtlasTransposal source target -> AtlasTransposalElement source -> Bool
atlasTransposalSourceValid (PrimitiveAtlasTransposal _ action _) element =
  transposalElementValid (transposalActionSource action) element
atlasTransposalSourceValid (IdentityAtlasTransposal _) _ = True
atlasTransposalSourceValid (CompositeAtlasTransposal _ first) element = atlasTransposalSourceValid first element

-- | Check the owning domain at every primitive traversed by this raw input.
-- This is an execution premise, distinct from the first arrow's source domain.
-- Connecting those predicates requires the middle-owner compatibility proof.
{-@ reflect atlasTransposalPathValid @-}
atlasTransposalPathValid :: AtlasTransposal source target -> AtlasTransposalElement source -> Bool
atlasTransposalPathValid (PrimitiveAtlasTransposal _ action _) element =
  transposalElementValid (transposalActionSource action) element
atlasTransposalPathValid (IdentityAtlasTransposal _) _ = True
atlasTransposalPathValid (CompositeAtlasTransposal second first) element =
  atlasTransposalPathValid first element
    && atlasTransposalPathValid second (mapAtlasTransposalObject first element)


-- | Complete path acceptance includes the declared first source domain.
-- ALIGN: ATLAS-TRANSPOSAL-PATH-SOURCE.
{-@ atlasTransposalPathSource :: arrow:AtlasTransposal source target
      -> source:AtlasTransposalElement source
      -> {atlasTransposalPathValid arrow source => atlasTransposalSourceValid arrow source} @-}
atlasTransposalPathSource :: AtlasTransposal source target -> AtlasTransposalElement source -> ()
atlasTransposalPathSource (PrimitiveAtlasTransposal _ _ _) _ = ()
atlasTransposalPathSource (IdentityAtlasTransposal _) _ = ()
atlasTransposalPathSource (CompositeAtlasTransposal _ first) source = atlasTransposalPathSource first source

-- | Apply the injective object map on genuine Atlas elements.
{-@ reflect mapAtlasTransposalObject @-}
mapAtlasTransposalObject
  :: AtlasTransposal source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement target
mapAtlasTransposalObject (PrimitiveAtlasTransposal _ action _) source = mapTransposalAction action source
mapAtlasTransposalObject (IdentityAtlasTransposal identity) source = applyInsertion (storedIdentityInsertion identity) source
mapAtlasTransposalObject (CompositeAtlasTransposal second first) source =
  mapAtlasTransposalObject second (mapAtlasTransposalObject first source)

-- | Try to recover the source of an element under a transposal's object map.
{-@ reflect atlasTransposalPreimage @-}
atlasTransposalPreimage
  :: AtlasTransposal source target
  -> AtlasTransposalElement target
  -> Maybe (AtlasTransposalElement source)
atlasTransposalPreimage (PrimitiveAtlasTransposal _ action _) target = transposalActionPreimage action target
atlasTransposalPreimage (IdentityAtlasTransposal identity) target = preimage (storedIdentityInsertion identity) target
atlasTransposalPreimage (CompositeAtlasTransposal second first) target =
  case atlasTransposalPreimage second target of
    Nothing -> Nothing
    Just middle -> atlasTransposalPreimage first middle

-- | A successful inverse retains the original owner, including through
-- symbolic identities and compatible composite intermediates.
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-PREIMAGE-VALIDITY.
{-@ atlasTransposalPreimageValid :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> target:AtlasTransposalElement target
      -> source:{AtlasTransposalElement source | atlasTransposalPreimage arrow target == Just source}
      -> {transposalWitnessElementValid (atlasTransposalTargetWitness witness arrow) target
           => transposalWitnessElementValid witness source} @-}
atlasTransposalPreimageValid :: AtlasWitness source -> AtlasTransposal source target
  -> AtlasTransposalElement target -> AtlasTransposalElement source -> ()
atlasTransposalPreimageValid witness arrow@(PrimitiveAtlasTransposal _ action _) target source =
  transposalWitnessOwnerAgrees (atlasTransposalTargetWitness witness arrow)
    (transposalActionTarget action) target `seq`
  case transposalActionPreimage action target of
    Nothing -> ()
    Just _ -> transposalWitnessOwnerAgrees witness (transposalActionSource action) source
atlasTransposalPreimageValid witness (IdentityAtlasTransposal identity) target source =
  identityPreimageValid identity witness target source
atlasTransposalPreimageValid witness (CompositeAtlasTransposal second first) target source =
  atlasTransposalOwnersEmpty first `seq`
  case atlasTransposalPreimage second target of
    Nothing -> ()
    Just middle ->
      atlasTransposalPreimageValid (atlasTransposalTargetWitness witness first) second target middle `seq`
      atlasTransposalPreimageValid witness first middle source

-- | Observe the same raw inverse, adding membership only for owning targets.
-- ALIGN: ATLAS-TRANSPOSAL-OWNED-PREIMAGE.
{-@ atlasTransposalOwnedPreimage :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> target:AtlasTransposalElement target
      -> {result:Maybe ({source:AtlasTransposalElement source |
           transposalWitnessElementValid (atlasTransposalTargetWitness witness arrow) target
             => transposalWitnessElementValid witness source}) |
           result == atlasTransposalPreimage arrow target} @-}
atlasTransposalOwnedPreimage :: AtlasWitness source -> AtlasTransposal source target
  -> AtlasTransposalElement target -> Maybe (AtlasTransposalElement source)
atlasTransposalOwnedPreimage witness arrow target =
  case atlasTransposalPreimage arrow target of
    Nothing -> Nothing
    Just source -> atlasTransposalPreimageValid witness arrow target source `seq` Just source


-- | Retain a genuine owning image through each compatible syntax stage.
{-@ reflect mapOwnedAtlasTransposalObject @-}
{-@ mapOwnedAtlasTransposalObject :: arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow}
      -> source:{OwnedAtlasTransposalElement source |
           atlasTransposalSourceOwner arrow == Nothing
           || atlasTransposalSourceOwner arrow == Just (ownedTransposalElementOwner source)}
      -> {result:OwnedAtlasTransposalElement target |
           ownedTransposalElementRaw result == mapAtlasTransposalObject arrow (ownedTransposalElementRaw source)
           && (atlasTransposalTargetOwner arrow == Just (ownedTransposalElementOwner result)
                || (atlasTransposalTargetOwner arrow == Nothing
                     && ownedTransposalElementOwner result == ownedTransposalElementOwner source))} @-}
mapOwnedAtlasTransposalObject :: AtlasTransposal source target
  -> OwnedAtlasTransposalElement source -> OwnedAtlasTransposalElement target
mapOwnedAtlasTransposalObject (PrimitiveAtlasTransposal _ action _) source = mapOwnedTransposalAction action source
mapOwnedAtlasTransposalObject (IdentityAtlasTransposal identity) source = identityOwnedMap identity source
mapOwnedAtlasTransposalObject (CompositeAtlasTransposal second first) source =
  atlasTransposalOwnersEmpty first `seq`
    mapOwnedAtlasTransposalObject second (mapOwnedAtlasTransposalObject first source)

-- | Recover owning candidates while retaining the entire original raw lookup.
{-@ reflect ownedAtlasTransposalPreimage @-}
{-@ ownedAtlasTransposalPreimage :: arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow}
      -> target:{OwnedAtlasTransposalElement target |
           atlasTransposalTargetOwner arrow == Nothing
           || atlasTransposalTargetOwner arrow == Just (ownedTransposalElementOwner target)}
      -> {result:Maybe ({source:OwnedAtlasTransposalElement source |
           atlasTransposalSourceOwner arrow == Just (ownedTransposalElementOwner source)
           || (atlasTransposalSourceOwner arrow == Nothing
                && ownedTransposalElementOwner source == ownedTransposalElementOwner target)}) |
           ownedTransposalPreimageRaw result == atlasTransposalPreimage arrow (ownedTransposalElementRaw target)} @-}
ownedAtlasTransposalPreimage :: AtlasTransposal source target
  -> OwnedAtlasTransposalElement target -> Maybe (OwnedAtlasTransposalElement source)
ownedAtlasTransposalPreimage (PrimitiveAtlasTransposal _ action _) target = ownedTransposalActionPreimage action target
ownedAtlasTransposalPreimage (IdentityAtlasTransposal identity) target = identityOwnedPreimage identity target
ownedAtlasTransposalPreimage (CompositeAtlasTransposal second first) target =
  atlasTransposalOwnersEmpty second `seq`
  case ownedAtlasTransposalPreimage second target of
    Nothing -> Nothing
    Just middle -> ownedAtlasTransposalPreimage first middle

-- | Invoke the inverse certificate on the original owning source.
-- ALIGN: ATLAS-TRANSPOSAL-LEFT-INVERSE.
-- ALIGN: ATLAS-TRANSPOSAL-PATH-LEFT-INVERSE.
{-@ atlasTransposalLeftInverse :: transposal:{AtlasTransposal source target | atlasTransposalOwnersCompatible transposal}
      -> sourceElement:{OwnedAtlasTransposalElement source |
           atlasTransposalSourceOwner transposal == Nothing
           || atlasTransposalSourceOwner transposal == Just (ownedTransposalElementOwner sourceElement)}
      -> {atlasTransposalPreimage transposal (mapAtlasTransposalObject transposal (ownedTransposalElementRaw sourceElement))
             == Just (ownedTransposalElementRaw sourceElement)} @-}
atlasTransposalLeftInverse
  :: AtlasTransposal source target
  -> OwnedAtlasTransposalElement source
  -> ()
atlasTransposalLeftInverse (PrimitiveAtlasTransposal _ action _) source = transposalActionLeftInverse action source
atlasTransposalLeftInverse (IdentityAtlasTransposal identity) source =
  insertionLeftInverse (storedIdentityInsertion identity) (ownedTransposalElementRaw source)
atlasTransposalLeftInverse (CompositeAtlasTransposal second first) source =
  atlasTransposalOwnersEmpty first `seq`
  atlasTransposalLeftInverse second (mapOwnedAtlasTransposalObject first source) `seq`
    atlasTransposalLeftInverse first source

-- | The identity Atlas arrow with its identity object preimage.
-- ALIGN: ATLAS-TRANSPOSAL-IDENTITY.
{-@ opaque-reflect identityAtlasHom @-}
{-@ reflect identityAtlasTransposal @-}
{-@ identityAtlasTransposal :: {result:AtlasTransposal object object |
      atlasTransposalOwnersCompatible result && atlasTransposalSourceOwner result == Nothing
        && atlasTransposalTargetOwner result == Nothing} @-}
identityAtlasTransposal :: AtlasTransposal object object
identityAtlasTransposal = IdentityAtlasTransposal
  (TransposalIdentity identityAtlasHom identityInsertion preserveIdentityOwnedMap preserveIdentityOwnedPreimage
    preserveIdentityWitness preserveIdentityMembership
    preserveIdentityHomMap preserveIdentityPreimageMembership)

{-@ preserveIdentityOwnedMap :: source:OwnedTransposalElement a s d
      -> {result:OwnedTransposalElement a s d |
           ownedTransposalElementOwner result == ownedTransposalElementOwner source
           && ownedTransposalElementRaw result == applyInsertion identityInsertion (ownedTransposalElementRaw source)} @-}
preserveIdentityOwnedMap :: OwnedTransposalElement a s d -> OwnedTransposalElement a s d
preserveIdentityOwnedMap source = identityInsertionApply (ownedTransposalElementRaw source) `seq` source

{-@ preserveIdentityOwnedPreimage :: target:OwnedTransposalElement a s d
      -> {result:Maybe ({source:OwnedTransposalElement a s d |
           ownedTransposalElementOwner source == ownedTransposalElementOwner target}) |
           ownedTransposalPreimageRaw result == preimage identityInsertion (ownedTransposalElementRaw target)} @-}
preserveIdentityOwnedPreimage :: OwnedTransposalElement a s d -> Maybe (OwnedTransposalElement a s d)
preserveIdentityOwnedPreimage target = identityInsertionApply (ownedTransposalElementRaw target) `seq` Just target

{-@ reflect preserveIdentityWitness @-}
preserveIdentityWitness :: AtlasWitness object -> AtlasWitness object
preserveIdentityWitness witness = witness

{-@ preserveIdentityMembership :: witness:AtlasWitness object
      -> source:{AtlasTransposalElement object | transposalWitnessElementValid witness source}
      -> {transposalWitnessElementValid (preserveIdentityWitness witness)
           (applyInsertion identityInsertion source)} @-}
preserveIdentityMembership :: AtlasWitness object -> AtlasTransposalElement object -> ()
preserveIdentityMembership _ source = identityInsertionApply source

-- ALIGN: ATLAS-TRANSPOSAL-IDENTITY-PREIMAGE-VALIDITY.
{-@ preserveIdentityPreimageMembership :: witness:AtlasWitness object
      -> target:AtlasTransposalElement object
      -> source:{AtlasTransposalElement object | preimage identityInsertion target == Just source}
      -> {transposalWitnessElementValid (preserveIdentityWitness witness) target
           => transposalWitnessElementValid witness source} @-}
preserveIdentityPreimageMembership :: AtlasWitness object
  -> AtlasTransposalElement object -> AtlasTransposalElement object -> ()
preserveIdentityPreimageMembership _ target _ =
  identityInsertionApply target `seq` insertionLeftInverse identityInsertion target

-- ALIGN: ATLAS-TRANSPOSAL-IDENTITY-AGREEMENT.
{-@ preserveIdentityHomMap :: witness:AtlasWitness object
      -> source:{AtlasTransposalElement object | transposalWitnessElementValid witness source}
      -> {applyInsertion identityInsertion source == mapAtlasHomObject witness identityAtlasHom source} @-}
preserveIdentityHomMap :: AtlasWitness object -> AtlasTransposalElement object -> ()
preserveIdentityHomMap witness source =
  identityInsertionApply source `seq`
  materializeAtlasHom witness identityAtlasHom `seq`
  identityAtlasHomObject witness identityAtlasHom source `seq`
  transposalElementsEqual source (mapAtlasHomObject witness identityAtlasHom source)

-- | Observe identity on every raw input, without an owning-domain premise.
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-IDENTITY-CALLBACKS.
{-@ identityAtlasTransposalRetains
      :: identity:{AtlasTransposal object object | identity == identityAtlasTransposal}
      -> source:AtlasTransposalElement object
      -> {mapAtlasTransposalObject identity source == source
           && atlasTransposalPreimage identity source == Just source
           && atlasTransposalPathValid identity source} @-}
identityAtlasTransposalRetains :: AtlasTransposal object object -> AtlasTransposalElement object -> ()
identityAtlasTransposalRetains identity source =
  identityInsertionApply source `seq` insertionLeftInverse identityInsertion source

-- | Compose transposals in categorical order. Their partial preimages compose
-- in the reverse order, and the two left-inverse certificates establish the
-- certificate of the composite.
-- ALIGN: ATLAS-TRANSPOSAL-COMPOSITION.
{-@ reflect composeAtlasTransposals @-}
composeAtlasTransposals
  :: AtlasTransposal middle target
  -> AtlasTransposal source middle
  -> AtlasTransposal source target
composeAtlasTransposals = CompositeAtlasTransposal

-- | Observe the complete owner summary without supplying raw elements.
-- ALIGN: ATLAS-TRANSPOSAL-COMPOSITION-OWNERS.
{-@ atlasTransposalCompositionOwners :: second:AtlasTransposal middle target -> first:AtlasTransposal source middle
      -> {atlasTransposalSourceOwner (composeAtlasTransposals second first)
             == (if atlasTransposalSourceOwner first == Nothing then atlasTransposalSourceOwner second else atlasTransposalSourceOwner first)
           && atlasTransposalTargetOwner (composeAtlasTransposals second first)
             == (if atlasTransposalTargetOwner second == Nothing then atlasTransposalTargetOwner first else atlasTransposalTargetOwner second)
           && (atlasTransposalOwnersCompatible (composeAtlasTransposals second first)
             <=> (atlasTransposalOwnersCompatible first && atlasTransposalOwnersCompatible second
               && (atlasTransposalTargetOwner first == Nothing || atlasTransposalSourceOwner second == Nothing
                 || atlasTransposalTargetOwner first == atlasTransposalSourceOwner second)))} @-}
atlasTransposalCompositionOwners :: AtlasTransposal middle target -> AtlasTransposal source middle -> ()
atlasTransposalCompositionOwners second first =
  case (atlasTransposalSourceOwner first, atlasTransposalTargetOwner second) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()

-- | Reassociation preserves compatibility even across identity-only subtrees.
-- ALIGN: ATLAS-TRANSPOSAL-OWNER-ASSOCIATIVITY.
{-@ atlasTransposalOwnersAssociativity :: third:AtlasTransposal next target
      -> second:AtlasTransposal middle next -> first:AtlasTransposal source middle
      -> {atlasTransposalSourceOwner (composeAtlasTransposals third (composeAtlasTransposals second first))
             == atlasTransposalSourceOwner (composeAtlasTransposals (composeAtlasTransposals third second) first)
           && atlasTransposalTargetOwner (composeAtlasTransposals third (composeAtlasTransposals second first))
             == atlasTransposalTargetOwner (composeAtlasTransposals (composeAtlasTransposals third second) first)
           && (atlasTransposalOwnersCompatible (composeAtlasTransposals third (composeAtlasTransposals second first))
             <=> atlasTransposalOwnersCompatible (composeAtlasTransposals (composeAtlasTransposals third second) first))} @-}
atlasTransposalOwnersAssociativity :: AtlasTransposal next target -> AtlasTransposal middle next
  -> AtlasTransposal source middle -> ()
atlasTransposalOwnersAssociativity third second first =
  compatibleAssociativity third second first `seq`
  case (atlasTransposalSourceOwner first, atlasTransposalTargetOwner third) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()

{-@ compatibleAssociativity :: third:AtlasTransposal next target
      -> second:AtlasTransposal middle next -> first:AtlasTransposal source middle
      -> {atlasTransposalOwnersCompatible (composeAtlasTransposals third (composeAtlasTransposals second first))
           <=> atlasTransposalOwnersCompatible (composeAtlasTransposals (composeAtlasTransposals third second) first)} @-}
compatibleAssociativity :: AtlasTransposal next target -> AtlasTransposal middle next -> AtlasTransposal source middle -> ()
compatibleAssociativity _ second _ =
  atlasTransposalOwnersEmpty second `seq`
  case (atlasTransposalSourceOwner second, atlasTransposalTargetOwner second) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()

-- | Compose owner evidence for the existing syntax operation. The second
-- subtree starts at the actual target witness recovered from the first.
-- ALIGN: ATLAS-TRANSPOSAL-OWNER-COMPATIBLE-COMPOSITION.
{-@ atlasTransposalComposeOwned :: witness:AtlasWitness source
      -> first:{AtlasTransposal source middle | atlasTransposalOwnersCompatible first
           && (atlasTransposalSourceOwner first == Nothing
                || atlasTransposalSourceOwner first == Just (atlasWitnessOwner witness))}
      -> second:{AtlasTransposal middle target | atlasTransposalOwnersCompatible second
           && (atlasTransposalSourceOwner second == Nothing
                || atlasTransposalSourceOwner second == Just (atlasWitnessOwner (atlasTransposalTargetWitness witness first)))}
      -> {atlasTransposalOwnersCompatible (composeAtlasTransposals second first)
           && (atlasTransposalSourceOwner (composeAtlasTransposals second first) == Nothing
                || atlasTransposalSourceOwner (composeAtlasTransposals second first) == Just (atlasWitnessOwner witness))} @-}
atlasTransposalComposeOwned :: AtlasWitness source -> AtlasTransposal source middle -> AtlasTransposal middle target -> ()
atlasTransposalComposeOwned witness first _ =
  atlasTransposalOwnersEmpty first `seq` atlasTransposalTargetWitness witness first `seq` ()

-- | Preserve both raw callbacks and the exact stage-acceptance condition.
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-COMPOSITION-CALLBACKS.
{-@ composeAtlasTransposalsRetains
      :: second:AtlasTransposal middle target -> first:AtlasTransposal source middle
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {mapAtlasTransposalObject (composeAtlasTransposals second first) sourceElement
             == mapAtlasTransposalObject second (mapAtlasTransposalObject first sourceElement)
           && atlasTransposalPreimage (composeAtlasTransposals second first) targetElement
             == composePartialInverses (atlasTransposalPreimage first) (atlasTransposalPreimage second) targetElement
           && (atlasTransposalPathValid (composeAtlasTransposals second first) sourceElement
             <=> (atlasTransposalPathValid first sourceElement
               && atlasTransposalPathValid second (mapAtlasTransposalObject first sourceElement)))} @-}
composeAtlasTransposalsRetains :: AtlasTransposal middle target -> AtlasTransposal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
composeAtlasTransposalsRetains second first source target =
  composeAtlasTransposals second first `seq`
    case atlasTransposalPreimage second target of
      Nothing -> ()
      Just _ -> ()

-- | Atlas transposals form a category with all Atlas objects and only the
-- point-injective Atlas arrows.
instance Category AtlasTransposal where
  id = identityAtlasTransposal
  (.) = composeAtlasTransposals

-- | Symbolic identity preserves raw execution and retained endpoint owners.
-- ALIGN: ATLAS-TRANSPOSAL-LEFT-IDENTITY.
{-@ atlasTransposalLeftIdentity :: identity:{AtlasTransposal target target | identity == identityAtlasTransposal}
      -> arrow:AtlasTransposal source target
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {mapAtlasTransposalObject (composeAtlasTransposals identity arrow) sourceElement == mapAtlasTransposalObject arrow sourceElement
           && atlasTransposalPreimage (composeAtlasTransposals identity arrow) targetElement == atlasTransposalPreimage arrow targetElement
           && (atlasTransposalPathValid (composeAtlasTransposals identity arrow) sourceElement <=> atlasTransposalPathValid arrow sourceElement)
           && atlasTransposalSourceOwner (composeAtlasTransposals identity arrow) == atlasTransposalSourceOwner arrow
           && atlasTransposalTargetOwner (composeAtlasTransposals identity arrow) == atlasTransposalTargetOwner arrow} @-}
atlasTransposalLeftIdentity :: AtlasTransposal target target -> AtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
atlasTransposalLeftIdentity identity arrow source target =
  identityAtlasTransposalRetains identity (mapAtlasTransposalObject arrow source) `seq`
  identityAtlasTransposalRetains identity target `seq`
  case atlasTransposalSourceOwner arrow of
    Nothing -> ()
    Just _ -> ()

-- | Symbolic identity preserves raw execution and retained endpoint owners.
-- ALIGN: ATLAS-TRANSPOSAL-RIGHT-IDENTITY.
{-@ atlasTransposalRightIdentity :: identity:{AtlasTransposal source source | identity == identityAtlasTransposal}
      -> arrow:AtlasTransposal source target
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {mapAtlasTransposalObject (composeAtlasTransposals arrow identity) sourceElement == mapAtlasTransposalObject arrow sourceElement
           && atlasTransposalPreimage (composeAtlasTransposals arrow identity) targetElement == atlasTransposalPreimage arrow targetElement
           && (atlasTransposalPathValid (composeAtlasTransposals arrow identity) sourceElement <=> atlasTransposalPathValid arrow sourceElement)
           && atlasTransposalSourceOwner (composeAtlasTransposals arrow identity) == atlasTransposalSourceOwner arrow
           && atlasTransposalTargetOwner (composeAtlasTransposals arrow identity) == atlasTransposalTargetOwner arrow} @-}
atlasTransposalRightIdentity :: AtlasTransposal source source -> AtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
atlasTransposalRightIdentity identity arrow source target =
  identityAtlasTransposalRetains identity source `seq`
  case atlasTransposalTargetOwner arrow of
    Nothing -> inverseIdentity
    Just _ -> inverseIdentity
  where
    inverseIdentity = case atlasTransposalPreimage arrow target of
      Nothing -> ()
      Just value -> identityAtlasTransposalRetains identity value

-- | Regrouping syntax preserves both raw callbacks, domains, and endpoint owners.
-- ALIGN: ATLAS-TRANSPOSAL-ASSOCIATIVITY.
{-@ atlasTransposalAssociativity :: third:AtlasTransposal next target
      -> second:AtlasTransposal middle next -> first:AtlasTransposal source middle
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {mapAtlasTransposalObject (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement == mapAtlasTransposalObject (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement
           && atlasTransposalPreimage (composeAtlasTransposals third (composeAtlasTransposals second first)) targetElement == atlasTransposalPreimage (composeAtlasTransposals (composeAtlasTransposals third second) first) targetElement
           && (atlasTransposalSourceValid (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement <=> atlasTransposalSourceValid (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement)
           && (atlasTransposalPathValid (composeAtlasTransposals third (composeAtlasTransposals second first)) sourceElement <=> atlasTransposalPathValid (composeAtlasTransposals (composeAtlasTransposals third second) first) sourceElement)
           && atlasTransposalSourceOwner (composeAtlasTransposals third (composeAtlasTransposals second first)) == atlasTransposalSourceOwner (composeAtlasTransposals (composeAtlasTransposals third second) first)
           && atlasTransposalTargetOwner (composeAtlasTransposals third (composeAtlasTransposals second first)) == atlasTransposalTargetOwner (composeAtlasTransposals (composeAtlasTransposals third second) first)} @-}
atlasTransposalAssociativity :: AtlasTransposal next target -> AtlasTransposal middle next
  -> AtlasTransposal source middle -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
atlasTransposalAssociativity third second first _ target =
  atlasTransposalPreimageAssociativity third second first target `seq`
    atlasTransposalOwnersAssociativity third second first

{-@ atlasTransposalPreimageAssociativity :: third:AtlasTransposal next target
      -> second:AtlasTransposal middle next -> first:AtlasTransposal source middle
      -> targetElement:AtlasTransposalElement target
      -> {atlasTransposalPreimage (composeAtlasTransposals third (composeAtlasTransposals second first)) targetElement
           == atlasTransposalPreimage (composeAtlasTransposals (composeAtlasTransposals third second) first) targetElement} @-}
atlasTransposalPreimageAssociativity :: AtlasTransposal next target -> AtlasTransposal middle next
  -> AtlasTransposal source middle -> AtlasTransposalElement target -> ()
atlasTransposalPreimageAssociativity third second _ target =
  case atlasTransposalPreimage third target of
    Nothing -> ()
    Just middle -> case atlasTransposalPreimage second middle of
      Nothing -> ()
      Just _ -> ()

-- | Native execution agrees with the included Hom on accepted owning elements.
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-HOM-OBJECT.
{-@ atlasTransposalHomObjects :: witness:AtlasWitness source
      -> arrow:{AtlasTransposal source target | atlasTransposalOwnersCompatible arrow
           && (atlasTransposalSourceOwner arrow == Nothing
                || atlasTransposalSourceOwner arrow == Just (atlasWitnessOwner witness))}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapAtlasTransposalObject arrow source == mapAtlasHomObject witness (atlasTransposalHom arrow) source} @-}
atlasTransposalHomObjects :: AtlasWitness source -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
atlasTransposalHomObjects witness (PrimitiveAtlasTransposal _ _ agrees) source = agrees witness source
atlasTransposalHomObjects witness (IdentityAtlasTransposal identity) source = identityMapAgrees identity witness source
atlasTransposalHomObjects witness (CompositeAtlasTransposal second first) source =
  atlasTransposalOwnersEmpty first `seq`
  atlasTransposalHomOwned witness first `seq`
  atlasTransposalOwnedPath witness first source `seq`
  atlasTransposalMapValid witness first source `seq`
  let nativeMiddle = atlasTransposalTargetWitness witness first
      homMiddle = targetAtlasWitness witness (atlasTransposalHom first)
  in atlasWitnessOwnersEqual nativeMiddle homMiddle `seq`
     atlasTransposalHomOwned nativeMiddle second `seq`
     atlasTransposalHomObjects witness first source `seq`
     atlasTransposalHomObjects nativeMiddle second (mapAtlasTransposalObject first source) `seq`
     atlasHomCompositionObjects witness (atlasTransposalHom first) (atlasTransposalHom second) source

-- | The canonical native identity and its included Hom agree on owning elements.
-- ALIGN: ATLAS-TRANSPOSAL-IDENTITY-HOM-OBJECT.
{-@ identityAtlasTransposalHomObject :: witness:AtlasWitness object
      -> identity:{AtlasTransposal object object | identity == identityAtlasTransposal}
      -> source:{AtlasTransposalElement object | transposalWitnessElementValid witness source}
      -> {transposalElementSource (mapAtlasTransposalObject identity source)
           == transposalElementSource (mapAtlasHomObject witness (atlasTransposalHom identity) source)} @-}
identityAtlasTransposalHomObject :: AtlasWitness object -> AtlasTransposal object object -> AtlasTransposalElement object -> ()
identityAtlasTransposalHomObject witness identity source = case identity of
  IdentityAtlasTransposal evidence -> identityMapAgrees evidence witness source
  PrimitiveAtlasTransposal _ _ _ -> ()
  CompositeAtlasTransposal _ _ -> ()
