{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Eliminate a retained covered action with its complete materialized image.
-- Transport the whole consumer before exposing its dependent callback.
module AtlasTransversal.CoveredAction.Consumer
  ( CoveredActionConsumer, coveredActionConsumer
  , coveredConsumerSource, coveredConsumerTarget, coveredConsumerMorphism
  , transportCoveredConsumer, nativeCoveredConsumer
  , useIdentityCoveredAction, useMappedCoveredAction
  , coveredActionWitnessAgrees ) where

import Atlas
  ( Atlas, AtlasHom, AtlasObject, AtlasObjectEquality (..)
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, atlasOwner )
import Atlas.Morphism.Data (AtlasMorphism)
import Atlas.Materialization.Index (materializedMorphismIdentity, materializedMorphismIdentityAgrees)
import Atlas.Materialization (materializeAtlasHom, morphismSourceOwner, morphismTargetOwner)
import Atlas.Witness (AtlasOwner, AtlasWitness, atlasWitnessOwner, atlasWitnessOwnersEqual)
import AtlasCoveredPageElement (CoveredPageElement, coveredPageElementValid, coveredPageElementOwnersAgree)
import AtlasTransversal.CoveredAction (CoveredActionData (..), coveredTransversalImageValid)
import AtlasTransversal.Image.Payload (coveredTransversalImage, normalizeTransversalImage)
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, materializedTransversalImageOwners, materializedIdentityTransversalImage )

{-@ predicate CoveredImageAgrees S T M INPUT OUTPUT =
      normalizeTransversalImage T (coveredTransversalImage OUTPUT)
        == mapMaterializedTransversalImage S T M (coveredTransversalImage INPUT) @-}

type role CoveredActionConsumer nominal nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data CoveredActionConsumer sa ss sd so sf ta ts td result = CoveredActionConsumer
      { coveredConsumerSource :: Atlas sa ss sd so sf
      , coveredConsumerTarget :: AtlasOwner
      , coveredConsumerMorphism :: AtlasMorphism sa ta ss ts sd td
      , coveredConsumerUse :: forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == coveredConsumerTarget}
          -> ({source:CoveredPageElement sa ss sd | coveredPageElementValid coveredConsumerSource source}
               -> {image:CoveredPageElement ta ts td | coveredPageElementValid owner image
                    && CoveredImageAgrees coveredConsumerSource owner coveredConsumerMorphism source image})
          -> result
      } @-}
data CoveredActionConsumer sa ss sd so sf ta ts td result = CoveredActionConsumer
  { coveredConsumerSource :: Atlas sa ss sd so sf
  , coveredConsumerTarget :: AtlasOwner
  , coveredConsumerMorphism :: AtlasMorphism sa ta ss ts sd td
  , coveredConsumerUse :: forall o f. Atlas ta ts td o f
      -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td) -> result
  }

-- | Keep the callback's result contract explicit at package construction.
{-@ coveredActionConsumer :: forall <p :: result -> Bool>.
      source:Atlas sa ss sd so sf -> target:AtlasOwner
      -> morphism:AtlasMorphism sa ta ss ts sd td
      -> (forall o f. owner:{Atlas ta ts td o f | atlasOwner owner == target}
           -> ({input:CoveredPageElement sa ss sd | coveredPageElementValid source input}
                -> {output:CoveredPageElement ta ts td | coveredPageElementValid owner output
                     && CoveredImageAgrees source owner morphism input output})
           -> result<p>)
      -> {consumer:CoveredActionConsumer sa ss sd so sf ta ts td (result<p>) |
           coveredConsumerSource consumer == source && coveredConsumerTarget consumer == target
           && coveredConsumerMorphism consumer == morphism} @-}
coveredActionConsumer :: Atlas sa ss sd so sf -> AtlasOwner -> AtlasMorphism sa ta ss ts sd td
  -> (forall o f. Atlas ta ts td o f
       -> (CoveredPageElement sa ss sd -> CoveredPageElement ta ts td) -> result)
  -> CoveredActionConsumer sa ss sd so sf ta ts td result
coveredActionConsumer source target morphism use =
  CoveredActionConsumer source target morphism (\owner forward -> use owner forward)

-- ALIGN: ATLAS-COVERED-CONSUMER-TARGET-TRANSPORT.
{-@ transportCoveredConsumer :: forall <p :: result -> Bool>. AtlasObjectEquality (AtlasObject ta ts td) ta2 ts2 td2
      -> consumer:CoveredActionConsumer sa ss sd so sf ta ts td (result<p>)
      -> {transported:CoveredActionConsumer sa ss sd so sf ta2 ts2 td2 (result<p>) |
           coveredConsumerSource transported == coveredConsumerSource consumer
           && coveredConsumerTarget transported == coveredConsumerTarget consumer
           && materializedMorphismIdentity (coveredConsumerMorphism transported) == materializedMorphismIdentity (coveredConsumerMorphism consumer)
           && morphismSourceOwner (coveredConsumerMorphism transported) == morphismSourceOwner (coveredConsumerMorphism consumer)
           && morphismTargetOwner (coveredConsumerMorphism transported) == morphismTargetOwner (coveredConsumerMorphism consumer)
           && (morphismIsIdentity (coveredConsumerMorphism transported) <=> morphismIsIdentity (coveredConsumerMorphism consumer))
           && (morphismOwnersCompatible (coveredConsumerMorphism transported) <=> morphismOwnersCompatible (coveredConsumerMorphism consumer))} @-}
transportCoveredConsumer
  :: forall sa ss sd so sf ta ts td result ta2 ts2 td2.
     AtlasObjectEquality (AtlasObject ta ts td) ta2 ts2 td2
  -> CoveredActionConsumer sa ss sd so sf ta ts td result
  -> CoveredActionConsumer sa ss sd so sf ta2 ts2 td2 result
transportCoveredConsumer AtlasObjectEquality consumer =
  (consumer :: CoveredActionConsumer sa ss sd so sf ta ts td result)

-- ALIGN: ATLAS-COVERED-CONSUMER-NATIVE-TRANSPORT.
{-@ nativeCoveredConsumer :: forall <p :: result -> Bool>. AtlasObjectEquality source sa ss sd
      -> AtlasObjectEquality target ta ts td
      -> consumer:CoveredActionConsumer sa ss sd so sf ta ts td (result<p>)
      -> {native:CoveredActionConsumer (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) (result<p>) |
           atlasOwner (coveredConsumerSource native) == atlasOwner (coveredConsumerSource consumer)
           && coveredConsumerTarget native == coveredConsumerTarget consumer
           && materializedMorphismIdentity (coveredConsumerMorphism native) == materializedMorphismIdentity (coveredConsumerMorphism consumer)} @-}
nativeCoveredConsumer :: forall source target sa ss sd so sf ta ts td result.
  AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> CoveredActionConsumer sa ss sd so sf ta ts td result
  -> CoveredActionConsumer (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) result
nativeCoveredConsumer AtlasObjectEquality AtlasObjectEquality consumer =
  (consumer :: CoveredActionConsumer sa ss sd so sf ta ts td result)

{-@ predicate IdentityCoveredConsumer C =
      coveredConsumerTarget C == atlasOwner (coveredConsumerSource C)
      && morphismIsIdentity (coveredConsumerMorphism C)
      && morphismOwnersCompatible (coveredConsumerMorphism C)
      && morphismSourceOwner (coveredConsumerMorphism C) == atlasOwner (coveredConsumerSource C)
      && morphismTargetOwner (coveredConsumerMorphism C) == atlasOwner (coveredConsumerSource C) @-}

-- ALIGN: ATLAS-COVERED-CONSUMER-IDENTITY-ELIMINATION.
{-@ useIdentityCoveredAction :: forall <p :: result -> Bool>. consumer:{CoveredActionConsumer a s d o f a s d (result<p>) |
      IdentityCoveredConsumer consumer} -> result<p> @-}
useIdentityCoveredAction :: CoveredActionConsumer a s d o f a s d result -> result
useIdentityCoveredAction consumer@(CoveredActionConsumer owner _ _ use) =
  use owner (identityCoveredConsumerMap consumer)

{-@ identityCoveredConsumerMap :: consumer:{CoveredActionConsumer a s d o f a s d result | IdentityCoveredConsumer consumer}
      -> source:{CoveredPageElement a s d | coveredPageElementValid (coveredConsumerSource consumer) source}
      -> {image:CoveredPageElement a s d | image == source
           && CoveredImageAgrees (coveredConsumerSource consumer) (coveredConsumerSource consumer) (coveredConsumerMorphism consumer) source image} @-}
identityCoveredConsumerMap :: CoveredActionConsumer a s d o f a s d result
  -> CoveredPageElement a s d -> CoveredPageElement a s d
identityCoveredConsumerMap consumer source =
  coveredTransversalImageValid (coveredConsumerSource consumer) source `seq`
  materializedIdentityTransversalImage (coveredConsumerSource consumer) (coveredConsumerMorphism consumer)
    (coveredTransversalImage source) `seq` source

{-@ predicate CoveredConsumerMatches C A =
      atlasOwner (coveredActionSource A) == atlasOwner (coveredConsumerSource C)
      && atlasOwner (coveredActionOwner A) == coveredConsumerTarget C
      && materializedMorphismIdentity (coveredConsumerMorphism C)
           == materializedMorphismIdentity (materializeAtlasHom (coveredActionWitness A) (coveredActionHom A)) @-}

-- | Compare witnesses at nominal indices before a caller's raw carriers can
-- specialize the witness representation through type-family casts.
{-@ coveredActionWitnessAgrees :: witness:AtlasWitness source
      -> action:{CoveredActionData source target so sf to tf |
           atlasOwner (coveredActionSource action) == atlasWitnessOwner witness}
      -> {witness == coveredActionWitness action} @-}
coveredActionWitnessAgrees :: AtlasWitness source -> CoveredActionData source target so sf to tf -> ()
coveredActionWitnessAgrees witness action = atlasWitnessOwnersEqual witness (coveredActionWitness action)

-- ALIGN: ATLAS-COVERED-CONSUMER-MAPPED-ELIMINATION.
{-@ useMappedCoveredAction :: forall <p :: result -> Bool>. consumer:CoveredActionConsumer (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) (result<p>)
      -> action:{CoveredActionData source target so2 sf2 to tf | CoveredConsumerMatches consumer action}
      -> result<p> @-}
useMappedCoveredAction :: CoveredActionConsumer (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) result
  -> CoveredActionData source target so2 sf2 to tf -> result
useMappedCoveredAction consumer@(CoveredActionConsumer _ _ _ use) action =
  use (coveredActionOwner action) (mappedCoveredConsumerMap consumer action)

{-@ mappedCoveredConsumerMap :: consumer:CoveredActionConsumer (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) result
      -> action:{CoveredActionData source target so2 sf2 to tf | CoveredConsumerMatches consumer action}
      -> source:{CoveredPageElement (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) | coveredPageElementValid (coveredConsumerSource consumer) source}
      -> {image:CoveredPageElement (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) |
           coveredPageElementValid (coveredActionOwner action) image
           && CoveredImageAgrees (coveredConsumerSource consumer) (coveredActionOwner action) (coveredConsumerMorphism consumer) source image} @-}
mappedCoveredConsumerMap :: CoveredActionConsumer (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) result
  -> CoveredActionData source target so2 sf2 to tf
  -> CoveredPageElement (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> CoveredPageElement (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
mappedCoveredConsumerMap consumer action source =
  let owner = coveredActionSource action
      target = coveredActionOwner action
      morphism = materializeAtlasHom (coveredActionWitness action) (coveredActionHom action)
  in coveredPageElementOwnersAgree (coveredConsumerSource consumer) owner `seq`
     materializedMorphismIdentityAgrees (coveredConsumerMorphism consumer) morphism `seq`
     coveredTransversalImageValid owner source `seq`
     materializedTransversalImageOwners owner (coveredConsumerSource consumer) target target morphism
       (coveredTransversalImage source) `seq`
     coveredActionMap action source
