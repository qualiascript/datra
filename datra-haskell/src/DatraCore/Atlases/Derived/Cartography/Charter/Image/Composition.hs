{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Complete native composition images at the actual Charter owners.
module Charter.Image.Composition (chartCompositeOwners, nativeCompositionImage) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality (..), AtlasHom, AtlasWitness
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasWitness, atlasWitnessOwner, atlasOwner, composeAtlasHoms )
import Atlas.Witness (atlasWitnessOwnersEqual)
import Atlas.Materialization
  ( materializeAtlasHom, targetAtlasWitness, symbolicHomTargetMatches, homTargetOwner )
import Atlas.Materialization.Index
  ( materializeAtlasObjectHom, materializedMorphismIdentity, materializedMorphismIdentityAgrees )
import Atlas.Morphism.Data (AtlasMorphism)
import AtlasTransposal (atlasTransposalTargetWitness, atlasTransposalCompositionOwners)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalHom, atlasTransversalHomOwned, atlasTransversalTransposal
  , composeAtlasTransversals, atlasTransversalHomComposition
  , atlasTransversalComposeOwned, atlasTransversalComposeCoverageOwned )
import AtlasTransversal.Image.Payload (TransversalImage, transversalImageValid)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Symbolic (symbolicCompositeTransversalImage)
import Charter.Map.Ownership (chartMapMorphismOwners)

-- Keep projected witness indices opaque while comparing complete owners.
{-@ nativeWitnessOwnersEqual :: first:AtlasWitness object
      -> second:{AtlasWitness object | atlasWitnessOwner second == atlasWitnessOwner first}
      -> {first == second} @-}
nativeWitnessOwnersEqual :: forall object. AtlasWitness object -> AtlasWitness object -> ()
nativeWitnessOwnersEqual = atlasWitnessOwnersEqual @object
  @(AtlasObjectAtlasScope object) @(AtlasObjectPaginationScope object) @(AtlasObjectCellData object)

-- The middle owner is recovered from the first native arrow, then identified
-- with the actual supplied owner before the second arrow is admitted.
{-@ chartCompositeOwners :: sourceAtlas:Atlas sa ss sd so sf
      -> middleAtlas:Atlas ma ms md mo mf -> targetAtlas:Atlas ta ts td to tf
      -> first:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness middleAtlas) first}
      -> second:{AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness middleAtlas) (atlasWitness targetAtlas) second}
      -> {CharterMorphismOwned sourceAtlas middleAtlas first
           && CharterMorphismOwned middleAtlas targetAtlas second
           && CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness targetAtlas)
                (composeAtlasTransversals second first)
           && CharterMorphismOwned sourceAtlas targetAtlas (composeAtlasTransversals second first)} @-}
chartCompositeOwners :: Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) -> ()
chartCompositeOwners sourceAtlas middleAtlas targetAtlas first second =
  let witness = atlasWitness sourceAtlas
      middleWitness = atlasWitness middleAtlas
      firstNative = atlasTransversalTransposal first
      secondNative = atlasTransversalTransposal second
  in witness `seq` middleWitness `seq` atlasWitness targetAtlas `seq`
     chartMapMorphismOwners sourceAtlas middleAtlas first `seq`
     chartMapMorphismOwners middleAtlas targetAtlas second `seq`
     atlasTransposalTargetWitness witness firstNative `seq`
     nativeWitnessOwnersEqual (atlasTransposalTargetWitness witness firstNative) middleWitness `seq`
     atlasTransversalComposeOwned witness first second `seq`
     atlasTransversalComposeCoverageOwned sourceAtlas first second `seq`
     atlasTransposalCompositionOwners secondNative firstNative `seq`
     composeAtlasTransversals second first `seq`
     chartMapMorphismOwners sourceAtlas targetAtlas (composeAtlasTransversals second first)

-- Transport the whole checked law before applying raw carrier arguments.
-- All three materializations retain the entire morphism, including inverses.
{-@ type MaterializedCompositionLaw source middle target sa ss sd so sf ma ms md mo mf ta ts td to tf =
      first:AtlasHom source middle -> second:AtlasHom middle target
      -> witness:{AtlasWitness source | SymbolicHomOwned witness first
           && SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> sourceAtlas:{Atlas sa ss sd so sf | atlasOwner sourceAtlas == atlasWitnessOwner witness}
      -> middleAtlas:{Atlas ma ms md mo mf | atlasOwner middleAtlas == homTargetOwner witness first}
      -> targetAtlas:{Atlas ta ts td to tf | atlasOwner targetAtlas == homTargetOwner (targetAtlasWitness witness first) second}
      -> firstMorphism:{AtlasMorphism sa ma ss ms sd md |
           materializedMorphismIdentity firstMorphism == materializedMorphismIdentity (materializeAtlasHom witness first)}
      -> secondMorphism:{AtlasMorphism ma ta ms ts md td |
           materializedMorphismIdentity secondMorphism == materializedMorphismIdentity (materializeAtlasHom (targetAtlasWitness witness first) second)}
      -> compositeMorphism:{AtlasMorphism sa ta ss ts sd td |
           materializedMorphismIdentity compositeMorphism == materializedMorphismIdentity (materializeAtlasHom witness (composeAtlasHoms second first))}
      -> input:{TransversalImage ss sd | transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas targetAtlas compositeMorphism input
           == mapMaterializedTransversalImage middleAtlas targetAtlas secondMorphism
                (mapMaterializedTransversalImage sourceAtlas middleAtlas firstMorphism input)} @-}
{-@ data MaterializedCompositionProof source middle target sa ss sd so sf ma ms md mo mf ta ts td to tf = MaterializedCompositionProof
      { materializedCompositionLaw :: MaterializedCompositionLaw source middle target sa ss sd so sf ma ms md mo mf ta ts td to tf } @-}
data MaterializedCompositionProof source middle target sa ss sd so sf ma ms md mo mf ta ts td to tf = MaterializedCompositionProof
  { materializedCompositionLaw :: AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
      -> Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
      -> AtlasMorphism sa ma ss ms sd md -> AtlasMorphism ma ta ms ts md td
      -> AtlasMorphism sa ta ss ts sd td -> TransversalImage ss sd -> () }

-- Construct the refined record while nominal objects remain abstract; only
-- then transport the record, so casts cannot erase the function's contract.
materializedCompositionProof :: forall source middle target so sf mo mf to tf.
  MaterializedCompositionProof source middle target
       (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
       (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
materializedCompositionProof = MaterializedCompositionProof
  (materializedCompositionImage @source @middle @target @so @sf @mo @mf @to @tf)

indexedCompositionProof :: forall source middle target sa ss sd so sf ma ms md mo mf ta ts td to tf.
  AtlasObjectEquality source sa ss sd -> AtlasObjectEquality middle ma ms md
  -> AtlasObjectEquality target ta ts td -> MaterializedCompositionProof source middle target sa ss sd so sf ma ms md mo mf ta ts td to tf
indexedCompositionProof AtlasObjectEquality AtlasObjectEquality AtlasObjectEquality =
  (materializedCompositionProof @source @middle @target @so @sf @mo @mf @to @tf :: MaterializedCompositionProof source middle target
       (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
       (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf)

{-@ materializedCompositionImage :: MaterializedCompositionLaw source middle target
       (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
       (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf @-}
materializedCompositionImage :: forall source middle target so sf mo mf to tf. AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope middle)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope middle)
       (AtlasObjectCellData source) (AtlasObjectCellData middle)
  -> AtlasMorphism (AtlasObjectAtlasScope middle) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope middle) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData middle) (AtlasObjectCellData target)
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target)
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
materializedCompositionImage first second witness sourceAtlas middleAtlas targetAtlas
    firstMorphism secondMorphism compositeMorphism input =
  materializeAtlasHom witness first `seq`
  materializeAtlasHom (targetAtlasWitness witness first) second `seq`
  materializeAtlasHom witness (composeAtlasHoms second first) `seq`
  materializedMorphismIdentityAgrees firstMorphism (materializeAtlasHom witness first) `seq`
  materializedMorphismIdentityAgrees secondMorphism (materializeAtlasHom (targetAtlasWitness witness first) second) `seq`
  materializedMorphismIdentityAgrees compositeMorphism (materializeAtlasHom witness (composeAtlasHoms second first)) `seq`
  symbolicCompositeTransversalImage first second witness sourceAtlas middleAtlas targetAtlas input

-- ALIGN: CHARTER-NATIVE-COMPOSITION-IMAGE.
{-@ nativeCompositionImage :: sourceAtlas:Atlas sa ss sd so sf
      -> middleAtlas:Atlas ma ms md mo mf -> targetAtlas:Atlas ta ts td to tf
      -> first:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness middleAtlas) first}
      -> second:{AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness middleAtlas) (atlasWitness targetAtlas) second}
      -> input:{TransversalImage ss sd | transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas targetAtlas
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (composeAtlasTransversals second first))) input
           == mapMaterializedTransversalImage middleAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness middleAtlas) (atlasTransversalHom second))
                (mapMaterializedTransversalImage sourceAtlas middleAtlas
                  (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom first)) input)} @-}
nativeCompositionImage :: Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> TransversalImage ss sd -> ()
nativeCompositionImage sourceAtlas middleAtlas targetAtlas first second input =
  let witness = atlasWitness sourceAtlas
      middleWitness = atlasWitness middleAtlas
      firstHom = atlasTransversalHom first
      secondHom = atlasTransversalHom second
      compositeHom = atlasTransversalHom (composeAtlasTransversals second first)
  in chartCompositeOwners sourceAtlas middleAtlas targetAtlas first second `seq`
     atlasTransversalHomOwned witness first `seq`
     atlasTransversalHomOwned middleWitness second `seq`
     atlasTransposalTargetWitness witness (atlasTransversalTransposal first) `seq`
     symbolicHomTargetMatches witness firstHom `seq`
     nativeWitnessOwnersEqual (targetAtlasWitness witness firstHom) middleWitness `seq`
     atlasTransversalHomComposition second first `seq`
     let firstMorphism = materializeAtlasObjectHom witness firstHom
         secondMorphism = materializeAtlasObjectHom middleWitness secondHom
         compositeMorphism = materializeAtlasObjectHom witness compositeHom
     in firstMorphism `seq` secondMorphism `seq` compositeMorphism `seq`
        case indexedCompositionProof AtlasObjectEquality AtlasObjectEquality AtlasObjectEquality of
          MaterializedCompositionProof law ->
            law firstHom secondHom witness sourceAtlas middleAtlas targetAtlas
              firstMorphism secondMorphism compositeMorphism input

