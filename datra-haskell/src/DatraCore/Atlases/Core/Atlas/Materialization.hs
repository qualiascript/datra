{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | Endpoint observations of the actual symbolic materialization. These retain
-- complete owners even when nominal object indices alone do not identify them.
module Atlas.Materialization
  ( atlasMorphism, identityAtlasMorphism, composeAtlasMorphisms, mapSymbolicHomElement, morphismSourceOwner, morphismTargetOwner, homSourceOwner, homTargetOwner
  , atlasMorphismTargetWitness, targetAtlasWitness, materializeAtlasHom
  , atlasMorphismSourceWitness, sourceAtlasWitness
  , symbolicHomSourceOwner, symbolicHomTargetOwner
  , symbolicHomSourceMatches, symbolicHomTargetMatches
  , symbolicHomComposeOwned, symbolicHomOwners, atlasHomFor, identityMorphismObjects
  ) where

import Atlas.Internal (Atlas, normalizeSomeAtlasElement)
{-@ opaque-reflect normalizeSomeAtlasElement @-}
import Atlas.Morphism (AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, mapAtlasMorphismActionElement)
import Atlas.Witness (atlasOwner, atlasWitnessOwner)
import Atlas.Witness.Internal (AtlasWitness, AtlasWitnessData (..), AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData)
import Data.Type.Equality ((:~:) (Refl))
import Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasHom (..), AtlasEquality (..), mapAtlasMorphismObject, mapSymbolicHomElement, morphismSourceOwner, morphismTargetOwner, homSourceOwner, homTargetOwner
  , atlasMorphismTargetWitness, targetAtlasWitness
  , atlasMorphismSourceWitness, sourceAtlasWitness
  , symbolicHomSourceOwner, symbolicHomTargetOwner
  , symbolicHomSourceMatches, symbolicHomTargetMatches
  , symbolicHomComposeOwned, symbolicHomCompositionOwned, symbolicHomJoinMatches, symbolicHomOwners, atlasHomFor, identityMorphismObjects )

-- | Promote the checked action, retaining its owners and complete raw object map.
-- ALIGN: ATLAS-PRIMITIVE-MATERIALIZED-OBJECT.
{-@ opaque-reflect atlasMorphism @-}
{-@ atlasMorphism :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {morphism:AtlasMorphism sa ta ss ts sd td |
           morphismSourceOwner morphism == atlasOwner (atlasMorphismSource action)
           && morphismTargetOwner morphism == atlasOwner (atlasMorphismTarget action)
           && morphismOwnersCompatible morphism && not (morphismIsIdentity morphism)
           && mapAtlasMorphismObject morphism == mapAtlasMorphismActionElement action} @-}
atlasMorphism :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> AtlasMorphism sa ta ss ts sd td
atlasMorphism action = PrimitiveAtlasMorphism action

-- | The coherent identity of a particular Atlas. Its page action is the
-- normalization idempotent, not the raw full-spine identity.
-- ALIGN: ATLAS-IDENTITY-COHERENCE.
-- ALIGN: ATLAS-MATERIALIZED-IDENTITY.
-- ALIGN: ATLAS-MATERIALIZED-IDENTITY-OWNERS.
{-@ identityAtlasMorphism :: owner:Atlas a s d o f
      -> {result:AtlasMorphism a a s s d d |
           morphismSourceOwner result == atlasOwner owner
           && morphismTargetOwner result == atlasOwner owner
           && morphismOwnersCompatible result && morphismIsIdentity result
           && mapAtlasMorphismObject result == normalizeSomeAtlasElement owner} @-}
identityAtlasMorphism
  :: Atlas a s d o f
  -> AtlasMorphism a a s s d d
identityAtlasMorphism owner = IdentityAtlasMorphism owner

-- | Compose in categorical order. Recursive evaluation explicitly retains
-- the middle Atlas coherence, giving Karoubi composition @g . eMiddle . f@.
-- ALIGN: ATLAS-COMPOSE-COHERENCE.
-- ALIGN: ATLAS-MATERIALIZED-COMPOSITION.
-- ALIGN: ATLAS-MATERIALIZED-COMPOSITION-OWNERS.
{-@ composeAtlasMorphisms :: second:AtlasMorphism ma ta ms ts md td
      -> first:AtlasMorphism sa ma ss ms sd md
      -> {result:AtlasMorphism sa ta ss ts sd td |
           morphismSourceOwner result == morphismSourceOwner first
           && morphismTargetOwner result == morphismTargetOwner second
           && not (morphismIsIdentity result)
           && mapAtlasMorphismObject result == mapAtlasMorphismObject (CompositeAtlasMorphism second first)
           && (morphismOwnersCompatible result <=>
             (morphismOwnersCompatible first && morphismOwnersCompatible second
               && morphismTargetOwner first == morphismSourceOwner second))} @-}
composeAtlasMorphisms
  :: AtlasMorphism
       ma ta
       ms ts md td
  -> AtlasMorphism
       sa ma
       ss ms sd md
  -> AtlasMorphism
       sa ta
       ss ts sd td
composeAtlasMorphisms second first = CompositeAtlasMorphism second first


-- | Interpret a symbolic category arrow as the checked semantic morphism for
-- a particular source object. This is where symbolic 'Category.id' becomes
-- 'identityAtlasMorphism', hence the source Atlas's coherence idempotent.
-- ALIGN: ATLAS-FINITE-NORMALIZED-EQUIVALENCE.
-- ALIGN: ATLASHOM-MATERIALIZE-COMPOSE.
-- ALIGN: ATLASHOM-MATERIALIZE.
-- ALIGN: ATLAS-RESTRICT-TALL.
-- ALIGN: ATLAS-TALL-RESTRICT.
-- ALIGN: ATLAS-CONCRETE-IDENTITY.
-- ALIGN: ATLAS-CONCRETE-COMPOSITION.
{-@ opaque-reflect materializeAtlasHom @-}
-- ALIGN: ATLASHOM-MATERIALIZED-OWNERS.
-- ALIGN: ATLASHOM-SYMBOLIC-MATERIALIZATION-COMPATIBLE.
-- ALIGN: ATLASHOM-MATERIALIZED-IDENTITY-CASE.
-- ALIGN: ATLASHOM-PRIMITIVE-MATERIALIZATION.
{-@ materializeAtlasHom :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {morphism:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) |
           mapAtlasMorphismObject morphism == mapSymbolicHomElement witness hom
           && morphismSourceOwner morphism == homSourceOwner witness hom
           && morphismTargetOwner morphism == homTargetOwner witness hom
           && (morphismIsIdentity morphism <=> symbolicHomMaterializesIdentity hom)
           && (symbolicHomPrimitiveMorphism hom == Nothing || symbolicHomPrimitiveMorphism hom == Just morphism)
           && (SymbolicHomOwned witness hom <=> (morphismOwnersCompatible morphism && morphismSourceOwner morphism == atlasWitnessOwner witness))} @-}
materializeAtlasHom
  :: AtlasWitness source
  -> AtlasHom source target
  -> AtlasMorphism
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
materializeAtlasHom (AtlasWitness _ valueAtlas) (IdentityAtlasHom (AtlasEquality Refl)) =
  identityAtlasMorphism valueAtlas
materializeAtlasHom _ (PrimitiveAtlasHom _ _ morphism) = morphism
materializeAtlasHom sourceWitness (CompositeAtlasHom second first) =
  seq (symbolicHomCompositionOwned sourceWitness second first) $
  seq (symbolicHomJoinMatches sourceWitness second first) $
  composeAtlasMorphisms
    (materializeAtlasHom
      (targetAtlasWitness sourceWitness first)
      second)
    (materializeAtlasHom sourceWitness first)

