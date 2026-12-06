{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Preserve entire materialized morphisms across explicit Atlas-object indices.
module Atlas.Materialization.Index
  ( materializeAtlasObjectHom, transportMaterializedMorphism
  , materializedMorphismIdentity, materializedMorphismIdentityAgrees
  , atlasObjectHom, atlasObjectHomMaterializes ) where

import Atlas.Morphism.Internal
  ( AtlasMorphism, AtlasHom, atlasHomFor, materializeAtlasHom
  , morphismSourceOwner, morphismTargetOwner, homSourceOwner, homTargetOwner
  , symbolicHomSourceOwner, symbolicHomTargetOwner )
import Atlas.Witness
  ( AtlasObject, AtlasObjectEquality (..), AtlasObjectAtlasScope
  , AtlasObjectPaginationScope, AtlasObjectCellData, AtlasWitness, atlasWitnessOwner )

-- | Retain the whole morphism across genuinely equal carrier indices. The
-- private wrapper permits a sorted equality observation without exposing a
-- component or inverse at an unrelated type.
data MaterializedMorphismIdentity where
  MaterializedMorphismIdentity :: AtlasMorphism sa ta ss ts sd td -> MaterializedMorphismIdentity

{-@ reflect materializedMorphismIdentity @-}
materializedMorphismIdentity :: AtlasMorphism sa ta ss ts sd td -> MaterializedMorphismIdentity
materializedMorphismIdentity = MaterializedMorphismIdentity

{-@ materializedMorphismIdentityAgrees :: first:AtlasMorphism sa ta ss ts sd td
      -> second:{AtlasMorphism sa ta ss ts sd td | materializedMorphismIdentity second == materializedMorphismIdentity first}
      -> {first == second} @-}
materializedMorphismIdentityAgrees :: AtlasMorphism sa ta ss ts sd td -> AtlasMorphism sa ta ss ts sd td -> ()
materializedMorphismIdentityAgrees _ _ = ()

-- | Specialize the existing materializer to explicit raw Atlas-object indices.
-- Its entire result is retained; no second evaluator or payload conversion is
-- introduced at the public covered-action boundary.
{-@ opaque-reflect materializeAtlasObjectHom @-}
{-@ materializeAtlasObjectHom :: witness:AtlasWitness (AtlasObject sa ss sd)
      -> hom:AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {morphism:AtlasMorphism sa ta ss ts sd td |
           materializedMorphismIdentity morphism == materializedMorphismIdentity (materializeAtlasHom witness hom)
           && morphismSourceOwner morphism == homSourceOwner witness hom
           && morphismTargetOwner morphism == homTargetOwner witness hom
           && (morphismIsIdentity morphism <=> symbolicHomMaterializesIdentity hom)
           && (SymbolicHomOwned witness hom <=> (morphismOwnersCompatible morphism
                && morphismSourceOwner morphism == atlasWitnessOwner witness))} @-}
materializeAtlasObjectHom :: AtlasWitness (AtlasObject sa ss sd)
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) -> AtlasMorphism sa ta ss ts sd td
materializeAtlasObjectHom witness hom =
  transportMaterializedMorphism AtlasObjectEquality AtlasObjectEquality (materializeAtlasHom witness hom)

{-@ reflect transportMaterializedMorphism @-}
{-@ transportMaterializedMorphism :: AtlasObjectEquality source sa ss sd
      -> AtlasObjectEquality target ta ts td
      -> morphism:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target)
      -> {raw:AtlasMorphism sa ta ss ts sd td |
           materializedMorphismIdentity raw == materializedMorphismIdentity morphism
           && morphismSourceOwner raw == morphismSourceOwner morphism
           && morphismTargetOwner raw == morphismTargetOwner morphism
           && (morphismIsIdentity raw <=> morphismIsIdentity morphism)
           && (morphismOwnersCompatible raw <=> morphismOwnersCompatible morphism)} @-}
transportMaterializedMorphism :: forall source target sa ss sd ta ts td.
  AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target)
  -> AtlasMorphism sa ta ss ts sd td
transportMaterializedMorphism AtlasObjectEquality AtlasObjectEquality morphism =
  (morphism :: AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target))

{-@ indexMaterializedMorphism :: AtlasObjectEquality source sa ss sd
      -> AtlasObjectEquality target ta ts td
      -> morphism:AtlasMorphism sa ta ss ts sd td
      -> {indexed:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) |
           materializedMorphismIdentity indexed == materializedMorphismIdentity morphism
           && morphismSourceOwner indexed == morphismSourceOwner morphism
           && morphismTargetOwner indexed == morphismTargetOwner morphism
           && (morphismIsIdentity indexed <=> morphismIsIdentity morphism)
           && (morphismOwnersCompatible indexed <=> morphismOwnersCompatible morphism)} @-}
indexMaterializedMorphism :: forall source target sa ss sd ta ts td.
  AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphism sa ta ss ts sd td
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target)
indexMaterializedMorphism AtlasObjectEquality AtlasObjectEquality morphism =
  (morphism :: AtlasMorphism sa ta ss ts sd td)

-- | Keep construction lazy; the witness indexes its materialization law.
-- ALIGN: ATLASHOM-INDEXED-PRIMITIVE.
{-@ opaque-reflect atlasObjectHom @-}
{-@ atlasObjectHom :: witness:AtlasWitness (AtlasObject sa ss sd)
      -> morphism:AtlasMorphism sa ta ss ts sd td
      -> {hom:AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           (symbolicHomCompatible hom <=> morphismOwnersCompatible morphism)
           && symbolicHomSourceOwner hom == Just (morphismSourceOwner morphism)
           && symbolicHomTargetOwner hom == Just (morphismTargetOwner morphism)
           && materializedMorphismIdentity (materializeAtlasHom witness hom)
                == materializedMorphismIdentity morphism} @-}
atlasObjectHom :: forall sa ta ss ts sd td.
  AtlasWitness (AtlasObject sa ss sd) -> AtlasMorphism sa ta ss ts sd td
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
atlasObjectHom _ morphism = atlasHomFor AtlasObjectEquality AtlasObjectEquality
  (indexMaterializedMorphism @(AtlasObject sa ss sd) @(AtlasObject ta ts td)
    AtlasObjectEquality AtlasObjectEquality morphism)

-- ALIGN: ATLASHOM-INDEXED-PRIMITIVE-MATERIALIZATION.
{-@ atlasObjectHomMaterializes :: witness:AtlasWitness (AtlasObject sa ss sd)
      -> morphism:AtlasMorphism sa ta ss ts sd td
      -> {materializeAtlasObjectHom witness (atlasObjectHom witness morphism) == morphism} @-}
atlasObjectHomMaterializes :: AtlasWitness (AtlasObject sa ss sd) -> AtlasMorphism sa ta ss ts sd td -> ()
atlasObjectHomMaterializes witness morphism =
  let hom = atlasObjectHom witness morphism
      materialized = materializeAtlasObjectHom witness hom
  in materialized `seq` materializedMorphismIdentityAgrees materialized morphism
