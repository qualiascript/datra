{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Preserve the complete primitive operation across native object indices.
module Atlas.Materialization.Primitive
  ( indexedMorphismMaterialization, materializeIndexedPrimitive ) where

import Atlas.Morphism (AtlasMorphismAction)
import Atlas.Morphism.Internal (AtlasHom)
import Atlas.Morphism.Index
  ( atlasObjectEquality, atlasMorphismActionFor, atlasMorphismActionIdentity )
import Atlas.Materialization (atlasMorphism, materializeAtlasHom)
import Atlas.Materialization.Index
  ( materializeAtlasObjectHom, materializedMorphismIdentity, materializedMorphismIdentityAgrees )
import Atlas.Witness (AtlasObjectEquality, AtlasObject, AtlasWitness)

-- ALIGN: ATLAS-INDEXED-ACTION-MATERIALIZATION.
{-@ indexedMorphismMaterialization :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {materializedMorphismIdentity
             (atlasMorphism (atlasMorphismActionFor sourceEquality targetEquality action))
           == materializedMorphismIdentity (atlasMorphism action)} @-}
indexedMorphismMaterialization :: AtlasObjectEquality source sa ss sd
  -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> ()
indexedMorphismMaterialization sourceEquality targetEquality action =
  let native = atlasMorphismActionFor sourceEquality targetEquality action
  in atlasMorphismActionIdentity native `seq`
     atlasMorphismActionIdentity action `seq`
     materializedMorphismIdentity (atlasMorphism native) `seq`
     materializedMorphismIdentity (atlasMorphism action) `seq` ()

-- | The symbolic primitive contains exactly the supplied indexed action.
-- Its materialization retains the original raw morphism, including every
-- component's chosen partial inverse.
-- ALIGN: ATLASHOM-INDEXED-ACTION-MATERIALIZATION.
{-@ materializeIndexedPrimitive :: witness:AtlasWitness (AtlasObject sa ss sd)
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> hom:{AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           symbolicHomPrimitiveMorphism hom
             == Just (atlasMorphism (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality action))}
      -> {materializeAtlasObjectHom witness hom == atlasMorphism action} @-}
materializeIndexedPrimitive :: AtlasWitness (AtlasObject sa ss sd)
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
materializeIndexedPrimitive witness action hom =
  indexedMorphismMaterialization atlasObjectEquality atlasObjectEquality action `seq`
  materializeAtlasHom witness hom `seq`
  materializeAtlasObjectHom witness hom `seq`
  materializedMorphismIdentityAgrees
    (materializeAtlasObjectHom witness hom) (atlasMorphism action)
