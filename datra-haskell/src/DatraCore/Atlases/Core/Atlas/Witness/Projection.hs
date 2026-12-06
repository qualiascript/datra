{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Observe the complete owner without exposing its existential endpoints.
module Atlas.Witness.Projection
  ( projectAtlasWitness, projectAtlasWitnessOwner
  , projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt ) where

import Atlas.Internal (Atlas)
import Atlas.Witness.Internal
  ( AtlasWitnessData (..), AtlasObjectEquality (..), atlasOwner, atlasWitnessOwner )

-- ALIGN: ATLAS-WITNESS-PROJECTION.
{-@ reflect projectAtlasWitness @-}
projectAtlasWitness :: (forall o f. Atlas a s d o f -> result)
  -> AtlasWitnessData object a s d -> result
projectAtlasWitness project (AtlasWitness _ owner) = project owner

-- | The same complete owner gives the same observation at any endpoints.
-- ALIGN: ATLAS-WITNESS-PROJECTION-OWNER.
{-@ projectAtlasWitnessOwner :: project:(forall o f. Atlas a s d o f -> result)
      -> witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {projectAtlasWitness project witness == project owner} @-}
projectAtlasWitnessOwner :: (forall o f. Atlas a s d o f -> result)
  -> AtlasWitnessData object a s d -> Atlas a s d o f -> ()
projectAtlasWitnessOwner _ (AtlasWitness _ _) _ = ()

-- | A construction may consume both the genuine object index and the owner
-- agreement. Keep this observation reflected so its complete result is visible.
-- ALIGN: ATLAS-WITNESS-INDEXED-PROJECTION.
{-@ reflect projectAtlasWitnessWithIndex @-}
{-@ projectAtlasWitnessWithIndex :: witness:AtlasWitnessData object a s d
      -> (forall o f. AtlasObjectEquality object a s d
           -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness} -> result)
      -> result @-}
projectAtlasWitnessWithIndex :: AtlasWitnessData object a s d
  -> (forall o f. AtlasObjectEquality object a s d -> Atlas a s d o f -> result)
  -> result
projectAtlasWitnessWithIndex (AtlasWitness equality owner) project = project equality owner

{-@ objectEqualitiesAgree :: first:AtlasObjectEquality object a s d
      -> second:AtlasObjectEquality object a s d -> {first == second} @-}
objectEqualitiesAgree :: AtlasObjectEquality object a s d -> AtlasObjectEquality object a s d -> ()
objectEqualitiesAgree AtlasObjectEquality AtlasObjectEquality = ()

-- ALIGN: ATLAS-WITNESS-INDEXED-PROJECTION-OWNER.
{-@ projectAtlasWitnessWithIndexAt :: witness:AtlasWitnessData object a s d
      -> project:(forall o f. AtlasObjectEquality object a s d
           -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness} -> result)
      -> equality:AtlasObjectEquality object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {projectAtlasWitnessWithIndex witness project == project equality owner} @-}
projectAtlasWitnessWithIndexAt :: AtlasWitnessData object a s d
  -> (forall o f. AtlasObjectEquality object a s d -> Atlas a s d o f -> result)
  -> AtlasObjectEquality object a s d -> Atlas a s d o f -> ()
projectAtlasWitnessWithIndexAt (AtlasWitness storedEquality _) _ equality _ =
  objectEqualitiesAgree storedEquality equality
