{-# LANGUAGE CPP #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Name the allocated charted owner while the source endpoints stay hidden.
module Charter.Owner.Witness (chartWitnessOwner, chartWitnessOwnerAt) where

import Atlas (Atlas, AtlasOwner, atlasOwner, atlasWitnessOwner)
import Atlas.Witness (AtlasWitnessData)
import Atlas.Witness.Projection (projectAtlasWitness, projectAtlasWitnessOwner)
import Charter.Allocation (chartAtlas)

{-@ reflect chartAtlasOwner @-}
chartAtlasOwner :: Atlas a s d o f -> AtlasOwner
chartAtlasOwner owner = atlasOwner (chartAtlas owner)

-- ALIGN: CHARTER-WITNESS-OWNER.
{-@ reflect chartWitnessOwner @-}
chartWitnessOwner :: AtlasWitnessData object a s d -> AtlasOwner
chartWitnessOwner = projectAtlasWitness chartAtlasOwner

-- ALIGN: CHARTER-WITNESS-OWNER-ELIMINATION.
{-@ chartWitnessOwnerAt :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {chartWitnessOwner witness == atlasOwner (chartAtlas owner)} @-}
chartWitnessOwnerAt :: AtlasWitnessData object a s d -> Atlas a s d o f -> ()
chartWitnessOwnerAt witness owner = projectAtlasWitnessOwner chartAtlasOwner witness owner
