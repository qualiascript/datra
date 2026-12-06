{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Observe the Hom and full dependent image of the actual covered unit.
module Charter.Unit.Observation (chartUnitForHom, chartUnitForData) where

import Atlas (Atlas, AtlasObject, AtlasObjectPaginationScope, atlasOwner, atlasWitnessOwner)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Witness (AtlasWitness, atlasWitnessElementValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal (atlasTransversalHom, mapAtlasTransversalData)
import Charter.Unit.Action (chartUnitAction)
import Charter.Unit.Ordered (chartUnitOrdered, chartUnitOrderedDataFor)
import Charter.Unit.Construction (chartUnitFor)
import OrderedAtlasTransposal (orderedAtlasTransposalHom)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-UNIT-RETURNED-HOM.
{-@ chartUnitForHom :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {atlasTransversalHom (chartUnitFor value owner)
           == orderedAtlasTransposalHom (chartUnitOrdered value owner)} @-}
chartUnitForHom :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> ()
{-@ ple chartUnitForHom @-}
chartUnitForHom value owner = chartUnitFor value owner `seq` ()

-- ALIGN: CHARTER-UNIT-RETURNED-DATA.
{-@ chartUnitForData :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> witness:{AtlasWitness (AtlasObject a s d) | atlasWitnessOwner witness == atlasOwner owner}
      -> source:{PageElement (AtlasObjectPaginationScope (AtlasObject a s d)) object |
           atlasWitnessElementValid witness source}
      -> {mapAtlasTransversalData witness (chartUnitFor value owner) source
           == mapAtlasMorphismActionData
                (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                  (chartUnitAction value owner)) source} @-}
chartUnitForData :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> AtlasWitness (AtlasObject a s d)
  -> PageElement (AtlasObjectPaginationScope (AtlasObject a s d)) object -> ()
chartUnitForData value owner witness source =
  let unit = chartUnitFor value owner
  in mapAtlasTransversalData witness unit source `seq`
     chartUnitOrderedDataFor value owner witness source
