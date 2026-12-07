{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Lowering the actual lift recovers the complete original native output.
module Charter.Hom.LeftInverse (chartLowerLiftForImage) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner, atlasAcceptsDatum)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Output (chartLiftForForgets)
import Charter.Lower (chartLower)
import Charter.Lower.Output (chartLowerForgets)
import Charter.Map.Ownership (chartMapMorphismOwners)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-LOWER-LIFT-RETURNED-IMAGE.
{-@ chartLowerLiftForImage :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness targetAtlas) arrow}
      -> backward:CounitBackward ta ts td targetAtlas
      -> inverse:CounitLeftInverse ta ts td targetAtlas backward
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {mapMaterializedTransversalImage sourceAtlas targetAtlas
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (chartLower targetAtlas backward inverse
                (chartLiftFor value sourceAtlas targetAtlas arrow)))) (TransversalImage source datum)
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow))
                (TransversalImage source datum)} @-}
chartLowerLiftForImage :: AtlasMap (AtlasObject sa ss sd)
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ts cell -> td cell -> Maybe (ChartedDatum ta ts td cell))
  -> (forall cell. PageElement ts cell -> ChartedDatum ta ts td cell -> ())
  -> PageElement ss object -> sd object -> ()
chartLowerLiftForImage value sourceAtlas targetAtlas arrow backward inverse source datum =
  chartMapMorphismOwners sourceAtlas targetAtlas arrow `seq`
  chartAtlas targetAtlas `seq`
  atlasWitness sourceAtlas `seq` atlasWitness (chartAtlas targetAtlas) `seq`
  chartLowerForgets sourceAtlas targetAtlas backward inverse
    (chartLiftFor value sourceAtlas targetAtlas arrow) (TransversalImage source datum) `seq`
  chartLiftForForgets value sourceAtlas targetAtlas arrow source datum
