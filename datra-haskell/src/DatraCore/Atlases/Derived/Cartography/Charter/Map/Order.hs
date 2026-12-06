{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Strict order for the actual charted Hom on owning input occurrences.
module Charter.Map.Order
  ( chartHomPreservesOrder, chartHom, mapAtlasObjectHom, chartHomObjectRelabel
  , chartAtlas, ChartedDatum, ConstructedAtlasScope ) where

import Atlas (Atlas, AtlasObject, atlasWitness)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasTransposal (atlasTransposalElementLT, atlasTransposalOrderAgrees, atlasTransposalTargetWitness)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal, atlasTransversalOrderedTransposal
  , atlasTransversalHom, atlasTransversalHomOwned )
import AtlasTransposal.Element (TransposalElementData, transposalElementValid)
import AtlasTransposal.Element.Reindex (relabelTransposalElement)
import AtlasTransposal.Objects.Index
  ( mapAtlasObjectHom, mapAtlasObjectTransposal, atlasObjectTransposalMapValid )
import AtlasTransposal.Objects.Order (atlasObjectTransposalPreservesOrder)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Map.Objects (chartHom, chartHomObjectRelabel)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-MAP-HOM-OBJECT-ORDER.
{-@ chartHomPreservesOrder :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> left:{TransposalElementData (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) |
           transposalElementValid (chartAtlas sourceAtlas) left}
      -> right:{TransposalElementData (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) |
           transposalElementValid (chartAtlas sourceAtlas) right && atlasTransposalElementLT left right}
      -> {atlasTransposalElementLT
           (mapAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
             (chartHom sourceAtlas targetAtlas arrow backward leftInverse) left)
           (mapAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
             (chartHom sourceAtlas targetAtlas arrow backward leftInverse) right)} @-}
chartHomPreservesOrder :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd)
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) -> ()
chartHomPreservesOrder sourceAtlas targetAtlas arrow backward leftInverse left right =
  let witness = atlasWitness sourceAtlas
      native = atlasTransversalTransposal arrow
      sourceChart = chartAtlas sourceAtlas
      targetChart = chartAtlas targetAtlas
      originalLeft = relabelTransposalElement sourceChart sourceAtlas left
      originalRight = relabelTransposalElement sourceChart sourceAtlas right
      mappedLeft = mapAtlasObjectTransposal sourceAtlas native originalLeft
      mappedRight = mapAtlasObjectTransposal sourceAtlas native originalRight
  in atlasTransversalHomOwned witness arrow `seq`
     materializeAtlasObjectHom witness (atlasTransversalHom arrow) `seq`
     atlasTransposalTargetWitness witness native `seq`
     chartHomObjectRelabel sourceAtlas targetAtlas arrow backward leftInverse left `seq`
     chartHomObjectRelabel sourceAtlas targetAtlas arrow backward leftInverse right `seq`
     atlasTransposalOrderAgrees left right originalLeft originalRight `seq`
     atlasObjectTransposalPreservesOrder sourceAtlas (atlasTransversalOrderedTransposal arrow)
       originalLeft originalRight `seq`
     atlasObjectTransposalMapValid sourceAtlas native targetAtlas originalLeft `seq`
     atlasObjectTransposalMapValid sourceAtlas native targetAtlas originalRight `seq`
     atlasTransposalOrderAgrees mappedLeft mappedRight
       (relabelTransposalElement targetAtlas targetChart mappedLeft)
       (relabelTransposalElement targetAtlas targetChart mappedRight)
