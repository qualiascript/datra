{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Identify the actual charted Hom action on complete owning occurrences.
module Charter.Map.Objects
  ( chartHom, mapAtlasObjectHom, chartHomObjectRelabel ) where

import Atlas (Atlas, AtlasObject, atlasWitness, materializeAtlasHom)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization (morphismObjectsNormalized, symbolicHomTargetMatches)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasTransversal (AtlasTransversal, atlasTransversalTransposal)
import AtlasTransposal.Element
  ( TransposalElementData, transposalElementSource, transposalElementValid, transposalElementsEqual )
import AtlasTransposal.Element.Reindex (relabelTransposalElement)
import AtlasTransposal.Objects.Index (mapAtlasObjectHom, mapAtlasObjectTransposal)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Map.Hom (chartHom, chartHomObjects)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-MAP-HOM-OBJECT-RELABEL.
{-@ chartHomObjectRelabel :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> source:{TransposalElementData (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) |
           transposalElementValid (chartAtlas sourceAtlas) source}
      -> {mapAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
            (chartHom sourceAtlas targetAtlas arrow backward leftInverse) source
           == relabelTransposalElement targetAtlas (chartAtlas targetAtlas)
                (mapAtlasObjectTransposal sourceAtlas (atlasTransversalTransposal arrow)
                  (relabelTransposalElement (chartAtlas sourceAtlas) sourceAtlas source))} @-}
chartHomObjectRelabel :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd)
  -> ()
chartHomObjectRelabel sourceAtlas targetAtlas arrow backward leftInverse source =
  let chartedSource = chartAtlas sourceAtlas
      chartedTarget = chartAtlas targetAtlas
      witness = atlasWitness chartedSource
      hom = chartHom sourceAtlas targetAtlas arrow backward leftInverse
      original = relabelTransposalElement chartedSource sourceAtlas source
      nativeTarget = mapAtlasObjectTransposal sourceAtlas (atlasTransversalTransposal arrow) original
      relabeled = relabelTransposalElement targetAtlas chartedTarget nativeTarget
  in materializeAtlasHom witness hom `seq`
     symbolicHomTargetMatches witness hom `seq`
     chartHomObjects sourceAtlas targetAtlas arrow backward leftInverse (transposalElementSource source) `seq`
     morphismObjectsNormalized (materializeAtlasObjectHom witness hom)
       chartedSource chartedTarget (transposalElementSource source) `seq`
     transposalElementsEqual (mapAtlasObjectHom witness hom source) relabeled
