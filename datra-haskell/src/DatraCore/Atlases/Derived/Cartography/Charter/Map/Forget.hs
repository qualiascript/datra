{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Relate the actual charted construction to the complete native image.
module Charter.Map.Forget (chartMorphismForgets, chartMapForForgets) where

import Atlas (Atlas, AtlasObject, atlasAcceptsDatum, atlasWitness, atlasOwner)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, OwnedAtlasInsertion
  , atlasMorphismSource, atlasMorphismTarget )
import Atlas.Morphism.Data (ownedMorphismImage, mapAtlasMorphismData, mapAtlasMorphismActionData)
import AtlasExtent (cellTraceValid)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, atlasTransversalTransposal)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, materializedTransversalImageOwners )
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Data (ChartedDatum, chartedCellDataValue)
import Charter.Image (forgetChartedImage)
import Charter.Owner (chartedOwnersAgree, chartAtlasOwnersAgree)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Image (chartMapActionImage)
import Charter.Map.Image.Forget (chartMapActionForgets)
import Charter.Map.Morphism (chartMorphism, withChartMorphismImage)
import Charter.Map.Observation (chartMapForMaterializes)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-MAP-MORPHISM-FORGET-IMAGE.
{-@ chartMorphismForgets :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{ChartedDatum sa ss sd object | atlasAcceptsDatum (chartAtlas sourceAtlas) source datum}
      -> {forgetChartedImage (mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas targetAtlas)
            (chartMorphism sourceAtlas targetAtlas arrow backward leftInverse) (TransversalImage source datum))
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow))
                (TransversalImage source (chartedCellDataValue datum))} @-}
chartMorphismForgets :: forall sa ss sd so sf ta ts td to tf object.
  Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object -> ()
chartMorphismForgets sourceAtlas targetAtlas arrow backward leftInverse source datum =
  chartAtlas sourceAtlas `seq`
  chartAtlas targetAtlas `seq`
  chartAtlasMembership sourceAtlas source datum `seq`
  withChartMorphismImage sourceAtlas targetAtlas arrow backward leftInverse source
    (chartMorphismImageForgets sourceAtlas targetAtlas arrow backward leftInverse source datum)

-- Keep the callback's quantified cell distinct from the concrete input cell.
{-@ chartMorphismImageForgets :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> originalBackward:ChartMapBackward sa ss sd sourceAtlas
      -> originalInverse:ChartMapLeftInverse sa ss sd sourceAtlas originalBackward
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{ChartedDatum sa ss sd object | atlasAcceptsDatum (chartAtlas sourceAtlas) source datum}
      -> action:{AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to2 tf2 |
           atlasOwner (atlasMorphismSource action) == atlasOwner sourceAtlas
           && atlasOwner (atlasMorphismTarget action) == atlasOwner targetAtlas}
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> inverse:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> inverseLaw:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) inverse
      -> (forall cell. occurrence:{PageElement ss cell | cellTraceValid (atlasMorphismSource action) occurrence}
           -> value:{sd cell | atlasAcceptsDatum (atlasMorphismSource action) occurrence value}
           -> {inverse occurrence value == originalBackward occurrence value})
      -> (forall cell. occurrence:{PageElement ss cell | cellTraceValid (atlasMorphismSource action) occurrence}
           -> {mapAtlasMorphismActionData action occurrence == mapAtlasMorphismData
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)) occurrence})
      -> packet:{OwnedAtlasInsertion
           (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) so2 sf2
           (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td) to2 tf2
           object (AtlasMappedObject m object) |
           packet == chartMapActionImage action forward inverse inverseLaw source
           && ownedMorphismImage packet == mapAtlasMorphismData
                (chartMorphism sourceAtlas targetAtlas arrow originalBackward originalInverse) source}
      -> {forgetChartedImage (mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas targetAtlas)
            (chartMorphism sourceAtlas targetAtlas arrow originalBackward originalInverse) (TransversalImage source datum))
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow))
                (TransversalImage source (chartedCellDataValue datum))} @-}
chartMorphismImageForgets :: forall sa ss sd so sf ta ts td to tf object m so2 sf2 to2 tf2.
  Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object
  -> AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to2 tf2
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell
        -> ChartedDatum ta ts td (AtlasMappedObject m cell))
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> (forall cell. PageElement ss cell -> sd cell -> ())
  -> (forall cell. PageElement ss cell -> ())
  -> OwnedAtlasInsertion
       (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) so2 sf2
       (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td) to2 tf2
       object (AtlasMappedObject m object)
  -> ()
chartMorphismImageForgets sourceAtlas targetAtlas arrow backward leftInverse source datum
    action forward inverse inverseLaw _ images packet =
  let actionSource = atlasMorphismSource action
      actionTarget = atlasMorphismTarget action
      mapped = chartMorphism sourceAtlas targetAtlas arrow backward leftInverse
      native = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)
      cachedInput = TransversalImage source datum
      nativeInput = TransversalImage source (chartedCellDataValue datum)
  in chartAtlas sourceAtlas `seq`
     chartAtlas targetAtlas `seq`
     chartAtlasMembership sourceAtlas source datum `seq`
     chartedOwnersAgree sourceAtlas actionSource source datum `seq`
     chartAtlasOwnersAgree sourceAtlas actionSource `seq`
     chartAtlasOwnersAgree targetAtlas actionTarget `seq`
     materializedTransversalImageOwners (chartAtlas sourceAtlas) (chartAtlas actionSource)
       (chartAtlas targetAtlas) (chartAtlas actionTarget) mapped cachedInput `seq`
     materializedTransversalImageOwners sourceAtlas actionSource targetAtlas actionTarget native nativeInput `seq`
     chartMapActionImage action forward inverse inverseLaw source `seq`
     chartMapActionForgets action forward inverse inverseLaw source datum `seq`
     images @object source `seq`
     ownedMorphismImage packet `seq`
     mapMaterializedTransversalImage (chartAtlas actionSource) (chartAtlas actionTarget) mapped cachedInput `seq`
     mapMaterializedTransversalImage actionSource actionTarget native nativeInput `seq` ()

-- ALIGN: CHARTER-MAP-RETURNED-FORGET-IMAGE.
{-@ chartMapForForgets :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{ChartedDatum sa ss sd object | atlasAcceptsDatum (chartAtlas sourceAtlas) source datum}
      -> {forgetChartedImage (mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
              (atlasTransversalHom (chartMapFor sourceAtlas targetAtlas arrow backward leftInverse)))
            (TransversalImage source datum))
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow))
                (TransversalImage source (chartedCellDataValue datum))} @-}
chartMapForForgets :: forall sa ss sd so sf ta ts td to tf object.
  Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object -> ()
chartMapForForgets sourceAtlas targetAtlas arrow backward leftInverse source datum =
  chartMapForMaterializes sourceAtlas targetAtlas arrow backward leftInverse `seq`
  chartMorphismForgets sourceAtlas targetAtlas arrow backward leftInverse source datum
