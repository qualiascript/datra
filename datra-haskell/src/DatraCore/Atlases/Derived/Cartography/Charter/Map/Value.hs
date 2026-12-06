{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Certify the selected cached output using the transversal's exact image.
module Charter.Map.Value (chartMapValue) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasAcceptsDatum)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource, atlasMorphismTarget
  , normalizeAtlasMorphismAction, normalizedActionObject
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent )
import Atlas.Morphism.Data (mapAtlasMorphismActionData, mapAtlasMorphismData)
import Atlas.Materialization (morphismSourceOwner, morphismTargetOwner)
import Atlas.Witness (atlasWitnessData, atlasWitnessOwnerAgrees)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement
  ( CoveredPageElement, coveredPageElementValid
  , coveredPageElementOwnersAgree, atlasCoveredPageElementWitness )
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalHom, atlasTransversalCoveredTargetOwner
  , withAtlasTransversalCoveredImage )
import AtlasTransversal.CoveredAction.Consumer (materializeAtlasObjectHom)
import AtlasTransversal.Image.Payload
  ( TransversalImage (..), normalizeTransversalImage, coveredTransversalImage
  , coverTransversalImage, coveredTransversalImageWitness )
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, materializedTransversalImageOwners )
import AtlasTransversal.Image.Evaluation (actionTransversalImage)
import AtlasTransversal.Image.Action (actionTransversalImageAgrees)
import Charter.Data
  ( ChartedDatum, chartedDatumValid, chartedCellDataValue, chartedCellCoverage, chartCellData )
import DomanialInsertion.Core (applyInsertion)
import DomanialInsertion.Accepted (applyAcceptedInsertion)
import PageElements.Structure (PageElement)

{-@ predicate CharterMapOwned A T =
      CoveredTransversalOwned (atlasMorphismSource A) T
      && atlasTransversalCoveredTargetOwner (atlasMorphismSource A) T == atlasOwner (atlasMorphismTarget A)
      && morphismOwnersCompatible (materializeAtlasObjectHom (atlasWitness (atlasMorphismSource A)) (atlasTransversalHom T))
      && morphismSourceOwner (materializeAtlasObjectHom (atlasWitness (atlasMorphismSource A)) (atlasTransversalHom T)) == atlasOwner (atlasMorphismSource A)
      && morphismTargetOwner (materializeAtlasObjectHom (atlasWitness (atlasMorphismSource A)) (atlasTransversalHom T)) == atlasOwner (atlasMorphismTarget A) @-}

-- | Keep both fields of the image together when equal owners normalize it.
{-@ normalizedImageOwnersAgree :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> image:TransversalImage s d
      -> {normalizeTransversalImage first image == normalizeTransversalImage second image} @-}
normalizedImageOwnersAgree :: Atlas a s d o f -> Atlas a s d o2 f2 -> TransversalImage s d -> ()
normalizedImageOwnersAgree first second (TransversalImage occurrence _) =
  let witness = atlasWitnessData first
  in atlasWitnessOwnerAgrees witness first occurrence `seq`
     atlasWitnessOwnerAgrees witness second occurrence

-- ALIGN: CHARTER-MAP-COVERED-VALUE.
{-@ chartMapValue :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMapOwned action transversal}
      -> (forall cell. source:{PageElement ss cell | cellTraceValid (atlasMorphismSource action) source}
           -> {mapAtlasMorphismActionData action source == mapAtlasMorphismData
                (materializeAtlasObjectHom (atlasWitness (atlasMorphismSource action)) (atlasTransversalHom transversal)) source})
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget action) (normalizedActionObject action source) result
           && chartedCellDataValue result == applyInsertion
                (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source) (chartedCellDataValue datum)} @-}
chartMapValue :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object
  -> ChartedDatum ta ts td (AtlasMappedObject m object)
chartMapValue action transversal images occurrence charted =
  let sourceAtlas = atlasMorphismSource action
      sourceDatum = chartedCellDataValue charted
      sourceCoverage = chartedCellCoverage sourceAtlas occurrence charted
      covered = coverTransversalImage sourceAtlas (TransversalImage occurrence sourceDatum) sourceCoverage
  in withAtlasTransversalCoveredImage sourceAtlas transversal covered
       (chartMapValueWithImage action transversal images occurrence charted)

{-@ chartMapValueWithImage :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMapOwned action transversal}
      -> (forall cell. source:{PageElement ss cell | cellTraceValid (atlasMorphismSource action) source}
           -> {mapAtlasMorphismActionData action source == mapAtlasMorphismData
                (materializeAtlasObjectHom (atlasWitness (atlasMorphismSource action)) (atlasTransversalHom transversal)) source})
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> owner:{Atlas ta ts td o f | atlasOwner owner == atlasOwner (atlasMorphismTarget action)}
      -> mapped:{CoveredPageElement ta ts td | coveredPageElementValid owner mapped
           && normalizeTransversalImage owner (coveredTransversalImage mapped)
                == mapMaterializedTransversalImage (atlasMorphismSource action) owner
                     (materializeAtlasObjectHom (atlasWitness (atlasMorphismSource action)) (atlasTransversalHom transversal))
                     (TransversalImage source (chartedCellDataValue datum))}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget action) (normalizedActionObject action source) result
           && chartedCellDataValue result == applyInsertion
                (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source) (chartedCellDataValue datum)} @-}
chartMapValueWithImage :: forall m sa ta ss ts sd td so sf to tf object o f.
     AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object
  -> Atlas ta ts td o f -> CoveredPageElement ta ts td
  -> ChartedDatum ta ts td (AtlasMappedObject m object)
chartMapValueWithImage action transversal images occurrence charted owner mapped =
  let sourceAtlas = atlasMorphismSource action
      targetAtlas = atlasMorphismTarget action
      normalized = normalizeAtlasMorphismAction action
      morphism = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom transversal)
      sourceDatum = chartedCellDataValue charted
      sourceImage = TransversalImage occurrence sourceDatum
      targetOccurrence = mapAtlasMorphismActionObject normalized occurrence
      targetDatum = applyAcceptedInsertion @(sd object) @(td (AtlasMappedObject m object))
        (atlasAcceptsDatum @sa @ss @sd @so @sf @object sourceAtlas occurrence)
        (atlasAcceptsDatum @ta @ts @td @to @tf @(AtlasMappedObject m object) targetAtlas targetOccurrence)
        (mapAtlasMorphismActionComponent normalized occurrence) sourceDatum
  in images occurrence `seq`
     actionTransversalImageAgrees action occurrence sourceDatum `seq`
     actionTransversalImage action occurrence sourceDatum `seq`
     mapMaterializedTransversalImage sourceAtlas targetAtlas morphism sourceImage `seq`
     coveredPageElementOwnersAgree owner targetAtlas `seq`
     normalizedImageOwnersAgree owner targetAtlas (coveredTransversalImage mapped) `seq`
     materializedTransversalImageOwners sourceAtlas sourceAtlas owner targetAtlas morphism sourceImage `seq`
     coveredTransversalImageWitness targetAtlas mapped `seq`
     chartCellData targetAtlas targetOccurrence targetDatum (atlasCoveredPageElementWitness mapped) ()
