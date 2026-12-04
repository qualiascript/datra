{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-missing-signatures #-}

-- | Runtime construction of Charter from data with canonical coverage codes.
module Charter.Internal
  ( ChartedCellData
  , ChartedDatum
  , ChartedAtlasObject
  , chartCellData
  , chartedCellDataValue
  , chartedDatumValid
  , chartCounit
  , chartMap
  , charterFunctorObject
  , charterFunctorHom
  , charterFunctorIdentity
  , charterFunctorComposition
  , chartLift
  , chartLower
  , chartHomEquivTo
  , chartHomEquivFrom
  , chartHomEquivLeftInverse
  , chartHomEquivRightInverse
  , chartHomEquivNaturalityLeft
  , chartHomEquivNaturalityRight
  , cartographyAdjunction
  , cartographyLemma
  ) where

import Atlas
  ( AtlasObjectEquality (..)
  , Atlas
  , AtlasHom
  , AtlasMorphism
  , AtlasObject
  , AtlasObjectCellData
  , AtlasObjectAtlasScope
  , AtlasObjectPaginationScope
  , AtlasWitness
  , atlasHomFor
  , atlasMorphism
  , atlasMorphismAction
  , atlasWitness
  , withAtlasWitness
  , atlasMorphismActionNaturality
  , atlasMorphismObjectMapWitness
  , withAtlasMorphismAction
  , normalizeAtlasMorphismAction
  , atlasMorphismActionPreservesArrow
  , atlasMorphismSource
  , atlasMorphismTarget
  , mapAtlasMorphismActionComponent
  , mapAtlasMorphismActionObject
  , materializeAtlasHom
  )
import Atlas.Construction (ConstructedAtlasScope)
import AtlasCoveredPageElement
  ( atlasCoveredByWitness, atlasCoveredPageElementWitness )
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransposal (atlasTransposal)
import AtlasTransposal.Element.Reindex (relabelTransposalElement)
import AtlasTransversal
  ( AtlasTransversal
  , atlasTransversal
  , withTransversalImage
  , atlasTransversalHom
  , mapAtlasTransversalCoveredPageElement
  , atlasTransversalLeftInverse
  , atlasTransversalPreimage
  , atlasTransversalPreservesOrder
  )
import AtlasTransversalMap
  ( AtlasTransversalMap
  , atlasTransversalMap
  , composeAtlasTransversalMaps
  )
import Charter.Allocation (chartAtlas)
import Charter.Counit.Transversal (chartCounit)
import Charter.Lower (chartLower, chartHomEquivFrom)
import Charter.Unit.Component (chartUnitValue, chartUnitRoundTrip)
import Charter.Unit.Transversal (ChartedAtlasObject, chartUnit)
import Charter.Coverage (chartAtlasMap, chartCoverageWitness)
import Charter.Data
  ( ChartedCellData
  , ChartedDatum
  , chartCellData
  , chartMapInsertion
  , chartHomLeftInverseValue
  , chartHomNaturalityLeftValue
  , chartHomNaturalityRightValue
  , chartHomRightInverseValue
  , charterCompositionValue
  , charterIdentityValue
  , chartedCellDataValue
  , chartedDatumValid
  , chartedCellCoverage
  )
import DomanialInsertion
  ( applyInsertion )
import Numeric.Natural (Natural)
import OrderedAtlasTransposal (orderedAtlasTransposal)
import PageElements.Structure
  ( PageElement
  )

chartMorphism
  :: AtlasMorphism
       sourceAtlasScope targetAtlasScope
       sourceScope targetScope sourceCellData targetCellData
  -> AtlasTransversal (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
  -> (forall object. PageElement sourceScope object -> sourceCellData object
        -> Maybe (ChartedCellData (AtlasObject sourceAtlasScope sourceScope sourceCellData) object))
  -> (forall object. PageElement sourceScope object
        -> ChartedCellData (AtlasObject sourceAtlasScope sourceScope sourceCellData) object -> ())
  -> AtlasMorphism
       (ConstructedAtlasScope ChartedDatum sourceAtlasScope sourceScope sourceCellData)
       (ConstructedAtlasScope ChartedDatum targetAtlasScope targetScope targetCellData)
       sourceScope targetScope
       (ChartedCellData (AtlasObject sourceAtlasScope sourceScope sourceCellData))
       (ChartedCellData (AtlasObject targetAtlasScope targetScope targetCellData))
chartMorphism morphism transversal backward leftInverse =
  withAtlasMorphismAction morphism $ \completeAction _ ->
    let action = normalizeAtlasMorphismAction completeAction
    in atlasMorphism
      (atlasMorphismAction
        (atlasMorphismObjectMapWitness action)
        (chartAtlas (atlasMorphismSource action))
        (chartAtlas (atlasMorphismTarget action))
        (mapAtlasMorphismActionObject action)
        (\occurrence -> chartMapInsertion
          (atlasMorphismSource action) occurrence
          (atlasMorphismTarget action) (mapAtlasMorphismActionObject action occurrence)
          (mapAtlasMorphismActionComponent action occurrence)
          (\charted ->
            let sourceAtlas = atlasMorphismSource action
                targetAtlas = atlasMorphismTarget action
                sourceDatum = chartedCellDataValue charted
                sourceCoverage = chartedCellCoverage sourceAtlas occurrence charted
                covered = atlasCoveredByWitness sourceAtlas occurrence sourceDatum sourceCoverage
                mapped = mapAtlasTransversalCoveredPageElement transversal covered
                targetOccurrence = mapAtlasMorphismActionObject action occurrence
                targetDatum = applyInsertion (mapAtlasMorphismActionComponent action occurrence) sourceDatum
            in chartCellData targetAtlas targetOccurrence targetDatum
                 (atlasCoveredPageElementWitness mapped) ())
          (backward occurrence) (leftInverse occurrence))
        (atlasMorphismActionPreservesArrow action)
        (\pageArrow covered ->
          atlasMorphismActionNaturality action pageArrow (chartedCellDataValue covered)))

chartHom
  :: AtlasWitness source
  -> AtlasWitness target
  -> AtlasTransversal source target
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object))
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> ChartedCellData source object -> ())
  -> AtlasHom (ChartedAtlasObject source) (ChartedAtlasObject target)
chartHom sourceWitness targetWitness transversal backward leftInverse =
  withAtlasWitness sourceWitness $ \AtlasObjectEquality _ ->
  withAtlasWitness targetWitness $ \AtlasObjectEquality _ ->
  atlasHomFor AtlasObjectEquality AtlasObjectEquality (chartMorphism (materializeAtlasHom sourceWitness (atlasTransversalHom transversal)) transversal backward leftInverse)

-- | Arrow action of the Charter functor.
-- ALIGN: CHARTER-MAP-INTERPRETATION.
-- ALIGN: CHARTER-MAP-FULL-SUBCATEGORY.
chartMap
  :: AtlasWitness source
  -> AtlasWitness target
  -> AtlasTransversal source target
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object))
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> ChartedCellData source object -> ())
  -> AtlasTransversalMap
       (ChartedAtlasObject source)
       (ChartedAtlasObject target)
chartMap sourceWitness targetWitness transversal backward leftInverse =
  withAtlasWitness sourceWitness $ \AtlasObjectEquality sourceAtlas ->
  withAtlasWitness targetWitness $ \AtlasObjectEquality targetAtlas ->
  let sourceChartWitness = atlasWitness (chartAtlas sourceAtlas)
      hom = chartHom sourceWitness targetWitness transversal backward leftInverse

      chartedTransposal =
        atlasTransposal
          sourceChartWitness
          hom
          (\targetElement ->
            relabelTransposalElement sourceAtlas (chartAtlas sourceAtlas)
              <$> atlasTransversalPreimage transversal
                    (relabelTransposalElement (chartAtlas targetAtlas) targetAtlas targetElement))
          (atlasTransversalLeftInverse transversal . relabelTransposalElement (chartAtlas sourceAtlas) sourceAtlas)

      chartedOrdered =
        orderedAtlasTransposal chartedTransposal $ \left right ->
          atlasTransversalPreservesOrder
            transversal
            (relabelTransposalElement (chartAtlas sourceAtlas) sourceAtlas left)
            (relabelTransposalElement (chartAtlas sourceAtlas) sourceAtlas right)
  in atlasTransversalMap
    (atlasTransversal
      (chartAtlas sourceAtlas)
      (chartAtlas targetAtlas)
      chartedOrdered
      (\covered -> withTransversalImage (chartAtlas sourceAtlas) chartedOrdered covered $
        \targetOccurrence targetDatum ->
          chartCoverageWitness targetAtlas targetOccurrence targetDatum))

-- | Object and arrow actions, named separately instead of packaging a
-- record. This is the requested no-@data@ representation of the functor.
charterFunctorObject
  :: Atlas atlasScope scope cellData origin final
  -> AtlasMap (ChartedAtlasObject (AtlasObject atlasScope scope cellData))
charterFunctorObject = chartAtlasMap

-- ALIGN: CHARTER-ARROW-IDENTITY.
-- ALIGN: CHARTER-ARROW-COMPOSITION.
charterFunctorHom
  :: AtlasWitness source
  -> AtlasWitness target
  -> AtlasTransversal source target
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object))
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object
        -> ChartedCellData source object -> ())
  -> AtlasTransversalMap
       (ChartedAtlasObject source)
       (ChartedAtlasObject target)
charterFunctorHom = chartMap

charterFunctorIdentity
  :: (AtlasObjectCellData atlasObject object -> Natural)
  -> ChartedCellData atlasObject object
  -> ()
charterFunctorIdentity = charterIdentityValue

charterFunctorComposition
  :: forall source sourceObject middle middleObject target targetObject.
     (AtlasObjectCellData source sourceObject
      -> AtlasObjectCellData middle middleObject)
  -> (AtlasObjectCellData middle middleObject
      -> AtlasObjectCellData target targetObject)
  -> (AtlasObjectCellData middle middleObject -> Natural)
  -> (AtlasObjectCellData target targetObject -> Natural)
  -> ChartedCellData source sourceObject
  -> ()
charterFunctorComposition =
  charterCompositionValue
    @(AtlasObjectAtlasScope source) @(AtlasObjectPaginationScope source) @(AtlasObjectCellData source) @sourceObject @(AtlasObjectAtlasScope middle) @(AtlasObjectPaginationScope middle) @(AtlasObjectCellData middle) @middleObject @(AtlasObjectAtlasScope target) @(AtlasObjectPaginationScope target) @(AtlasObjectCellData target) @targetObject

-- | Forward direction of the hom-set equivalence, Lean's @chartLift@.
-- ALIGN: CHARTER-LIFT-INTERPRETATION.
-- ALIGN: CHARTER-LIFT-FULL-SUBCATEGORY.
chartLift
  :: AtlasMap source
  -> AtlasWitness target
  -> AtlasTransversal source target
  -> AtlasTransversalMap source (ChartedAtlasObject target)
chartLift sourceMap targetWitness arrow =
  let sourceWitness = atlasMapAtlas sourceMap
  in withAtlasWitness sourceWitness $ \AtlasObjectEquality sourceAtlas ->
      composeAtlasTransversalMaps
        (chartMap sourceWitness targetWitness arrow
          (\occurrence datum -> Just (chartUnitValue sourceMap sourceAtlas occurrence datum))
          (chartUnitRoundTrip sourceMap sourceAtlas))
        (atlasTransversalMap (chartUnit sourceMap))

-- ALIGN: CHARTER-HOM-EQUIV-TO.
chartHomEquivTo
  :: AtlasMap source
  -> AtlasWitness target
  -> AtlasTransversal source target
  -> AtlasTransversalMap source (ChartedAtlasObject target)
chartHomEquivTo = chartLift

-- The remaining functions are the checked pointwise equations underlying
-- Lean's two inverse and two naturality extensionality proofs.
-- ALIGN: CHARTER-HOM-LEFT-INVERSE-FULL.
chartHomEquivLeftInverse
  :: forall sourceValue target targetObject.
     (sourceValue -> AtlasObjectCellData target targetObject)
  -> (AtlasObjectCellData target targetObject -> Natural)
  -> sourceValue
  -> ()
chartHomEquivLeftInverse =
  chartHomLeftInverseValue @sourceValue @(AtlasObjectAtlasScope target) @(AtlasObjectPaginationScope target) @(AtlasObjectCellData target) @targetObject

-- ALIGN: CHARTER-HOM-RIGHT-INVERSE-FULL.
chartHomEquivRightInverse
  :: forall sourceValue target targetObject.
     (sourceValue -> ChartedCellData target targetObject)
  -> (AtlasObjectCellData target targetObject -> Natural)
  -> (sourceValue -> ())
  -> sourceValue
  -> ()
chartHomEquivRightInverse =
  chartHomRightInverseValue @sourceValue @(AtlasObjectAtlasScope target) @(AtlasObjectPaginationScope target) @(AtlasObjectCellData target) @targetObject

-- ALIGN: CHARTER-HOM-NATURALITY-LEFT-FULL.
chartHomEquivNaturalityLeft
  :: forall firstValue secondValue target targetObject.
     (firstValue -> secondValue)
  -> (secondValue -> AtlasObjectCellData target targetObject)
  -> (AtlasObjectCellData target targetObject -> Natural)
  -> firstValue
  -> ()
chartHomEquivNaturalityLeft =
  chartHomNaturalityLeftValue
    @firstValue @secondValue @(AtlasObjectAtlasScope target) @(AtlasObjectPaginationScope target) @(AtlasObjectCellData target) @targetObject

-- ALIGN: CHARTER-HOM-NATURALITY-RIGHT-FULL.
chartHomEquivNaturalityRight
  :: forall sourceValue middle middleObject target targetObject.
     (sourceValue -> AtlasObjectCellData middle middleObject)
  -> (AtlasObjectCellData middle middleObject
      -> AtlasObjectCellData target targetObject)
  -> (AtlasObjectCellData middle middleObject -> Natural)
  -> (AtlasObjectCellData target targetObject -> Natural)
  -> sourceValue
  -> ()
chartHomEquivNaturalityRight =
  chartHomNaturalityRightValue
    @sourceValue @(AtlasObjectAtlasScope middle) @(AtlasObjectPaginationScope middle) @(AtlasObjectCellData middle) @middleObject @(AtlasObjectAtlasScope target) @(AtlasObjectPaginationScope target) @(AtlasObjectCellData target) @targetObject

-- | Proof aliases rather than record-shaped proof tokens. Their polymorphic
-- function values are the hom-equivalence and naturality witnesses checked in
-- "Charter.Data".
cartographyAdjunction =
  ( chartHomEquivLeftInverse
  , chartHomEquivRightInverse
  , chartHomEquivNaturalityLeft
  , chartHomEquivNaturalityRight
  )

cartographyLemma = cartographyAdjunction
