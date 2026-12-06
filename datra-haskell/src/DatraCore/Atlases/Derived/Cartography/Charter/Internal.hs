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
  ( AtlasObjectCellData
  , AtlasObjectAtlasScope
  , AtlasObjectPaginationScope
  )
import Charter.Counit.Transversal (chartCounit)
import Charter.Lower (chartLower, chartHomEquivFrom)
import Charter.Lift.Witness (chartLift, chartHomEquivTo)
import Charter.Object (ChartedAtlasObject)
import Charter.Functor.Object (charterFunctorObject)
import Charter.Functor.WitnessIdentity (charterFunctorIdentity)
import Charter.Functor.WitnessComposition (charterFunctorComposition)
import Charter.Map.Witness (chartMap, charterFunctorHom)
import Charter.Data
  ( ChartedCellData
  , ChartedDatum
  , chartCellData
  , chartHomLeftInverseValue
  , chartHomNaturalityLeftValue
  , chartHomNaturalityRightValue
  , chartHomRightInverseValue
  , chartedCellDataValue
  , chartedDatumValid
  )
import Numeric.Natural (Natural)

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
