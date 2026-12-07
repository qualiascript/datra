{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--fast" @-}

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
  , CartographyAdjunction
  , cartographyLeftInverseLaw
  , cartographyRightInverseLaw
  , cartographyNaturalityLeftLaw
  , cartographyNaturalityRightLaw
  , cartographyAdjunction
  , cartographyLemma
  ) where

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
  , chartedCellDataValue
  , chartedDatumValid
  )

import Charter.Hom.WitnessLeftInverse (chartHomEquivLeftInverse)
import Charter.Hom.WitnessRightInverse (chartHomEquivRightInverse)
import Charter.Hom.WitnessNaturalityLeft (chartHomEquivNaturalityLeft)
import Charter.Hom.WitnessNaturalityRight (chartHomEquivNaturalityRight)
import Charter.Adjunction
  ( CartographyAdjunction, cartographyAdjunction, cartographyLemma
  , cartographyLeftInverseLaw, cartographyRightInverseLaw
  , cartographyNaturalityLeftLaw, cartographyNaturalityRightLaw )
