{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}

-- | The Charter functor from Atlas transversals to Atlas transversal maps.
--
-- Its object action restricts every cell to data covered by a final region;
-- its arrow action is induced by preservation of coverage. The counit and
-- natural hom-set equivalence expose the right adjunction to the canonical
-- inclusion.
module Charter
  ( ChartedCellData
  , ChartedDatum
  , ChartedAtlasObject
  , chartCellData
  , chartedCellDataValue
  , chartAtlas
  , chartAtlasMembership
  , chartAtlasDataRank
  , chartAtlasDataMap
  , chartAtlasOriginRank
  , chartCoverageWitness
  , chartAtlasMap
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

import Charter.Internal
import Charter.Allocation
  ( chartAtlas, chartAtlasMembership, chartAtlasDataRank, chartAtlasDataMap, chartAtlasOriginRank )
import Charter.Coverage (chartCoverageWitness, chartAtlasMap)
