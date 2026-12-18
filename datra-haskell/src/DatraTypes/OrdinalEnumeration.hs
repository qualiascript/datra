-- | Fair countable enumerations of arbitrary Datra ordinal order types.
--
-- Cantor normal form decomposes an ordinal into finitely many @omega^n@
-- lanes. Each lane has its ordinary Cantor diagonal traversal;
-- 'OrdinalEnumeration' interleaves those lanes into a fair bijection with
-- 'EnumerationRank' without changing the ordinal's own access order.
module OrdinalEnumeration
  ( OrdinalEnumeration
  , EnumerationRank
  , enumerationRank
  , enumerationRankNumber
  , ordinalEnumeration
  , ordinalEnumerationOrderType
  , ordinalAtEnumerationRank
  , enumerationRankOfOrdinal
  , ordinalEnumerationPositions
  ) where

import Data.List (genericLength, genericReplicate)
import DatraOrdinal
  ( Ordinal
  , addOrdinals
  , finiteOrdinal
  , naturalRankOfOrdinal
  , ordinal
  , ordinalAtNaturalRank
  , ordinalCoefficients
  , ordinalLT
  )
import Numeric.Natural (Natural)

newtype OrdinalEnumeration = OrdinalEnumeration
  { ordinalEnumerationOrderType :: Ordinal
  }

-- | Opaque fair-traversal rank indexing an 'OrdinalEnumeration'.
newtype EnumerationRank = EnumerationRank Natural
  deriving (Eq, Ord, Show)

enumerationRank :: Natural -> EnumerationRank
enumerationRank = EnumerationRank

enumerationRankNumber :: EnumerationRank -> Natural
enumerationRankNumber (EnumerationRank n) = n

ordinalEnumeration :: Ordinal -> OrdinalEnumeration
ordinalEnumeration = OrdinalEnumeration

-- | Lazily enumerate all ordinal positions below this order type in fair
-- diagonal order.
ordinalEnumerationPositions :: OrdinalEnumeration -> [Ordinal]
ordinalEnumerationPositions enumeration = go 0
  where
    go rank = case ordinalAtEnumerationRank enumeration (EnumerationRank rank) of
      Nothing -> []
      Just position -> position : go (rank + 1)

-- | Select the ordinal position at a fair traversal rank.
ordinalAtEnumerationRank :: OrdinalEnumeration -> EnumerationRank -> Maybe Ordinal
ordinalAtEnumerationRank (OrdinalEnumeration orderType) (EnumerationRank rankCode) = do
  let coefficients = ordinalCoefficients orderType
      laneCount = sum coefficients
      infiniteLaneCount = sum (dropFiniteCoefficient coefficients)
  if rankCode < laneCount
    then do
      lane <- laneAt coefficients True rankCode
      valueInLane lane 0
    else if infiniteLaneCount == 0
      then Nothing
      else do
        let shifted = rankCode - laneCount
            (laterRound, infiniteLane) =
              shifted `divMod` infiniteLaneCount
        lane <- laneAt coefficients False infiniteLane
        valueInLane lane (laterRound + 1)

-- | Invert 'ordinalAtEnumerationRank' for positions below this order type.
enumerationRankOfOrdinal :: OrdinalEnumeration -> Ordinal -> Maybe EnumerationRank
enumerationRankOfOrdinal (OrdinalEnumeration orderType) position
  | not (ordinalLT position orderType) = Nothing
  | otherwise = do
      let coefficients = ordinalCoefficients orderType
          laneCount = sum coefficients
          infiniteLaneCount = sum (dropFiniteCoefficient coefficients)
      lane <- laneContaining coefficients (ordinalCoefficients position)
      localRank <- case laneExponent lane of
        0 -> Just 0
        degree -> naturalRankOfOrdinal degree (laneRemainder lane)
      pure . EnumerationRank $
        if localRank == 0
          then laneOverallIndex lane
          else laneCount
            + (localRank - 1) * infiniteLaneCount
            + laneInfiniteIndex lane

data TraversalLane = TraversalLane
  { lanePrefix :: Ordinal
  , laneExponent :: Natural
  , laneOverallIndex :: Natural
  , laneInfiniteIndex :: Natural
  , laneRemainder :: Ordinal
  }

valueInLane :: TraversalLane -> Natural -> Maybe Ordinal
valueInLane lane localRank = do
  local <- case laneExponent lane of
    0 -> if localRank == 0 then Just (finiteOrdinal 0) else Nothing
    degree -> ordinalAtNaturalRank degree localRank
  pure (addOrdinals (lanePrefix lane) local)

coefficientsWithExponents :: [Natural] -> [(Natural, Natural)]
coefficientsWithExponents = reverse . zip [0 :: Natural ..] . reverse

laneAt :: [Natural] -> Bool -> Natural -> Maybe TraversalLane
laneAt coefficients includeFinite target =
  go [] 0 0 target (coefficientsWithExponents coefficients)
  where
    go _ _ _ _ [] = Nothing
    go higher overallIndex infiniteIndex remaining ((degree, coefficient) : lower)
      | not includeFinite && degree == 0 = Nothing
      | remaining < coefficient = Just TraversalLane
          { lanePrefix = ordinal
              (higher <> [remaining] <> genericReplicate degree 0)
          , laneExponent = degree
          , laneOverallIndex = overallIndex + remaining
          , laneInfiniteIndex = infiniteIndex + remaining
          , laneRemainder = finiteOrdinal 0
          }
      | otherwise =
          go
            (higher <> [coefficient])
            (overallIndex + coefficient)
            (if degree == 0 then infiniteIndex else infiniteIndex + coefficient)
            (remaining - coefficient)
            lower

laneContaining :: [Natural] -> [Natural] -> Maybe TraversalLane
laneContaining orderCoefficients positionCoefficients =
  go [] 0 0 (coefficientsWithExponents orderCoefficients) paddedPosition
  where
    width = genericLength orderCoefficients :: Natural
    posWidth = genericLength positionCoefficients :: Natural
    paddedPosition =
      genericReplicate (width - posWidth) 0 <> positionCoefficients
    go _ _ _ [] _ = Nothing
    go _ _ _ _ [] = Nothing
    go higher overallIndex infiniteIndex ((degree, limit) : limits) (selected : selecteds)
      | selected < limit = Just TraversalLane
          { lanePrefix = ordinal
              (higher <> [selected] <> genericReplicate degree 0)
          , laneExponent = degree
          , laneOverallIndex = overallIndex + selected
          , laneInfiniteIndex = infiniteIndex + selected
          , laneRemainder = ordinal selecteds
          }
      | selected == limit =
          go
            (higher <> [limit])
            (overallIndex + limit)
            (if degree == 0 then infiniteIndex else infiniteIndex + limit)
            limits
            selecteds
      | otherwise = Nothing

dropFiniteCoefficient :: [Natural] -> [Natural]
dropFiniteCoefficient [] = []
dropFiniteCoefficient [_] = []
dropFiniteCoefficient (coefficient : remaining) =
  coefficient : dropFiniteCoefficient remaining
