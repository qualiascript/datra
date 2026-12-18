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

data OrdinalEnumeration = OrdinalEnumeration
  { ordinalEnumerationOrderType :: !Ordinal
  , enumLanes :: ![(Natural, Natural)]
  , enumWidth :: !Natural
  , enumLaneCount :: !Natural
  , enumInfiniteLaneCount :: !Natural
  }

-- | Opaque fair-traversal rank indexing an 'OrdinalEnumeration'.
newtype EnumerationRank = EnumerationRank Natural
  deriving (Eq, Ord, Show)

enumerationRank :: Natural -> EnumerationRank
enumerationRank = EnumerationRank

enumerationRankNumber :: EnumerationRank -> Natural
enumerationRankNumber (EnumerationRank n) = n

ordinalEnumeration :: Ordinal -> OrdinalEnumeration
ordinalEnumeration orderType =
  let coefficients = ordinalCoefficients orderType
      lanes = reverse (zip [0 :: Natural ..] (reverse coefficients))
      width = genericLength coefficients
      laneCount = sum coefficients
      infiniteLaneCount = sum [c | (deg, c) <- lanes, deg > 0]
  in OrdinalEnumeration orderType lanes width laneCount infiniteLaneCount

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
ordinalAtEnumerationRank enumeration (EnumerationRank rankCode) = do
  let lanes = enumLanes enumeration
      laneCount = enumLaneCount enumeration
      infiniteLaneCount = enumInfiniteLaneCount enumeration
  if rankCode < laneCount
    then do
      lane <- laneAt lanes True rankCode
      valueInLane lane 0
    else if infiniteLaneCount == 0
      then Nothing
      else do
        let shifted = rankCode - laneCount
            (laterRound, infiniteLane) =
              shifted `divMod` infiniteLaneCount
        lane <- laneAt lanes False infiniteLane
        valueInLane lane (laterRound + 1)

-- | Invert 'ordinalAtEnumerationRank' for positions below this order type.
enumerationRankOfOrdinal :: OrdinalEnumeration -> Ordinal -> Maybe EnumerationRank
enumerationRankOfOrdinal enumeration position
  | not (ordinalLT position (ordinalEnumerationOrderType enumeration)) = Nothing
  | otherwise = do
      lane <- laneContaining
        (enumWidth enumeration)
        (enumLanes enumeration)
        (ordinalCoefficients position)
      localRank <- case laneExponent lane of
        0 -> Just 0
        degree -> naturalRankOfOrdinal degree (laneRemainder lane)
      pure . EnumerationRank $
        if localRank == 0
          then laneOverallIndex lane
          else enumLaneCount enumeration
            + (localRank - 1) * enumInfiniteLaneCount enumeration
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

laneAt :: [(Natural, Natural)] -> Bool -> Natural -> Maybe TraversalLane
laneAt lanes includeFinite target =
  go [] 0 0 target lanes
  where
    go _ _ _ _ [] = Nothing
    go revHigher overallIndex infiniteIndex remaining ((degree, coefficient) : lower)
      | not includeFinite && degree == 0 = Nothing
      | remaining < coefficient = Just TraversalLane
          { lanePrefix = ordinal
              (reverse (remaining : revHigher) <> genericReplicate degree 0)
          , laneExponent = degree
          , laneOverallIndex = overallIndex + remaining
          , laneInfiniteIndex = infiniteIndex + remaining
          , laneRemainder = finiteOrdinal 0
          }
      | otherwise =
          go
            (coefficient : revHigher)
            (overallIndex + coefficient)
            (if degree == 0 then infiniteIndex else infiniteIndex + coefficient)
            (remaining - coefficient)
            lower

laneContaining :: Natural -> [(Natural, Natural)] -> [Natural] -> Maybe TraversalLane
laneContaining width lanes positionCoefficients =
  go [] 0 0 lanes paddedPosition
  where
    posWidth = genericLength positionCoefficients :: Natural
    paddedPosition =
      genericReplicate (width - posWidth) 0 <> positionCoefficients
    go _ _ _ [] _ = Nothing
    go _ _ _ _ [] = Nothing
    go revHigher overallIndex infiniteIndex ((degree, limit) : limits) (selected : selecteds)
      | selected < limit = Just TraversalLane
          { lanePrefix = ordinal
              (reverse (selected : revHigher) <> genericReplicate degree 0)
          , laneExponent = degree
          , laneOverallIndex = overallIndex + selected
          , laneInfiniteIndex = infiniteIndex + selected
          , laneRemainder = ordinal selecteds
          }
      | selected == limit =
          go
            (limit : revHigher)
            (overallIndex + limit)
            (if degree == 0 then infiniteIndex else infiniteIndex + limit)
            limits
            selecteds
      | otherwise = Nothing
