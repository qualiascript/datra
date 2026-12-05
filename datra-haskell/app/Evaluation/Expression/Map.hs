-- | Structural map construction used by the expression interpreter.
module Evaluation.Expression.Map
  ( buildAtlasMapFromValues
  , ensureMapLevel
  ) where

import DatraLanguage.AST (Expression (..))
import DatraTypes
import Numeric.Natural (Natural)

buildAtlasMapFromValues
  :: (Natural -> [InterpretedValue] -> InterpretedValue)
  -> [Expression]
  -> [InterpretedValue]
  -> InterpretedValue
buildAtlasMapFromValues buildMap expressions values =
  let nestingDepths =
        zipWith expressionNestingDepth expressions values
      mapDepth
        | null expressions = 0
        | otherwise = 1 + maximum nestingDepths
      cardinality
        | mapDepth == 0 = 0
        | otherwise = mapDepth + 1
  in buildMap cardinality (map (coalizeMapMemberAt cardinality) values)

expressionNestingDepth :: Expression -> InterpretedValue -> Natural
expressionNestingDepth expressionValue value =
  case expressionValue of
    AtlasMap _ -> mapNestingDepth
    MapSequence _ -> mapNestingDepth
    MapExpansion _ _ -> mapNestingDepth
    _ -> 0
  where
    mapNestingDepth =
      let cardinality = interpretedMapPageCardinality (interpretedMap value)
      in if cardinality == 0 then 0 else cardinality - 1

ensureMapLevel :: Expression -> Expression
ensureMapLevel expressionValue =
  case expressionValue of
    AtlasMap _ -> expressionValue
    MapSequence _ -> expressionValue
    MapExpansion _ _ -> expressionValue
    _ -> AtlasMap [expressionValue]
