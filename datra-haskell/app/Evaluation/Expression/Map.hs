-- | Structural map construction and checked concatenation used by the
-- expression interpreter.
module Evaluation.Expression.Map
  ( buildAtlasMapFromValues
  , buildAtlasExpansionFromValues
  , concatenateExpressionValues
  ) where

import DatraLanguage.AST (Expression (..))
import DatraTypes

buildAtlasMapFromValues
  :: (AtlasPageCount -> [InterpretedValue] -> InterpretedValue)
  -> [Expression]
  -> [InterpretedValue]
  -> InterpretedValue
buildAtlasMapFromValues buildMap [] _ = buildMap emptyAtlasPages []
buildAtlasMapFromValues buildMap expressions values =
  let pageCount = foldr max flatAtlasPages (zipWith expressionPageCount expressions values)
  in buildMap pageCount (map (coalizeMapMemberAt pageCount) values)

buildAtlasExpansionFromValues :: [InterpretedValue] -> InterpretedValue
buildAtlasExpansionFromValues [] = emptyAtlasMap
buildAtlasExpansionFromValues values =
  let pageCount = foldr
        (max . nestAtlasPages . interpretedMapPageCount . interpretedMap)
        flatAtlasPages
        values
  in makeAtlasExpansion pageCount (map (coalizeMapMemberAt pageCount) values)

-- | Checked expression-level concatenation, rejecting @A, B@ when identical to
-- @(A; B)@ and @A,@ when identical to @A@ (while preserving @A, B,@ delegation
-- to the inner binary concatenation).
concatenateExpressionValues
  :: Expression
  -> Expression
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
concatenateExpressionValues leftExpr rightExpr actualLeft actualRight =
  case rightExpr of
    AtlasMap []
      | MapConcatenation _ _ <- leftExpr ->
          concatenateValues actualLeft actualRight
      | otherwise ->
          rejectRedundant actualLeft
    _ ->
      rejectRedundant
        (buildAtlasMapFromValues makeAtlasMap [leftExpr, rightExpr] [actualLeft, actualRight])
  where
    rejectRedundant equivalentTarget = do
      result <- concatenateValues actualLeft actualRight
      redundant <- equalValues result equivalentTarget >>= booleanCondition
      if redundant then Left RedundantConcatenation else Right result

expressionPageCount :: Expression -> InterpretedValue -> AtlasPageCount
expressionPageCount expressionValue value =
  case expressionValue of
    AtlasMap _ -> nestAtlasPages (interpretedMapPageCount (interpretedMap value))
    MapExpansion _ _ -> nestAtlasPages (interpretedMapPageCount (interpretedMap value))
    _ -> flatAtlasPages
