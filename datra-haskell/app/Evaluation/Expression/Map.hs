-- | Structural map construction used by the expression interpreter.
module Evaluation.Expression.Map
  ( buildAtlasMapFromValues
  , buildAtlasExpansionFromValues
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

expressionPageCount :: Expression -> InterpretedValue -> AtlasPageCount
expressionPageCount expressionValue value =
  case expressionValue of
    AtlasMap _ -> nestAtlasPages (interpretedMapPageCount (interpretedMap value))
    MapSequence _ -> nestAtlasPages (interpretedMapPageCount (interpretedMap value))
    MapExpansion _ _ -> nestAtlasPages (interpretedMapPageCount (interpretedMap value))
    _ -> flatAtlasPages
