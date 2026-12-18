-- | Access through the two-position map view of an identifier type.
module Evaluation.Access.Identifier
  ( accessDependentArgumentType
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraOrdinal
  ( Ordinal
  , finiteOrdinal
  , isZeroOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omegaPower
  )
import Evaluation.Access.Federation (requireInsertion)
import Evaluation.Error (InterpretingError (AccessRejected))
import Evaluation.Map (emptyAtlasMap, makeFlatAtlasMap)
import Evaluation.Value
import MapOperators.AccessOperator (validateAccessSelection)
import Numeric.Natural (Natural)
import SuperEllipsisInsertion
  ( someSuperEllipsisInsertionOrderType
  , someSuperEllipsisInsertionPositionAt
  , someSuperEllipsisInsertionRank
  )

accessDependentArgumentType
  :: InterpretedValue
  -> EvaluatedDependentArgumentType
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessDependentArgumentType original identifier insertionValue = do
  insertion <- requireInsertion insertionValue
  let insertionOrderType = someSuperEllipsisInsertionOrderType insertion
  Bifunctor.first AccessRejected
    (validateAccessSelection
      (omegaPower (someSuperEllipsisInsertionRank insertion))
      insertionOrderType
      sourceOrderType
      (someSuperEllipsisInsertionPositionAt insertion))
  case naturalAtOrdinal insertionOrderType of
    Nothing ->
      -- Validation against a two-position map always rejects this case.
      pure emptyAtlasMap
    Just cardinality -> do
      positions <- traverse (selectedPosition insertion) (finitePositions cardinality)
      accessPositions (evaluatedIdentifierName identifier) positions
  where
    underlying = evaluatedIdentifierUnderlying identifier
    accessPositions _ [] = Right emptyAtlasMap
    accessPositions identifierStringValue [position] = maybe
      (Right emptyAtlasMap)
      Right
      (valueAt identifierStringValue position)
    accessPositions identifierStringValue positions
      | positions == map finiteOrdinal (finitePositions sourceCardinality) =
          Right original
      | otherwise =
          Right
            (makeFlatAtlasMap
              [ value
              | position <- positions
              , Just value <- [valueAt identifierStringValue position]
              ])

    valueAt identifierStringValue position
      | isZeroOrdinal position = Just identifierStringValue
      | position == finiteOrdinal 1 = Just underlying
      | otherwise = interpretedMapValueAt sourceMap position

    sourceMap = interpretedMap original
    sourceOrderType = interpretedMapFinalOrderType sourceMap
    sourceCardinality = maybe 0 id (naturalAtOrdinal sourceOrderType)

selectedPosition
  :: SomeSuperEllipsisInsertion
  -> Natural
  -> Either InterpretingError Ordinal
selectedPosition insertion position =
  case someSuperEllipsisInsertionPositionAt insertion (finiteOrdinal position) of
    Just selected -> Right selected
    Nothing -> Right (finiteOrdinal 0)

finitePositions :: Natural -> [Natural]
finitePositions = naturalsBelow
