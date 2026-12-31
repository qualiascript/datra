-- | Range, explicit ordinal, formulation-level, and integer projections over
-- 'InterpretedValue'.
module Evaluation.Value.Range
  ( explicitOrdinal
  , explicitInsertion
  , rangeDescription
  , evaluatedRangeLevel
  , evaluatedRangeAccessPolicy
  , rangeInsertion
  , naturalRangeAsEvaluatedRange
  , valuedNaturalRangeAsEvaluatedRange
  , valueRanges
  , interpretedExplicitOrdinal
  , interpretedInteger
  , interpretedFormulationLevel
  , interpretedRangeDescription
  , withIntegerRangeDescription
  , appendSomeSuperEllipsisInsertion
  ) where

import DatraOrdinal (Ordinal, naturalAtOrdinal)
import Evaluation.Value.Semantics
  ( FormulationLevel
  , IntegerRangeDescription
  , formulationLevelFromNatural
  , isNaturalFormulationLevel
  , naturalFormulationLevel
  )
import IntegerLimit (integerLimitToFiniteInteger)
import Evaluation.Value.Types
import NaturalRange qualified
import NumericalOperators.NumericalOperand (someSuperEllipsisLevel)
import SuperEllipsisInsertion
  ( SomeSuperEllipsisInsertion
  , appendSomeSuperEllipsisInsertion
  , eraseSuperEllipsisInsertion
  )
import SuperEllipsisRange qualified as Range
import SuperEllipsisValue
  ( superEllipsisValueInsertion
  , superEllipsisValueOrdinal
  )
import ValuedNaturalRange qualified

withIntegerRangeDescription
  :: IntegerRangeDescription
  -> InterpretedValue
  -> InterpretedValue
withIntegerRangeDescription description =
  modifyAnnotations (\anns -> anns { annotationIntegerRangeDescription = Just description })

interpretedExplicitOrdinal
  :: InterpretedValue
  -> Maybe (FormulationLevel, Ordinal)
interpretedExplicitOrdinal value =
  case exactValueForm value of
    Just (ExplicitForm explicitValue) -> Just (explicitOrdinal explicitValue)
    _ -> Nothing

interpretedInteger :: InterpretedValue -> Maybe Integer
interpretedInteger value =
  case exactValueForm value of
    Just (IntegerForm integer) -> Just integer
    Just (IntegerLimitForm limit) -> integerLimitToFiniteInteger limit
    Just (ExplicitForm (EvaluatedExplicit level _ explicitValue))
      | isNaturalFormulationLevel level ->
          toInteger <$> naturalAtOrdinal (superEllipsisValueOrdinal explicitValue)
    _ -> Nothing

interpretedFormulationLevel :: InterpretedValue -> Maybe FormulationLevel
interpretedFormulationLevel value =
  case exactValueForm value of
    Just (FormulationForm formulation) ->
      Just (formulationLevelFromNatural (someSuperEllipsisLevel formulation))
    _ -> Nothing

interpretedRangeDescription
  :: InterpretedValue
  -> Maybe Range.SuperEllipsisRangeDescription
interpretedRangeDescription value =
  case exactValueForm value of
    Just (RangeForm valueRange) -> Just (rangeDescription valueRange)
    Just (NaturalRangeForm valueRange) ->
      Just (rangeDescription (naturalRangeAsEvaluatedRange valueRange))
    Just (ValuedNaturalRangeForm valueRange) ->
      Just (rangeDescription (valuedNaturalRangeAsEvaluatedRange valueRange))
    _ -> Nothing

explicitOrdinal :: EvaluatedExplicit -> (FormulationLevel, Ordinal)
explicitOrdinal (EvaluatedExplicit level _ value) =
  (level, superEllipsisValueOrdinal value)

explicitInsertion :: EvaluatedExplicit -> SomeSuperEllipsisInsertion
explicitInsertion (EvaluatedExplicit _ _ value) =
  eraseSuperEllipsisInsertion (superEllipsisValueInsertion value)

rangeDescription
  :: EvaluatedRange
  -> Range.SuperEllipsisRangeDescription
rangeDescription (EvaluatedRange _ _ valueRange) =
  Range.describeSuperEllipsisRange valueRange

evaluatedRangeLevel :: EvaluatedRange -> FormulationLevel
evaluatedRangeLevel (EvaluatedRange level _ _) = level

evaluatedRangeAccessPolicy :: EvaluatedRange -> RangeAccessPolicy
evaluatedRangeAccessPolicy (EvaluatedRange _ policy _) = policy

rangeInsertion :: EvaluatedRange -> SomeSuperEllipsisInsertion
rangeInsertion (EvaluatedRange _ _ valueRange) =
  eraseSuperEllipsisInsertion
    (Range.superEllipsisRangeInsertion valueRange)

naturalRangeAsEvaluatedRange :: EvaluatedNaturalRange -> EvaluatedRange
naturalRangeAsEvaluatedRange (EvaluatedNaturalRange valueRange) =
  EvaluatedRange
    naturalFormulationLevel
    ClippableRangeFederation
    (NaturalRange.naturalRangeEllipsisRange valueRange)

valuedNaturalRangeAsEvaluatedRange
  :: EvaluatedValuedNaturalRange
  -> EvaluatedRange
valuedNaturalRangeAsEvaluatedRange
    (EvaluatedValuedNaturalRange valueRange) =
  EvaluatedRange
    naturalFormulationLevel
    ExactRangeInsertion
    (ValuedNaturalRange.valuedNaturalRangeEllipsisRange valueRange)

valueRanges :: InterpretedValue -> Maybe [EvaluatedRange]
valueRanges value =
  case exactValueForm value of
    Just (RangeForm valueRange) -> Just [valueRange]
    Just (NaturalRangeForm valueRange) ->
      Just [naturalRangeAsEvaluatedRange valueRange]
    Just (ValuedNaturalRangeForm valueRange) ->
      Just [valuedNaturalRangeAsEvaluatedRange valueRange]
    Just (RangeConcatenationForm ranges _) -> Just ranges
    _ -> Nothing
