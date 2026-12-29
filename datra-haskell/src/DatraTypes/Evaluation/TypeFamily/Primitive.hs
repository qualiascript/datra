-- | Fundamental typing operations for primitive Datra types.
module Evaluation.TypeFamily.Primitive
  ( specifyPrimitiveType
  , decidePrimitiveSubfederation
  ) where

import Data.Maybe (isJust)
import Evaluation.Error (InterpretingError (ExpectedPrimitiveType))
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

specifyPrimitiveType
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyPrimitiveType decideSubfederation source target =
  case decideSubfederation source target of
    DecisionProved () -> Right source
    _ -> Left ExpectedPrimitiveType

decidePrimitiveSubfederation
  :: InterpretedValue
  -> PrimitiveType
  -> Decision ()
decidePrimitiveSubfederation source target =
  if accepted then DecisionProved () else DecisionRefuted
  where
    accepted = case (valueFederationForm source, target) of
      (_, RangePrimitive kind) -> isRange (valueFederation source) kind
      (CoalizationForm operand, expected) ->
        case decidePrimitiveSubfederation operand expected of
          DecisionProved () -> True
          _ -> False
      (_, AnyPrimitive) -> True
      (_, OrdinalPrimitive) -> isTransfiniteOrdinal
        (interpretedSemantics source)
      (PrimitiveTypeForm actual, expected) | actual == expected -> True
      (FunctionForm _, PrimitiveFunctionBodyPrimitive) ->
        isJust (interpretedFunctionBody source)
      _ -> False

    isRange value kind
      | Just description <- interpretedIntegerRangeDescription value =
          integerRangeDescriptionKind description == kind
      | otherwise = case (valueFederationForm value, kind) of
          (CoalizationForm operand, _) -> isRange operand kind
          (PrimitiveTypeForm (RangePrimitive actual), expected) -> actual == expected
          (NaturalRangeForm _, IntegerRangeKind) -> True
          (IntegerRangeForm _, IntegerRangeKind) -> True
          (RangeForm _, IntegerRangeKind) -> True
          (RangeConcatenationForm _ _, IntegerRangeKind) -> True
          (ValuedNaturalRangeForm _, ValuedIntegerRangeKind) -> True
          (ValuedIntegerRangeForm _, ValuedIntegerRangeKind) -> True
          _ -> False

isTransfiniteOrdinal :: ValueSemantics -> Bool
isTransfiniteOrdinal semantics = case semantics of
  ExplicitSemantics level _ -> level > naturalFormulationLevel
  FormulationSemantics level -> level > dotFormulationLevel
  DependentDeclarationSemantics _ _ body assigned ->
    case assigned of
      Just given -> isTransfiniteOrdinal given
      Nothing -> case body of
        StaticRuleIdentity underlying -> isTransfiniteOrdinal underlying
        DynamicRuleIdentity _ -> False
  SpecificationSemantics source _ -> isTransfiniteOrdinal source
  _ -> False
