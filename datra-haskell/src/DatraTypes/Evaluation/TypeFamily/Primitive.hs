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
    accepted = case (interpretedForm source, target) of
      (CoalizationForm operand, expected) ->
        case decidePrimitiveSubfederation operand expected of
          DecisionProved () -> True
          _ -> False
      (_, AnyPrimitive) -> True
      (_, OrdinalPrimitive) -> isTransfiniteOrdinal
        (interpretedSemantics source)
      (PrimitiveTypeForm actual, expected) | actual == expected -> True
      (FunctionForm _, SyntaxPrimitive FunctionBodyAST) ->
        isJust (interpretedFunctionBody source)
      (_, RangePrimitive kind) -> isRange source kind
      _ -> False

    rangeWithInfinity alternatives kind =
      let left = evaluatedEitherLeft alternatives
          right = evaluatedEitherRight alternatives
      in (isInfinity left && isRange right kind)
          || (isRange left kind && isInfinity right)

    isInfinity value =
      case interpretedSemanticResult value of
        CanonicalIntegerLimit _ -> True
        _ -> False

    isRange value kind =
      case (interpretedForm value, kind) of
        (CoalizationForm operand, _) -> isRange operand kind
        (PrimitiveTypeForm (RangePrimitive actual), expected) -> actual == expected
        (_, _) | isInfinity value -> True
        (NaturalRangeForm _, IntegerRangeKind) -> True
        (IntegerRangeForm _, IntegerRangeKind) -> True
        (RangeForm _, IntegerRangeKind) -> True
        (RangeConcatenationForm _ _, IntegerRangeKind) -> True
        (ValuedNaturalRangeForm _, ValuedIntegerRangeKind) -> True
        (ValuedIntegerRangeForm _, ValuedIntegerRangeKind) -> True
        (ConcatenatedMapForm left right, _) ->
          isRange left kind && isRange right kind
        (EitherForm nested, _) -> rangeWithInfinity nested kind
        _ -> False

isTransfiniteOrdinal :: ValueSemantics -> Bool
isTransfiniteOrdinal semantics = case semantics of
  ExplicitSemantics level _ -> level > 1
  FormulationSemantics level -> level > 0
  DependentArgumentTypeSemantics _ underlying _ _ ->
    isTransfiniteOrdinal underlying
  AssignmentSemantics _ _ given -> isTransfiniteOrdinal given
  SpecificationSemantics source _ -> isTransfiniteOrdinal source
  _ -> False
