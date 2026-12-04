-- | Evaluation of string-template values and their typed capture plans.
module Evaluation.Expression.StringTemplate
  ( evaluateStringTemplate ) where

import Control.Monad (foldM)
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( Expression (AsciiStringLiteral)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  )
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import Evaluation.Expression.Protected
  ( checkedProtectedBinary
  , checkedProtectedUnary
  )
import Evaluation.Scope.Protection (runProtectedOperation)
import StringInterpolation
  ( DependentSlot (..)
  , captureDescriptor
  )

data EvaluatedTemplatePart
  = EvaluatedTemplateLiteral InterpretedValue String
  | EvaluatedTemplateCapture InterpretedValue InterpretedValue

evaluateStringTemplate
  :: ScopeActivation
  -> Interpreter
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError InterpretedValue
evaluateStringTemplate protection interpret parts = do
  evaluated <- traverse interpretPart parts
  let firstPart :| remainingParts = evaluated
      firstValue = partValue firstPart
      remaining = map partValue remainingParts
  result <- foldM concatenateTemplateValues firstValue remaining
  runProtectedOperation protection [result] $ \actuals ->
    case actuals of
      [actual] ->
        let segments = templateSegments evaluated
            templated = templateValue actual
        in Right
          (if any isCapture evaluated
            then withStringTemplatePlan
              (makeEvaluatedStringTemplate segments)
              templated
            else templated)
      _ -> Right neverValue
  where
    interpretPart
        (StringTemplateInterpolation (AsciiStringLiteral literal)) = do
      value <- asciiStringValue literal
      pure (EvaluatedTemplateLiteral value literal)
    interpretPart (StringTemplateInterpolation expressionValue) = do
      value <- interpret expressionValue
      converted <- checkedProtectedUnary protection
        toStringValue value
      pure
        (case interpretedSemanticResult converted of
          CanonicalAsciiString literal -> EvaluatedTemplateLiteral converted literal
          _ -> EvaluatedTemplateCapture
            converted (captureSchema expressionValue value))

    captureSchema expressionValue value =
      case captureDescriptor expressionValue of
        DependentSlot (Just (SimpleIdentifierString name)) _
          | Just underlying <- identifierUnderlyingValue value ->
              simpleIdentifierTypeValue name underlying
        _ -> value

    partValue part =
      case part of
        EvaluatedTemplateLiteral value _ -> value
        EvaluatedTemplateCapture value _ -> value

    isCapture part =
      case part of
        EvaluatedTemplateCapture {} -> True
        EvaluatedTemplateLiteral {} -> False

    templateSegments (first :| remaining) =
      let (nextIndex, firstSegment) = segmentAt 0 first
      in snd (foldl appendPart
        (nextIndex, firstSegment :| []) remaining)
    appendPart (captureIndex, segments) part =
      let (nextIndex, segment) = segmentAt captureIndex part
      in (nextIndex, segments <> (segment :| []))
    segmentAt captureIndex part = case part of
      EvaluatedTemplateLiteral _ literal ->
        (captureIndex, EvaluatedStringTemplateLiteral literal)
      EvaluatedTemplateCapture _ schema ->
        ( captureIndex + 1
        , EvaluatedStringTemplateCapture
            captureIndex
            schema
            (argumentSchemaPositionalDomain
              (argumentSchemaFromValue schema))
        )

    concatenateTemplateValues left right =
      checkedProtectedBinary protection concatenateValues left right
