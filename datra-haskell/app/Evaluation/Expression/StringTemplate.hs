-- | Evaluate string interpolations without rebuilding their capture domains.
module Evaluation.Expression.StringTemplate
  ( evaluateStringTemplate ) where

import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Traversable (mapAccumL)
import DatraLanguage.AST
  ( Expression
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  )
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import Evaluation.Expression.Protected (checkedResult, contextuallySpecify)
import Evaluation.Scope.GenericProtection (genericOperationResultDecision)
import Evaluation.Scope.Protection (runProtectedOperationWithContract)
import StringInterpolation
  ( DependentSlot (..)
  , captureDescriptor
  )

data EvaluatedTemplatePart
  = EvaluatedTemplateLiteral String
  | EvaluatedTemplateCapture InterpretedValue InterpretedValue

evaluateStringTemplate
  :: ScopeActivation
  -> Interpreter
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError InterpretedValue
evaluateStringTemplate protection interpret parts = do
  let expressions = fmap (\(StringTemplateInterpolation expression) -> expression) parts
  values <- traverse interpret expressions
  runProtectedOperationWithContract protection
    genericOperationResultDecision contextuallySpecify (NonEmpty.toList values) $ \actuals ->
      case NonEmpty.nonEmpty (zip (NonEmpty.toList expressions) actuals) of
        Nothing -> Right (neverValue, Nothing)
        Just operands -> do
          evaluated <- traverse (uncurry evaluatePart) operands
          let (count, segments) = mapAccumL segmentAt 0 evaluated
              plan = makeEvaluatedStringTemplate segments
          if count == 0
            then checkedResult (canonicalTemplateText plan [] >>= asciiStringValue)
            else do
              family <- provedStringTemplateValue plan
              pure (family, Nothing)
  where
    evaluatePart expression value = do
      constant <- constantStringText value
      pure (maybe (capturePart expression value) EvaluatedTemplateLiteral constant)

    capturePart expression value =
      case captureDescriptor expression of
        DependentSlot (Just (SimpleIdentifierString name)) _
          | Just underlying <- identifierUnderlyingValue value ->
              EvaluatedTemplateCapture (simpleIdentifierTypeValue name underlying) underlying
        _ -> EvaluatedTemplateCapture value value

    segmentAt index part = case part of
      EvaluatedTemplateLiteral literal ->
        (index, EvaluatedStringTemplateLiteral literal)
      EvaluatedTemplateCapture schema bound ->
        (index + 1, EvaluatedStringTemplateCapture index schema bound)
