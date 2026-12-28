-- | Evaluate unified string templates (zero or more interpolations) without
-- rebuilding their capture domains.
module Evaluation.Expression.StringTemplate
  ( evaluateStringTemplate ) where

import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression
  , StringTemplateBody (..)
  , StringTemplateInterpolation (..)
  , staticStringTemplate
  , stringTemplateBodySegments
  )
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Strings qualified as Strings
import Evaluation.Expression.Protected (checkedResult, contextuallySpecify)
import Evaluation.Scope.GenericProtection (genericOperationResultDecision)
import Evaluation.Scope.Protection (runProtectedOperationWithContract)
import StringInterpolation
  ( DependentSlot (..)
  , DependentSlotHeader (NamedCaptureSlot)
  , captureDescriptor
  )

evaluateStringTemplate
  :: ScopeActivation
  -> Interpreter
  -> StringTemplateBody Expression
  -> Either InterpretingError InterpretedValue
evaluateStringTemplate protection interpret body =
  case staticStringTemplate body of
    Just literal -> Right (Strings.maybeStringValue literal)
    Nothing -> do
      let pairs = stringTemplateInterpolations body
      values <- traverse (interpret . fst) pairs
      runProtectedOperationWithContract protection
        genericOperationResultDecision contextuallySpecify values $ \actuals -> do
          let boundPairs = zipWith (\(expr, trail) actual -> ((expr, actual), trail)) pairs actuals
              boundBody = StringTemplateBody (stringTemplateLeadingLiteral body) boundPairs
          case NonEmpty.nonEmpty (stringTemplateBodySegments boundBody) of
            Nothing -> checkedResult (Right Strings.emptyStringValue)
            Just segments -> do
              compiled <- Strings.compileStringTemplate classifyPart segments
              case compiled of
                Strings.StaticTemplateLiteral literal ->
                  checkedResult (Right (Strings.maybeStringValue literal))
                Strings.ParameterizedTemplate plan -> do
                  family <- Strings.provedStringTemplateValue plan
                  pure (family, Nothing)
  where
    classifyPart (TemplateLiteral literal) =
      Right (Strings.TemplateLiteralPiece (Just literal))
    classifyPart (TemplateInterpolation (expression, value)) =
      Right (maybe (capturePart expression value) Strings.TemplateLiteralPiece (Strings.constantStringValue value))

    capturePart expression value =
      case captureDescriptor expression of
        DependentSlot (NamedCaptureSlot _ _) _
          | Just underlying <- identifierUnderlyingValue value ->
              Strings.TemplateCapturePiece value underlying
        _ -> Strings.TemplateCapturePiece value value
