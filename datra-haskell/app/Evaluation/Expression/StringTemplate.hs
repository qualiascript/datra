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
import DatraTypes.Evaluation (EvalM, askScope, evalExpression, liftEitherEval)
import DatraTypes.Scope (scopeActivation)
import DatraTypes.Strings qualified as Strings
import StringInterpolation (captureSlotHead)

evaluateStringTemplate
  :: StringTemplateBody Expression
  -> EvalM InterpretedValue
evaluateStringTemplate body =
  case staticStringTemplate body of
    Just literal -> pure (Strings.maybeStringValue literal)
    Nothing -> do
      scope <- askScope
      let pairs = stringTemplateInterpolations body
      values <- traverse (evalExpression . fst) pairs
      liftEitherEval $ withCheckedProtected (scopeActivation scope) values $ \actuals -> do
        let boundPairs = zipWith (\(expr, trail) actual -> ((expr, actual), trail)) pairs actuals
            boundBody = StringTemplateBody (stringTemplateLeadingLiteral body) boundPairs
        case NonEmpty.nonEmpty (stringTemplateBodySegments boundBody) of
          Nothing -> Right (dischargeProtectedResult Strings.emptyStringValue)
          Just segments -> do
            compiled <- Strings.compileStringTemplate classifyPart segments
            case compiled of
              Strings.StaticTemplateLiteral literal ->
                Right (dischargeProtectedResult (Strings.maybeStringValue literal))
              Strings.ParameterizedTemplate plan ->
                KeepProtected <$> Strings.provedStringTemplateValue plan
  where
    classifyPart (TemplateLiteral literal) =
      Right (Strings.TemplateLiteralPiece (Just literal))
    classifyPart (TemplateInterpolation (expression, value)) =
      Right (maybe (capturePart expression value) Strings.TemplateLiteralPiece (Strings.constantStringValue value))

    capturePart expression value =
      case captureSlotHead expression of
        Just _
          | Just underlying <- identifierUnderlyingValue value ->
              Strings.TemplateCapturePiece value underlying
        _ -> Strings.TemplateCapturePiece value value
