-- | Evaluate string interpolations without rebuilding their capture domains.
module Evaluation.Expression.StringTemplate
  ( evaluateStringTemplate ) where

import Control.Monad.Trans.State.Strict (evalState, state)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression
  , SimpleIdentifierString (..)
  , StringTemplateBody
  , StringTemplateInterpolation (..)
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
  , captureDescriptor
  )

evaluateStringTemplate
  :: ScopeActivation
  -> Interpreter
  -> StringTemplateBody Expression
  -> Either InterpretingError InterpretedValue
evaluateStringTemplate protection interpret body = do
  let parts = stringTemplateBodySegments body
  evaluated <- traverse evaluatePart parts
  let actualValues = [value | Right (_, value) <- NonEmpty.toList evaluated]
  runProtectedOperationWithContract protection
    genericOperationResultDecision contextuallySpecify actualValues $ \actuals -> do
      compiled <- Strings.compileStringTemplate classifyPart (recombine evaluated actuals)
      case compiled of
        Strings.StaticTemplateLiteral literal ->
          checkedResult (Right (Strings.maybeStringValue literal))
        Strings.ParameterizedTemplate plan -> do
          family <- Strings.provedStringTemplateValue plan
          pure (family, Nothing)
  where
    evaluatePart (TemplateLiteral literal) = Right (Left literal)
    evaluatePart (TemplateInterpolation expression) =
      Right . (expression,) <$> interpret expression

    recombine evaluated = evalState (traverse replace evaluated)
      where
        replace (Left literal) = pure (Left literal)
        replace (Right (expression, fallback)) = state $ \vals -> case vals of
          actual : rest -> (Right (expression, actual), rest)
          [] -> (Right (expression, fallback), [])

    classifyPart (Left literal) =
      Strings.TemplateLiteralPiece <$> Strings.validateDatraString literal
    classifyPart (Right (expression, value)) = do
      constant <- Strings.constantStringValue value
      pure (maybe (capturePart expression value) Strings.TemplateLiteralPiece constant)

    capturePart expression value =
      case captureDescriptor expression of
        DependentSlot (Just (SimpleIdentifierString name)) _
          | Just underlying <- identifierUnderlyingValue value ->
              Strings.TemplateCapturePiece (simpleIdentifierTypeValue name underlying) underlying
        _ -> Strings.TemplateCapturePiece value value
