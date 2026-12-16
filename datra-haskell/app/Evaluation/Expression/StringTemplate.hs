-- | Evaluate string interpolations without rebuilding their capture domains.
module Evaluation.Expression.StringTemplate
  ( evaluateStringTemplate ) where

import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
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
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError InterpretedValue
evaluateStringTemplate protection interpret parts = do
  let expressions = fmap (\(StringTemplateInterpolation expression) -> expression) parts
  values <- traverse interpret expressions
  runProtectedOperationWithContract protection
    genericOperationResultDecision contextuallySpecify values $ \actuals -> do
      compiled <- Strings.compileStringTemplate classifyPart (NonEmpty.zip expressions actuals)
      case compiled of
        Strings.StaticTemplateLiteral literal ->
          checkedResult (Right (Strings.maybeStringValue literal))
        Strings.ParameterizedTemplate plan -> do
          family <- Strings.provedStringTemplateValue plan
          pure (family, Nothing)
  where
    classifyPart (expression, value) = do
      constant <- Strings.constantStringValue value
      pure (maybe (capturePart expression value) Strings.TemplateLiteralPiece constant)

    capturePart expression value =
      case captureDescriptor expression of
        DependentSlot (Just (SimpleIdentifierString name)) _
          | Just underlying <- identifierUnderlyingValue value ->
              Strings.TemplateCapturePiece (simpleIdentifierTypeValue name underlying) underlying
        _ -> Strings.TemplateCapturePiece value value
