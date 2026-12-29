module Evaluation.Identifier
  ( DependentBindingKind (..)
  , interpretIdentifierExpression
  , interpretDependentArgumentName
  ) where

import DatraLanguage.AST
import DatraLanguage.Scoping (DependentBindingKind (..))
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , captureEval
  , deferEval
  , evalExpression
  , liftEitherEval
  , throwEval
  )
import Evaluation.Expression.Protected (runProtected2M)

-- | Single authority for evaluating @$expr@ into a strictly nonempty
-- identifier expression or identifier federation.
interpretIdentifierExpression
  :: Expression
  -> EvalM InterpretedValue
interpretIdentifierExpression body =
  evalExpression body >>= liftEitherEval . identifierValueFromStringValue

-- | Internal error sentinel used solely by the on-demand @it@-independence
-- probe; never returned to callers.
itProbeSentinel :: InterpretingError
itProbeSentinel = UnknownIdentifier "\0it-probe"

-- | Evaluate a dependent declaration's head expression into a fixed or
-- @it@-dependent argument type while preserving @^T@ scope protection,
-- supporting both required (@$a@) and optional (@$a?@, dynamic @(opt)@) heads
-- through one unified authority.
interpretDependentArgumentName
  :: DependentBindingKind
  -> (Either InterpretingError InterpretedValue -> Expression -> EvalM InterpretedValue)
  -> Expression
  -> InterpretedValue
  -> EvalM InterpretedValue
interpretDependentArgumentName bindingKind evaluateInItScope headExpr typeAnnotation = do
  probed <- deferEval (evaluateInItScope (Left itProbeSentinel) headExpr)
  case probed of
    Right staticRaw ->
      runProtected2M staticRaw typeAnnotation $ \actualRaw actualAnnotation ->
        liftEitherEval $ do
          checkAnnotation actualAnnotation
          mNamed <- classifyEvaluatedIdentifierHead actualRaw
          case mNamed of
            Nothing -> Right neverValue
            Just named -> do
              let present = binderNameTypeValue (namedSlotBinder named) actualAnnotation
              if namedSlotIsOptional named
                then eitherValue present actualAnnotation
                else Right present
    Left err | err == itProbeSentinel -> do
      evalInIt <- captureEval (\supplied ->
        evaluateInItScope (Right supplied) headExpr >>= liftEitherEval . extractPresentIdentifier)
      raw <- evaluateInItScope (Right typeAnnotation) headExpr
      runProtected2M raw typeAnnotation $ \actualRaw actualAnnotation ->
        liftEitherEval $ do
          checkAnnotation actualAnnotation
          case optionalUnderlying actualRaw of
            Just presentRaw -> do
              evaluated <- identifierValueFromStringValue presentRaw
              case identifierExpressionLang evaluated of
                Nothing -> Right neverValue
                Just lang -> do
                  requireNonPrivateOptionalName lang
                  let present = dependentArgumentTemplateTypeValue Nothing evaluated evalInIt actualAnnotation
                  eitherValue present actualAnnotation
            Nothing -> do
              evaluated <- identifierValueFromStringValue actualRaw
              case identifierExpressionLang evaluated of
                Nothing -> Right neverValue
                Just _ -> Right (dependentArgumentTemplateTypeValue Nothing evaluated evalInIt actualAnnotation)
    Left err -> throwEval err
  where
    checkAnnotation actualAnnotation = case bindingKind of
      TypedBinding -> requireNonSingletonTypeAnnotation actualAnnotation
      ValueBinding -> Right ()

    extractPresentIdentifier value = case optionalUnderlying value of
      Just present -> identifierValueFromStringValue present
      Nothing -> identifierValueFromStringValue value
