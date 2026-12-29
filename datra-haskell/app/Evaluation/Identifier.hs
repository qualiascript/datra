module Evaluation.Identifier
  ( DependentBindingKind (..)
  , interpretIdentifierExpression
  , interpretDependentArgumentName
  ) where

import DatraLanguage.AST
import DatraLanguage.Scoping
  ( DependentBindingKind (..)
  , expressionReferencesScoped
  )
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , captureEval
  , evalExpression
  , liftEitherEval
  )
import Evaluation.Expression.Protected (runProtected2M)

-- | Single authority for evaluating @$expr@ into a strictly nonempty
-- identifier expression or identifier federation.
interpretIdentifierExpression
  :: Expression
  -> EvalM InterpretedValue
interpretIdentifierExpression body =
  evalExpression body >>= liftEitherEval . identifierValueFromStringValue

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
interpretDependentArgumentName bindingKind evaluateInItScope headExpr typeAnnotation
  | not (expressionReferencesScoped (const False) headExpr) = do
      staticRaw <- evalExpression headExpr
      wrapHead staticRaw (\named actualAnnotation ->
        binderNameTypeValue (namedSlotBinder named) actualAnnotation)
  | otherwise = do
      evalInIt <- captureEval (\supplied ->
        evaluateInItScope (Right supplied) headExpr >>= liftEitherEval . extractPresentIdentifier)
      raw <- evaluateInItScope (Right typeAnnotation) headExpr
      wrapHead raw (\named actualAnnotation ->
        dependentArgumentTemplateTypeValue Nothing
          (makeIdentifierFederationValue (binderNameLanguage (namedSlotBinder named)))
          evalInIt
          actualAnnotation)
  where
    wrapHead rawValue buildPresent =
      runProtected2M rawValue typeAnnotation $ \actualRaw actualAnnotation ->
        liftEitherEval $ do
          checkAnnotation actualAnnotation
          mNamed <- classifyEvaluatedIdentifierHead actualRaw
          case mNamed of
            Nothing -> Right neverValue
            Just named ->
              let present = buildPresent named actualAnnotation
              in if namedSlotIsOptional named
                then eitherValue present actualAnnotation
                else Right present

    checkAnnotation actualAnnotation = case bindingKind of
      TypedBinding -> requireNonSingletonTypeAnnotation actualAnnotation
      ValueBinding -> Right ()

    extractPresentIdentifier value = case optionalUnderlying value of
      Just present -> identifierValueFromStringValue present
      Nothing -> identifierValueFromStringValue value
