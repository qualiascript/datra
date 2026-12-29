module Evaluation.Identifier
  ( DependentBindingKind (..)
  , interpretIdentifierExpression
  , interpretDependentArgumentName
  ) where

import DatraLanguage.AST
import DatraLanguage.Scoping
  ( DependentBindingKind (..)
  , expressionContextualItUsage
  )
import DatraTypes
import DatraTypes.Evaluation (EvalM, captureEval, evalExpression, liftEitherEval)
import Evaluation.Expression.Protected (runProtected2M)

-- | Single authority for evaluating @$expr@ into a strictly nonempty
-- identifier expression or identifier federation.
interpretIdentifierExpression
  :: Expression
  -> EvalM InterpretedValue
interpretIdentifierExpression body =
  evalExpression body >>= liftEitherEval . identifierValueFromStringValue

-- | Evaluate a dependent argument's name expression into a fixed or
-- @it@-dependent argument type while preserving @^T@ scope protection.
--
-- All heads go through the single expression-evaluation path; single-literal
-- optimization lives exclusively in 'NonEmptyLangSingle' inside
-- 'DatraTypes.Strings.Internal.Lang'.
interpretDependentArgumentName
  :: DependentBindingKind
  -> (Either InterpretingError InterpretedValue -> Expression -> EvalM InterpretedValue)
  -> IdentifierExpression Expression
  -> InterpretedValue
  -> EvalM InterpretedValue
interpretDependentArgumentName bindingKind evaluateInItScope (IdentifierExpressionBody body) typeAnnotation =
  let (usesIt, hasFreeAmbient) = expressionContextualItUsage body
      checkAnnotation actualAnnotation = case bindingKind of
        TypedBinding -> requireNonSingletonTypeAnnotation actualAnnotation
        ValueBinding -> Right ()
  in if not usesIt
    then do
      staticRaw <- evalExpression body
      runProtected2M staticRaw typeAnnotation $ \actualRaw actualAnnotation ->
        liftEitherEval $ do
          checkAnnotation actualAnnotation
          evaluated <- identifierValueFromStringValue actualRaw
          Right (maybe neverValue (`identifierTypeValue` actualAnnotation)
            (identifierExpressionLang evaluated))
    else do
      evalInIt <- captureEval (\supplied ->
        evaluateInItScope (Right supplied) body >>= liftEitherEval . identifierValueFromStringValue)
      let identity
            | hasFreeAmbient = Nothing
            | otherwise = Just (normalizeExpression body)
      raw <- evaluateInItScope (Right typeAnnotation) body
      runProtected2M raw typeAnnotation $ \actualRaw actualAnnotation ->
        liftEitherEval $ do
          checkAnnotation actualAnnotation
          evaluated <- identifierValueFromStringValue actualRaw
          case identifierExpressionLang evaluated of
            Nothing -> Right neverValue
            Just _ -> Right (dependentArgumentTemplateTypeValue identity evaluated evalInIt actualAnnotation)
