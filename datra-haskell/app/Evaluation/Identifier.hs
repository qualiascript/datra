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
import DatraTypes.Evaluation (Interpreter)
import Evaluation.Scope.Protection (runProtected2)

-- | Single authority for evaluating @$expr@ into a strictly nonempty
-- identifier expression or identifier federation.
interpretIdentifierExpression
  :: Interpreter
  -> Expression
  -> Either InterpretingError InterpretedValue
interpretIdentifierExpression interpret body =
  interpret body >>= identifierValueFromStringValue

-- | Evaluate a dependent argument's name expression into a fixed or
-- @it@-dependent argument type while preserving @^T@ scope protection.
--
-- All heads go through the single expression-evaluation path; single-literal
-- optimization lives exclusively in 'NonEmptyLangSingle' inside
-- 'DatraTypes.Strings.Internal.Lang'.
interpretDependentArgumentName
  :: DependentBindingKind
  -> ScopeActivation
  -> Interpreter
  -> (Either InterpretingError InterpretedValue -> Interpreter)
  -> IdentifierExpression Expression
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretDependentArgumentName bindingKind protection evaluateStatic evaluateInItScope (IdentifierExpressionBody body) typeAnnotation =
  let (usesIt, hasFreeAmbient) = expressionContextualItUsage body
      checkAnnotation actualAnnotation = case bindingKind of
        TypedBinding -> requireNonSingletonTypeAnnotation actualAnnotation
        ValueBinding -> Right ()
  in if not usesIt
    then do
      staticRaw <- evaluateStatic body
      runProtected2 protection staticRaw typeAnnotation $ \actualRaw actualAnnotation -> do
        checkAnnotation actualAnnotation
        evaluated <- identifierValueFromStringValue actualRaw
        Right (maybe neverValue (`identifierTypeValue` actualAnnotation)
          (identifierExpressionLang evaluated))
    else do
      let nameFamily supplied =
            evaluateInItScope (Right supplied) body >>= identifierValueFromStringValue
          identity
            | hasFreeAmbient = Nothing
            | otherwise = Just (normalizeExpression body)
      raw <- evaluateInItScope (Right typeAnnotation) body
      runProtected2 protection raw typeAnnotation $ \actualRaw actualAnnotation -> do
        checkAnnotation actualAnnotation
        evaluated <- identifierValueFromStringValue actualRaw
        case identifierExpressionLang evaluated of
          Nothing -> Right neverValue
          Just _ -> Right (dependentArgumentTemplateTypeValue identity evaluated nameFamily actualAnnotation)
