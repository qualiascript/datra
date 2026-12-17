module Evaluation.Identifier
  ( interpretIdentifierExpression
  , interpretDependentArgumentName
  ) where

import Data.Either (isRight)
import DatraLanguage.AST
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import Evaluation.Scope.Protection (runProtected1, runProtected2)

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
-- Simple literal heads short-circuit through 'evaluateStaticIdentifierName'.
-- General heads are probed semantically with a lazy @Left OperationHasNoEffect@
-- @ContextualIt@ binding: if the probe is never demanded, the name is proved
-- independent of @it@ and normalizes to 'FixedIdentifierNames'; otherwise it
-- becomes 'SourceIdentifierNames', retaining structural AST identity only when
-- evaluation also succeeds in the isolated contextual scope (zero free ambient
-- bindings).
interpretDependentArgumentName
  :: ScopeActivation
  -> (Either InterpretingError InterpretedValue -> Interpreter)
  -> (Either InterpretingError InterpretedValue -> Interpreter)
  -> IdentifierExpression Expression
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretDependentArgumentName protection evaluateInItScope evaluateInIsolatedItScope nameExpression typeAnnotation =
  case literalIdentifierName nameExpression of
    Just _ -> do
      mName <- evaluateStaticIdentifierName
        (evaluateInItScope (Left OperationHasNoEffect))
        nameExpression
      runProtected1 protection typeAnnotation $ \actualAnnotation ->
        Right (maybe neverValue (`binderNameTypeValue` actualAnnotation) mName)
    Nothing -> case nameExpression of
      IdentifierExpressionBody body ->
        interpretDependentArgumentNameFamily
          protection evaluateInItScope evaluateInIsolatedItScope body typeAnnotation

interpretDependentArgumentNameFamily
  :: ScopeActivation
  -> (Either InterpretingError InterpretedValue -> Interpreter)
  -> (Either InterpretingError InterpretedValue -> Interpreter)
  -> Expression
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretDependentArgumentNameFamily
    protection evaluateInItScope evaluateInIsolatedItScope body typeAnnotation =
  case evaluateInItScope (Left OperationHasNoEffect) body of
    Right staticRaw ->
      runProtected2 protection staticRaw typeAnnotation $ \actualRaw actualAnnotation -> do
        evaluated <- identifierValueFromStringValue actualRaw
        Right (maybe neverValue (`identifierTypeValue` actualAnnotation) (identifierExpressionLang evaluated))
    Left OperationHasNoEffect -> do
      let nameFamily supplied =
            evaluateInItScope (Right supplied) body >>= identifierValueFromStringValue
      raw <- evaluateInItScope (Right typeAnnotation) body
      runProtected2 protection raw typeAnnotation $ \actualRaw actualAnnotation -> do
        evaluated <- identifierValueFromStringValue actualRaw
        case identifierExpressionLang evaluated of
          Nothing -> Right neverValue
          Just _ ->
            let identity
                  | isRight (evaluateInIsolatedItScope (Right actualAnnotation) body) =
                      Just (normalizeExpression body)
                  | otherwise = Nothing
            in Right (dependentArgumentTemplateTypeValue identity evaluated nameFamily actualAnnotation)
    Left failure -> Left failure
