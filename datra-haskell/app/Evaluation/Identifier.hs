module Evaluation.Identifier
  ( interpretIdentifierExpression
  , interpretDependentArgumentName
  ) where

import DatraLanguage.AST
import DatraLanguage.Scoping (expressionContextualItUsage)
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
-- General heads are classified statically via 'expressionContextualItUsage':
-- expressions without free @ContextualIt@ evaluate once to
-- 'FixedIdentifierNames'; @it@-dependent expressions become
-- 'SourceIdentifierNames', retaining structural AST identity only when free of
-- ambient identifiers and lookups.
interpretDependentArgumentName
  :: ScopeActivation
  -> Interpreter
  -> (Either InterpretingError InterpretedValue -> Interpreter)
  -> IdentifierExpression Expression
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretDependentArgumentName protection evaluateStatic evaluateInItScope nameExpression typeAnnotation =
  case literalIdentifierName nameExpression of
    Just ident -> do
      names <- simpleIdentifierNameLang ident
      runProtected1 protection typeAnnotation $ \actualAnnotation ->
        Right (identifierTypeValue names actualAnnotation)
    Nothing -> case nameExpression of
      IdentifierExpressionBody body ->
        let (usesIt, hasFreeAmbient) = expressionContextualItUsage body
        in if not usesIt
          then do
            staticRaw <- evaluateStatic body
            runProtected2 protection staticRaw typeAnnotation $ \actualRaw actualAnnotation -> do
              evaluated <- identifierValueFromStringValue actualRaw
              Right (maybe neverValue (`identifierTypeValue` actualAnnotation) (identifierExpressionLang evaluated))
          else do
            let nameFamily supplied =
                  evaluateInItScope (Right supplied) body >>= identifierValueFromStringValue
                identity
                  | hasFreeAmbient = Nothing
                  | otherwise = Just (normalizeExpression body)
            raw <- evaluateInItScope (Right typeAnnotation) body
            runProtected2 protection raw typeAnnotation $ \actualRaw actualAnnotation -> do
              evaluated <- identifierValueFromStringValue actualRaw
              case identifierExpressionLang evaluated of
                Nothing -> Right neverValue
                Just _ -> Right (dependentArgumentTemplateTypeValue identity evaluated nameFamily actualAnnotation)
