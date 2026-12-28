module Evaluation.Identifier
  ( DependentBindingKind (..)
  , interpretIdentifierExpression
  , interpretDependentArgumentName
  ) where

import Control.Monad (when)
import DatraLanguage.AST
import DatraLanguage.Scoping (expressionContextualItUsage)
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import Evaluation.Scope.Protection (runProtected2)

-- | Whether a dependent identifier binding was written with @:@ (a type
-- annotation, rejecting singleton RHS values) or @:=@ (a value binding,
-- permitting both singletons and federations).
data DependentBindingKind
  = TypedBinding
  | ValueBinding
  deriving (Eq, Show)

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
      checkAnnotation actualAnnotation =
        when (bindingKind == TypedBinding) (requireNonSingletonTypeAnnotation actualAnnotation)
  in if not usesIt
    then do
      staticRaw <- evaluateStatic body
      runProtected2 protection staticRaw typeAnnotation $ \actualRaw actualAnnotation -> do
        checkAnnotation actualAnnotation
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
        checkAnnotation actualAnnotation
        evaluated <- identifierValueFromStringValue actualRaw
        case identifierExpressionLang evaluated of
          Nothing -> Right neverValue
          Just _ -> Right (dependentArgumentTemplateTypeValue identity evaluated nameFamily actualAnnotation)
