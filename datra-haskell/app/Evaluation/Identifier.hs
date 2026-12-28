module Evaluation.Identifier
  ( DependentBindingKind (..)
  , DependentAnnotation (..)
  , validateDependentAnnotation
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

-- | Validated RHS of a dependent identifier binding: a @:@ type annotation
-- carries an opaque 'NonSingletonType' witness, whereas @:=@ accepts any
-- evaluated value.
data DependentAnnotation
  = TypedAnnotation !NonSingletonType
  | ValueAnnotation !InterpretedValue

dependentAnnotationValue :: DependentAnnotation -> InterpretedValue
dependentAnnotationValue (TypedAnnotation witness) = nonSingletonTypeValue witness
dependentAnnotationValue (ValueAnnotation value) = value

validateDependentAnnotation
  :: DependentBindingKind
  -> InterpretedValue
  -> Either InterpretingError DependentAnnotation
validateDependentAnnotation TypedBinding value =
  TypedAnnotation <$> requireNonSingletonTypeAnnotation value
validateDependentAnnotation ValueBinding value =
  Right (ValueAnnotation value)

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
  in if not usesIt
    then do
      staticRaw <- evaluateStatic body
      runProtected2 protection staticRaw typeAnnotation $ \actualRaw actualAnnotation -> do
        validated <- validateDependentAnnotation bindingKind actualAnnotation
        evaluated <- identifierValueFromStringValue actualRaw
        Right (maybe neverValue (`identifierTypeValue` dependentAnnotationValue validated)
          (identifierExpressionLang evaluated))
    else do
      let nameFamily supplied =
            evaluateInItScope (Right supplied) body >>= identifierValueFromStringValue
          identity
            | hasFreeAmbient = Nothing
            | otherwise = Just (normalizeExpression body)
      raw <- evaluateInItScope (Right typeAnnotation) body
      runProtected2 protection raw typeAnnotation $ \actualRaw actualAnnotation -> do
        validated <- validateDependentAnnotation bindingKind actualAnnotation
        evaluated <- identifierValueFromStringValue actualRaw
        case identifierExpressionLang evaluated of
          Nothing -> Right neverValue
          Just _ -> Right (dependentArgumentTemplateTypeValue identity evaluated nameFamily
            (dependentAnnotationValue validated))
