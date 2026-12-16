module Evaluation.Identifier
  ( IdentifierNameRule (..)
  , interpretIdentifierExpression
  , interpretSimpleDependentArgument
  , interpretDependentArgumentName
  , interpretDependentArgumentNameFamily
  , identifierNameRuleEvidence
  ) where

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt), contextualSurfaceName, isContextualAccessOf )
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.Protection (runProtected1)

-- | Whether a structurally inspectable dependent argument name rule is static
-- or depends on the contextual witness @it@.
data IdentifierNameRule
  = StaticIdentifierNameRule Expression
  | DependentIdentifierNameRule Expression
  deriving (Eq, Show)

-- | A structural identity is available when all free reads are of the
-- supplied witness.
identifierNameRuleEvidence :: Expression -> Maybe IdentifierNameRule
identifierNameRuleEvidence source =
  let normalized = normalizeExpression source
  in (\depends -> if depends
      then DependentIdentifierNameRule normalized
      else StaticIdentifierNameRule normalized)
    <$> readsWitness normalized
  where
    readsWitness expressionValue
      | isContextualAccessOf ContextualIt expressionValue = Just True
    readsWitness expressionValue = case expressionValue of
      IdentifierReference name
        | simpleIdentifierStringText name == contextualSurfaceName ContextualIt -> Just True
      AsciiStringLiteral {} -> Just False
      EllipsisNatural {} -> Just False
      BooleanLiteral {} -> Just False
      NothingLiteral -> Just False
      IdentifierExpression {} -> children
      StringTemplate {} -> children
      SyntaxBoundary {} -> children
      MapConcatenation {} -> children
      MapSequence {} -> children
      AtlasMap {} -> children
      MapAccess {} -> children
      EitherType {} -> children
      OptionalType {} -> children
      Equality {} -> children
      Conditional {} -> children
      _ -> Nothing
      where
        children = or <$> traverse readsWitness (expressionChildren expressionValue)

-- | Evaluate @$expr@ uniformly into a strictly nonempty identifier expression.
interpretIdentifierExpression
  :: Interpreter
  -> Expression
  -> Either InterpretingError InterpretedValue
interpretIdentifierExpression interpret body = do
  value <- interpret body
  case Strings.valueString value of
    Just (Just text) -> Right (makeIdentifierExpression text)
    Just Nothing -> Left Strings.emptyIdentifierError
    Nothing -> Left (LookupRequiresString (interpretedValueKind value))

interpretSimpleDependentArgument
  :: ScopeActivation
  -> String
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretSimpleDependentArgument protection identifierString typeAnnotation = do
  _ <- Strings.validateNonEmptyDatraString identifierString
  runProtected1 protection typeAnnotation $ \actualAnnotation ->
    Right (simpleIdentifierTypeValue identifierString actualAnnotation)

interpretDependentArgumentName
  :: ScopeActivation
  -> (InterpretedValue -> Interpreter)
  -> IdentifierExpression Expression
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretDependentArgumentName protection evaluateInItScope nameExpression typeAnnotation =
  case literalIdentifierName nameExpression of
    Just (SimpleIdentifierString identifierString) ->
      interpretSimpleDependentArgument protection identifierString typeAnnotation
    Nothing -> case nameExpression of
      IdentifierExpressionBody body ->
        interpretDependentArgumentNameFamily protection evaluateInItScope body typeAnnotation

requireNonEmptyNameValue :: InterpretedValue -> Either InterpretingError InterpretedValue
requireNonEmptyNameValue value =
  case Strings.stringLanguageOf value of
    Just lang
      | Nothing <- Strings.nonEmptyStringLang lang -> Left Strings.emptyIdentifierError
    _ -> Right value

interpretDependentArgumentNameFamily
  :: ScopeActivation
  -> (InterpretedValue -> Interpreter)
  -> Expression
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretDependentArgumentNameFamily protection evaluateInItScope body typeAnnotation = do
  let nameFamily supplied = evaluateInItScope supplied body >>= requireNonEmptyNameValue
  identifier <- nameFamily typeAnnotation
  case (identifierNameRuleEvidence body, Strings.valueNonEmptyString identifier >>= Strings.stringToIdentifierName) of
    (Just (StaticIdentifierNameRule _), Just (SimpleIdentifierString identifierString)) ->
      interpretSimpleDependentArgument protection identifierString typeAnnotation
    (Just (StaticIdentifierNameRule _), _) ->
      Right (identifierTemplateTypeValue identifier typeAnnotation)
    (Just (DependentIdentifierNameRule ruleExpression), _) ->
      Right (dependentArgumentTemplateTypeValue (Just ruleExpression) identifier nameFamily typeAnnotation)
    (Nothing, _) ->
      Right (dependentArgumentTemplateTypeValue Nothing identifier nameFamily typeAnnotation)
