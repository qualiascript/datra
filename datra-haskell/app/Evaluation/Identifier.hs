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
  ( ContextualRole (ContextualIt), isContextualAccessOf )
import DatraLanguage.Identifier (isIdentifierValue)
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope
  ( DeclarationLayerIdentity (ContextualDeclarationLayer)
  , DependentDeclarationLayer (dependentDeclarationLayerIdentity)
  , Scope (scopeDependentDeclarationLayers)
  , dependentDeclarationLayerMembers
  )
import Evaluation.Scope
  ( declarationAcceptsName
  , scopedDependentDeclarationValue
  )
import Evaluation.Scope.Contextual (extendContextualScope)
import Evaluation.Scope.Protection (runProtected1)

-- | Structural classification of a dependent-argument name expression:
-- either independent of the contextual @it@ witness or structurally derived
-- from it.
data IdentifierNameRule
  = StaticIdentifierNameRule Expression
  | DependentIdentifierNameRule Expression
  deriving (Eq, Show)

-- | A structural identity is available when all free reads are of the
-- supplied contextual @it@ witness installed in the active contextual layer.
identifierNameRuleEvidence :: Scope -> Expression -> Maybe IdentifierNameRule
identifierNameRuleEvidence scope source =
  let normalized = normalizeExpression source
      contextualScope = extendContextualScope ContextualIt (Left OperationHasNoEffect) scope
  in classify normalized <$> readsWitness contextualScope normalized
  where
    classify normalized False = StaticIdentifierNameRule normalized
    classify normalized True = DependentIdentifierNameRule normalized

    readsWitness _ expressionValue
      | isContextualAccessOf ContextualIt expressionValue = Just True
    readsWitness contextualScope expressionValue = case expressionValue of
      IdentifierReference (SimpleIdentifierString name)
        | resolvesTopContextualIt contextualScope name -> Just True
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
        children = or <$> traverse (readsWitness contextualScope)
          (expressionChildren expressionValue)

    resolvesTopContextualIt contextualScope name =
      go (scopeDependentDeclarationLayers contextualScope)
      where
        go [] = False
        go (layer : rest) =
          case filter (declarationAcceptsName name) (dependentDeclarationLayerMembers layer) of
            [] -> go rest
            matches ->
              dependentDeclarationLayerIdentity layer == Just (ContextualDeclarationLayer ContextualIt)
                && any isContextualItSurface matches
        isContextualItSurface scoped =
          maybe False (isContextualAccessOf ContextualIt . dependentDeclarationImplementation)
            (scopedDependentDeclarationValue scoped)

interpretIdentifierExpression
  :: Interpreter
  -> Expression
  -> Either InterpretingError InterpretedValue
interpretIdentifierExpression interpret body = case body of
  AsciiStringLiteral name ->
    Right (makeIdentifierExpression (SimpleIdentifierString name))
  _ -> do
    value <- interpret body
    case interpretedSemanticResult value of
      CanonicalAsciiString name -> Right
        (makeIdentifierExpression (SimpleIdentifierString name))
      _ -> Left (LookupRequiresString (interpretedValueKind value))

interpretSimpleDependentArgument
  :: ScopeActivation
  -> String
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretSimpleDependentArgument protection identifierString typeAnnotation =
  runProtected1 protection typeAnnotation $ \actualAnnotation ->
    Right (simpleIdentifierTypeValue identifierString actualAnnotation)

interpretDependentArgumentName
  :: ScopeActivation
  -> (InterpretedValue -> Interpreter)
  -> Scope
  -> IdentifierExpression Expression
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretDependentArgumentName protection evaluateInItScope scope nameExpression typeAnnotation =
  case literalIdentifierName nameExpression of
    Just (SimpleIdentifierString identifierString) ->
      interpretSimpleDependentArgument protection identifierString typeAnnotation
    Nothing -> case nameExpression of
      IdentifierExpressionBody body ->
        interpretDependentArgumentNameFamily protection evaluateInItScope scope body typeAnnotation

interpretDependentArgumentNameFamily
  :: ScopeActivation
  -> (InterpretedValue -> Interpreter)
  -> Scope
  -> Expression
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretDependentArgumentNameFamily protection evaluateInItScope scope body typeAnnotation = do
  let nameFamily supplied = evaluateInItScope supplied body
  identifier <- nameFamily typeAnnotation
  case (identifierNameRuleEvidence scope body, interpretedSemanticResult identifier) of
    (Just (StaticIdentifierNameRule _), CanonicalAsciiString identifierString)
      | isIdentifierValue identifierString ->
          interpretSimpleDependentArgument protection identifierString typeAnnotation
    (Just (StaticIdentifierNameRule _), _) ->
      Right (identifierTemplateTypeValue identifier typeAnnotation)
    (Just (DependentIdentifierNameRule ruleExpression), _) ->
      Right (dependentArgumentTemplateTypeValue (Just ruleExpression) identifier nameFamily typeAnnotation)
    (Nothing, _) ->
      Right (dependentArgumentTemplateTypeValue Nothing identifier nameFamily typeAnnotation)
