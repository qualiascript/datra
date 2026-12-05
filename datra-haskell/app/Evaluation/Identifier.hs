module Evaluation.Identifier
  ( interpretIdentifierExpression
  , interpretSimpleDependentArgument
  , identifierNameRuleEvidence
  ) where

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt), contextualSurfaceName, isContextualAccessOf )
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import Evaluation.Scope.Protection (runProtectedOperation)

-- | A structural identity is available when all free reads are of the
-- supplied witness. The second result records whether there is such a read.
identifierNameRuleEvidence :: Expression -> Maybe (Expression, Bool)
identifierNameRuleEvidence source =
  let normalized = normalizeExpression source
  in (normalized,) <$> readsWitness normalized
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
  runProtectedOperation protection [typeAnnotation] $ \actuals ->
    case actuals of
      [actualAnnotation] -> Right
        (simpleIdentifierTypeValue identifierString actualAnnotation)
      _ -> Right neverValue
