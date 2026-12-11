-- | Structural retained source for evaluated functions.
module DatraTypes.FunctionSource
  ( FunctionSource
  , makeFunctionSource
  , makeBlockFunctionSource
  , declarationModifierFunctionSource
  , parseNaturalFunctionSource
  , integerRangeFunctionSource
  , contextualFunctionSource
  , unresolvedFunctionSource
  , applyFunctionSource
  , specifyFunctionSource
  , functionSourcePresentation
  , functionSourceClosedExpression
  , functionSourceClosedBlock
  , functionSourceSelfRecursion
  , functionSourceHasEqualityEvidence
  ) where

import DatraLanguage.AST
  ( DeclarationModifier
  , Expression (..)
  , normalizeExpression
  )
import DatraLanguage.ContextualRole (ContextualRole)
import DatraTypes.ClosedExpression
import DatraTypes.ExpressionBlock (ExpressionBlock)
import Evaluation.DatraType (IntegerRangeKind)
import Evaluation.Specification.Decision (Decision (..), decideAny)
import Numeric.Natural (Natural)

data FunctionSource
  = ClosedFunctionSource ClosedExpression
  | ClosedBlockFunctionSource (Decision ()) Expression ExpressionBlock
  | DeclarationModifierFunctionSource DeclarationModifier
  | ParseNaturalFunctionSource
  | IntegerRangeFunctionSource IntegerRangeKind
  | ContextualFunctionSource ContextualRole Natural
  | UnresolvedFunctionSource (Decision ()) Expression
  | AppliedFunctionSource FunctionSource FunctionSource
  | SpecifiedFunctionSource FunctionSource FunctionSource
  deriving (Eq, Ord, Show)

makeFunctionSource :: ClosedExpression -> FunctionSource
makeFunctionSource = ClosedFunctionSource

makeBlockFunctionSource :: Decision () -> Expression -> ExpressionBlock -> FunctionSource
makeBlockFunctionSource selfRecursive signature =
  ClosedBlockFunctionSource selfRecursive (normalizeExpression signature)

declarationModifierFunctionSource :: DeclarationModifier -> FunctionSource
declarationModifierFunctionSource = DeclarationModifierFunctionSource

parseNaturalFunctionSource :: FunctionSource
parseNaturalFunctionSource = ParseNaturalFunctionSource

integerRangeFunctionSource :: IntegerRangeKind -> FunctionSource
integerRangeFunctionSource = IntegerRangeFunctionSource

contextualFunctionSource :: ContextualRole -> Natural -> FunctionSource
contextualFunctionSource = ContextualFunctionSource

-- | The callable retains its live lexical scope when selection has no
-- closed source that can be replayed in another scope.
unresolvedFunctionSource :: Decision () -> Expression -> FunctionSource
unresolvedFunctionSource = UnresolvedFunctionSource

applyFunctionSource :: FunctionSource -> FunctionSource -> FunctionSource
applyFunctionSource = AppliedFunctionSource

specifyFunctionSource :: FunctionSource -> FunctionSource -> FunctionSource
specifyFunctionSource = SpecifiedFunctionSource

functionSourcePresentation :: FunctionSource -> Maybe Expression
functionSourcePresentation source = case source of
  ClosedFunctionSource closed
    | null (closedExpressionCapturedDeclarations closed) ->
        Just (closedExpressionBody closed)
    | otherwise -> Nothing
  ClosedBlockFunctionSource _ _ _ -> Nothing
  DeclarationModifierFunctionSource _ -> Nothing
  ParseNaturalFunctionSource -> Nothing
  IntegerRangeFunctionSource _ -> Nothing
  ContextualFunctionSource _ _ -> Nothing
  UnresolvedFunctionSource _ _ -> Nothing
  AppliedFunctionSource function argument -> FunctionApplication
    <$> functionSourcePresentation function
    <*> functionSourcePresentation argument
  SpecifiedFunctionSource presented target -> MapSpecification
    <$> functionSourcePresentation presented
    <*> functionSourcePresentation target

functionSourceClosedExpression :: FunctionSource -> Maybe ClosedExpression
functionSourceClosedExpression source = case source of
  ClosedFunctionSource closed -> Just closed
  _ -> Nothing

functionSourceClosedBlock :: FunctionSource -> Maybe (Decision (), Expression, ExpressionBlock)
functionSourceClosedBlock source = case source of
  ClosedBlockFunctionSource selfRecursive signature block ->
    Just (selfRecursive, signature, block)
  _ -> Nothing

functionSourceSelfRecursion :: FunctionSource -> Decision ()
functionSourceSelfRecursion source = case source of
  ClosedFunctionSource _ -> DecisionRefuted
  ClosedBlockFunctionSource selfRecursive _ _ -> selfRecursive
  DeclarationModifierFunctionSource _ -> DecisionRefuted
  ParseNaturalFunctionSource -> DecisionRefuted
  IntegerRangeFunctionSource _ -> DecisionRefuted
  ContextualFunctionSource _ _ -> DecisionRefuted
  UnresolvedFunctionSource selfRecursive _ -> selfRecursive
  AppliedFunctionSource function argument ->
    decideAny [functionSourceSelfRecursion function, functionSourceSelfRecursion argument]
  SpecifiedFunctionSource function target ->
    decideAny [functionSourceSelfRecursion function, functionSourceSelfRecursion target]

functionSourceHasEqualityEvidence :: FunctionSource -> Bool
functionSourceHasEqualityEvidence source = case source of
  ClosedFunctionSource _ -> True
  ClosedBlockFunctionSource _ _ _ -> True
  DeclarationModifierFunctionSource _ -> True
  ParseNaturalFunctionSource -> True
  IntegerRangeFunctionSource _ -> True
  ContextualFunctionSource _ _ -> False
  UnresolvedFunctionSource _ _ -> False
  AppliedFunctionSource function argument ->
    functionSourceHasEqualityEvidence function && functionSourceHasEqualityEvidence argument
  SpecifiedFunctionSource function target ->
    functionSourceHasEqualityEvidence function && functionSourceHasEqualityEvidence target
