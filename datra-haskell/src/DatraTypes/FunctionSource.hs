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
  , functionSourceClosedExpression
  , functionSourceClosedBlock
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
import Numeric.Natural (Natural)

data FunctionSource
  = ClosedFunctionSource ClosedExpression
  | ClosedBlockFunctionSource Bool Expression ExpressionBlock
  | DeclarationModifierFunctionSource DeclarationModifier
  | ParseNaturalFunctionSource
  | IntegerRangeFunctionSource IntegerRangeKind
  | ContextualFunctionSource ContextualRole Natural
  | UnresolvedFunctionSource Expression
  | AppliedFunctionSource FunctionSource FunctionSource
  | SpecifiedFunctionSource FunctionSource FunctionSource
  deriving (Eq, Ord, Show)

makeFunctionSource :: ClosedExpression -> FunctionSource
makeFunctionSource = ClosedFunctionSource

makeBlockFunctionSource :: Bool -> Expression -> ExpressionBlock -> FunctionSource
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
unresolvedFunctionSource :: Expression -> FunctionSource
unresolvedFunctionSource = UnresolvedFunctionSource

applyFunctionSource :: FunctionSource -> FunctionSource -> FunctionSource
applyFunctionSource = AppliedFunctionSource

specifyFunctionSource :: FunctionSource -> FunctionSource -> FunctionSource
specifyFunctionSource = SpecifiedFunctionSource

functionSourceClosedExpression :: FunctionSource -> Maybe ClosedExpression
functionSourceClosedExpression source = case source of
  ClosedFunctionSource closed -> Just closed
  _ -> Nothing

functionSourceClosedBlock :: FunctionSource -> Maybe (Bool, Expression, ExpressionBlock)
functionSourceClosedBlock source = case source of
  ClosedBlockFunctionSource selfRecursive signature block ->
    Just (selfRecursive, signature, block)
  _ -> Nothing

functionSourceHasEqualityEvidence :: FunctionSource -> Bool
functionSourceHasEqualityEvidence source = case source of
  ClosedFunctionSource _ -> True
  ClosedBlockFunctionSource _ _ _ -> True
  DeclarationModifierFunctionSource _ -> True
  ParseNaturalFunctionSource -> True
  IntegerRangeFunctionSource _ -> True
  ContextualFunctionSource _ _ -> False
  UnresolvedFunctionSource _ -> False
  AppliedFunctionSource function argument ->
    functionSourceHasEqualityEvidence function && functionSourceHasEqualityEvidence argument
  SpecifiedFunctionSource function target ->
    functionSourceHasEqualityEvidence function && functionSourceHasEqualityEvidence target
