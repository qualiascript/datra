-- | Structural retained source for evaluated functions.
module DatraTypes.FunctionSource
  ( SelfRecursion (..)
  , combineSelfRecursion
  , mayBeSelfRecursive
  , isProvedSelfRecursive
  , FunctionSource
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
import Numeric.Natural (Natural)

-- | Self-recursion classification for a function body.
--
-- Conservative safety queries should use 'mayBeSelfRecursive', which treats
-- 'SelfRecursionUnknown' as potentially recursive. Constructive consumers
-- that unfold or rewrite a self-recursive cycle should require
-- 'isProvedSelfRecursive'.
data SelfRecursion
  = NonRecursive
  | SelfRecursionUnknown
  | SelfRecursive
  deriving (Eq, Ord, Show)

combineSelfRecursion :: SelfRecursion -> SelfRecursion -> SelfRecursion
combineSelfRecursion = max

mayBeSelfRecursive :: SelfRecursion -> Bool
mayBeSelfRecursive NonRecursive = False
mayBeSelfRecursive SelfRecursionUnknown = True
mayBeSelfRecursive SelfRecursive = True

isProvedSelfRecursive :: SelfRecursion -> Bool
isProvedSelfRecursive SelfRecursive = True
isProvedSelfRecursive _ = False

data FunctionSource
  = ClosedFunctionSource ClosedExpression
  | ClosedBlockFunctionSource SelfRecursion Expression ExpressionBlock
  | DeclarationModifierFunctionSource DeclarationModifier
  | ParseNaturalFunctionSource
  | IntegerRangeFunctionSource IntegerRangeKind
  | ContextualFunctionSource ContextualRole Natural
  | UnresolvedFunctionSource SelfRecursion Expression
  | AppliedFunctionSource FunctionSource FunctionSource
  | SpecifiedFunctionSource FunctionSource FunctionSource
  deriving (Eq, Ord, Show)

makeFunctionSource :: ClosedExpression -> FunctionSource
makeFunctionSource = ClosedFunctionSource

makeBlockFunctionSource :: SelfRecursion -> Expression -> ExpressionBlock -> FunctionSource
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
unresolvedFunctionSource :: SelfRecursion -> Expression -> FunctionSource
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

functionSourceClosedBlock :: FunctionSource -> Maybe (SelfRecursion, Expression, ExpressionBlock)
functionSourceClosedBlock source = case source of
  ClosedBlockFunctionSource selfRecursive signature block ->
    Just (selfRecursive, signature, block)
  _ -> Nothing

functionSourceSelfRecursion :: FunctionSource -> SelfRecursion
functionSourceSelfRecursion source = case source of
  ClosedFunctionSource _ -> NonRecursive
  ClosedBlockFunctionSource selfRecursive _ _ -> selfRecursive
  DeclarationModifierFunctionSource _ -> NonRecursive
  ParseNaturalFunctionSource -> NonRecursive
  IntegerRangeFunctionSource _ -> NonRecursive
  ContextualFunctionSource _ _ -> NonRecursive
  UnresolvedFunctionSource selfRecursive _ -> selfRecursive
  AppliedFunctionSource function argument ->
    combineSelfRecursion
      (functionSourceSelfRecursion function)
      (functionSourceSelfRecursion argument)
  SpecifiedFunctionSource function target ->
    combineSelfRecursion
      (functionSourceSelfRecursion function)
      (functionSourceSelfRecursion target)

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
