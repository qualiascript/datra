-- | Structural retained source for evaluated functions.
module DatraTypes.FunctionSource
  ( FunctionSource
  , makeFunctionSource
  , hostFunctionSource
  , unresolvedFunctionSource
  , applyFunctionSource
  , specifyFunctionSource
  , functionSourcePresentation
  , functionSourceClosedExpression
  , functionSourceHasEqualityEvidence
  ) where

import DatraLanguage.AST
  ( Expression (..) )
import DatraTypes.ClosedExpression
import DatraTypes.EvaluationIdentity (EvaluationIdentity)

data FunctionSource
  = ClosedFunctionSource ClosedExpression
  | HostFunctionSource EvaluationIdentity
  | UnresolvedFunctionSource Expression
  | AppliedFunctionSource FunctionSource FunctionSource
  | SpecifiedFunctionSource FunctionSource FunctionSource
  deriving (Eq, Ord, Show)

makeFunctionSource :: ClosedExpression -> FunctionSource
makeFunctionSource = ClosedFunctionSource

hostFunctionSource :: EvaluationIdentity -> FunctionSource
hostFunctionSource = HostFunctionSource

-- | The callable retains its live lexical scope when selection has no
-- closed source that can be replayed in another scope.
unresolvedFunctionSource :: Expression -> FunctionSource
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
  HostFunctionSource _ -> Nothing
  UnresolvedFunctionSource _ -> Nothing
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

functionSourceHasEqualityEvidence :: FunctionSource -> Bool
functionSourceHasEqualityEvidence source = case source of
  ClosedFunctionSource _ -> True
  HostFunctionSource _ -> True
  UnresolvedFunctionSource _ -> False
  AppliedFunctionSource function argument ->
    functionSourceHasEqualityEvidence function && functionSourceHasEqualityEvidence argument
  SpecifiedFunctionSource function target ->
    functionSourceHasEqualityEvidence function && functionSourceHasEqualityEvidence target
