-- | Structural retained source for evaluated functions.
module DatraTypes.FunctionSource
  ( FunctionSource
  , makeFunctionSource
  , applyFunctionSource
  , specifyFunctionSource
  , functionSourcePresentation
  , functionSourceClosedExpression
  ) where

import DatraLanguage.AST
  ( Expression (..) )
import DatraTypes.ClosedExpression

data FunctionSource
  = ClosedFunctionSource ClosedExpression
  | AppliedFunctionSource FunctionSource FunctionSource
  | SpecifiedFunctionSource FunctionSource FunctionSource
  deriving (Eq, Ord, Show)

makeFunctionSource :: ClosedExpression -> FunctionSource
makeFunctionSource = ClosedFunctionSource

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
