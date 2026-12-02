-- | Structural retained source for evaluated functions.
module DatraTypes.FunctionSource
  ( FunctionSource
  , makeFunctionSource
  , applyFunctionSource
  , specifyFunctionSource
  , functionSourcePresentation
  ) where

import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualThis)
  , contextualAccess
  )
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

functionSourcePresentation :: FunctionSource -> Expression
functionSourcePresentation source = case source of
  ClosedFunctionSource closed -> closedPresentation closed
  AppliedFunctionSource function argument ->
    FunctionApplication
      (functionSourcePresentation function)
      (functionSourcePresentation argument)
  SpecifiedFunctionSource presented target ->
    MapSpecification
      (functionSourcePresentation presented)
      (functionSourcePresentation target)

closedPresentation :: ClosedExpression -> Expression
closedPresentation closed
  | null captured = body
  | Fun recursiveBody <- body = Fun (withCapturedScope recursiveBody)
  | otherwise = withCapturedScope body
  where
    captured = closedExpressionCapturedDeclarations closed
    body = closedExpressionBody closed
    withCapturedScope expression = FunctionApplication
      (FunctionApplication (identifier "with") capturedScope)
      expression
    capturedScope = application
      ( [identifier "begin"]
          <> [ AtlasMap (map DeclarationExpression captured)
             | not (null captured)
             ]
          <> [identifier "yield", contextualAccess ContextualThis]
      )
    application [] = AtlasMap []
    application (first : remaining) = foldl FunctionApplication first remaining
    identifier = IdentifierReference . SimpleIdentifierString
