-- | Closed structural syntax shared by function sources and expression blocks.
module DatraTypes.ClosedExpression
  ( ClosedExpression
  , makeClosedExpression
  , closedExpressionCapturedDeclarations
  , closedExpressionBody
  ) where

import DatraLanguage.AST
  ( DependentDeclaration
  , Expression
  , mapDependentDeclaration
  , normalizeExpression
  )

data ClosedExpression = ClosedExpression
  { closedExpressionCapturedDeclarations
      :: [DependentDeclaration Expression Expression]
  , closedExpressionBody :: Expression
  }
  deriving (Eq, Ord, Show)

makeClosedExpression
  :: [DependentDeclaration Expression Expression]
  -> Expression
  -> ClosedExpression
makeClosedExpression captured body = ClosedExpression
  { closedExpressionCapturedDeclarations = map normalizeDeclaration captured
  , closedExpressionBody = normalizeExpression body
  }
  where
    normalizeDeclaration = mapDependentDeclaration normalizeExpression
