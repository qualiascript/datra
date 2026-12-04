-- | Structural source for a future @with_body@ implementation.
--
-- This type deliberately carries syntax only. It is not an AST constructor,
-- evaluated value, host hook, or executable application boundary.
module DatraTypes.WithExpression
  ( WithExpression
  , makeWithExpression
  , withExpressionOperands
  , withExpressionBody
  ) where

import DatraLanguage.AST (Expression, normalizeExpression)

data WithExpression = WithExpression
  { withExpressionOperands :: [Expression]
  , withExpressionBody :: Expression
  }
  deriving (Eq, Ord, Show)

makeWithExpression :: [Expression] -> Expression -> WithExpression
makeWithExpression operands body = WithExpression
  { withExpressionOperands = map normalizeExpression operands
  , withExpressionBody = normalizeExpression body
  }
