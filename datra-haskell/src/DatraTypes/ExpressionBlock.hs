-- | A closed, structural Datra computation.
--
-- The block owns syntax and declarations only. Runtime scopes, evaluators,
-- caches, module identities, and rendered source belong to the application
-- layer and must never be retained here.
module DatraTypes.ExpressionBlock
  ( ExpressionBlock
  , makeExpressionBlock
  , expressionBlockCapturedDeclarations
  , expressionBlockBodyDeclarations
  , expressionBlockYieldedExpression
  ) where

import DatraLanguage.AST
  ( DependentDeclaration
  , Expression
  , mapDependentDeclaration
  , normalizeExpression
  )

data ExpressionBlock = ExpressionBlock
  { expressionBlockCapturedDeclarations
      :: [DependentDeclaration Expression Expression]
  , expressionBlockBodyDeclarations
      :: [DependentDeclaration Expression Expression]
  , expressionBlockYieldedExpression :: Expression
  }
  deriving (Eq, Ord, Show)

-- | Construct the canonical structural representation. Closing a block and
-- deciding which declarations it captures are application-layer operations;
-- normalization of those closed parts belongs to the value itself.
makeExpressionBlock
  :: [DependentDeclaration Expression Expression]
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> ExpressionBlock
makeExpressionBlock captured body yielded = ExpressionBlock
  { expressionBlockCapturedDeclarations = map normalizeDeclaration captured
  , expressionBlockBodyDeclarations = map normalizeDeclaration body
  , expressionBlockYieldedExpression = normalizeExpression yielded
  }
  where
    normalizeDeclaration = mapDependentDeclaration normalizeExpression
