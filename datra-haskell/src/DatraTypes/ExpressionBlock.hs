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
  , expressionBlockResultExpression
  ) where

import DatraLanguage.AST
  ( Expression
  , normalizeExpression
  )
import DatraLanguage.DependentDeclaration (BlockEntry)

data ExpressionBlock = ExpressionBlock
  { expressionBlockCapturedDeclarations
      :: [BlockEntry Expression]
  , expressionBlockBodyDeclarations
      :: [BlockEntry Expression]
  , expressionBlockResultExpression :: Expression
  }
  deriving (Eq, Ord, Show)

-- | Construct the canonical structural representation. Closing a block and
-- deciding which declarations it captures are application-layer operations;
-- normalization of those closed parts belongs to the value itself.
makeExpressionBlock
  :: [BlockEntry Expression]
  -> [BlockEntry Expression]
  -> Expression
  -> ExpressionBlock
makeExpressionBlock captured body result = ExpressionBlock
  { expressionBlockCapturedDeclarations = map (fmap normalizeExpression) captured
  , expressionBlockBodyDeclarations = map (fmap normalizeExpression) body
  , expressionBlockResultExpression = normalizeExpression result
  }
