-- | Rewrite-time semantic observation and syntax-branch invocation policy.
module Evaluation.Syntax
  ( syntaxEvaluator
  , syntaxExpressionType
  ) where

import DatraLanguage.AST (Expression (..))
import DatraTypes
  ( EvaluationIdentity
  , InterpretedValue
  , InterpretingError
  , PreparedDependentSlot
  , booleanTypeValue
  )
import DatraTypes.Evaluation
  ( DeclarationCapture (..)
  , SyntaxEvaluator (..)
  )
import DatraTypes.Scope (Scope)
import Evaluation.Declaration
  ( evaluateDeclarationSchemaFor
  , invokeSelectedDeclarationApplication
  )
import Evaluation.Expression
  ( evalInScopeWith
  , evalWithDeclarationOwner
  , evaluateExpressionInScope
  )
import Evaluation.Scope (ScopedDependentDeclarationBranch)

syntaxExpressionType
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
syntaxExpressionType scope expressionValue
  | isComparisonExpression expressionValue = booleanTypeValue
  | otherwise = evaluateExpressionInScope scope expressionValue

isComparisonExpression :: Expression -> Bool
isComparisonExpression expressionValue = case expressionValue of
  Equality {} -> True
  Inequality {} -> True
  LessThan {} -> True
  LessThanOrEqual {} -> True
  GreaterThan {} -> True
  GreaterThanOrEqual {} -> True
  _ -> False

syntaxEvaluator :: SyntaxEvaluator
syntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression = syntaxExpressionType
  , observeSyntaxTarget = evaluateDeclarationSchemaFor evalWithDeclarationOwner []
  , invokeSyntaxBranch = invokeSelectedSyntax
  }

invokeSelectedSyntax
  :: EvaluationIdentity
  -> Scope
  -> ScopedDependentDeclarationBranch
  -> Expression
  -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
  -> Either InterpretingError InterpretedValue
invokeSelectedSyntax invocationIdentity caller selected expressionValue captures =
  case expressionValue of
    DeclarationBranchExpression reference -> invoke reference
    DeclarationBranchApplication reference _ -> invoke reference
    -- Identifier application still uses ordinary lexical access, with its
    -- strict-import and protected-shadowing checks.
    _ -> syntaxExpressionType caller expressionValue
  where
    invoke reference = invokeSelectedDeclarationApplication evalWithDeclarationOwner
        invocationIdentity []
        caller (\childId -> evalInScopeWith childId caller []) reference selected (map fst captures)
        (map (invocationCapture . snd) captures)
    -- A comparison's rewrite observation supplies its type. A declaration
    -- implementation that takes its result still needs the concrete value.
    invocationCapture (ValueCapture source _)
      | isComparisonExpression source = SourceCapture source
    invocationCapture capture = capture
