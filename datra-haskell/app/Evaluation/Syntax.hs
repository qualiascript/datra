-- | Rewrite-time semantic observation and syntax-branch invocation policy.
module Evaluation.Syntax
  ( syntaxEvaluator
  ) where

import DatraLanguage.AST (Expression (..))
import DatraTypes
  ( EvaluationIdentity
  , InterpretedValue
  , InterpretingError
  , PreparedDependentSlot
  )
import DatraTypes.Evaluation
  ( DeclarationCapture
  , SyntaxEvaluator (..)
  , emptyResolutionStack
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

syntaxEvaluator :: SyntaxEvaluator
syntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression = evaluateExpressionInScope
  , observeSyntaxTarget = evaluateDeclarationSchemaFor evalWithDeclarationOwner emptyResolutionStack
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
    _ -> evaluateExpressionInScope caller expressionValue
  where
    invoke reference = invokeSelectedDeclarationApplication evalWithDeclarationOwner
        invocationIdentity emptyResolutionStack
        caller (\childId -> evalInScopeWith childId caller emptyResolutionStack) reference selected (map fst captures)
        (map snd captures)
