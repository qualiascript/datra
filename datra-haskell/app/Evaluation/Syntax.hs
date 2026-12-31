-- | Rewrite-time semantic observation and syntax-branch invocation policy.
module Evaluation.Syntax
  ( syntaxEvaluator
  ) where

import DatraLanguage.AST (Expression (DeclarationBranchApplication))
import DatraTypes
  ( EvaluationIdentity
  , InterpretedValue
  , InterpretingError
  , PreparedDependentSlot
  , rootEvaluationIdentity
  )
import DatraTypes.Evaluation
  ( DeclarationCapture
  , SyntaxEvaluator
  , makeSyntaxEvaluatorWithBindings
  )
import DatraTypes.Scope (Scope)
import Evaluation.Declaration (evaluateDeclarationSchemaFor)
import Evaluation.Declaration.Invoke (invokeSelectedDeclarationApplication)
import Evaluation.Expression
  ( evaluateExpressionInScope
  , evaluateExpressionWithBindingsInScope
  , runEval
  )
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , scopedDependentDeclarationFamilyScope
  )

syntaxEvaluator :: SyntaxEvaluator
syntaxEvaluator = makeSyntaxEvaluatorWithBindings
  evaluateExpressionInScope
  evaluateExpressionWithBindingsInScope
  (\scoped slot expr ->
    runEval rootEvaluationIdentity (scopedDependentDeclarationFamilyScope scoped)
      (evaluateDeclarationSchemaFor scoped slot expr))
  invokeSelectedSyntax

invokeSelectedSyntax
  :: EvaluationIdentity
  -> Scope
  -> ScopedDependentDeclarationBranch
  -> Expression
  -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
  -> Either InterpretingError InterpretedValue
invokeSelectedSyntax invocationIdentity caller selected expressionValue captures =
  case expressionValue of
    DeclarationBranchApplication reference _ -> invoke reference
    -- Identifier application still uses ordinary lexical access, with its
    -- strict-import and protected-shadowing checks.
    _ -> evaluateExpressionInScope caller expressionValue
  where
    invoke reference = runEval invocationIdentity caller $
      invokeSelectedDeclarationApplication reference selected (map fst captures) (map snd captures)
