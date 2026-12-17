-- | Rewrite-time semantic observation and syntax-branch invocation policy.
module Evaluation.Syntax
  ( syntaxEvaluator
  , syntaxExpressionType
  , comparisonType
  , invokeSelectedSyntax
  ) where

import DatraLanguage.AST (Expression (..))
import DatraTypes
  ( InterpretedValue
  , InterpretingError
  , PreparedDependentSlot
  , childEvaluationIdentity
  , rootEvaluationIdentity
  )
import DatraTypes.Evaluation
  ( DeclarationCapture (..)
  , SyntaxEvaluator (..)
  )
import DatraTypes.Scope (Scope)
import Evaluation.Declaration
  ( invokeSelectedDeclarationApplication
  , withDeclarationProvisionalSeed
  )
import Evaluation.Expression
  ( evalInScopeWith
  , evalWithDeclarationOwner
  , evaluateExpressionInScope
  )
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , scopeChildEvaluationIdentity
  , scopedDependentDeclarationFamilyScope
  )

syntaxExpressionType
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
syntaxExpressionType scope expressionValue =
  evaluateExpressionInScope scope
    (maybe expressionValue id (comparisonType expressionValue))

comparisonType :: Expression -> Maybe Expression
comparisonType expressionValue = case expressionValue of
  Equality {} -> Just BooleanType
  Inequality {} -> Just BooleanType
  LessThan {} -> Just BooleanType
  LessThanOrEqual {} -> Just BooleanType
  GreaterThan {} -> Just BooleanType
  GreaterThanOrEqual {} -> Just BooleanType
  _ -> Nothing

syntaxEvaluator :: SyntaxEvaluator
syntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression = syntaxExpressionType
  , observeSyntaxTarget = \declaration index ->
      let captured = scopedDependentDeclarationFamilyScope declaration
          seeded = withDeclarationProvisionalSeed evalWithDeclarationOwner declaration []
      in evalInScopeWith (scopeChildEvaluationIdentity index captured)
        captured seeded
  , invokeSyntaxBranch = invokeSelectedSyntax
  }

invokeSelectedSyntax
  :: Scope
  -> ScopedDependentDeclarationBranch
  -> Expression
  -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
  -> Either InterpretingError InterpretedValue
invokeSelectedSyntax caller selected expressionValue captures =
  case expressionValue of
    DeclarationBranchExpression reference -> invoke reference
    DeclarationBranchApplication reference _ -> invoke reference
    -- Identifier application still uses ordinary lexical access, with its
    -- strict-import and protected-shadowing checks.
    _ -> syntaxExpressionType caller expressionValue
  where
    invoke reference = invokeSelectedDeclarationApplication evalWithDeclarationOwner
        (childEvaluationIdentity 2 rootEvaluationIdentity) []
        caller (evaluateExpressionInScope caller) reference selected (map fst captures)
        (map (invocationCapture . snd) captures)
    -- A comparison's rewrite observation supplies its type. A declaration
    -- implementation that takes its result still needs the concrete value.
    invocationCapture (ValueCapture source _)
      | Just _ <- comparisonType source = SourceCapture source
    invocationCapture capture = capture
