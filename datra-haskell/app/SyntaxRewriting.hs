-- | Scope-aware declarative syntax expansion over an already-read AST.
-- Application spines retain logical line breaks until a declaration has
-- selected the extent it wants to match.
module SyntaxRewriting
  ( SyntaxRewriteFailure (..)
  , SyntaxEvaluator
  , rewriteStandaloneSyntax
  , rewriteResourceSyntaxLocated
  ) where

import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics (Located (..), SourceSpan)
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure (..))
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation (SyntaxEvaluator, prepareSyntaxScope)
import SyntaxRewriting.Diagnostics (syntaxRejectionFailure)
import SyntaxRewriting.Stack (runRewriteStack)
import SyntaxRewriting.Types
  ( RewriteOutcome (..)
  , outcomeHasSelection
  )

-- | Rewrite one already-delimited expression with the supplied declaration
-- environment.
rewriteStandaloneSyntax
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
rewriteStandaloneSyntax evaluate scope =
  runRewriteExpression evaluate Nothing scope

rewriteResourceSyntaxLocated
  :: SyntaxEvaluator
  -> Scope
  -> Located Expression
  -> Either SyntaxRewriteFailure (Located Expression)
rewriteResourceSyntaxLocated evaluate scope (Located sourceSpan raw) =
  Located sourceSpan <$> runRewriteExpression evaluate (Just sourceSpan) scope raw

runRewriteExpression
  :: SyntaxEvaluator
  -> Maybe SourceSpan
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
runRewriteExpression evaluate sourceSpan environment value = do
  let preparedEnv = prepareSyntaxScope evaluate environment
  (outcome, rejections) <- runRewriteStack evaluate sourceSpan preparedEnv value
  case rejections of
    _ : _ | not (outcomeHasSelection (outcomeSelection outcome)) ->
      Left (syntaxRejectionFailure preparedEnv rejections)
    _ -> Right (outcomeExpression outcome)
