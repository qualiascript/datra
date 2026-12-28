module SyntaxRewriting.Stack
  ( runRewriteStack
  ) where

import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics (SourceSpan)
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure)
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation (SyntaxEvaluator)
import SyntaxRewriting.Stack.Machine (runStack)
import SyntaxRewriting.Stack.Monad
  ( StackEnv (..)
  , initialOwnerCounter
  , runStackM
  , throwExhausted
  )
import SyntaxRewriting.Stack.Speculate (settleBlocked)
import SyntaxRewriting.Stack.Types
  ( StackResult (..)
  , StackResume (ResumeEval)
  , normalStack
  )
import SyntaxRewriting.Types (CandidateRejection, RewriteOutcome)

-- | Run the rewrite stack over one expression in an initial scope.
runRewriteStack
  :: SyntaxEvaluator
  -> Maybe SourceSpan
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure (RewriteOutcome, [CandidateRejection])
runRewriteStack evaluate sourceSpan initialEnvironment source =
  fst <$> runStackM (drive (ResumeEval initialEnvironment source Nothing) (normalStack [])) env initialOwnerCounter
  where
    env = StackEnv
      { envEvaluator = evaluate
      , envSourceSpan = sourceSpan
      , envInitial = initialEnvironment
      }

    drive resume frames = do
      result <- runStack resume frames
      case result of
        StackFinalized outcome rejections -> pure (outcome, rejections)
        StackRootSuspended rootSusp -> do
          (nextResume, nextFrames) <- settleBlocked rootSusp
          drive nextResume (normalStack nextFrames)
        StackContainerSettled {} -> throwExhausted
