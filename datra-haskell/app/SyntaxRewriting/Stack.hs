module SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  ) where

import DatraLanguage.AST (Expression)
import DatraTypes.Scope (Scope)
import SyntaxRewriting.Stack.Machine (runStack)
import SyntaxRewriting.Stack.Monad
  ( RewriteStackOperations (..)
  , StackEnv (..)
  , StackMode (NormalMode)
  , StackResult (..)
  , StackResume (ResumeEval)
  , runStackM
  , throwExhausted
  )
import SyntaxRewriting.Stack.Speculate (settleBlocked)
import SyntaxRewriting.Types (CandidateRejection, RewriteOutcome)

-- | Run the rewrite stack over one expression in an initial scope.
runRewriteStack
  :: RewriteStackOperations failure
  -> Scope
  -> Expression
  -> Either failure (RewriteOutcome, [CandidateRejection])
runRewriteStack operations initialEnvironment source =
  fst <$> runStackM (drive (ResumeEval initialEnvironment source Nothing []) []) env 1
  where
    env = StackEnv
      { envOps = operations
      , envInitial = initialEnvironment
      , envMode = NormalMode
      }

    drive resume frames = do
      result <- runStack resume frames
      case result of
        StackFinalized outcome rejections -> pure (outcome, rejections)
        StackRootSuspended rootSusp -> do
          (nextResume, nextFrames) <- settleBlocked rootSusp
          drive nextResume nextFrames
        StackContainerSettled {} -> throwExhausted
