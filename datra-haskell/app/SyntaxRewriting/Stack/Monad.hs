-- | Concrete rewrite-stack monad and core environment combinators.
module SyntaxRewriting.Stack.Monad
  ( StackMode (..)
  , StackEnv (..)
  , StackM (..)
  , runStackM
  , askEvaluator
  , askSourceSpan
  , askInitialScope
  , askMode
  , inMode
  , liftEither
  , throwExhausted
  , ownerIdentity
  , freshOwner
  , freshOccurrence
  , tryTransaction
  , namedBindingsFor
  , refreshSelected
  , observeCandidateReturn
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT (..), ask, local)
import Control.Monad.Trans.State.Strict (StateT (..), get, put, state)
import DatraLanguage.Diagnostics (SourceSpan)
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure (RewriteStackExhausted))
import DatraTypes
  ( DynamicScopeLabel (..)
  , EvaluationIdentity
  , InterpretedValue
  , childEvaluationIdentity
  , rewriteEvaluationIdentity
  )
import DatraTypes.Scope (DeclarationOccurrence (..), Scope)
import Evaluation.Declaration (SyntaxEvaluator)
import Evaluation.Scope (scopeEvaluationIdentity)
import Numeric.Natural (Natural)
import SyntaxRewriting.Candidates
  ( SelectedRefreshMode
  , refreshSelectedCandidate
  )
import SyntaxRewriting.Observe
  ( bindingsFromObservation
  , observeOutcome
  , observeSemantic
  )
import SyntaxRewriting.Types
  ( RewriteOutcome
  , SelectedCandidate (..)
  , SyntaxObservationRequest (ObserveSelectedBranch)
  , candidateContinuationScope
  )

data StackMode
  = NormalMode
  | SpeculateContainerMode

data StackEnv = StackEnv
  { envEvaluator :: SyntaxEvaluator
  , envSourceSpan :: Maybe SourceSpan
  , envInitial :: Scope
  , envMode :: StackMode
  }

-- | Core rewrite-stack monad carrying read-only evaluator/span/mode, the fresh
-- occurrence owner counter, and typed rewrite failures.
newtype StackM a = StackM
  { unStackM :: ReaderT StackEnv (StateT Natural (Either SyntaxRewriteFailure)) a }
  deriving (Functor, Applicative, Monad)

runStackM :: StackM a -> StackEnv -> Natural -> Either SyntaxRewriteFailure (a, Natural)
runStackM (StackM action) env = runStateT (runReaderT action env)

askEvaluator :: StackM SyntaxEvaluator
askEvaluator = StackM (envEvaluator <$> ask)

askSourceSpan :: StackM (Maybe SourceSpan)
askSourceSpan = StackM (envSourceSpan <$> ask)

askInitialScope :: StackM Scope
askInitialScope = StackM (envInitial <$> ask)

askMode :: StackM StackMode
askMode = StackM (envMode <$> ask)

inMode :: StackMode -> StackM a -> StackM a
inMode mode (StackM action) = StackM (local (\env -> env { envMode = mode }) action)

liftEither :: Either SyntaxRewriteFailure a -> StackM a
liftEither = StackM . lift . lift

throwExhausted :: StackM a
throwExhausted = liftEither (Left RewriteStackExhausted)

ownerIdentity :: Scope -> Natural -> EvaluationIdentity
ownerIdentity initialEnv owner =
  childEvaluationIdentity owner
    (rewriteEvaluationIdentity (scopeEvaluationIdentity initialEnv))

freshOwner :: StackM Natural
freshOwner = StackM (lift (state (\owner -> (owner, owner + 1))))

freshOccurrence :: StackM DeclarationOccurrence
freshOccurrence = do
  initialEnv <- askInitialScope
  owner <- freshOwner
  pure (DeclarationOccurrence (DynamicScopeLabel (ownerIdentity initialEnv owner)) 0)

-- | Run a speculative action transactionally, rolling back the owner counter
-- and swallowing errors when the action returns 'Nothing' or fails.
tryTransaction :: StackM (Maybe a) -> StackM (Maybe a)
tryTransaction action = StackM $ do
  env <- ask
  savedOwner <- lift get
  case runStackM action env savedOwner of
    Right (Just val, nextOwner) -> do
      lift (put nextOwner)
      pure (Just val)
    _ -> pure Nothing

namedBindingsFor :: Scope -> RewriteOutcome -> StackM [(String, InterpretedValue)]
namedBindingsFor env outcome = do
  eval <- askEvaluator
  pure (bindingsFromObservation (observeOutcome eval env outcome))

refreshSelected
  :: SelectedRefreshMode
  -> Scope
  -> SelectedCandidate
  -> StackM (Maybe (Bool, SelectedCandidate))
refreshSelected mode env selected = do
  eval <- askEvaluator
  pure (refreshSelectedCandidate mode eval env selected)

observeCandidateReturn :: SelectedCandidate -> StackM SelectedCandidate
observeCandidateReturn selected = do
  eval <- askEvaluator
  pure selected
    { selectedReturnObservation = observeSemantic eval
        (candidateContinuationScope (selectedContinuation selected))
        (ObserveSelectedBranch selected)
    }
