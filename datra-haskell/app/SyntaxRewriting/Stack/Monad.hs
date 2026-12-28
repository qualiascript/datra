-- | Concrete rewrite-stack monad and core environment combinators.
module SyntaxRewriting.Stack.Monad
  ( RewriteOwnerTag
  , RewriteOwnerSlot
  , StackMode (..)
  , StackEnv (..)
  , StackM (..)
  , runStackM
  , initialOwnerCounter
  , askEvaluator
  , askSourceSpan
  , askInitialScope
  , askMode
  , inMode
  , liftEither
  , throwExhausted
  , freshOwner
  , freshIdentity
  , freshOccurrence
  , syntheticOccurrence
  , tryTransaction
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT (..), ask, local)
import Control.Monad.Trans.State.Strict (StateT (..), get, put, state)
import DatraLanguage.Diagnostics (SourceSpan)
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure (RewriteStackExhausted))
import DatraLanguage.SlotIndex (SlotIndex, nextSlot, zeroSlot)
import DatraTypes
  ( EvaluationIdentity
  , rewriteEvaluationIdentity
  , slotEvaluationIdentity
  )
import DatraTypes.Scope (DeclarationOccurrence, Scope)
import DatraTypes.Evaluation (SyntaxEvaluator)
import Evaluation.Scope (scopeEvaluationIdentity, syntheticDeclarationOccurrence)

data RewriteOwnerTag
type RewriteOwnerSlot = SlotIndex RewriteOwnerTag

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
  { unStackM :: ReaderT StackEnv (StateT RewriteOwnerSlot (Either SyntaxRewriteFailure)) a }
  deriving (Functor, Applicative, Monad)

runStackM :: StackM a -> StackEnv -> RewriteOwnerSlot -> Either SyntaxRewriteFailure (a, RewriteOwnerSlot)
runStackM (StackM action) env = runStateT (runReaderT action env)

initialOwnerCounter :: RewriteOwnerSlot
initialOwnerCounter = nextSlot zeroSlot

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

ownerIdentity :: Scope -> RewriteOwnerSlot -> EvaluationIdentity
ownerIdentity initialEnv owner =
  slotEvaluationIdentity owner
    (rewriteEvaluationIdentity (scopeEvaluationIdentity initialEnv))

freshOwner :: StackM RewriteOwnerSlot
freshOwner = StackM (lift (state (\owner -> (owner, nextSlot owner))))

freshIdentity :: StackM EvaluationIdentity
freshIdentity = ownerIdentity <$> askInitialScope <*> freshOwner

freshOccurrence :: StackM DeclarationOccurrence
freshOccurrence = syntheticDeclarationOccurrence <$> freshIdentity

-- | Deterministic reserved occurrence (owner 0, disjoint from 'freshOccurrence'
-- which starts at 'initialOwnerCounter') used for provisional pending-provider
-- probes during speculation.
syntheticOccurrence :: StackM DeclarationOccurrence
syntheticOccurrence = do
  initialEnv <- askInitialScope
  pure (syntheticDeclarationOccurrence (ownerIdentity initialEnv zeroSlot))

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
