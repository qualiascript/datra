module DatraTypes.Evaluation
  ( Interpreter
  , EvalCapabilities
  , makeEvalCapabilities
  , EvalM
  , runEvalM
  , liftEitherEval
  , throwEval
  , askScope
  , askOwner
  , askDeclarationSeed
  , isResolvingHeadM
  , isUnseededEval
  , freshEvalIdentity
  , inFreshBranch
  , evalExpression
  , evalPreservingOwner
  , admitBlockFrameM
  , installBlockThisM
  , withEvalScope
  , withEvalIdentity
  , inEvalContext
  , withDeclarationOwner
  , withoutDeclarationOwner
  , withDeclarationSeedM
  , withDeclarationHeadResolutionM
  , withFreshResolution
  , withActiveGenericsM
  , withoutActiveGenericsM
  , lookupActiveGenericM
  , collectInlineBindingsM
  , recordInlineBindingM
  , deferEval
  , captureEval
  , captureInterpreter
  , tieEvalKnot
  , tieEvalKnot2
  , SyntaxEvaluator
  , makeSyntaxEvaluator
  , makeSyntaxEvaluatorWithBindings
  , prepareSyntaxScope
  , observeSyntaxExpression
  , observeSyntaxExpressionWithBindings
  , observeSyntaxTarget
  , observeSyntaxSlotWith
  , invokeSyntaxBranch
  , DeclarationCapture (..)
  , declarationCaptureExpression
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT (..), ask, asks, local)
import Control.Monad.Trans.State.Strict (StateT (..), evalStateT, gets, modify', state)
import Data.Foldable (toList)
import Data.Map.Lazy (Map)
import Data.Map.Lazy qualified as Map
import Data.Sequence (Seq, (|>))
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST (Expression, GenericArgument)
import DatraLanguage.DependentDeclaration
  ( BlockEntry
  , dependentDeclarationBranchOrdinal
  )
import DatraTypes
  ( BinderName
  , EvaluationIdentity
  , IdentityFork ((:&))
  , InterpretedValue
  , InterpretingError
  , PreparedDependentSlot
  , declarationBranchSlotTarget
  , forkIdentities
  )
import DatraTypes.Scope
  ( DeclarationGroup
  , DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , ScopedDependentDeclarationBranch
  , scopedDeclarationEvidence
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchValue
  )
import Evaluation.Scope.Internal (noDeclarationEvidence, withDeclarationEvidencePolicy)
import StringInterpolation (CaptureSlot)

type Interpreter = Expression -> Either InterpretingError InterpretedValue

-- | Opaque capability bundle supplied once by the expression evaluator knot.
data EvalCapabilities = EvalCapabilities
  { capEvalExpression :: Expression -> EvalM InterpretedValue
  , capAdmitBlockFrame
      :: Scope
      -> [BlockEntry Expression]
      -> EvalM (DeclarationGroup, Scope)
  , capInstallBlockThis :: DeclarationGroup -> Scope -> EvalM Scope
  }

makeEvalCapabilities
  :: (Expression -> EvalM InterpretedValue)
  -> (Scope -> [BlockEntry Expression] -> EvalM (DeclarationGroup, Scope))
  -> (DeclarationGroup -> Scope -> EvalM Scope)
  -> EvalCapabilities
makeEvalCapabilities = EvalCapabilities

data EvalEnv = EvalEnv
  { evalCaps           :: !EvalCapabilities
  , evalOwner          :: !(Maybe ScopedDependentDeclaration)
  , evalScope          :: !Scope
  , evalResolving      :: !ResolutionStack
  , evalActiveGenerics :: !(Map (GenericArgument Expression) InterpretedValue)
  }

data EvalState = EvalState
  { evalIdentities :: !IdentityFork
  , evalInlineBindings :: !(Maybe (Seq (BinderName, InterpretedValue)))
  }

initialEvalState :: EvaluationIdentity -> EvalState
initialEvalState identity = EvalState
  { evalIdentities = forkIdentities identity
  , evalInlineBindings = Nothing
  }

-- | Opaque evaluation monad threading an 'IdentityFork' supply and scoped
-- inline-binding accumulator alongside capabilities, active declaration owner,
-- lexical scope, and active resolution stack.
--
-- Constructors of 'EvalM', 'EvalEnv', 'EvalState', and 'EvalCapabilities'
-- remain private so callers cannot forge environments, bypass 'evalOwner'
-- clearing on ordinary sub-expressions, or silently drop 'ResolutionStack'.
newtype EvalM a =
  EvalM { unEvalM :: StateT EvalState (ReaderT EvalEnv (Either InterpretingError)) a }
  deriving (Functor, Applicative, Monad)

runEvalAt
  :: EvaluationIdentity
  -> EvalEnv
  -> EvalM a
  -> Either InterpretingError a
runEvalAt identity env (EvalM action) =
  runReaderT (evalStateT action (initialEvalState identity)) env

runEvalM
  :: EvalCapabilities
  -> EvaluationIdentity
  -> Scope
  -> EvalM a
  -> Either InterpretingError a
runEvalM caps identity scope =
  runEvalAt identity EvalEnv
    { evalCaps = caps
    , evalOwner = Nothing
    , evalScope = scope
    , evalResolving = emptyResolutionStack
    , evalActiveGenerics = Map.empty
    }

liftEitherEval :: Either InterpretingError a -> EvalM a
liftEitherEval = EvalM . lift . lift

throwEval :: InterpretingError -> EvalM a
throwEval = liftEitherEval . Left

askEnv :: EvalM EvalEnv
askEnv = EvalM (lift ask)

localEnv :: (EvalEnv -> EvalEnv) -> EvalM a -> EvalM a
localEnv f (EvalM (StateT run)) =
  EvalM (StateT (\supply -> local f (run supply)))

askScope :: EvalM Scope
askScope = EvalM (lift (asks evalScope))

askOwner :: EvalM (Maybe ScopedDependentDeclaration)
askOwner = EvalM (lift (asks evalOwner))

askDeclarationSeed
  :: DeclarationOccurrence
  -> EvalM (Maybe (Either InterpretingError InterpretedValue))
askDeclarationSeed occ = EvalM (lift (asks (declarationOccurrenceSeed occ . evalResolving)))

isResolvingHeadM :: DeclarationOccurrence -> EvalM Bool
isResolvingHeadM occ = EvalM (lift (asks (isResolvingDeclarationHead occ . evalResolving)))

isUnseededEval :: EvalM Bool
isUnseededEval = EvalM (lift (asks (nullResolutionStack . evalResolving)))

-- | Pop the next deterministic 'EvaluationIdentity' from the current supply.
freshEvalIdentity :: EvalM EvaluationIdentity
freshEvalIdentity = EvalM $ state $ \st ->
  case evalIdentities st of
    nextId :& rest -> (nextId, st { evalIdentities = rest })

-- | Run an action inside an explicit deterministic identity subtree without
-- perturbing the caller's identity supply, while threading any active inline
-- binding collector through executed expressions.
withEvalIdentity :: EvaluationIdentity -> EvalM a -> EvalM a
withEvalIdentity identity action = EvalM $ StateT $ \st -> do
  (result, st') <- runStateT (unEvalM action)
    (st { evalIdentities = forkIdentities identity })
  pure (result, st' { evalIdentities = evalIdentities st })

-- | Pop one child branch identity and run @action@ inside its fresh subtree.
inFreshBranch :: EvalM a -> EvalM a
inFreshBranch action = do
  branchId <- freshEvalIdentity
  withEvalIdentity branchId action

-- | Evaluate an expression in a fresh identity branch, unconditionally
-- clearing 'evalOwner' so non-transparent sub-expressions cannot inherit an
-- enclosing declaration owner.
evalExpression :: Expression -> EvalM InterpretedValue
evalExpression expr = inFreshBranch $ do
  caps <- EvalM (lift (asks evalCaps))
  withoutDeclarationOwner (capEvalExpression caps expr)

-- | Evaluate an expression in a fresh identity branch while preserving the
-- active 'evalOwner'. Reserved for transparent wrapper forms (@EitherType@,
-- @OptionalType@) and direct declaration RHS evaluation.
evalPreservingOwner :: Expression -> EvalM InterpretedValue
evalPreservingOwner expr = inFreshBranch $ do
  caps <- EvalM (lift (asks evalCaps))
  capEvalExpression caps expr

admitBlockFrameM
  :: Scope
  -> [BlockEntry Expression]
  -> EvalM (DeclarationGroup, Scope)
admitBlockFrameM base decls = do
  caps <- EvalM (lift (asks evalCaps))
  capAdmitBlockFrame caps base decls

installBlockThisM :: DeclarationGroup -> Scope -> EvalM Scope
installBlockThisM group scope = do
  caps <- EvalM (lift (asks evalCaps))
  capInstallBlockThis caps group scope

withEvalScope :: Scope -> EvalM a -> EvalM a
withEvalScope scope = localEnv (\env -> env { evalScope = scope })

inEvalContext :: EvaluationIdentity -> Scope -> EvalM a -> EvalM a
inEvalContext identity scope =
  withEvalIdentity identity . withEvalScope scope

withDeclarationOwner :: ScopedDependentDeclaration -> EvalM a -> EvalM a
withDeclarationOwner owner = localEnv (\env -> env { evalOwner = Just owner })

withoutDeclarationOwner :: EvalM a -> EvalM a
withoutDeclarationOwner = localEnv (\env -> env { evalOwner = Nothing })

-- | Attach a lazy provisional implementation seed for a declaration occurrence
-- in 'evalResolving'. The seed computation is deferred via 'deferEval' and
-- forced only on recursive self-reference.
withDeclarationSeedM
  :: DeclarationOccurrence
  -> EvalM InterpretedValue
  -> EvalM a
  -> EvalM a
withDeclarationSeedM occ seedAction body = do
  seed <- deferEval seedAction
  localEnv (\env -> env { evalResolving = withDeclarationSeed occ seed (evalResolving env) }) body

-- | Record both a lazy provisional seed and an active head-resolution frame in
-- 'evalResolving' while evaluating capture targets.
withDeclarationHeadResolutionM
  :: DeclarationOccurrence
  -> EvalM InterpretedValue
  -> EvalM a
  -> EvalM a
withDeclarationHeadResolutionM occ seedAction body = do
  seed <- deferEval seedAction
  localEnv (\env -> env { evalResolving = withDeclarationHeadResolution occ seed (evalResolving env) }) body

-- | Explicitly reset 'evalResolving', 'evalActiveGenerics', and any outer
-- inline-binding collector at a fresh execution boundary (such as a function
-- body invocation).
withFreshResolution :: EvalM a -> EvalM a
withFreshResolution action = EvalM $ StateT $ \st ->
  local
    (\env -> env
      { evalResolving = emptyResolutionStack
      , evalActiveGenerics = Map.empty
      })
    (do
      (result, st') <- runStateT (unEvalM action) (st { evalInlineBindings = Nothing })
      pure (result, st' { evalInlineBindings = evalInlineBindings st }))

-- | Bind active function-domain generic introductions for evaluating inline
-- 'GenericIntroductionExpression' nodes inside the owning function's domain
-- without synthetic AST rewriting.
withActiveGenericsM
  :: Map (GenericArgument Expression) InterpretedValue
  -> EvalM a
  -> EvalM a
withActiveGenericsM generics =
  localEnv (\env -> env { evalActiveGenerics = generics })

-- | Clear active domain generic introductions when entering a nested function
-- type or body boundary so outer generic markers cannot leak across function
-- scopes.
withoutActiveGenericsM :: EvalM a -> EvalM a
withoutActiveGenericsM = withActiveGenericsM Map.empty

lookupActiveGenericM
  :: GenericArgument Expression
  -> EvalM (Maybe InterpretedValue)
lookupActiveGenericM intro = EvalM (lift (asks (Map.lookup intro . evalActiveGenerics)))

-- | Run an evaluation step while collecting inline value bindings
-- (@next := v@) executed along the live control-flow path. Isolated from any
-- enclosing collector so nested conditions do not leak into outer conditions.
collectInlineBindingsM
  :: EvalM a
  -> EvalM (a, [(BinderName, InterpretedValue)])
collectInlineBindingsM action = EvalM $ StateT $ \st -> do
  let saved = evalInlineBindings st
  (result, st') <- runStateT (unEvalM action) (st { evalInlineBindings = Just Seq.empty })
  let collected = maybe [] toList (evalInlineBindings st')
  pure ((result, collected), st' { evalInlineBindings = saved })

-- | Record one dynamically evaluated inline value binding into the active
-- 'collectInlineBindingsM' scope, if any. No-op outside collection.
recordInlineBindingM :: BinderName -> InterpretedValue -> EvalM ()
recordInlineBindingM binder value = EvalM $ modify' $ \st ->
  case evalInlineBindings st of
    Nothing -> st
    Just acc -> st { evalInlineBindings = Just (acc |> (binder, value)) }

-- | Suspend an 'EvalM' computation into a lazy 'Either' thunk snapshotting the
-- current 'EvalEnv' and synchronously popping a disjoint branch identity.
-- Never forces the computation until the caller demands the returned 'Either'.
deferEval :: EvalM a -> EvalM (Either InterpretingError a)
deferEval action = do
  branchId <- freshEvalIdentity
  env <- askEnv
  pure (runEvalAt branchId env action)

-- | Capture an 'EvalM' function into a pure callback crossing into library
-- closures while preserving the current 'EvalEnv' and a disjoint branch root.
captureEval :: (x -> EvalM a) -> EvalM (x -> Either InterpretingError a)
captureEval f = do
  branchId <- freshEvalIdentity
  env <- askEnv
  pure (\x -> runEvalAt branchId env (f x))

captureInterpreter :: EvalM Interpreter
captureInterpreter = captureEval evalExpression

-- | Run an 'EvalM' computation with an explicit identity and optional inline
-- binding collection, returning the value alongside any collected bindings.
runEvalAtCollecting
  :: Bool
  -> EvaluationIdentity
  -> EvalEnv
  -> EvalM a
  -> Either InterpretingError (a, Seq (BinderName, InterpretedValue))
runEvalAtCollecting collecting identity env (EvalM action) = do
  let st0 = (initialEvalState identity)
        { evalInlineBindings = if collecting then Just Seq.empty else Nothing }
  (val, st1) <- runReaderT (runStateT action st0) env
  pure (val, maybe Seq.empty id (evalInlineBindings st1))

appendInlineBindingsM :: Seq (BinderName, InterpretedValue) -> EvalM ()
appendInlineBindingsM extra
  | Seq.null extra = pure ()
  | otherwise = EvalM $ modify' $ \st ->
      case evalInlineBindings st of
        Nothing -> st
        Just acc -> st { evalInlineBindings = Just (acc <> extra) }

isCollectingInlineBindingsM :: EvalM Bool
isCollectingInlineBindingsM =
  EvalM (gets (maybe False (const True) . evalInlineBindings))

-- | Tie a lazy pure 'Either' value knot in the current 'EvalEnv' without
-- strict 'MonadFix' on 'Either', preserving any dynamically evaluated inline
-- bindings into an active outer 'collectInlineBindingsM' scope.
tieEvalKnot :: (Either InterpretingError a -> EvalM a) -> EvalM a
tieEvalKnot build = do
  branchId <- freshEvalIdentity
  env <- askEnv
  collecting <- isCollectingInlineBindingsM
  let knot = runEvalAtCollecting collecting branchId env (build (fst <$> knot))
  (val, bindings) <- liftEitherEval knot
  appendInlineBindingsM bindings
  pure val

-- | Tie a lazy two-sided mutual 'Either' value knot in the current 'EvalEnv'
-- (used for bidirectional @it@ in 2-part standalone declarations), popping two
-- disjoint branch identities synchronously before building the knot and
-- preserving any dynamically evaluated inline bindings.
tieEvalKnot2
  :: (Either InterpretingError b -> EvalM a)
  -> (Either InterpretingError a -> EvalM b)
  -> EvalM (a, b)
tieEvalKnot2 buildA buildB = do
  idA <- freshEvalIdentity
  idB <- freshEvalIdentity
  env <- askEnv
  collecting <- isCollectingInlineBindingsM
  let resA = runEvalAtCollecting collecting idA env (buildA (fst <$> resB))
      resB = runEvalAtCollecting collecting idB env (buildB (fst <$> resA))
  ((valA, bindsA), (valB, bindsB)) <- liftEitherEval ((,) <$> resA <*> resB)
  appendInlineBindingsM (bindsA <> bindsB)
  pure (valA, valB)

-- | Opaque rewrite-time semantic observation and branch-invocation authority.
-- Constructed via 'makeSyntaxEvaluator' or 'makeSyntaxEvaluatorWithBindings'
-- by 'Evaluation.Syntax'.
data SyntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpressionWithBindings
      :: Scope -> Expression -> Either InterpretingError (InterpretedValue, [(BinderName, InterpretedValue)])
  -- The owning declaration (whose lexical schema scope and provisional seed
  -- govern capture-target evaluation).
  , observeSyntaxTarget
      :: ScopedDependentDeclaration -> CaptureSlot -> Interpreter
  , invokeSyntaxBranch
      :: EvaluationIdentity
      -> Scope
      -> ScopedDependentDeclarationBranch
      -> Expression
      -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
      -> Either InterpretingError InterpretedValue
  , syntaxEvaluatorUsesCachedEvidence :: !Bool
  }

observeSyntaxExpression :: SyntaxEvaluator -> Scope -> Interpreter
observeSyntaxExpression evaluate scope expr =
  fst <$> observeSyntaxExpressionWithBindings evaluate scope expr

-- | Align a root rewrite 'Scope''s evidence policy with the active
-- 'SyntaxEvaluator' so custom mock evaluators never consult cached standard
-- evaluator evidence.
prepareSyntaxScope :: SyntaxEvaluator -> Scope -> Scope
prepareSyntaxScope evaluate scope
  | syntaxEvaluatorUsesCachedEvidence evaluate = scope
  | otherwise = withDeclarationEvidencePolicy noDeclarationEvidence scope

-- | Observe one branch capture slot, reusing its lazy per-slot
-- 'PreparedBranchCache' when the active 'SyntaxEvaluator' owns the scope's
-- cached evidence and otherwise delegating directly to 'observeSyntaxTarget'.
observeSyntaxSlotWith
  :: SyntaxEvaluator
  -> ScopedDependentDeclarationBranch
  -> CaptureSlot
  -> (Interpreter -> Either InterpretingError PreparedDependentSlot)
  -> Either InterpretingError PreparedDependentSlot
observeSyntaxSlotWith evaluate branch slot prepareFresh
  | syntaxEvaluatorUsesCachedEvidence evaluate
  , Just evidence <- scopedDeclarationEvidence decl
  , Just cached <- declarationBranchSlotTarget
      (dependentDeclarationBranchOrdinal (scopedDependentDeclarationBranchValue branch))
      slot
      evidence = cached
  | otherwise = prepareFresh (observeSyntaxTarget evaluate decl slot)
  where
    decl = scopedDependentDeclarationBranchDeclaration branch

makeSyntaxEvaluator
  :: (Scope -> Interpreter)
  -> (ScopedDependentDeclaration -> CaptureSlot -> Interpreter)
  -> (EvaluationIdentity
        -> Scope
        -> ScopedDependentDeclarationBranch
        -> Expression
        -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
        -> Either InterpretingError InterpretedValue)
  -> SyntaxEvaluator
makeSyntaxEvaluator observeExpr observeTarget invoke =
  SyntaxEvaluator (\scope expr -> (, []) <$> observeExpr scope expr) observeTarget invoke False

makeSyntaxEvaluatorWithBindings
  :: (Scope -> Expression -> Either InterpretingError (InterpretedValue, [(BinderName, InterpretedValue)]))
  -> (ScopedDependentDeclaration -> CaptureSlot -> Interpreter)
  -> (EvaluationIdentity
        -> Scope
        -> ScopedDependentDeclarationBranch
        -> Expression
        -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
        -> Either InterpretingError InterpretedValue)
  -> SyntaxEvaluator
makeSyntaxEvaluatorWithBindings observeExpr observeTarget invoke =
  SyntaxEvaluator observeExpr observeTarget invoke True

-- | Canonical input supplies source slots. Rewriting can also supply a
-- semantic value already observed or normalized in the caller.
data DeclarationCapture
  = SourceCapture Expression
  | ValueCapture Expression InterpretedValue

declarationCaptureExpression :: DeclarationCapture -> Expression
declarationCaptureExpression capture = case capture of
  SourceCapture expression -> expression
  ValueCapture expression _ -> expression

-- | Active provisional implementation seeds and in-progress head resolutions
-- for declarations currently being prepared. Seeds are stored in a lazy map so
-- provisional bodies are only forced on recursive self-reference.
data ResolutionStack = ResolutionStack
  { resolvingSeeds :: !(Map DeclarationOccurrence (Either InterpretingError InterpretedValue))
  , resolvingHeads :: !(Set DeclarationOccurrence)
  }

emptyResolutionStack :: ResolutionStack
emptyResolutionStack = ResolutionStack Map.empty Set.empty

nullResolutionStack :: ResolutionStack -> Bool
nullResolutionStack stack =
  Map.null (resolvingSeeds stack) && Set.null (resolvingHeads stack)

-- | Attach a lazy provisional implementation seed for a declaration occurrence
-- while preparing its attached function signature. Recursive access is the
-- only consumer of this provisional value.
withDeclarationSeed
  :: DeclarationOccurrence
  -> Either InterpretingError InterpretedValue
  -> ResolutionStack
  -> ResolutionStack
withDeclarationSeed owner seed stack = stack
  { resolvingSeeds = Map.insertWith (\_new old -> old) owner seed (resolvingSeeds stack) }

-- | Record both a lazy provisional implementation seed and an active
-- head-resolution frame for a declaration occurrence while evaluating its
-- capture targets, preventing the declaration from probing its own head
-- recursively while resolving peer names in the same frame.
withDeclarationHeadResolution
  :: DeclarationOccurrence
  -> Either InterpretingError InterpretedValue
  -> ResolutionStack
  -> ResolutionStack
withDeclarationHeadResolution owner seed stack =
  let seeded = withDeclarationSeed owner seed stack
  in seeded { resolvingHeads = Set.insert owner (resolvingHeads seeded) }

declarationOccurrenceSeed
  :: DeclarationOccurrence
  -> ResolutionStack
  -> Maybe (Either InterpretingError InterpretedValue)
declarationOccurrenceSeed owner = Map.lookup owner . resolvingSeeds

isResolvingDeclarationHead
  :: DeclarationOccurrence
  -> ResolutionStack
  -> Bool
isResolvingDeclarationHead owner = Set.member owner . resolvingHeads
