module DatraTypes.Evaluation
  ( Interpreter
  , EvalCapabilities
  , makeEvalCapabilities
  , EvalM
  , runEvalM
  , liftEitherEval
  , throwEval
  , askScope
  , askIdentity
  , askOwner
  , askDeclarationSeed
  , isResolvingHeadM
  , isUnseededEval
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
  , deferEval
  , captureEval
  , captureInterpreter
  , tieEvalKnot
  , tieEvalKnot2
  , SyntaxEvaluator
  , makeSyntaxEvaluator
  , observeSyntaxExpression
  , observeSyntaxTarget
  , invokeSyntaxBranch
  , DeclarationCapture (..)
  , declarationCaptureExpression
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT (..), ask, asks, local)
import Data.Map.Lazy (Map)
import Data.Map.Lazy qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST (Expression, GenericArgument)
import DatraLanguage.DependentDeclaration (BlockEntry)
import DatraTypes
  ( EvaluationIdentity, InterpretedValue, InterpretingError, PreparedDependentSlot )
import DatraTypes.Scope
  ( DeclarationGroup
  , DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , ScopedDependentDeclarationBranch
  )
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
  , evalIdentity       :: !EvaluationIdentity
  , evalScope          :: !Scope
  , evalResolving      :: !ResolutionStack
  , evalActiveGenerics :: !(Map (GenericArgument Expression) InterpretedValue)
  }

-- | Opaque evaluation monad threading capabilities, active declaration owner,
-- evaluation identity, lexical scope, and active resolution stack.
--
-- Constructors of 'EvalM', 'EvalEnv', and 'EvalCapabilities' remain private so
-- callers cannot forge environments, bypass 'evalOwner' clearing on ordinary
-- sub-expressions, or silently drop 'ResolutionStack'.
newtype EvalM a = EvalM { unEvalM :: ReaderT EvalEnv (Either InterpretingError) a }
  deriving (Functor, Applicative, Monad)

runEvalM
  :: EvalCapabilities
  -> EvaluationIdentity
  -> Scope
  -> EvalM a
  -> Either InterpretingError a
runEvalM caps identity scope (EvalM action) =
  runReaderT action EvalEnv
    { evalCaps = caps
    , evalOwner = Nothing
    , evalIdentity = identity
    , evalScope = scope
    , evalResolving = emptyResolutionStack
    , evalActiveGenerics = Map.empty
    }

liftEitherEval :: Either InterpretingError a -> EvalM a
liftEitherEval = EvalM . lift

throwEval :: InterpretingError -> EvalM a
throwEval = liftEitherEval . Left

askScope :: EvalM Scope
askScope = EvalM (asks evalScope)

askIdentity :: EvalM EvaluationIdentity
askIdentity = EvalM (asks evalIdentity)

askOwner :: EvalM (Maybe ScopedDependentDeclaration)
askOwner = EvalM (asks evalOwner)

askDeclarationSeed
  :: DeclarationOccurrence
  -> EvalM (Maybe (Either InterpretingError InterpretedValue))
askDeclarationSeed occ = EvalM (asks (declarationOccurrenceSeed occ . evalResolving))

isResolvingHeadM :: DeclarationOccurrence -> EvalM Bool
isResolvingHeadM occ = EvalM (asks (isResolvingDeclarationHead occ . evalResolving))

isUnseededEval :: EvalM Bool
isUnseededEval = EvalM (asks (nullResolutionStack . evalResolving))

-- | Evaluate an expression in the current context, unconditionally clearing
-- 'evalOwner' so non-transparent sub-expressions cannot inherit an enclosing
-- declaration owner.
evalExpression :: Expression -> EvalM InterpretedValue
evalExpression expr = do
  caps <- EvalM (asks evalCaps)
  withoutDeclarationOwner (capEvalExpression caps expr)

-- | Evaluate an expression while preserving the active 'evalOwner'. Reserved
-- for transparent wrapper forms (@EitherType@, @OptionalType@) and direct
-- declaration RHS evaluation.
evalPreservingOwner :: Expression -> EvalM InterpretedValue
evalPreservingOwner expr = do
  caps <- EvalM (asks evalCaps)
  capEvalExpression caps expr

admitBlockFrameM
  :: Scope
  -> [BlockEntry Expression]
  -> EvalM (DeclarationGroup, Scope)
admitBlockFrameM base decls = do
  caps <- EvalM (asks evalCaps)
  capAdmitBlockFrame caps base decls

installBlockThisM :: DeclarationGroup -> Scope -> EvalM Scope
installBlockThisM group scope = do
  caps <- EvalM (asks evalCaps)
  capInstallBlockThis caps group scope

withEvalScope :: Scope -> EvalM a -> EvalM a
withEvalScope scope = EvalM . local (\env -> env { evalScope = scope }) . unEvalM

withEvalIdentity :: EvaluationIdentity -> EvalM a -> EvalM a
withEvalIdentity identity = EvalM . local (\env -> env { evalIdentity = identity }) . unEvalM

inEvalContext :: EvaluationIdentity -> Scope -> EvalM a -> EvalM a
inEvalContext identity scope =
  EvalM . local (\env -> env { evalIdentity = identity, evalScope = scope }) . unEvalM

withDeclarationOwner :: ScopedDependentDeclaration -> EvalM a -> EvalM a
withDeclarationOwner owner =
  EvalM . local (\env -> env { evalOwner = Just owner }) . unEvalM

withoutDeclarationOwner :: EvalM a -> EvalM a
withoutDeclarationOwner =
  EvalM . local (\env -> env { evalOwner = Nothing }) . unEvalM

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
  EvalM . local (\env -> env { evalResolving = withDeclarationSeed occ seed (evalResolving env) })
    $ unEvalM body

-- | Record both a lazy provisional seed and an active head-resolution frame in
-- 'evalResolving' while evaluating capture targets.
withDeclarationHeadResolutionM
  :: DeclarationOccurrence
  -> EvalM InterpretedValue
  -> EvalM a
  -> EvalM a
withDeclarationHeadResolutionM occ seedAction body = do
  seed <- deferEval seedAction
  EvalM . local (\env -> env { evalResolving = withDeclarationHeadResolution occ seed (evalResolving env) })
    $ unEvalM body

-- | Explicitly reset 'evalResolving' and 'evalActiveGenerics' at a fresh
-- execution boundary (such as a function body invocation).
withFreshResolution :: EvalM a -> EvalM a
withFreshResolution =
  EvalM . local (\env -> env
    { evalResolving = emptyResolutionStack
    , evalActiveGenerics = Map.empty
    }) . unEvalM

-- | Bind active function-domain generic introductions for evaluating inline
-- 'GenericIntroductionExpression' nodes inside the owning function's domain
-- without synthetic AST rewriting.
withActiveGenericsM
  :: Map (GenericArgument Expression) InterpretedValue
  -> EvalM a
  -> EvalM a
withActiveGenericsM generics =
  EvalM . local (\env -> env { evalActiveGenerics = generics }) . unEvalM

-- | Clear active domain generic introductions when entering a nested function
-- type or body boundary so outer generic markers cannot leak across function
-- scopes.
withoutActiveGenericsM :: EvalM a -> EvalM a
withoutActiveGenericsM = withActiveGenericsM Map.empty

lookupActiveGenericM
  :: GenericArgument Expression
  -> EvalM (Maybe InterpretedValue)
lookupActiveGenericM intro = EvalM (asks (Map.lookup intro . evalActiveGenerics))

-- | Suspend an 'EvalM' computation into a lazy 'Either' thunk snapshotting the
-- current 'EvalEnv'. Never forces the computation until the caller demands the
-- returned 'Either'.
deferEval :: EvalM a -> EvalM (Either InterpretingError a)
deferEval (EvalM action) = EvalM $ do
  env <- ask
  pure (runReaderT action env)

-- | Capture an 'EvalM' function into a pure callback crossing into library
-- closures while preserving the current 'EvalEnv'.
captureEval :: (x -> EvalM a) -> EvalM (x -> Either InterpretingError a)
captureEval f = EvalM $ do
  env <- ask
  pure (\x -> runReaderT (unEvalM (f x)) env)

captureInterpreter :: EvalM Interpreter
captureInterpreter = captureEval evalExpression

-- | Tie a lazy pure 'Either' value knot in the current 'EvalEnv' without
-- strict 'MonadFix' on 'Either'.
tieEvalKnot :: (Either InterpretingError a -> EvalM a) -> EvalM a
tieEvalKnot build = EvalM $ do
  env <- ask
  let knot = runReaderT (unEvalM (build knot)) env
  lift knot

-- | Tie a lazy two-sided mutual 'Either' value knot in the current 'EvalEnv'
-- (used for bidirectional @it@ in 2-part standalone declarations).
tieEvalKnot2
  :: (Either InterpretingError b -> EvalM a)
  -> (Either InterpretingError a -> EvalM b)
  -> EvalM (a, b)
tieEvalKnot2 buildA buildB = EvalM $ do
  env <- ask
  let resA = runReaderT (unEvalM (buildA resB)) env
      resB = runReaderT (unEvalM (buildB resA)) env
  lift ((,) <$> resA <*> resB)

-- | Opaque rewrite-time semantic observation and branch-invocation authority.
-- Constructed solely via 'makeSyntaxEvaluator' by 'Evaluation.Syntax'.
data SyntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression :: Scope -> Interpreter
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
  }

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
makeSyntaxEvaluator = SyntaxEvaluator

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
