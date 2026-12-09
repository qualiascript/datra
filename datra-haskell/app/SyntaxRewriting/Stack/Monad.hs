module SyntaxRewriting.Stack.Monad
  ( RewriteStackOperations (..)
  , StackMode (..)
  , StackEnv (..)
  , StackM (..)
  , runStackM
  , askOps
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
  , blockedPublicationFor
  , RewriteTree (..)
  , treeIsSuspended
  , DeclarationDemand (..)
  , BlockedCaptureTarget (..)
  , HeldCandidateStage (..)
  , HeldCandidate (..)
  , heldCandidateChildRejections
  , HeldPhrase (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , SequenceKind (..)
  , ChildScopeRule (..)
  , ContainerKind (..)
  , ContainerSlotKind (..)
  , SlotDeferredCandidate (..)
  , ContainerSlot (..)
  , slotCanPublish
  , slotGetsOccurrence
  , containerBaseScope
  , containerPublishes
  , FrameWake (..)
  , ApplyArgMode (..)
  , SingleChildFrame (..)
  , ContainerFrame (..)
  , ParentFrame (..)
  , SlotCursor (..)
  , StackResult (..)
  , StackResume (..)
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT (..), ask, local)
import Control.Monad.Trans.State.Strict (StateT (..), get, put)
import Data.List.NonEmpty (NonEmpty)
import DatraLanguage.AST
  ( DependentDeclaration (dependentDeclarationHead)
  , Expression
  , literalIdentifierName
  )
import DatraLanguage.Application (FallbackDecomposition, MatchContinuation (..))
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraTypes
  ( DynamicScopeLabel (..)
  , EvaluationIdentity
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , childEvaluationIdentity
  , rewriteEvaluationIdentity
  )
import DatraTypes.Scope (DeclarationOccurrence (..), Scope, ScopedDependentDeclaration)
import Evaluation.Scope (scopeEvaluationIdentity)
import Evaluation.Scope.DependentDeclarations (enterDependentDeclarationScope)
import Numeric.Natural (Natural)
import StringInterpolation (DeclarativeCapture)
import StringInterpolation.Matching (CaptureExtent)
import SyntaxRewriting.Candidates
  ( CandidateM
  , CandidateState (..)
  , CandidateStep
  , SelectedRefreshMode
  , TargetResolution
  , refreshSelectedCandidate
  )
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateContinuation
  , CandidateDecision
  , CandidateRejection
  , CandidateRejectionDetails
  , CandidateSearch
  , CandidateSearchPurpose
  , CapturePreparation
  , CompletedCandidateCapture (..)
  , MissingDeclaration (..)
  , OutcomeSelection (..)
  , RewriteDeclarationEffect
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , candidateContinuationScope
  )

data RewriteStackOperations failure = RewriteStackOperations
  { stackExhausted :: failure
  , stackEnumerateCandidates
      :: Scope -> Expression -> [StructuralCandidate]
  , stackEnumerateOperandCandidates
      :: Scope -> Expression -> [StructuralCandidate]
  , stackDecomposeFallback
      :: Expression -> FallbackDecomposition
  , stackForwardsCapturePublications
      :: Maybe InterpretedValue -> Bool
  , stackPrepareCapture
      :: Scope
      -> CaptureExtent
      -> DeclarativeCapture
      -> Maybe InterpretedValue
      -> Expression
      -> CapturePreparation
  , stackExpectedHole
      :: Scope
      -> StructuralCandidate
      -> DeclarativeCapture
      -> SemanticObservation
  , stackCandidateApplication
      :: CandidateSearchPurpose
      -> StructuralCandidate
      -> [CompletedCandidateCapture]
      -> Expression
  , stackObserve
      :: Scope -> SyntaxObservationRequest -> SemanticObservation
  , stackBindingsFromObservation
      :: SemanticObservation -> [(String, InterpretedValue)]
  , stackDecideCandidate
      :: SelectedCandidate -> CandidateDecision
  , stackFinalizeOrdinary
      :: Expression -> Either failure RewriteOutcome
  , stackDeclarationEffects
      :: DeclarationOccurrence
      -> RewriteOutcome
      -> [RewriteDeclarationEffect]
  , stackOpenScopedSource
      :: Scope
      -> Scope
      -> RewriteOutcome
      -> Either failure Scope
  , stackAdmitDeclarations :: Scope -> [RewriteDeclarationEffect] -> Either failure ()
  , stackAdmitCandidate :: Scope -> SelectedCandidate -> Either failure ()
  , stackRejectQualifiedSource
      :: Expression -> [CandidateRejection] -> failure
  , stackCandidateRejection
      :: CandidateRejectionDetails
      -> [CandidateRejection]
      -> CandidateRejection
  }

data StackMode
  = NormalMode
  | SpeculateContainerMode

data StackEnv failure = StackEnv
  { envOps :: RewriteStackOperations failure
  , envInitial :: Scope
  , envMode :: StackMode
  }

-- | Core rewrite-stack monad carrying read-only operations/mode, the fresh
-- occurrence owner counter, and typed rewrite failures.
newtype StackM failure a = StackM
  { unStackM :: ReaderT (StackEnv failure) (StateT Natural (Either failure)) a }
  deriving (Functor, Applicative, Monad)

runStackM :: StackM failure a -> StackEnv failure -> Natural -> Either failure (a, Natural)
runStackM (StackM action) env = runStateT (runReaderT action env)

askOps :: StackM failure (RewriteStackOperations failure)
askOps = StackM (envOps <$> ask)

askInitialScope :: StackM failure Scope
askInitialScope = StackM (envInitial <$> ask)

askMode :: StackM failure StackMode
askMode = StackM (envMode <$> ask)

inMode :: StackMode -> StackM failure a -> StackM failure a
inMode mode (StackM action) = StackM (local (\env -> env { envMode = mode }) action)

liftEither :: Either failure a -> StackM failure a
liftEither = StackM . lift . lift

throwExhausted :: StackM failure a
throwExhausted = askOps >>= liftEither . Left . stackExhausted

ownerIdentity :: Scope -> Natural -> EvaluationIdentity
ownerIdentity initialEnv owner =
  childEvaluationIdentity owner
    (rewriteEvaluationIdentity (scopeEvaluationIdentity initialEnv))

freshOwner :: StackM failure Natural
freshOwner = StackM $ lift $ do
  owner <- get
  put (owner + 1)
  pure owner

freshOccurrence :: StackM failure DeclarationOccurrence
freshOccurrence = do
  initialEnv <- askInitialScope
  owner <- freshOwner
  pure (DeclarationOccurrence (DynamicScopeLabel (ownerIdentity initialEnv owner)) 0)

-- | Run a speculative action transactionally, rolling back the owner counter
-- and swallowing errors when the action returns 'Nothing' or fails.
tryTransaction :: StackM failure (Maybe a) -> StackM failure (Maybe a)
tryTransaction action = StackM $ do
  env <- ask
  savedOwner <- lift get
  case runStackM action env savedOwner of
    Right (Just val, nextOwner) -> do
      lift (put nextOwner)
      pure (Just val)
    _ -> pure Nothing

namedBindingsFor :: Scope -> RewriteOutcome -> StackM failure [(String, InterpretedValue)]
namedBindingsFor env outcome = do
  ops <- askOps
  let obs = case outcomeSelection outcome of
        ExactSelection selected -> selectedReturnObservation selected
        _ -> stackObserve ops env (ObserveExpression (outcomeExpression outcome))
  pure (stackBindingsFromObservation ops obs)

refreshSelected
  :: SelectedRefreshMode
  -> Scope
  -> SelectedCandidate
  -> StackM failure (Maybe (Bool, SelectedCandidate))
refreshSelected mode env selected = do
  ops <- askOps
  pure $ refreshSelectedCandidate
    mode
    (stackForwardsCapturePublications ops)
    (stackPrepareCapture ops)
    (\scope capKind -> stackExpectedHole ops scope (selectedStructuralCandidate selected) capKind)
    (\scope actualExpr -> stackObserve ops scope (ObserveExpression actualExpr))
    (\scope sel -> stackObserve ops scope (ObserveSelectedBranch sel))
    (stackBindingsFromObservation ops)
    env
    selected

observeCandidateReturn :: SelectedCandidate -> StackM failure SelectedCandidate
observeCandidateReturn selected = do
  ops <- askOps
  pure selected
    { selectedReturnObservation = stackObserve ops
        (candidateContinuationScope (selectedContinuation selected))
        (ObserveSelectedBranch selected)
    }

blockedPublicationFor :: SelectedCandidate -> Maybe BlockedDeclarationPublication
blockedPublicationFor selected
  | SemanticPublicationBlocked (MissingDeclaration name) <- selectedReturnObservation selected
  , let candidate = selectedStructuralCandidate selected
  , MatchDone <- structuralCandidateContinuation candidate
  , [capture] <- selectedCaptures selected
  , Just declaration <- dependentDeclaration (outcomeExpression (completedCaptureOutcome capture))
  , Just inputName <- literalIdentifierName (dependentDeclarationHead declaration) =
      Just (BlockedDeclarationPublication
        (structuralCandidateDeclarationBranch candidate)
        inputName
        (UnknownIdentifier name))
  | otherwise = Nothing

-- ---------------------------------------------------------------------------
-- Push-based CEK zipper & unified suspended-subtree representation
-- ---------------------------------------------------------------------------

data RewriteTree
  = ReadyTree !RewriteOutcome [CandidateRejection]
  | SuspendedTree SuspendedNode

treeIsSuspended :: RewriteTree -> Bool
treeIsSuspended SuspendedTree {} = True
treeIsSuspended ReadyTree {} = False

-- | Uniform reason a suspended rewrite node is waiting for a declaration
-- publication: either an identifier lookup name (checked via
-- 'declarationAcceptsName') or a syntactic phrase (checked via candidate
-- enumeration).
data DeclarationDemand
  = DemandIdentifierName String
  | DemandPhraseSyntax Expression

data BlockedCaptureTarget = BlockedCaptureTarget
  { bctCapture :: DeclarativeCapture
  , bctOutcome :: RewriteOutcome
  , bctRejections :: [CandidateRejection]
  , bctContinue :: TargetResolution -> CandidateM [CompletedCandidateCapture]
  , bctState :: CandidateState
  }

data HeldCandidateStage
  = HoldingCaptureTarget BlockedCaptureTarget
  | HoldingPreparedCandidate SelectedCandidate [CandidateRejection]

data HeldCandidate = HeldCandidate
  { heldCandidateSearch :: CandidateSearch
  , heldCandidateStage :: HeldCandidateStage
  , heldCandidateBlockers :: NonEmpty MissingDeclaration
  , heldCandidateFallback :: CandidateRejectionDetails
  }

heldCandidateChildRejections :: HeldCandidate -> [CandidateRejection]
heldCandidateChildRejections held = case heldCandidateStage held of
  HoldingCaptureTarget blocked -> csRejections (bctState blocked) <> bctRejections blocked
  HoldingPreparedCandidate _ rejections -> rejections

-- | An unresolved application phrase suspended while an enclosing declaration
-- frame still has unvisited or pending slots that may publish a matching
-- syntax declaration.
newtype HeldPhrase = HeldPhrase
  { heldPhraseRejections :: [CandidateRejection]
  }

data SuspendedLeafKind
  = LeafHeldCandidate HeldCandidate
  | LeafHeldPhrase HeldPhrase

data SuspendedNode
  = SuspendedLeaf Scope Expression (Maybe DeclarationOccurrence) SuspendedLeafKind
  | SuspendedWrap SingleChildFrame SuspendedNode
  | SuspendedContainer ContainerKind Scope (Maybe DeclarationOccurrence) [CandidateRejection] [ContainerSlot]

data SequenceKind
  = SeqAtlasMap
  | SeqMapSequence

data ChildScopeRule
  = PlainChildScope
  | BindDeclParams (DependentDeclaration Expression Expression)
  | EnterLocalDeclScope EvaluationIdentity

-- | All multi-child containers (sequences/blocks, function bodies, and plain
-- AST nodes) share one ordered-slot zipper and wake/advance/rebase engine.
data ContainerKind
  = SequenceContainer SequenceKind OutcomeSelection
  | FunctionBodyContainer EvaluationIdentity
  | PlainContainer Expression

data ContainerSlotKind
  = SequenceSlot !Bool
  | FunctionDeclSlot (DependentDeclaration Expression Expression)
  | FunctionBodySlot
  | PlainChildSlot ChildScopeRule

-- | One deferred candidate committed speculatively inside a slot, paired with
-- the slot-local zipper frames needed to rebase its scope on verification.
data SlotDeferredCandidate = SlotDeferredCandidate
  { slotDeferredInnerFrames :: [ParentFrame]
  , slotDeferredSelected :: SelectedCandidate
  }

data ContainerSlot = ContainerSlot
  { slotKind :: ContainerSlotKind
  , slotTree :: RewriteTree
  , slotBindings :: [(String, InterpretedValue)]
  , slotDeferred :: [SlotDeferredCandidate]
  }

slotCanPublish :: ContainerSlotKind -> Bool
slotCanPublish SequenceSlot {} = True
slotCanPublish FunctionDeclSlot {} = True
slotCanPublish FunctionBodySlot = False
slotCanPublish PlainChildSlot {} = False

slotGetsOccurrence :: ContainerSlotKind -> Bool
slotGetsOccurrence = slotCanPublish

containerBaseScope :: ContainerKind -> Scope -> Scope
containerBaseScope (FunctionBodyContainer ident) outer =
  enterDependentDeclarationScope ident outer
containerBaseScope _ outer = outer

containerPublishes :: ContainerKind -> Bool
containerPublishes SequenceContainer {} = True
containerPublishes FunctionBodyContainer {} = True
containerPublishes PlainContainer {} = False

data FrameWake
  = LocalFrameWake DeclarationOccurrence !Bool !Bool
    -- ^ (publishedOccurrence, isLet, rightOnly)
  | InheritedOuterWake ScopedDependentDeclaration

data ApplyArgMode
  = TryOperandCandidate Expression
  | RewritePlainArg

-- | Frames that own a single active child and cannot advance past it while it
-- is suspended.
data SingleChildFrame
  = ProviderFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection]
  | ScopedSourceFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] EvaluationIdentity
  | ScopedBodyFrame Scope Expression RewriteOutcome (Maybe DeclarationOccurrence) [CandidateRejection] EvaluationIdentity
  | CaptureFrame
      Scope
      Expression
      (Maybe DeclarationOccurrence)
      CandidateSearch
      (RewriteOutcome -> [CandidateRejection] -> CandidateM [CompletedCandidateCapture])
      CandidateState
  | CandidateEnvFrame Scope CandidateContinuation
  | ApplyHeadFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] [Expression]
  | ApplyArgFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] RewriteOutcome ApplyArgMode [Expression]

data ContainerFrame = ContainerFrame
  { cfKind :: ContainerKind
  , cfOuterScope :: Scope
  , cfBaseScope :: Scope
  , cfOccurrence :: Maybe DeclarationOccurrence
  , cfRejections :: [CandidateRejection]
  , cfLeftRev :: [ContainerSlot]
  , cfCurrentKind :: ContainerSlotKind
  , cfCurrentScope :: Scope
  , cfCurrentDeferred :: [SlotDeferredCandidate]
  , cfRightVisited :: [ContainerSlot]
  , cfRightTodo :: [(ContainerSlotKind, Expression)]
  , cfPendingWakes :: [FrameWake]
  }

data ParentFrame
  = FrameSingle SingleChildFrame
  | FrameContainer ContainerFrame

-- | Pure zipper view over one slot inside a container, carrying its split
-- neighbors and computed lexical scope without numeric slot indices.
data SlotCursor = SlotCursor
  { cursorLeftRev :: [ContainerSlot]
  , cursorSlot :: ContainerSlot
  , cursorRight :: [ContainerSlot]
  , cursorScope :: Scope
  }

data StackResult
  = StackFinalized RewriteOutcome [CandidateRejection]
  | StackRootSuspended SuspendedNode
  | StackContainerSettled [ContainerSlot]

data StackResume
  = ResumeEval Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection]
  | ResumeTree RewriteTree
  | ResumeCapture
      Scope
      Expression
      (Maybe DeclarationOccurrence)
      CandidateSearch
      (Maybe (CandidateStep [CompletedCandidateCapture]))
  | ResumeDecide Scope Expression (Maybe DeclarationOccurrence) CandidateSearch SelectedCandidate [CandidateRejection]
  | ResumeCommit Scope Expression (Maybe DeclarationOccurrence) CandidateSearch SelectedCandidate
  | ResumeRejectHeld Scope Expression (Maybe DeclarationOccurrence) HeldCandidate
  | ResumeFallbackPhrase Bool Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection]
