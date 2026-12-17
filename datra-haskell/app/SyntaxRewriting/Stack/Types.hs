-- | Push-based CEK zipper frames, wake records, and unified suspended-subtree
-- types for the rewrite stack.
module SyntaxRewriting.Stack.Types
  ( RewriteTree (..)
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
  , SequenceEntryGrouping (..)
  , ChildScopeRule (..)
  , ContainerKind (..)
  , ContainerSlotKind (..)
  , ContainerRightSlot (..)
  , isVisitedRightSlot
  , SlotDeferredWork (..)
  , ContainerSlot (..)
  , slotCanPublish
  , containerPublishes
  , containerPropagatesNamedBindings
  , WakeVisibility (..)
  , WakeScanScope (..)
  , FrameWake (..)
  , HoldPhrasePolicy (..)
  , ApplyArgMode (..)
  , SingleChildFrame (..)
  , ContainerFrame (..)
  , ParentFrame (..)
  , SlotCursor (..)
  , StackResult (..)
  , StackResume (..)
  ) where

import Data.List.NonEmpty (NonEmpty)
import DatraLanguage.AST (DependentDeclaration, Expression (..))
import DatraTypes (BinderName, EvaluationIdentity, InterpretedValue)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import StringInterpolation (DeclarativeCapture)
import SyntaxRewriting.Candidates
  ( CandidateM
  , CandidateState (..)
  , CandidateStep
  , TargetResolution
  )
import SyntaxRewriting.Types
  ( CandidateContinuation
  , CandidateRejection
  , CandidateRejectionDetails
  , CandidateSearch
  , CompletedCandidateCapture
  , MissingDeclaration
  , OutcomeSelection
  , RewriteDeclarationEffect
  , RewriteOutcome
  , SelectedCandidate
  )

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

data SequenceEntryGrouping
  = UngroupedEntry
  | GroupedEntry
  deriving (Eq, Show)

data ChildScopeRule
  = PlainChildScope
  | BindDeclParams (DependentDeclaration Expression Expression)
  | EnterLocalDeclScope EvaluationIdentity

-- | All multi-child containers (sequences/blocks and plain AST nodes) share
-- one ordered-slot zipper and wake/advance/rebase engine.
data ContainerKind
  = SequenceContainer SequenceKind OutcomeSelection
  | PlainContainer Expression

data ContainerSlotKind
  = SequenceSlot !SequenceEntryGrouping
  | PlainChildSlot ChildScopeRule

-- | Work deferred during container speculation inside a slot, paired with the
-- slot-local zipper frames needed to rebase its scope on verification/admission.
data SlotDeferredWork
  = DeferredCandidate [ParentFrame] SelectedCandidate
  | DeferredSequenceAdmission [ParentFrame] [RewriteDeclarationEffect]

data ContainerSlot = ContainerSlot
  { slotKind :: ContainerSlotKind
  , slotTree :: RewriteTree
  , slotBindings :: [(BinderName, InterpretedValue)]
  , slotDeferred :: [SlotDeferredWork]
  }

slotCanPublish :: ContainerSlotKind -> Bool
slotCanPublish SequenceSlot {} = True
slotCanPublish PlainChildSlot {} = False

containerPublishes :: ContainerKind -> Bool
containerPublishes SequenceContainer {} = True
containerPublishes PlainContainer {} = False

containerPropagatesNamedBindings :: ContainerKind -> Bool
containerPropagatesNamedBindings SequenceContainer {} = True
containerPropagatesNamedBindings (PlainContainer expr) = case expr of
  ArgumentativeMap {} -> True
  MapConcatenation {} -> True
  FunctionTypeExpression {} -> True
  FunctionApplication {} -> True
  _ -> False

data WakeVisibility
  = WakeAfterPublisher
  | WakeWholeFrame
  deriving (Eq, Show)

data WakeScanScope
  = ScanAllSlots
  | ScanRightSlots
  deriving (Eq, Show)

data FrameWake
  = LocalFrameWake DeclarationOccurrence !WakeVisibility !WakeScanScope
  | InheritedOuterWake ScopedDependentDeclaration

data HoldPhrasePolicy
  = AllowHoldPhrase
  | DisallowHoldPhrase
  deriving (Eq, Show)

data ApplyArgMode
  = TryOperandCandidate Expression
  | RewritePlainArg

-- | Frames that own a single active child and cannot advance past it while it
-- is suspended.
data SingleChildFrame
  = ProviderFrame Scope Expression (Maybe DeclarationOccurrence)
  | ScopedSourceFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] EvaluationIdentity
  | ScopedBodyFrame Scope RewriteOutcome (Maybe DeclarationOccurrence) [CandidateRejection] EvaluationIdentity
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

data ContainerRightSlot
  = VisitedSlot ContainerSlot
  | PendingSlot ContainerSlotKind Expression

isVisitedRightSlot :: ContainerRightSlot -> Bool
isVisitedRightSlot VisitedSlot {} = True
isVisitedRightSlot PendingSlot {} = False

data ContainerFrame = ContainerFrame
  { cfKind :: ContainerKind
  , cfScope :: Scope
  , cfOccurrence :: Maybe DeclarationOccurrence
  , cfRejections :: [CandidateRejection]
  , cfLeftRev :: [ContainerSlot]
  , cfCurrentKind :: ContainerSlotKind
  , cfCurrentScope :: Scope
  , cfCurrentDeferred :: [SlotDeferredWork]
  , cfRight :: [ContainerRightSlot]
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
  , cursorRight :: [ContainerRightSlot]
  , cursorScope :: Scope
  }

data StackResult
  = StackFinalized RewriteOutcome [CandidateRejection]
  | StackRootSuspended SuspendedNode
  | StackContainerSettled [ContainerSlot]

data StackResume
  = ResumeEval Scope Expression (Maybe DeclarationOccurrence)
  | ResumeTree RewriteTree
  | ResumeCapture
      Scope
      Expression
      (Maybe DeclarationOccurrence)
      CandidateSearch
      (Maybe (CandidateStep [CompletedCandidateCapture]))
  | ResumeDecide Scope Expression (Maybe DeclarationOccurrence) CandidateSearch SelectedCandidate [CandidateRejection]
  | ResumeDeferredCommit Scope Expression (Maybe DeclarationOccurrence) CandidateSearch SelectedCandidate
  | ResumeRejectHeld Scope Expression (Maybe DeclarationOccurrence) HeldCandidate
  | ResumeFallbackPhrase Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection]
