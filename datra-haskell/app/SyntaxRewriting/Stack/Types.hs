-- | Domain-agnostic push-based CEK zipper frames, slot publications, unified
-- wake records, and suspended-subtree types for the rewrite stack.
--
-- Knows nothing about Datra declarations, modifiers, or AST container kinds;
-- all AST container policies live in 'SyntaxRewriting.Containers'.
module SyntaxRewriting.Stack.Types
  ( ContainerSlotTag
  , ContainerSlotIndex
  , SlotScopePlan
  , SlotSpliceability (..)
  , SlotPublication (..)
  , FrameWake (..)
  , FinalizeMode (..)
  , LineSplicePolicy (..)
  , ContainerSpeculation (..)
  , ContainerSpec (..)
  , RewriteTree (..)
  , treeIsSuspended
  , BlockedCaptureTarget (..)
  , HeldCandidateStage (..)
  , HeldCandidate (..)
  , heldCandidateChildRejections
  , HeldPhrase (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , SlotDeferredWork (..)
  , ContainerSlot (..)
  , ContainerRightSlot (..)
  , isVisitedRightSlot
  , HoldPhrasePolicy (..)
  , ApplyArgMode (..)
  , SingleChildFrame (..)
  , ContainerFrame (..)
  , ParentFrame (..)
  , StackRoot (..)
  , StackFrames (..)
  , normalStack
  , speculateStack
  , pushFrame
  , pushFrames
  , isSpeculatingStack
  , isDirectCaptureStack
  , recordSpeculatedWork
  , FrameReturnTarget (..)
  , ContainerStep (..)
  , SlotCursor (..)
  , StackResult (..)
  , StackResume (..)
  ) where

import Data.List.NonEmpty (NonEmpty)
import Data.Sequence (Seq, (|>))
import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure)
import DatraLanguage.SlotIndex (SlotIndex)
import DatraTypes (BinderName, EvaluationIdentity, InterpretedValue)
import DatraTypes.Evaluation (SyntaxEvaluator)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import StringInterpolation (DeclarativeCapture)
import SyntaxRewriting.Candidates
  ( CandidateM
  , CandidateState (..)
  , CandidateStep
  , TargetResolution
  , candidateStateRejections
  )
import SyntaxRewriting.Stack.Monad (StackM)
import SyntaxRewriting.Types
  ( CandidateContinuation
  , CandidateRejection
  , CandidateRejectionDetails
  , CandidateSearch
  , CompletedCandidateCapture
  , MissingDeclaration
  , RewriteDeclarationEffect
  , RewriteOutcome
  , SelectedCandidate
  , StructuralCandidate
  )

data ContainerSlotTag
type ContainerSlotIndex = SlotIndex ContainerSlotTag
type SlotScopePlan = ContainerSlotIndex -> Scope

-- | Whether a container slot represents an ungrouped entry eligible for
-- nested line/sequence splicing and flattening, or an opaque grouped/child slot.
data SlotSpliceability
  = SlotSpliceable
  | SlotOpaque
  deriving (Eq, Show)

-- | One publication emitted by a container slot (or inherited from an outer
-- container), carrying its occurrence identity, tied binding, and sibling
-- visibility predicate.
data SlotPublication = SlotPublication
  { slotPublicationId :: !DeclarationOccurrence
  , slotPublicationBinding :: !ScopedDependentDeclaration
  , slotPublicationVisibleTo :: ContainerSlotIndex -> Bool
  }

-- | Unified wake record for both local slot publications and inherited outer
-- wakes, scanning slots starting at 'frameWakeStartSlot' that satisfy
-- 'slotPublicationVisibleTo'.
data FrameWake = FrameWake
  { frameWakePublication :: !SlotPublication
  , frameWakeStartSlot :: !ContainerSlotIndex
  }

data FinalizeMode
  = FinalizeNormal
  | FinalizeSpeculating
  | FinalizeSpeculatingDirectCapture
  deriving (Eq, Show)

newtype LineSplicePolicy = LineSplicePolicy
  { spliceEntryMode :: Expression -> SlotSpliceability
  }

data ContainerSpeculation = ContainerSpeculation
  { speculateProvisionalPublications
      :: DeclarationOccurrence -> ContainerSlotIndex -> SuspendedNode -> [SlotPublication]
  , speculateRefreshSlot
      :: DeclarationOccurrence -> ContainerSlot -> [SelectedCandidate] -> Maybe ContainerSlot
  , speculateAdmitDeferred
      :: SyntaxEvaluator -> Scope -> SlotDeferredWork -> Either SyntaxRewriteFailure ()
  }

-- | Complete domain-agnostic behavioral contract for one multi-slot container.
data ContainerSpec = ContainerSpec
  { containerAnalyzeSlots :: Scope -> [ContainerSlot] -> (SlotScopePlan, [(ContainerSlotIndex, SlotPublication)])
  , containerSlotCanPublish :: ContainerSlotIndex -> Bool
  , containerSlotBindings :: SyntaxEvaluator -> Scope -> RewriteOutcome -> [(BinderName, InterpretedValue)]
  , containerProvisionalPublications :: DeclarationOccurrence -> [SlotPublication]
  , containerFinalize
      :: FinalizeMode
      -> Scope
      -> Maybe DeclarationOccurrence
      -> [CandidateRejection]
      -> [ContainerSlot]
      -> StackM (RewriteTree, [[ParentFrame] -> SlotDeferredWork])
  , containerSpeculation :: Maybe ContainerSpeculation
  , containerLineSplice :: Maybe LineSplicePolicy
  }

data RewriteTree
  = ReadyTree !RewriteOutcome [CandidateRejection]
  | SuspendedTree SuspendedNode

treeIsSuspended :: RewriteTree -> Bool
treeIsSuspended SuspendedTree {} = True
treeIsSuspended ReadyTree {} = False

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
  { heldCandidate :: StructuralCandidate
  , heldCandidateRest :: CandidateSearch
  , heldCandidateStage :: HeldCandidateStage
  , heldCandidateBlockers :: NonEmpty MissingDeclaration
  , heldCandidateFallback :: CandidateRejectionDetails
  }

heldCandidateChildRejections :: HeldCandidate -> [CandidateRejection]
heldCandidateChildRejections held = case heldCandidateStage held of
  HoldingCaptureTarget blocked -> candidateStateRejections (bctState blocked) <> bctRejections blocked
  HoldingPreparedCandidate _ rejections -> rejections

-- | An unresolved application phrase suspended while an enclosing publishing
-- container still has unvisited or pending slots that may publish a matching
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
  | SuspendedContainer ContainerSpec Scope (Maybe DeclarationOccurrence) [CandidateRejection] [ContainerSlot]

-- | Work deferred during container speculation inside a slot, paired with the
-- slot-local zipper frames needed to rebase its scope on verification/admission.
data SlotDeferredWork
  = DeferredCandidate [ParentFrame] SelectedCandidate
  | DeferredSequenceAdmission [ParentFrame] (NonEmpty RewriteDeclarationEffect)

data ContainerSlot = ContainerSlot
  { slotSpliceability :: !SlotSpliceability
  , slotTree :: !RewriteTree
  , slotBindings :: [(BinderName, InterpretedValue)]
  , slotDeferred :: Seq SlotDeferredWork
  }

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
      StructuralCandidate
      CandidateSearch
      (RewriteOutcome -> [CandidateRejection] -> CandidateM [CompletedCandidateCapture])
      CandidateState
  | CandidateEnvFrame Scope CandidateContinuation
  | ApplyHeadFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] [Expression]
  | ApplyArgFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] RewriteOutcome ApplyArgMode [Expression]

data ContainerRightSlot
  = VisitedSlot ContainerSlot
  | PendingSlot !SlotSpliceability Expression

isVisitedRightSlot :: ContainerRightSlot -> Bool
isVisitedRightSlot VisitedSlot {} = True
isVisitedRightSlot PendingSlot {} = False

-- | Zipper frame for an in-progress multi-slot container. Carries no cached
-- slot scope; slot scopes are computed on demand from 'containerAnalyzeSlots'.
data ContainerFrame = ContainerFrame
  { cfSpec :: ContainerSpec
  , cfScope :: Scope
  , cfOccurrence :: Maybe DeclarationOccurrence
  , cfRejections :: [CandidateRejection]
  , cfLeftRev :: [ContainerSlot]
  , cfCurrentSplice :: !SlotSpliceability
  , cfCurrentDeferred :: Seq SlotDeferredWork
  , cfRight :: [ContainerRightSlot]
  , cfPendingWakes :: [FrameWake]
  }

data ParentFrame
  = FrameSingle SingleChildFrame
  | FrameContainer ContainerFrame

-- | Explicit stack root separating top-level execution from speculative
-- container settlement (making invalid empty speculative roots unrepresentable
-- and deferred-work recording O(1)).
data StackRoot
  = NormalRoot
  | SpeculateRoot ContainerFrame

data StackFrames = StackFrames
  { sfFrames :: [ParentFrame]
  , sfRoot :: StackRoot
  }

normalStack :: [ParentFrame] -> StackFrames
normalStack frames = StackFrames frames NormalRoot

speculateStack :: [ParentFrame] -> ContainerFrame -> StackFrames
speculateStack frames specCF = StackFrames frames (SpeculateRoot specCF)

pushFrame :: ParentFrame -> StackFrames -> StackFrames
pushFrame frame sf = sf { sfFrames = frame : sfFrames sf }

pushFrames :: [ParentFrame] -> StackFrames -> StackFrames
pushFrames frames sf = sf { sfFrames = frames <> sfFrames sf }

isSpeculatingStack :: StackFrames -> Bool
isSpeculatingStack sf = case sfRoot sf of
  NormalRoot -> False
  SpeculateRoot {} -> True

isDirectCaptureStack :: StackFrames -> Bool
isDirectCaptureStack sf = case sfFrames sf of
  FrameSingle CaptureFrame {} : _ -> True
  _ -> False

recordSpeculatedWork :: ([ParentFrame] -> SlotDeferredWork) -> StackFrames -> StackFrames
recordSpeculatedWork mkWork sf = case sfRoot sf of
  NormalRoot -> sf
  SpeculateRoot specCF ->
    let deferred = mkWork (sfFrames sf)
        updated = specCF { cfCurrentDeferred = cfCurrentDeferred specCF |> deferred }
    in sf { sfRoot = SpeculateRoot updated }

data FrameReturnTarget
  = ReturnNormal StackFrames
  | ReturnSpeculateRoot

-- | Step outcome returned by 'SyntaxRewriting.Stack.ContainerEngine' to
-- 'SyntaxRewriting.Stack.Machine' without cyclic module imports.
data ContainerStep
  = ContainerContinue StackResume StackFrames
  | ContainerSettled [ContainerSlot]

-- | Pure zipper view over one slot inside a container, carrying its typed
-- 'ContainerSlotIndex', split neighbors, and precomputed lexical scope.
data SlotCursor = SlotCursor
  { cursorIndex :: !ContainerSlotIndex
  , cursorLeftRev :: [ContainerSlot]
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
      StructuralCandidate
      CandidateSearch
      (CandidateStep [CompletedCandidateCapture])
  | ResumeDecide Scope Expression (Maybe DeclarationOccurrence) CandidateSearch SelectedCandidate [CandidateRejection]
  | ResumeDeferredCommit Scope Expression (Maybe DeclarationOccurrence) CandidateSearch SelectedCandidate
  | ResumeRejectHeld Scope Expression (Maybe DeclarationOccurrence) HeldCandidate
  | ResumeFallbackPhrase Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection]
