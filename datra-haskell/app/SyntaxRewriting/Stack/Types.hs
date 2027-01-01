{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE GADTs #-}

-- | Domain-agnostic push-based CEK zipper frames, honest slot cells,
-- shape-preserving 'Traversable' containers, unified wake records, and
-- suspended-subtree types for the rewrite stack.
--
-- Knows nothing about Datra declarations, modifiers, or AST container kinds;
-- all AST container policies live in 'SyntaxRewriting.Containers'.
module SyntaxRewriting.Stack.Types
  ( ContainerSlotTag
  , ContainerSlotIndex
  , SlotSpliceability (..)
  , SlotCell (..)
  , SlotPublication (..)
  , FrameWake (..)
  , FinalizeMode (..)
  , LineSplicePolicy (..)
  , ContainerSpeculation (..)
  , ContainerSpec (..)
  , RewriteHoles (..)
  , fillRewriteHoles
  , collectRewriteHoles
  , RewriteTree (..)
  , treeIsSuspended
  , BlockedCaptureTarget (..)
  , HeldCandidateStage (..)
  , HeldCandidate (..)
  , heldCandidateChildRejections
  , heldCandidateTopLevelOutcomes
  , HeldPhrase (..)
  , HeldScopeOpenMode (..)
  , HeldScopeOpen (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , SlotDeferredWork (..)
  , ContainerSlot (..)
  , ReadySlot (..)
  , HoldPhrasePolicy (..)
  , ApplyArgMode (..)
  , SingleChildFrame (..)
  , ContainerAnalysis (..)
  , ContainerFrame (..)
  , SomeContainerFrame (..)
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
import DatraLanguage.AST (Expression, traverseRewriteChildren)
import DatraLanguage.DependentDeclaration (topLevelBranchCaptures)
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure)
import DatraLanguage.SlotIndex (SlotIndex)
import DatraTypes (EvaluationIdentity)
import DatraTypes.Evaluation (SyntaxEvaluator)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (scopedDependentDeclarationBranchValue)
import StringInterpolation (DeclarativeCapture)
import SyntaxRewriting.Candidates
  ( CandidateM
  , CandidateState
  , CandidateStep
  , TargetResolution
  , candidateStateAtTopLevel
  , candidateStateCompleted
  , candidateStateRejections
  )
import SyntaxRewriting.Stack.Monad (StackM)
import SyntaxRewriting.Types
  ( CandidateContinuation
  , CandidateRejection
  , CandidateRejectionDetails
  , CandidateSearch
  , CompletedCandidateCapture (completedCaptureOutcome)
  , MissingDeclaration
  , RewriteBinding
  , RewriteDeclarationEffect
  , RewriteOutcome
  , SelectedCandidate (selectedCaptures)
  , StructuralCandidate (structuralCandidateDeclarationBranch)
  )

data ContainerSlotTag
type ContainerSlotIndex = SlotIndex ContainerSlotTag

-- | Whether a container slot represents an ungrouped entry eligible for
-- nested line/sequence splicing and flattening, or an opaque grouped/child slot.
data SlotSpliceability
  = SlotSpliceable
  | SlotOpaque
  deriving (Eq, Show)

-- | Honest lifecycle state of one slot inside an in-progress container,
-- keeping every slot at its true position without fake placeholder outcomes.
data SlotCell
  = CellPending !SlotSpliceability !Expression
  | CellActive !SlotSpliceability
  | CellVisited !ContainerSlot

-- | Exact shape-preserving decomposition of a fixed-arity AST node into its
-- child holes @a@ and total reconstructor into @r@. Filling every hole applies
-- the rewritten children directly with zero second traversal and zero partial
-- list matching.
data RewriteHoles r a where
  HoleDone :: !r -> RewriteHoles r a
  HoleMore :: !a -> !(RewriteHoles (Expression -> r) a) -> RewriteHoles r a
  deriving (Functor, Foldable, Traversable)

fillRewriteHoles :: RewriteHoles r Expression -> r
fillRewriteHoles (HoleDone result) = result
fillRewriteHoles (HoleMore arg rest) = fillRewriteHoles rest arg

newtype CollectHoles r = CollectHoles { runCollectHoles :: RewriteHoles r Expression }

mapHoleResult :: (a -> b) -> RewriteHoles a e -> RewriteHoles b e
mapHoleResult fn (HoleDone v) = HoleDone (fn v)
mapHoleResult fn (HoleMore e rest) = HoleMore e (mapHoleResult (fn .) rest)

instance Functor CollectHoles where
  fmap fn (CollectHoles holes) = CollectHoles (mapHoleResult fn holes)

instance Applicative CollectHoles where
  pure = CollectHoles . HoleDone
  CollectHoles f <*> CollectHoles x = CollectHoles (apHoles f x)
    where
      apHoles :: RewriteHoles (a -> b) e -> RewriteHoles a e -> RewriteHoles b e
      apHoles (HoleDone fn) holes = mapHoleResult fn holes
      apHoles (HoleMore e rest) holes = HoleMore e (apHoles (mapHoleResult flip rest) holes)

collectRewriteHoles :: Expression -> RewriteHoles Expression Expression
collectRewriteHoles =
  runCollectHoles . traverseRewriteChildren (\child -> CollectHoles (HoleMore child (HoleDone id)))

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

-- | Type-level proof that line splicing applies strictly to variable-length
-- sequence containers (@f ~ []@).
data LineSplicePolicy f where
  SequenceLineSplice :: (Expression -> SlotSpliceability) -> LineSplicePolicy []

-- | Type-level proof that defer-and-verify speculation applies strictly to
-- variable-length sequence containers (@f ~ []@).
data ContainerSpeculation f where
  SequenceSpeculation
    :: { speculateProvisionalPublications
           :: DeclarationOccurrence -> ContainerSlotIndex -> SuspendedNode -> [SlotPublication]
       , speculateRefreshSlot
           :: DeclarationOccurrence -> ContainerSlot -> [SelectedCandidate] -> Maybe ContainerSlot
       , speculateAdmitDeferred
           :: SyntaxEvaluator -> Scope -> SlotDeferredWork -> Either SyntaxRewriteFailure ()
       }
    -> ContainerSpeculation []

-- | Complete domain-agnostic behavioral contract for one container of
-- 'Traversable' slot shape @f@.
data ContainerSpec f = ContainerSpec
  { containerAnalyzeSlots :: Scope -> f SlotCell -> (f Scope, [(ContainerSlotIndex, SlotPublication)])
  , containerSlotCanPublish :: ContainerSlotIndex -> Bool
  , containerSlotBindings :: SyntaxEvaluator -> Scope -> RewriteOutcome -> [RewriteBinding]
  , containerProvisionalPublications :: DeclarationOccurrence -> [SlotPublication]
  , containerFinalize
      :: FinalizeMode
      -> Scope
      -> Maybe DeclarationOccurrence
      -> [CandidateRejection]
      -> f ReadySlot
      -> StackM (RewriteTree, [[ParentFrame] -> SlotDeferredWork])
  , containerSpeculation :: Maybe (ContainerSpeculation f)
  , containerLineSplice :: Maybe (LineSplicePolicy f)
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

-- | Top-level (ungrouped) capture outcomes observed so far for a held
-- candidate, excluding captures isolated inside coalized capture groups.
heldCandidateTopLevelOutcomes :: HeldCandidate -> [RewriteOutcome]
heldCandidateTopLevelOutcomes held =
  let branch = scopedDependentDeclarationBranchValue
        (structuralCandidateDeclarationBranch (heldCandidate held))
  in case heldCandidateStage held of
      HoldingCaptureTarget blocked ->
        let state = bctState blocked
            completed = map completedCaptureOutcome
              (topLevelBranchCaptures branch (candidateStateCompleted state))
        in [bctOutcome blocked | candidateStateAtTopLevel state] <> completed
      HoldingPreparedCandidate selected _ ->
        map completedCaptureOutcome
          (topLevelBranchCaptures branch (selectedCaptures selected))

-- | An unresolved application phrase suspended while an enclosing publishing
-- container still has unvisited or pending slots that may publish a matching
-- syntax declaration.
newtype HeldPhrase = HeldPhrase
  { heldPhraseRejections :: [CandidateRejection]
  }

data HeldScopeOpenMode
  = HeldAccessOpen !Expression ![CandidateRejection]
  | HeldIsolatedSourceOpen !Expression ![CandidateRejection] !EvaluationIdentity

data HeldScopeOpen = HeldScopeOpen
  { heldScopeOpenOutcome :: !RewriteOutcome
  , heldScopeOpenMode :: !HeldScopeOpenMode
  , heldScopeOpenBlocker :: !MissingDeclaration
  }

data SuspendedLeafKind
  = LeafHeldCandidate HeldCandidate
  | LeafHeldPhrase HeldPhrase
  | LeafHeldScopeOpen HeldScopeOpen

data SuspendedNode where
  SuspendedLeaf :: Scope -> Expression -> Maybe DeclarationOccurrence -> SuspendedLeafKind -> SuspendedNode
  SuspendedWrap :: SingleChildFrame -> SuspendedNode -> SuspendedNode
  SuspendedContainer
    :: Traversable f
    => ContainerSpec f
    -> Scope
    -> Maybe DeclarationOccurrence
    -> [CandidateRejection]
    -> f ContainerSlot
    -> SuspendedNode

-- | Work deferred during container speculation inside a slot, paired with the
-- slot-local zipper frames needed to rebase its scope on verification/admission.
data SlotDeferredWork
  = DeferredCandidate [ParentFrame] SelectedCandidate
  | DeferredSequenceAdmission [ParentFrame] (NonEmpty RewriteDeclarationEffect)

data ContainerSlot = ContainerSlot
  { slotSpliceability :: !SlotSpliceability
  , slotTree :: !RewriteTree
  , slotBindings :: [RewriteBinding]
  , slotDeferred :: Seq SlotDeferredWork
  }

-- | Proof that a container slot has finalized to a 'ReadyTree' outcome,
-- making partial @SuspendedTree@ fallbacks inside 'containerFinalize'
-- unrepresentable.
data ReadySlot = ReadySlot
  { readySlotSpliceability :: !SlotSpliceability
  , readySlotOutcome :: !RewriteOutcome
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
  = AccessReceiverFrame Scope Expression (Maybe DeclarationOccurrence)
  | AccessSelectorFrame Scope RewriteOutcome (Maybe DeclarationOccurrence) [CandidateRejection]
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

-- | Analyzed per-slot scopes and publications cached on 'ContainerFrame'.
data ContainerAnalysis f = ContainerAnalysis
  { analysisScopes :: f Scope
  , analysisPublications :: [(ContainerSlotIndex, SlotPublication)]
  }

-- | Shape-preserving frame for an in-progress container of shape @f@, caching
-- its analyzed per-slot scopes and publications so sibling steps reuse tied
-- declarations and their lazy evidence thunks without recomputing on every
-- return/wake/advance transition.
data ContainerFrame f = ContainerFrame
  { cfSpec :: ContainerSpec f
  , cfScope :: Scope
  , cfOccurrence :: Maybe DeclarationOccurrence
  , cfRejections :: [CandidateRejection]
  , cfFocus :: !ContainerSlotIndex
  , cfCurrentSplice :: !SlotSpliceability
  , cfCurrentDeferred :: Seq SlotDeferredWork
  , cfCells :: f SlotCell
  , cfPendingWakes :: [FrameWake]
  , cfAnalysis :: ContainerAnalysis f
  }

data SomeContainerFrame where
  SomeContainerFrame :: Traversable f => ContainerFrame f -> SomeContainerFrame

data ParentFrame
  = FrameSingle SingleChildFrame
  | FrameContainer SomeContainerFrame

-- | Explicit stack root separating top-level execution from speculative
-- sequence-container settlement (making invalid empty speculative roots
-- unrepresentable and deferred-work recording O(1)).
data StackRoot
  = NormalRoot
  | SpeculateRoot (ContainerFrame [])

data StackFrames = StackFrames
  { sfFrames :: [ParentFrame]
  , sfRoot :: StackRoot
  }

normalStack :: [ParentFrame] -> StackFrames
normalStack frames = StackFrames frames NormalRoot

speculateStack :: [ParentFrame] -> ContainerFrame [] -> StackFrames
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

data FrameReturnTarget f where
  ReturnNormal :: StackFrames -> FrameReturnTarget f
  ReturnSpeculateRoot :: FrameReturnTarget []

-- | Step outcome returned by 'SyntaxRewriting.Stack.ContainerEngine' to
-- 'SyntaxRewriting.Stack.Machine' without cyclic module imports.
data ContainerStep
  = ContainerContinue StackResume StackFrames
  | ContainerSettled [ContainerSlot]

-- | Pure view over one visited slot inside a container, carrying its typed
-- 'ContainerSlotIndex', visited slot, and precomputed lexical scope.
data SlotCursor = SlotCursor
  { cursorIndex :: !ContainerSlotIndex
  , cursorSlot :: ContainerSlot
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
  | ResumeOpenScope Scope (Maybe DeclarationOccurrence) HeldScopeOpen
  | ResumeMapAccess Scope (Maybe DeclarationOccurrence) RewriteOutcome Expression [CandidateRejection]
  | ResumeFailScopeOpen SyntaxRewriteFailure
