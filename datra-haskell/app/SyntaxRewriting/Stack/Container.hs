-- | Pure, domain-agnostic shape-preserving container navigation and scope-plan
-- combinators over any 'Traversable' slot shape @f@.
--
-- Knows nothing about Datra declarations, modifiers, or AST shapes; every
-- container behavior is supplied through 'ContainerSpec'.
module SyntaxRewriting.Stack.Container
  ( singleDeclarationScope
  , makeContainerFrame
  , updateContainerFrameCells
  , focusContainerSlot
  , frameFocusScope
  , frameSlotCursorsSplit
  , slotScopeAt
  , firstPendingCell
  , allVisitedSlots
  , allReadySlots
  , rebaseContainerFrame
  , traverseContainerSlots
  , containerSlotCursors
  , resumeContainerFrame
  , containerHasOtherPublishingSlot
  ) where

import Data.Foldable (toList)
import Data.Maybe (fromMaybe, listToMaybe)
import Data.Sequence (Seq)
import Data.Sequence qualified as Seq
import DatraLanguage.AST (Expression)
import DatraLanguage.SlotIndex (atSlot, indexTraversable, replaceTraversableAt)
import DatraTypes (rootEvaluationIdentity)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (isolatedScopeAt)
import Evaluation.Scope.Frame (installFrameLayer)
import SyntaxRewriting.Stack.Types
  ( ContainerAnalysis (..)
  , ContainerFrame (..)
  , ContainerSlot (..)
  , ContainerSlotIndex
  , ContainerSpec (..)
  , FrameWake
  , ReadySlot (..)
  , RewriteTree (ReadyTree)
  , SlotCell (..)
  , SlotCursor (..)
  , SlotDeferredWork
  , SlotPublication
  , SlotSpliceability
  , treeIsSuspended
  )
import SyntaxRewriting.Types (CandidateRejection)

singleDeclarationScope :: ScopedDependentDeclaration -> Scope
singleDeclarationScope decl = installFrameLayer (isolatedScopeAt rootEvaluationIdentity) [decl]

analyzeFrame :: ContainerSpec f -> Scope -> f SlotCell -> ContainerAnalysis f
analyzeFrame spec scope cells =
  let (scopes, publications) = containerAnalyzeSlots spec scope cells
  in ContainerAnalysis scopes publications

-- | Single smart constructor for 'ContainerFrame' attaching its lazy analyzed
-- 'ContainerAnalysis' snapshot once per frame state.
makeContainerFrame
  :: ContainerSpec f
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> ContainerSlotIndex
  -> SlotSpliceability
  -> Seq SlotDeferredWork
  -> f SlotCell
  -> [FrameWake]
  -> ContainerFrame f
makeContainerFrame spec scope maybeOcc rejections focus splice deferred cells wakes =
  ContainerFrame
    { cfSpec = spec
    , cfScope = scope
    , cfOccurrence = maybeOcc
    , cfRejections = rejections
    , cfFocus = focus
    , cfCurrentSplice = splice
    , cfCurrentDeferred = deferred
    , cfCells = cells
    , cfPendingWakes = wakes
    , cfAnalysis = analyzeFrame spec scope cells
    }

updateContainerFrameCells :: f SlotCell -> ContainerFrame f -> ContainerFrame f
updateContainerFrameCells nextCells cf = cf
  { cfCells = nextCells
  , cfAnalysis = analyzeFrame (cfSpec cf) (cfScope cf) nextCells
  }

-- | Move focus onto a pending cell without invalidating the cached
-- 'ContainerAnalysis' (activating a pending cell never alters visited slots).
focusContainerSlot
  :: Traversable f
  => ContainerSlotIndex
  -> SlotSpliceability
  -> ContainerFrame f
  -> (ContainerFrame f, Scope)
focusContainerSlot nextIdx nextSplice cf =
  let nextCF = cf
        { cfFocus = nextIdx
        , cfCurrentSplice = nextSplice
        , cfCurrentDeferred = Seq.empty
        , cfCells = replaceTraversableAt nextIdx (CellActive nextSplice) (cfCells cf)
        }
  in (nextCF, frameFocusScope nextCF)

frameFocusScope :: Foldable f => ContainerFrame f -> Scope
frameFocusScope cf = slotScopeAt (cfScope cf) (cfFocus cf) (analysisScopes (cfAnalysis cf))

slotCursorsFromAnalysis
  :: Traversable f
  => f SlotCell
  -> ContainerAnalysis f
  -> ([(ContainerSlotIndex, SlotPublication)], [SlotCursor])
slotCursorsFromAnalysis cells analysis =
  let cursors =
        [ SlotCursor idx slot scope
        | ((idx, CellVisited slot), scope) <-
            zip (toList (indexTraversable cells)) (toList (analysisScopes analysis))
        ]
  in (analysisPublications analysis, cursors)

frameSlotCursorsSplit
  :: Traversable f
  => ContainerFrame f
  -> ([(ContainerSlotIndex, SlotPublication)], [SlotCursor])
frameSlotCursorsSplit cf = slotCursorsFromAnalysis (cfCells cf) (cfAnalysis cf)

slotScopeAt :: Foldable f => Scope -> ContainerSlotIndex -> f Scope -> Scope
slotScopeAt fallback idx scopes = fromMaybe fallback (atSlot idx (toList scopes))

firstPendingCell
  :: Traversable f
  => f SlotCell
  -> Maybe (ContainerSlotIndex, SlotSpliceability, Expression)
firstPendingCell cells = listToMaybe
  [ (idx, splice, expr)
  | (idx, CellPending splice expr) <- toList (indexTraversable cells)
  ]

allVisitedSlots :: Traversable f => f SlotCell -> Maybe (f ContainerSlot)
allVisitedSlots = traverse $ \cell -> case cell of
  CellVisited slot -> Just slot
  _ -> Nothing

allReadySlots :: Traversable f => f ContainerSlot -> Maybe (f ReadySlot)
allReadySlots = traverse $ \slot -> case slotTree slot of
  ReadyTree outcome _ -> Just (ReadySlot (slotSpliceability slot) outcome)
  _ -> Nothing

rebaseContainerFrame
  :: Traversable f
  => Scope
  -> ContainerFrame f
  -> (ContainerFrame f, Scope)
rebaseContainerFrame newParentEnv cf =
  let updated = cf
        { cfScope = newParentEnv
        , cfAnalysis = analyzeFrame (cfSpec cf) newParentEnv (cfCells cf)
        }
  in (updated, frameFocusScope updated)

-- | Monadic left-to-right traversal over all visited slots of a container
-- using one precomputed shape-preserving scope pass.
traverseContainerSlots
  :: (Monad m, Traversable f)
  => ContainerSpec f
  -> Scope
  -> f ContainerSlot
  -> (ContainerSlotIndex -> Scope -> ContainerSlot -> m (ContainerSlot, a))
  -> m (f ContainerSlot, [a])
traverseContainerSlots spec baseScope slots visit = do
  let scopes = analysisScopes (analyzeFrame spec baseScope (fmap CellVisited slots))
      scopeFor idx = slotScopeAt baseScope idx scopes
  paired <- traverse (\(idx, slot) -> visit idx (scopeFor idx) slot) (indexTraversable slots)
  pure (fmap fst paired, toList (fmap snd paired))

-- | Pure cursor generator over all visited slots of a container.
containerSlotCursors
  :: Traversable f
  => ContainerSpec f
  -> Scope
  -> f ContainerSlot
  -> [SlotCursor]
containerSlotCursors spec baseScope slots =
  let cells = fmap CellVisited slots
  in snd (slotCursorsFromAnalysis cells (analyzeFrame spec baseScope cells))

resumeContainerFrame
  :: Traversable f
  => ContainerSpec f
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> f SlotCell
  -> SlotCursor
  -> [FrameWake]
  -> ContainerFrame f
resumeContainerFrame spec scope maybeOcc rejections cells cursor pendingWakes =
  let splice = slotSpliceability (cursorSlot cursor)
  in makeContainerFrame spec scope maybeOcc rejections
    (cursorIndex cursor)
    splice
    (slotDeferred (cursorSlot cursor))
    (replaceTraversableAt (cursorIndex cursor) (CellActive splice) cells)
    pendingWakes

containerHasOtherPublishingSlot :: Traversable f => ContainerFrame f -> Bool
containerHasOtherPublishingSlot cf =
  any isOtherPublishing (toList (indexTraversable (cfCells cf)))
  where
    canPub = containerSlotCanPublish (cfSpec cf)
    isOtherPublishing (idx, cell) = idx /= cfFocus cf && canPub idx && case cell of
      CellPending {} -> True
      CellActive {} -> False
      CellVisited slot -> treeIsSuspended (slotTree slot)
