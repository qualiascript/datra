-- | Pure, domain-agnostic shape-preserving container navigation and scope-plan
-- combinators over any 'Traversable' slot shape @f@.
--
-- Knows nothing about Datra declarations, modifiers, or AST shapes; every
-- container behavior is supplied through 'ContainerSpec'.
module SyntaxRewriting.Stack.Container
  ( singleDeclarationScope
  , slotScopeAt
  , slotScopeForFocus
  , firstPendingCell
  , allVisitedSlots
  , allReadySlots
  , rebaseContainerFrame
  , traverseContainerSlots
  , containerSlotCursorsSplit
  , containerSlotCursors
  , resumeContainerFrame
  , containerHasOtherPublishingSlot
  ) where

import Data.Foldable (toList)
import Data.Maybe (fromMaybe, listToMaybe)
import DatraLanguage.AST (Expression)
import DatraLanguage.SlotIndex (atSlot, indexTraversable, replaceTraversableAt)
import DatraTypes (rootEvaluationIdentity)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (isolatedScopeAt)
import Evaluation.Scope.Frame (installFrameLayer)
import SyntaxRewriting.Stack.Types
  ( ContainerFrame (..)
  , ContainerSlot (..)
  , ContainerSlotIndex
  , ContainerSpec (..)
  , FrameWake
  , ReadySlot (..)
  , RewriteTree (ReadyTree)
  , SlotCell (..)
  , SlotCursor (..)
  , SlotPublication
  , SlotSpliceability
  , treeIsSuspended
  )
import SyntaxRewriting.Types (CandidateRejection)

singleDeclarationScope :: ScopedDependentDeclaration -> Scope
singleDeclarationScope decl = installFrameLayer (isolatedScopeAt rootEvaluationIdentity) [decl]

slotScopeAt :: Foldable f => Scope -> ContainerSlotIndex -> f Scope -> Scope
slotScopeAt fallback idx scopes = fromMaybe fallback (atSlot idx (toList scopes))

-- | Compute the lexical scope for the currently focused slot of a container
-- using honest 'SlotCell' states (zero placeholder outcomes).
slotScopeForFocus
  :: Traversable f
  => ContainerSpec f
  -> Scope
  -> ContainerSlotIndex
  -> f SlotCell
  -> Scope
slotScopeForFocus spec baseScope focusIdx cells =
  let (scopes, _) = containerAnalyzeSlots spec baseScope cells
  in slotScopeAt baseScope focusIdx scopes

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
  let focusScope = slotScopeForFocus (cfSpec cf) newParentEnv (cfFocus cf) (cfCells cf)
  in (cf { cfScope = newParentEnv }, focusScope)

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
  let (scopes, _) = containerAnalyzeSlots spec baseScope (fmap CellVisited slots)
      scopeFor idx = slotScopeAt baseScope idx scopes
  paired <- traverse (\(idx, slot) -> visit idx (scopeFor idx) slot) (indexTraversable slots)
  pure (fmap fst paired, toList (fmap snd paired))

-- | Compute all publications and visited-slot cursors for a container's cells
-- in one pass over 'containerAnalyzeSlots'.
containerSlotCursorsSplit
  :: Traversable f
  => ContainerSpec f
  -> Scope
  -> f SlotCell
  -> ([(ContainerSlotIndex, SlotPublication)], [SlotCursor])
containerSlotCursorsSplit spec baseScope cells =
  let (scopes, publications) = containerAnalyzeSlots spec baseScope cells
      cursors =
        [ SlotCursor idx slot scope
        | ((idx, CellVisited slot), scope) <- zip (toList (indexTraversable cells)) (toList scopes)
        ]
  in (publications, cursors)

-- | Pure cursor generator over all visited slots of a container.
containerSlotCursors
  :: Traversable f
  => ContainerSpec f
  -> Scope
  -> f ContainerSlot
  -> [SlotCursor]
containerSlotCursors spec baseScope slots =
  snd (containerSlotCursorsSplit spec baseScope (fmap CellVisited slots))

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
  in ContainerFrame
    { cfSpec = spec
    , cfScope = scope
    , cfOccurrence = maybeOcc
    , cfRejections = rejections
    , cfFocus = cursorIndex cursor
    , cfCurrentSplice = splice
    , cfCurrentDeferred = slotDeferred (cursorSlot cursor)
    , cfCells = replaceTraversableAt (cursorIndex cursor) (CellActive splice) cells
    , cfPendingWakes = pendingWakes
    }

containerHasOtherPublishingSlot :: Traversable f => ContainerFrame f -> Bool
containerHasOtherPublishingSlot cf =
  any isOtherPublishing (toList (indexTraversable (cfCells cf)))
  where
    canPub = containerSlotCanPublish (cfSpec cf)
    isOtherPublishing (idx, cell) = idx /= cfFocus cf && canPub idx && case cell of
      CellPending {} -> True
      CellActive {} -> False
      CellVisited slot -> treeIsSuspended (slotTree slot)
