-- | Pure, domain-agnostic container zipper and scope-plan combinators.
--
-- Knows nothing about Datra declarations, modifiers, or AST shapes; every
-- container behavior is supplied through 'ContainerSpec'.
module SyntaxRewriting.Stack.Container
  ( singleDeclarationScope
  , currentSlotIndex
  , visitedRightSlots
  , slotScopeForFocus
  , rebaseContainerFrame
  , traverseContainerSlots
  , containerSlotCursorsSplit
  , containerSlotCursors
  , resumeContainerFrame
  , containerHasOtherPublishingSlot
  ) where

import Data.Sequence qualified as Seq
import DatraLanguage.AST (Expression (Skip))
import DatraLanguage.Cursor (Zipper (..), zipperPositionsFrom)
import DatraLanguage.SlotIndex (advanceSlot, indexedSlots, nextSlot, zeroSlot)
import DatraTypes (rootEvaluationIdentity)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (isolatedScopeAt)
import Evaluation.Scope.Frame (installFrameLayer)
import SyntaxRewriting.Stack.Types
  ( ContainerFrame (..)
  , ContainerRightSlot (..)
  , ContainerSlot (..)
  , ContainerSlotIndex
  , ContainerSpec (..)
  , FrameWake
  , RewriteTree (..)
  , SlotCursor (..)
  , SlotPublication
  , SlotSpliceability (SlotOpaque)
  , treeIsSuspended
  )
import SyntaxRewriting.Types
  ( CandidateRejection
  , OutcomeDeclarations (NoDeclarations)
  , OutcomeSelection (NoSelection)
  , ordinaryOutcome
  )

singleDeclarationScope :: ScopedDependentDeclaration -> Scope
singleDeclarationScope decl = installFrameLayer (isolatedScopeAt rootEvaluationIdentity) [decl]

currentSlotIndex :: [ContainerSlot] -> ContainerSlotIndex
currentSlotIndex leftRev = advanceSlot (length leftRev) zeroSlot

visitedRightSlots :: [ContainerRightSlot] -> [ContainerSlot]
visitedRightSlots right = [slot | VisitedSlot slot <- right]

splitLeadingVisited :: [ContainerRightSlot] -> ([ContainerSlot], [ContainerRightSlot])
splitLeadingVisited (VisitedSlot slot : rest) =
  let (leading, trailing) = splitLeadingVisited rest
  in (slot : leading, trailing)
splitLeadingVisited rest = ([], rest)

-- | Inert placeholder slot occupying the focus index when building a
-- 'SlotScopePlan' for an in-progress or pending focus slot.
focusPlaceholderSlot :: ContainerSlot
focusPlaceholderSlot = ContainerSlot
  { slotSpliceability = SlotOpaque
  , slotTree = ReadyTree (ordinaryOutcome NoDeclarations NoSelection Skip) []
  , slotBindings = []
  , slotDeferred = Seq.empty
  }

-- | Compute the lexical scope for the slot at @leftRev@'s focus between
-- @leftRev@ and @rightSlots@ using 'containerAnalyzeSlots'.
slotScopeForFocus
  :: ContainerSpec
  -> Scope
  -> [ContainerSlot]
  -> [ContainerRightSlot]
  -> Scope
slotScopeForFocus spec baseScope leftRev rightSlots =
  let focusIdx = currentSlotIndex leftRev
      allSlots = reverse leftRev <> (focusPlaceholderSlot : visitedRightSlots rightSlots)
      (plan, _) = containerAnalyzeSlots spec baseScope allSlots
  in plan focusIdx

rebaseContainerFrame :: Scope -> ContainerFrame -> (ContainerFrame, Scope)
rebaseContainerFrame newParentEnv cf =
  let focusScope = slotScopeForFocus (cfSpec cf) newParentEnv (cfLeftRev cf) (cfRight cf)
  in (cf { cfScope = newParentEnv }, focusScope)

-- | Monadic left-to-right traversal over all slots of a container using one
-- precomputed O(n) 'SlotScopePlan'.
traverseContainerSlots
  :: Monad m
  => ContainerSpec
  -> Scope
  -> [ContainerSlot]
  -> (ContainerSlotIndex -> Scope -> ContainerSlot -> m (ContainerSlot, a))
  -> m ([ContainerSlot], [a])
traverseContainerSlots spec baseScope slots visit = do
  let (plan, _) = containerAnalyzeSlots spec baseScope slots
  results <- traverse (\(idx, slot) -> visit idx (plan idx) slot) (indexedSlots slots)
  pure (unzip results)

suffixTails :: [ContainerRightSlot] -> [ContainerSlot] -> [[ContainerRightSlot]]
suffixTails trailing = snd . foldr step (trailing, [])
  where
    step slot (tailNow, acc) = (VisitedSlot slot : tailNow, tailNow : acc)

buildCursors
  :: (ContainerSlotIndex -> Scope)
  -> ContainerSlotIndex
  -> [ContainerRightSlot]
  -> [ContainerSlot]
  -> [ContainerSlot]
  -> [SlotCursor]
buildCursors plan startIdx trailing initialLeftRev slots =
  [ SlotCursor idx (zipperLeftRev z) (zipperFocus z) rightTail (plan idx)
  | (idx, z, rightTail) <-
      zip3 (iterate nextSlot startIdx) (zipperPositionsFrom initialLeftRev slots) (suffixTails trailing slots)
  ]

-- | Split a container's slots around its focus into all publications (tied
-- once), left/leading-right visited cursors (with one O(n) 'SlotScopePlan'),
-- leading visited right slots, and the remaining right suffix.
containerSlotCursorsSplit
  :: ContainerSpec
  -> Scope
  -> [ContainerSlot]
  -> [ContainerRightSlot]
  -> ([(ContainerSlotIndex, SlotPublication)], [SlotCursor], [SlotCursor], [ContainerSlot], [ContainerRightSlot])
containerSlotCursorsSplit spec baseScope leftRev rightSlots =
  let leftSlots = reverse leftRev
      (leadingRightVisited, tailRight) = splitLeadingVisited rightSlots
      allVisited = leftSlots <> visitedRightSlots rightSlots
      (plan, publications) = containerAnalyzeSlots spec baseScope allVisited
      leftCursors = buildCursors plan zeroSlot rightSlots [] leftSlots
      rightStart = currentSlotIndex leftRev
      rightCursors = buildCursors plan rightStart tailRight leftRev leadingRightVisited
  in (publications, leftCursors, rightCursors, leadingRightVisited, tailRight)

-- | Pure zipper generator over all slots of a container using one O(n) 'SlotScopePlan'.
containerSlotCursors :: ContainerSpec -> Scope -> [ContainerSlot] -> [SlotCursor]
containerSlotCursors spec baseScope slots =
  let (_, _, cursors, _, _) = containerSlotCursorsSplit spec baseScope [] (map VisitedSlot slots)
  in cursors

resumeContainerFrame
  :: ContainerSpec
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> SlotCursor
  -> [FrameWake]
  -> ContainerFrame
resumeContainerFrame spec scope maybeOcc rejections cursor pendingWakes =
  ContainerFrame
    { cfSpec = spec
    , cfScope = scope
    , cfOccurrence = maybeOcc
    , cfRejections = rejections
    , cfLeftRev = cursorLeftRev cursor
    , cfCurrentSplice = slotSpliceability (cursorSlot cursor)
    , cfCurrentDeferred = slotDeferred (cursorSlot cursor)
    , cfRight = cursorRight cursor
    , cfPendingWakes = pendingWakes
    }

containerHasOtherPublishingSlot :: ContainerFrame -> Bool
containerHasOtherPublishingSlot cf =
  let canPub = containerSlotCanPublish (cfSpec cf)
      leftHas = any
        (\(idx, slot) -> canPub idx && treeIsSuspended (slotTree slot))
        (indexedSlots (reverse (cfLeftRev cf)))
      rightStart = nextSlot (currentSlotIndex (cfLeftRev cf))
      rightHas = any
        (\(idx, rslot) -> canPub idx && case rslot of
          PendingSlot {} -> True
          VisitedSlot slot -> treeIsSuspended (slotTree slot))
        (zip (iterate nextSlot rightStart) (cfRight cf))
  in leftHas || rightHas
