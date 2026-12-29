{-# LANGUAGE GADTs #-}

-- | Monadic container stepping, waking, advancing, splicing, and finalization
-- engine driven solely by 'ContainerSpec', 'SlotCell', 'SlotPublication', and
-- 'FrameWake'.
--
-- Strictly acyclic below 'SyntaxRewriting.Stack.Machine': returns
-- 'ContainerStep' rather than calling 'runStack' directly.
module SyntaxRewriting.Stack.ContainerEngine
  ( enterContainer
  , returnToContainer
  , returnToSpeculateRoot
  , processContainerWakes
  , trySpliceIntoContainer
  ) where

import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Sequence qualified as Seq
import DatraLanguage.AST (Expression)
import DatraLanguage.SlotIndex (nextSlot, replaceTraversableAt, splitAtSlot, zeroSlot)
import DatraTypes.Scope (DeclarationOccurrence, Scope)
import SyntaxRewriting.Stack.Container
  ( allReadySlots
  , allVisitedSlots
  , containerSlotCursorsSplit
  , firstPendingCell
  , resumeContainerFrame
  , singleDeclarationScope
  , slotScopeAt
  , slotScopeForFocus
  )
import SyntaxRewriting.Stack.Monad
  ( StackM
  , askEvaluator
  , freshOccurrence
  , throwExhausted
  )
import SyntaxRewriting.Stack.Suspend
  ( subtreeMatchesWake
  , tryWakeSubtree
  )
import SyntaxRewriting.Stack.Types
  ( ContainerFrame (..)
  , ContainerSlot (..)
  , ContainerSlotIndex
  , ContainerSpec (..)
  , ContainerStep (..)
  , FinalizeMode (..)
  , FrameReturnTarget (..)
  , FrameWake (..)
  , LineSplicePolicy (..)
  , ParentFrame (FrameContainer)
  , ReadySlot
  , RewriteTree (..)
  , SlotCell (..)
  , SlotCursor (..)
  , SlotPublication (..)
  , SlotSpliceability (..)
  , SomeContainerFrame (..)
  , StackFrames (..)
  , StackResume (..)
  , SuspendedNode (SuspendedContainer)
  , isDirectCaptureStack
  , isSpeculatingStack
  , pushFrame
  , pushFrames
  , recordSpeculatedWork
  , speculateStack
  )
import SyntaxRewriting.Types (CandidateRejection)

enterContainer
  :: Traversable f
  => ContainerSpec f
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> f (SlotSpliceability, Expression)
  -> StackFrames
  -> StackM ContainerStep
enterContainer spec outerEnv maybeOcc rejections entries frames = do
  let pendingCells = fmap (uncurry CellPending) entries
  case firstPendingCell pendingCells of
    Nothing -> throwExhausted
    Just (firstIdx, firstSplice, firstExpr) -> do
      slotOcc <- if containerSlotCanPublish spec firstIdx then Just <$> freshOccurrence else pure Nothing
      let activeCells = replaceTraversableAt firstIdx (CellActive firstSplice) pendingCells
          (scopes, _) = containerAnalyzeSlots spec outerEnv activeCells
          firstScope = slotScopeAt outerEnv firstIdx scopes
          cf = ContainerFrame
            { cfSpec = spec
            , cfScope = outerEnv
            , cfOccurrence = maybeOcc
            , cfRejections = rejections
            , cfFocus = firstIdx
            , cfCurrentSplice = firstSplice
            , cfCurrentDeferred = Seq.empty
            , cfCells = activeCells
            , cfPendingWakes = []
            }
      pure (ContainerContinue (ResumeEval firstScope firstExpr slotOcc)
        (pushFrame (FrameContainer (SomeContainerFrame cf)) frames))

trySpliceIntoContainer
  :: [CandidateRejection]
  -> Maybe Expression
  -> [Expression]
  -> StackFrames
  -> Maybe (SomeContainerFrame, StackFrames)
trySpliceIntoContainer rejections maybeFirstExpr extraTodo frames = case sfFrames frames of
  FrameContainer (SomeContainerFrame cf) : outerFrames
    | Just (SequenceLineSplice spliceMode) <- containerLineSplice (cfSpec cf)
    , SlotSpliceable <- cfCurrentSplice cf ->
        let nextSplice = fromMaybe (cfCurrentSplice cf) (spliceMode <$> maybeFirstExpr)
            pendingExtra = [CellPending (spliceMode e) e | e <- extraTodo]
            (before, atAndAfter) = splitAtSlot (cfFocus cf) (cfCells cf)
            afterFocus = drop 1 atAndAfter
            nextCells = case maybeFirstExpr of
              Just _ -> before <> (CellActive nextSplice : pendingExtra) <> afterFocus
              Nothing -> before <> pendingExtra <> afterFocus
        in Just
             ( SomeContainerFrame cf
                 { cfRejections = cfRejections cf <> rejections
                 , cfCurrentSplice = nextSplice
                 , cfCells = nextCells
                 }
             , frames { sfFrames = outerFrames }
             )
  _ -> Nothing

returnToContainer
  :: Traversable f
  => ContainerFrame f
  -> RewriteTree
  -> StackFrames
  -> StackM ContainerStep
returnToContainer cf tree restFrames =
  returnToTarget cf tree (ReturnNormal restFrames)

returnToSpeculateRoot
  :: ContainerFrame []
  -> RewriteTree
  -> StackM ContainerStep
returnToSpeculateRoot cf tree =
  returnToTarget cf tree ReturnSpeculateRoot

returnToTarget
  :: Traversable f
  => ContainerFrame f
  -> RewriteTree
  -> FrameReturnTarget f
  -> StackM ContainerStep
returnToTarget cf tree target = do
  eval <- askEvaluator
  let spec = cfSpec cf
      focusIdx = cfFocus cf
      focusScope = slotScopeForFocus spec (cfScope cf) focusIdx (cfCells cf)
      bindings = case tree of
        ReadyTree outcome _ -> containerSlotBindings spec eval focusScope outcome
        SuspendedTree _ -> []
      slot = ContainerSlot (cfCurrentSplice cf) tree bindings (cfCurrentDeferred cf)
      updated = cf
        { cfCells = replaceTraversableAt focusIdx (CellVisited slot) (cfCells cf)
        }
      publishedFocus = case tree of
        ReadyTree {} | containerSlotCanPublish spec focusIdx -> Just focusIdx
        _ -> Nothing
  processContainerWakesWith publishedFocus updated target

processContainerWakes
  :: Traversable f
  => ContainerFrame f
  -> FrameReturnTarget f
  -> StackM ContainerStep
processContainerWakes = processContainerWakesWith Nothing

processContainerWakesWith
  :: Traversable f
  => Maybe ContainerSlotIndex
  -> ContainerFrame f
  -> FrameReturnTarget f
  -> StackM ContainerStep
processContainerWakesWith maybePublishedFocus cf target =
  let spec = cfSpec cf
      (publications, allCursors) = containerSlotCursorsSplit spec (cfScope cf) (cfCells cf)
      localPubMap = Map.fromList
        [(slotPublicationId pub, pub) | (_, pub) <- publications]
      newWakes = case maybePublishedFocus of
        Nothing -> []
        Just focusIdx ->
          [ FrameWake pub zeroSlot
          | (ownerIdx, pub) <- publications
          , ownerIdx == focusIdx
          ]
      allWakes = cfPendingWakes cf <> newWakes
      finishWakes = advanceContainer (cf { cfPendingWakes = [] }) target
  in case allWakes of
    [] -> finishWakes
    wakes ->
      let go [] = finishWakes
          go (FrameWake pub startSlot : remainingWakes) = do
            let livePub = Map.findWithDefault pub (slotPublicationId pub) localPubMap
                eligibleCursors =
                  [ c
                  | c <- allCursors
                  , cursorIndex c >= startSlot
                  , slotPublicationVisibleTo livePub (cursorIndex c)
                  ]
                singleDeclScope = singleDeclarationScope (slotPublicationBinding livePub)
                tryCursors [] = pure Nothing
                tryCursors (cursor : restCursors) = case slotTree (cursorSlot cursor) of
                  SuspendedTree susp
                    | subtreeMatchesWake (slotPublicationBinding livePub) singleDeclScope susp -> do
                        woken <- tryWakeSubtree livePub singleDeclScope (cursorScope cursor) susp
                        case woken of
                          Just (resume, innerFrames) -> do
                            let nextWake = FrameWake livePub (nextSlot (cursorIndex cursor))
                                nextWakes = nextWake : remainingWakes
                                resumedCF = resumeContainerFrame spec (cfScope cf)
                                  (cfOccurrence cf) (cfRejections cf) (cfCells cf) cursor nextWakes
                            pure (Just (resume, innerFrames, resumedCF))
                          Nothing -> tryCursors restCursors
                  _ -> tryCursors restCursors
            woken <- tryCursors eligibleCursors
            case woken of
              Just (resume, innerFrames, resumedCF) ->
                pure (ContainerContinue resume (resumeTarget target innerFrames resumedCF))
              Nothing -> go remainingWakes
      in go wakes

resumeTarget
  :: Traversable f
  => FrameReturnTarget f
  -> [ParentFrame]
  -> ContainerFrame f
  -> StackFrames
resumeTarget (ReturnNormal restFrames) innerFrames cf =
  pushFrames (innerFrames <> [FrameContainer (SomeContainerFrame cf)]) restFrames
resumeTarget ReturnSpeculateRoot innerFrames cf =
  speculateStack innerFrames cf

advanceContainer
  :: Traversable f
  => ContainerFrame f
  -> FrameReturnTarget f
  -> StackM ContainerStep
advanceContainer cf target = case firstPendingCell (cfCells cf) of
  Just (nextIdx, nextSplice, nextExpr) -> do
    let spec = cfSpec cf
    slotOcc <- if containerSlotCanPublish spec nextIdx then Just <$> freshOccurrence else pure Nothing
    let activeCells = replaceTraversableAt nextIdx (CellActive nextSplice) (cfCells cf)
        nextScope = slotScopeForFocus spec (cfScope cf) nextIdx activeCells
        nextCF = cf
          { cfFocus = nextIdx
          , cfCurrentSplice = nextSplice
          , cfCurrentDeferred = Seq.empty
          , cfCells = activeCells
          }
    pure (ContainerContinue (ResumeEval nextScope nextExpr slotOcc) (resumeTarget target [] nextCF))
  Nothing -> case allVisitedSlots (cfCells cf) of
    Nothing -> throwExhausted
    Just allSlots -> case target of
      ReturnSpeculateRoot ->
        pure (ContainerSettled allSlots)
      ReturnNormal restFrames ->
        case allReadySlots allSlots of
          Nothing ->
            let susp = SuspendedContainer
                  (cfSpec cf)
                  (cfScope cf)
                  (cfOccurrence cf)
                  (cfRejections cf)
                  allSlots
            in pure (ContainerContinue (ResumeTree (SuspendedTree susp)) restFrames)
          Just readySlots -> finalizeNormalContainer cf readySlots restFrames

finalizeNormalContainer
  :: Traversable f
  => ContainerFrame f
  -> f ReadySlot
  -> StackFrames
  -> StackM ContainerStep
finalizeNormalContainer cf readySlots restFrames = do
  let mode
        | not (isSpeculatingStack restFrames) = FinalizeNormal
        | isDirectCaptureStack restFrames = FinalizeSpeculatingDirectCapture
        | otherwise = FinalizeSpeculating
  (readyTree, extraDeferred) <- containerFinalize (cfSpec cf) mode
    (cfScope cf) (cfOccurrence cf) (cfRejections cf) readySlots
  let nextFrames = foldl' (flip recordSpeculatedWork) restFrames extraDeferred
  pure (ContainerContinue (ResumeTree readyTree) nextFrames)
