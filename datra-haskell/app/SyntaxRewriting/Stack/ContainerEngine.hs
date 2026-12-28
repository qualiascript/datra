-- | Monadic container stepping, waking, advancing, splicing, and finalization
-- engine driven solely by 'ContainerSpec', 'SlotPublication', and 'FrameWake'.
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
import DatraLanguage.AST (Expression)
import DatraLanguage.SlotIndex (nextSlot, zeroSlot)
import DatraTypes.Scope (DeclarationOccurrence, Scope)
import SyntaxRewriting.Stack.Container
  ( containerSlotCursorsSplit
  , currentSlotIndex
  , resumeContainerFrame
  , singleDeclarationScope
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
  , ContainerRightSlot (..)
  , ContainerSlot (..)
  , ContainerSpec (..)
  , ContainerStep (..)
  , FinalizeMode (..)
  , FrameReturnTarget (..)
  , FrameWake (..)
  , LineSplicePolicy (..)
  , ParentFrame (FrameContainer)
  , RewriteTree (..)
  , SlotCursor (..)
  , SlotDeferredWork (..)
  , SlotPublication (..)
  , SlotSpliceability (..)
  , StackFrames (..)
  , StackResume (..)
  , SuspendedNode (SuspendedContainer)
  , isDirectCaptureStack
  , isSpeculatingStack
  , isVisitedRightSlot
  , pushFrame
  , pushFrames
  , recordSpeculatedWork
  , speculateStack
  , treeIsSuspended
  )
import SyntaxRewriting.Types (CandidateRejection)

enterContainer
  :: ContainerSpec
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [(SlotSpliceability, Expression)]
  -> StackFrames
  -> StackM ContainerStep
enterContainer spec outerEnv maybeOcc rejections ((firstSplice, firstExpr) : restTodo) frames = do
  slotOcc <- if containerSlotCanPublish spec zeroSlot then Just <$> freshOccurrence else pure Nothing
  let firstScope = containerBuildScopePlan spec outerEnv [] zeroSlot
      cf = ContainerFrame
        { cfSpec = spec
        , cfScope = outerEnv
        , cfOccurrence = maybeOcc
        , cfRejections = rejections
        , cfLeftRev = []
        , cfCurrentSplice = firstSplice
        , cfCurrentDeferred = []
        , cfRight = [PendingSlot s e | (s, e) <- restTodo]
        , cfPendingWakes = []
        }
  pure (ContainerContinue (ResumeEval firstScope firstExpr slotOcc) (pushFrame (FrameContainer cf) frames))
enterContainer _ _ _ _ [] _ = throwExhausted

trySpliceIntoContainer
  :: [CandidateRejection]
  -> Maybe Expression
  -> [Expression]
  -> StackFrames
  -> Maybe (ContainerFrame, StackFrames)
trySpliceIntoContainer rejections maybeFirstExpr extraTodo frames = case sfFrames frames of
  FrameContainer cf : outerFrames
    | Just policy <- containerLineSplice (cfSpec cf)
    , SlotSpliceable <- cfCurrentSplice cf ->
        let nextSplice = fromMaybe (cfCurrentSplice cf) (spliceEntryMode policy <$> maybeFirstExpr)
            pendingExtra = [PendingSlot (spliceEntryMode policy e) e | e <- extraTodo]
        in Just
             ( cf
                 { cfRejections = cfRejections cf <> rejections
                 , cfCurrentSplice = nextSplice
                 , cfRight = pendingExtra <> cfRight cf
                 }
             , frames { sfFrames = outerFrames }
             )
  _ -> Nothing

returnToContainer
  :: ContainerFrame
  -> RewriteTree
  -> StackFrames
  -> StackM ContainerStep
returnToContainer cf tree restFrames =
  returnToTarget cf tree (ReturnNormal restFrames)

returnToSpeculateRoot
  :: ContainerFrame
  -> RewriteTree
  -> StackM ContainerStep
returnToSpeculateRoot cf tree =
  returnToTarget cf tree ReturnSpeculateRoot

returnToTarget
  :: ContainerFrame
  -> RewriteTree
  -> FrameReturnTarget
  -> StackM ContainerStep
returnToTarget cf tree target = do
  eval <- askEvaluator
  let spec = cfSpec cf
      focusIdx = currentSlotIndex (cfLeftRev cf)
      focusScope = slotScopeForFocus spec (cfScope cf) (cfLeftRev cf) (cfRight cf)
      bindings = case tree of
        ReadyTree outcome _ -> containerSlotBindings spec eval focusScope outcome
        SuspendedTree _ -> []
      slot = ContainerSlot (cfCurrentSplice cf) tree bindings (cfCurrentDeferred cf)
      nextLeftRev = slot : cfLeftRev cf
      newWakes = case tree of
        ReadyTree {} | containerSlotCanPublish spec focusIdx ->
          let allVisited = reverse nextLeftRev <> [s | VisitedSlot s <- cfRight cf]
          in [ FrameWake pub zeroSlot
             | (ownerIdx, pub) <- containerAllPublications spec (cfScope cf) allVisited
             , ownerIdx == focusIdx
             ]
        _ -> []
      updated = cf
        { cfLeftRev = nextLeftRev
        , cfPendingWakes = cfPendingWakes cf <> newWakes
        }
  processContainerWakes updated target

processContainerWakes :: ContainerFrame -> FrameReturnTarget -> StackM ContainerStep
processContainerWakes cf target =
  let spec = cfSpec cf
      (allVisited, leftCursors, rightCursors, leadingRightVisited, tailRight) =
        containerSlotCursorsSplit spec (cfScope cf) (cfLeftRev cf) (cfRight cf)
      hasDeferredVisited = any isVisitedRightSlot tailRight
      allLeftRev = reverse leadingRightVisited <> cfLeftRev cf
      nextDeferredStart = currentSlotIndex allLeftRev
      localPubMap = Map.fromList
        [ (slotPublicationId pub, pub)
        | (_, pub) <- containerAllPublications spec (cfScope cf) allVisited
        ]
      allCursors = leftCursors <> rightCursors
      finishWakes deferredRev =
        let normalized = cf
              { cfLeftRev = allLeftRev
              , cfRight = tailRight
              , cfPendingWakes = reverse deferredRev
              }
        in advanceContainer normalized target
  in case cfPendingWakes cf of
    [] -> finishWakes []
    wakes ->
      let go deferredRev [] = finishWakes deferredRev
          go deferredRev (FrameWake pub startSlot : remainingWakes) = do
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
                                nextWakes = nextWake : remainingWakes <> reverse deferredRev
                                resumedCF = resumeContainerFrame spec (cfScope cf)
                                  (cfOccurrence cf) (cfRejections cf) cursor nextWakes
                            pure (Just (resume, innerFrames, resumedCF))
                          Nothing -> tryCursors restCursors
                  _ -> tryCursors restCursors
            woken <- tryCursors eligibleCursors
            case woken of
              Just (resume, innerFrames, resumedCF) ->
                pure (ContainerContinue resume (resumeTarget target innerFrames resumedCF))
              Nothing ->
                let deferredWake =
                      if hasDeferredVisited
                        then Just (FrameWake livePub nextDeferredStart)
                        else Nothing
                in go (maybe deferredRev (: deferredRev) deferredWake) remainingWakes
      in go [] wakes

resumeTarget :: FrameReturnTarget -> [ParentFrame] -> ContainerFrame -> StackFrames
resumeTarget (ReturnNormal restFrames) innerFrames cf =
  pushFrames (innerFrames <> [FrameContainer cf]) restFrames
resumeTarget ReturnSpeculateRoot innerFrames cf =
  speculateStack innerFrames cf

advanceContainer :: ContainerFrame -> FrameReturnTarget -> StackM ContainerStep
advanceContainer cf target = case cfRight cf of
  PendingSlot nextSplice nextExpr : laterRight -> do
    let spec = cfSpec cf
        nextIdx = currentSlotIndex (cfLeftRev cf)
    slotOcc <- if containerSlotCanPublish spec nextIdx then Just <$> freshOccurrence else pure Nothing
    let nextScope = slotScopeForFocus spec (cfScope cf) (cfLeftRev cf) laterRight
        nextCF = cf
          { cfCurrentSplice = nextSplice
          , cfCurrentDeferred = []
          , cfRight = laterRight
          }
    pure (ContainerContinue (ResumeEval nextScope nextExpr slotOcc) (resumeTarget target [] nextCF))
  VisitedSlot slot : laterRight ->
    advanceContainer cf { cfLeftRev = slot : cfLeftRev cf, cfRight = laterRight } target
  [] ->
    let allSlots = reverse (cfLeftRev cf)
    in case target of
      ReturnSpeculateRoot ->
        pure (ContainerSettled allSlots)
      ReturnNormal restFrames ->
        if any (treeIsSuspended . slotTree) allSlots
          then
            let susp = SuspendedContainer
                  (cfSpec cf)
                  (cfScope cf)
                  (cfOccurrence cf)
                  (cfRejections cf)
                  allSlots
            in pure (ContainerContinue (ResumeTree (SuspendedTree susp)) restFrames)
          else finalizeNormalContainer cf allSlots restFrames

finalizeNormalContainer
  :: ContainerFrame
  -> [ContainerSlot]
  -> StackFrames
  -> StackM ContainerStep
finalizeNormalContainer cf allSlots restFrames = do
  let mode
        | not (isSpeculatingStack restFrames) = FinalizeNormal
        | isDirectCaptureStack restFrames = FinalizeSpeculatingDirectCapture
        | otherwise = FinalizeSpeculating
  (readyTree, extraDeferred) <- containerFinalize (cfSpec cf) mode
    (cfScope cf) (cfOccurrence cf) (cfRejections cf) allSlots
  let attachDeferred sf deferred = case deferred of
        DeferredSequenceAdmission _ effects ->
          recordSpeculatedWork (`DeferredSequenceAdmission` effects) sf
        DeferredCandidate _ selected ->
          recordSpeculatedWork (`DeferredCandidate` selected) sf
      nextFrames = foldl' attachDeferred restFrames extraDeferred
  pure (ContainerContinue (ResumeTree readyTree) nextFrames)
