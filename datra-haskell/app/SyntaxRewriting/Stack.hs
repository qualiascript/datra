module SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  ) where

import Control.Monad (foldM)
import Control.Monad.Trans.State.Strict (evalState, state)
import Data.Either (isRight)
import Data.List (find)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( DependentDeclaration (dependentDeclarationHead)
  , Expression (..)
  , SimpleIdentifierString (..)
  , dependentDeclarationIsLet
  , expansionFrom
  , literalIdentifierName
  , rewriteChildren
  , sequenceFrom
  , traverseRewriteChildren
  )
import DatraLanguage.Application
  ( FallbackDecomposition (..)
  , MatchContinuation (..)
  , unresolvedApplicationFrom
  )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraLanguage.Diagnostics (datraErrorReason)
import DatraTypes
  ( DynamicScopeLabel (..)
  , EvaluationIdentity
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , childEvaluationIdentity
  , rewriteEvaluationIdentity
  )
import DatraTypes.Scope
  ( DeclarationOccurrence (..)
  , Scope
  , ScopedDependentDeclaration (..)
  )
import Evaluation.Scope
  ( declarationAcceptsName
  , rootScope
  , scopeChildEvaluationIdentity
  , scopeEvaluationIdentity
  , scopeHasDeclarationName
  , sourceDependentDeclarationBinding
  )
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication (..)
  , enterDependentDeclarationScope
  , frameLayerScopeAt
  , installFrameLayer
  , tieFrameDeclarations
  )
import Numeric.Natural (Natural)
import StringInterpolation (DeclarativeCapture (..))
import StringInterpolation.Matching (CaptureExtent, MatchedCapture (..))
import SyntaxRewriting.Candidates
  ( advanceCandidateFrameWith
  , initialCandidateFrame
  )
import SyntaxRewriting.Capture (bindDeclarationCaptureParameters)
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateContinuation
  , CandidateDecision (..)
  , CandidateFrame (..)
  , CandidateFrameProgress (..)
  , CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , CandidateRejectionReason (..)
  , CandidateSearch (..)
  , CandidateSearchPurpose (..)
  , CapturePreparation (..)
  , CompletedCandidateCapture (..)
  , completedCaptureInputValues
  , DeclarationDemand (..)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , HeldPhrase (..)
  , MissingDeclaration (..)
  , OutcomeDeclarations (..)
  , OutcomeSelection (..)
  , PendingCaptureOutcome (..)
  , PendingCaptureTarget (..)
  , RewriteDeclarationEffect (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , candidateContinuationScope
  , candidateFrameCompletedInOrder
  , candidateFrameRejections
  , completeCandidateContinuation
  , downgradeOutcomeSelection
  , extendNamedBindings
  , heldCandidateChildRejections
  , initialCandidateContinuation
  , outcomeDeclarationEffects
  , outcomeHasSelection
  , rebaseCandidateContinuation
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
      -> Int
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

-- ---------------------------------------------------------------------------
-- Push-based CEK zipper & unified suspended-subtree representation
-- ---------------------------------------------------------------------------

data RewriteTree
  = ReadyTree !RewriteOutcome [CandidateRejection]
  | SuspendedTree SuspendedNode

treeIsSuspended :: RewriteTree -> Bool
treeIsSuspended SuspendedTree {} = True
treeIsSuspended ReadyTree {} = False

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

data ContainerSlot = ContainerSlot
  { slotKind :: ContainerSlotKind
  , slotTree :: RewriteTree
  , slotBindings :: [(String, InterpretedValue)]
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
  | CaptureFrame Scope Expression (Maybe DeclarationOccurrence) CandidateSearch CandidateFrame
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
  , cfRightVisited :: [ContainerSlot]
  , cfRightTodo :: [(ContainerSlotKind, Expression)]
  , cfPendingWakes :: [FrameWake]
  }

data ParentFrame
  = FrameSingle SingleChildFrame
  | FrameContainer ContainerFrame

type ResumeAction failure result =
  [ParentFrame] -> Natural -> Either failure result

data SubtreeUnzipPolicy failure result = SubtreeUnzipPolicy
  { policyFilterChild :: SuspendedNode -> Bool
  , policyOverrideFrame :: Scope -> SingleChildFrame -> Maybe (ResumeAction failure result)
  , policyMatchLeaf
      :: Bool
      -> Scope
      -> Expression
      -> Maybe DeclarationOccurrence
      -> SuspendedLeafKind
      -> Maybe (ResumeAction failure result)
  , policyContainerPendingWakes :: [FrameWake]
  }

-- | Completion boundary for one run of the rewrite stack machine: either
-- top-level rewriting (which settles blocked subtrees) or transactional
-- speculation inside a single publishing container (which returns the
-- container's updated slots before committing).
data StackCompletion failure result = StackCompletion
  { onRootReady :: RewriteOutcome -> [CandidateRejection] -> Natural -> Either failure result
  , onRootSuspended :: SuspendedNode -> Natural -> Either failure result
  , onRootContainerFinished :: [ContainerSlot] -> Natural -> Maybe (Either failure result)
  }

data MachineHooks failure result = MachineHooks
  { machineEval :: Scope -> Expression -> Maybe DeclarationOccurrence -> [CandidateRejection] -> [ParentFrame] -> Natural -> Either failure result
  , machineReturnTree :: RewriteTree -> [ParentFrame] -> Natural -> Either failure result
  , machineCaptureCandidate :: Scope -> Expression -> Maybe DeclarationOccurrence -> CandidateSearch -> Maybe CandidateFrame -> [ParentFrame] -> Natural -> Either failure result
  , machineCommitAccepted :: Scope -> Expression -> Maybe DeclarationOccurrence -> CandidateSearch -> SelectedCandidate -> [ParentFrame] -> Natural -> Either failure result
  , machineRejectHeld :: Scope -> Expression -> Maybe DeclarationOccurrence -> HeldCandidate -> [ParentFrame] -> Natural -> Either failure result
  , machineContinueAfter :: Bool -> Scope -> Expression -> Maybe DeclarationOccurrence -> [CandidateRejection] -> [ParentFrame] -> Natural -> Either failure result
  , machineUnzipSubtree :: SubtreeUnzipPolicy failure result -> Scope -> SuspendedNode -> Either failure (Maybe (ResumeAction failure result, [ParentFrame]))
  , machineRebaseSingle :: Scope -> SingleChildFrame -> Either failure (SingleChildFrame, Scope)
  , machineContainerSlotScope :: ContainerKind -> Scope -> [(DeclarationPublication, ScopedDependentDeclaration)] -> [(DeclarationPublication, ScopedDependentDeclaration)] -> [(String, InterpretedValue)] -> ContainerSlotKind -> Scope
  , machineFinalizePublishing :: ContainerKind -> Scope -> [CandidateRejection] -> [ContainerSlot] -> Either failure RewriteTree
  , machineAdmitEffects :: Scope -> [RewriteDeclarationEffect] -> Either failure ()
  , machineSatisfiesDemand :: ScopedDependentDeclaration -> Scope -> DeclarationDemand -> Bool
  , machineSubtreeDemands :: SuspendedNode -> [DeclarationDemand]
  }

data DeferredObligation = DeferredObligation
  { deferredSlotIndex :: Int
  , deferredInnerFrames :: [ParentFrame]
  , deferredSelected :: SelectedCandidate
  }

-- | Run the rewrite stack over one expression in an initial scope.
runRewriteStack
  :: RewriteStackOperations failure
  -> Scope
  -> Expression
  -> Either failure (RewriteOutcome, [CandidateRejection])
runRewriteStack operations initialEnvironment source =
  machineEval normalMachine initialEnvironment source Nothing [] [] 1
  where
    ownerIdentity owner =
      childEvaluationIdentity owner
        (rewriteEvaluationIdentity (scopeEvaluationIdentity initialEnvironment))

    normalMachine = buildMachine operations initialEnvironment StackCompletion
      { onRootReady = \outcome rejections _ -> Right (outcome, rejections)
      , onRootSuspended = settleBlocked
      , onRootContainerFinished = \_ _ -> Nothing
      }

    speculateMachine = buildMachine operations initialEnvironment StackCompletion
      { onRootReady = \_ _ _ -> Left (stackExhausted operations)
      , onRootSuspended = \_ _ -> Left (stackExhausted operations)
      , onRootContainerFinished = \slots nextOwner -> Just (Right (slots, nextOwner))
      }

    settleBlocked rootSusp nextOwner = do
      let suspRootScope = rootScopeOf rootSusp
      speculated <- trySpeculateSubtree suspRootScope rootSusp nextOwner
      case speculated of
        Just (committedTree, outerFrames, nextOwner') ->
          machineReturnTree normalMachine committedTree outerFrames nextOwner'
        Nothing ->
          trySettle
            [ unzipLeftmostLeaf matchSpeculativeCandidate suspRootScope rootSusp
            , unzipLeftmostLeaf matchSpeculativePhrase suspRootScope rootSusp
            , unzipLeftmostLeaf matchAnyCandidate suspRootScope rootSusp
            , unzipLeftmostLeaf matchAnyPhrase suspRootScope rootSusp
            ]
      where
        trySettle [] = Left (stackExhausted operations)
        trySettle (attempt : rest) = do
          settled <- attempt
          case settled of
            Just (action, frames) -> action frames nextOwner
            Nothing -> trySettle rest

        unzipLeftmostLeaf matchLeaf = machineUnzipSubtree normalMachine SubtreeUnzipPolicy
          { policyFilterChild = const True
          , policyOverrideFrame = \_ _ -> Nothing
          , policyMatchLeaf = matchLeaf
          , policyContainerPendingWakes = []
          }

        matchSpeculativeCandidate inSpec env expr occ (LeafHeldCandidate held)
          | inSpec = Just (machineRejectHeld normalMachine env expr occ held)
        matchSpeculativeCandidate _ _ _ _ _ = Nothing

        matchSpeculativePhrase inSpec env expr occ (LeafHeldPhrase held)
          | inSpec = Just (machineContinueAfter normalMachine False env expr occ (heldPhraseRejections held))
        matchSpeculativePhrase _ _ _ _ _ = Nothing

        matchAnyCandidate _ env expr occ (LeafHeldCandidate held) =
          Just (machineRejectHeld normalMachine env expr occ held)
        matchAnyCandidate _ _ _ _ _ = Nothing

        matchAnyPhrase _ env expr occ (LeafHeldPhrase held) =
          Just (machineContinueAfter normalMachine False env expr occ (heldPhraseRejections held))
        matchAnyPhrase _ _ _ _ _ = Nothing

    -- -----------------------------------------------------------------------
    -- Transactional defer-and-verify settling for mutually cyclic declarations
    -- -----------------------------------------------------------------------

    trySpeculateSubtree newOuter susp nextOwner = case susp of
      SuspendedLeaf {} -> Right Nothing
      SuspendedWrap frame child -> do
        (rebasedFrame, childScope) <- machineRebaseSingle normalMachine newOuter frame
        inner <- trySpeculateSubtree childScope child nextOwner
        pure (fmap (\(tree, frames, owner') -> (tree, frames <> [FrameSingle rebasedFrame], owner')) inner)
      SuspendedContainer kind _ maybeOcc rejections slots -> do
        let newBase = containerBaseScope kind newOuter
            tied = if containerPublishes kind
              then tieFrameDeclarations newBase (collectSlotPublications slots)
              else []
            walk _ [] _ _ _ = Right Nothing
            walk leftRev (slot : restRight) seenRev remTied prefixBindings =
              case slotTree slot of
                ReadyTree outcome _ ->
                  let (seenRev', remTied') = consumeTied (slotReadyPublications slot outcome) seenRev remTied
                  in walk (slot : leftRev) restRight seenRev' remTied'
                       (prefixBindings <> slotBindings slot)
                SuspendedTree childSusp -> do
                  let slotScope = machineContainerSlotScope normalMachine kind newBase
                        seenRev remTied prefixBindings (slotKind slot)
                  inner <- trySpeculateSubtree slotScope childSusp nextOwner
                  case inner of
                    Just (tree, innerFrames, owner') ->
                      let resumedCF = ContainerFrame
                            { cfKind = kind
                            , cfOuterScope = newOuter
                            , cfBaseScope = newBase
                            , cfOccurrence = maybeOcc
                            , cfRejections = rejections
                            , cfLeftRev = leftRev
                            , cfCurrentKind = slotKind slot
                            , cfCurrentScope = slotScope
                            , cfRightVisited = restRight
                            , cfRightTodo = []
                            , cfPendingWakes = []
                            }
                      in Right (Just (tree, innerFrames <> [FrameContainer resumedCF], owner'))
                    Nothing ->
                      walk (slot : leftRev) restRight seenRev remTied prefixBindings
        innerResult <- walk [] slots [] tied []
        case innerResult of
          Just found -> Right (Just found)
          Nothing
            | containerPublishes kind -> do
                spec <- trySpeculateContainer kind newOuter newBase maybeOcc rejections slots nextOwner
                pure (fmap (\(tree, owner') -> (tree, [], owner')) spec)
            | otherwise -> Right Nothing

    trySpeculateContainer kind outerEnv baseScope maybeOcc rejections initSlots initOwner =
      case speculateLoop initSlots [] initOwner of
        Left _ -> Right Nothing
        Right Nothing -> Right Nothing
        Right (Just (finalSlots, obligations, finalOwner)) ->
          if null obligations
            then Right Nothing
            else case verifyDeferredObligations baseScope kind finalSlots obligations of
              Right True ->
                if any (treeIsSuspended . slotTree) finalSlots
                  then
                    if countSuspended finalSlots < countSuspended initSlots
                      then Right (Just (SuspendedTree (SuspendedContainer kind outerEnv maybeOcc rejections finalSlots), finalOwner))
                      else Right Nothing
                  else case machineFinalizePublishing normalMachine kind baseScope rejections finalSlots of
                    Right readyTree -> Right (Just (readyTree, finalOwner))
                    Left _ -> Right Nothing
              _ -> Right Nothing
      where
        countSuspended = length . filter (treeIsSuspended . slotTree)

        speculateLoop slots obligations currentOwner =
          case findGuardedDeferral slots of
            Left err -> Left err
            Right Nothing ->
              if null obligations
                then Right Nothing
                else Right (Just (slots, obligations, currentOwner))
            Right (Just (action, frames, newObligations)) -> do
              (nextSlots, nextOwner) <- action frames currentOwner
              speculateLoop nextSlots (obligations <> newObligations) nextOwner

        findGuardedDeferral slots =
          let pendingProviders =
                [ (idx, synthScoped, installFrameLayer rootScope [synthScoped])
                | (idx, slot) <- zip [0 ..] slots
                , slotCanPublish (slotKind slot)
                , SuspendedTree susp <- [slotTree slot]
                , Just decl <- [suspendedSlotDeclaration susp]
                , let occ = DeclarationOccurrence (DynamicScopeLabel (ownerIdentity (fromIntegral idx))) 0
                      synthScoped = ScopedDependentDeclaration occ rootScope rootScope
                        (sourceDependentDeclarationBinding decl)
                ]
              allDemands =
                concat
                  [ machineSubtreeDemands speculateMachine susp
                  | ContainerSlot _ (SuspendedTree susp) _ <- slots
                  ]
              demandedSlotIndices =
                [ idx
                | (idx, synthScoped, singleDeclScope) <- pendingProviders
                , any (machineSatisfiesDemand speculateMachine synthScoped singleDeclScope) allDemands
                ]
              blockerSatisfiedByPending (MissingDeclaration name) =
                any (\(_, synthScoped, singleDeclScope) ->
                      machineSatisfiesDemand speculateMachine synthScoped singleDeclScope (DemandIdentifierName name))
                  pendingProviders
              tied = tieFrameDeclarations baseScope (collectSlotPublications slots)
              walk _ _ [] _ _ _ = Right Nothing
              walk idx leftRev (slot : restRight) seenRev remTied prefixBindings =
                case slotTree slot of
                  ReadyTree outcome _ ->
                    let (seenRev', remTied') = consumeTied (slotReadyPublications slot outcome) seenRev remTied
                    in walk (idx + 1) (slot : leftRev) restRight seenRev' remTied'
                         (prefixBindings <> slotBindings slot)
                  SuspendedTree susp
                    | idx `elem` demandedSlotIndices -> do
                        let slotScope = machineContainerSlotScope speculateMachine kind baseScope
                              seenRev remTied prefixBindings (slotKind slot)
                        found <- findDeferrableLeaf blockerSatisfiedByPending idx slotScope susp
                        case found of
                          Just (action, innerFrames, newObligations) ->
                            let resumedCF = ContainerFrame
                                  { cfKind = kind
                                  , cfOuterScope = outerEnv
                                  , cfBaseScope = baseScope
                                  , cfOccurrence = maybeOcc
                                  , cfRejections = rejections
                                  , cfLeftRev = leftRev
                                  , cfCurrentKind = slotKind slot
                                  , cfCurrentScope = slotScope
                                  , cfRightVisited = restRight
                                  , cfRightTodo = []
                                  , cfPendingWakes = []
                                  }
                            in Right (Just (action, innerFrames <> [FrameContainer resumedCF], newObligations))
                          Nothing ->
                            walk (idx + 1) (slot : leftRev) restRight seenRev remTied prefixBindings
                    | otherwise ->
                        walk (idx + 1) (slot : leftRev) restRight seenRev remTied prefixBindings
          in if null demandedSlotIndices
            then Right Nothing
            else walk 0 [] slots [] tied []

        findDeferrableLeaf blockerSatisfied slotIdx slotScope susp =
          -- Try deferring a HeldCandidate leaf inside this slot.
          let targetPolicy = SubtreeUnzipPolicy
                { policyFilterChild = const True
                , policyOverrideFrame = \_ _ -> Nothing
                , policyMatchLeaf = \_ newEnv expr maybeOcc leafKind -> case leafKind of
                    LeafHeldCandidate held
                      | any blockerSatisfied (NonEmpty.toList (heldCandidateBlockers held)) ->
                          case heldCandidateStage held of
                            HoldingCaptureTarget frame
                              | MatchedCapture {} : _ <- candidateFrameRemaining frame
                              , Just pending <- candidateFrameActiveCapture frame ->
                                  let missing = NonEmpty.head (heldCandidateBlockers held)
                                      rebasedCont = rebaseCandidateContinuation newEnv (candidateFrameContinuation frame)
                                      updatedFrame = frame
                                        { candidateFrameContinuation = rebasedCont
                                        , candidateFrameActiveCapture = Just pending
                                            { pendingCaptureTarget = PendingTargetDeferred missing }
                                        }
                                  in Just (machineCaptureCandidate speculateMachine newEnv expr maybeOcc
                                            (heldCandidateSearch held) (Just updatedFrame))
                            HoldingPreparedCandidate selected _ ->
                              Just (machineCommitAccepted speculateMachine newEnv expr maybeOcc
                                      (heldCandidateSearch held) selected)
                            _ -> Nothing
                    _ -> Nothing
                , policyContainerPendingWakes = []
                }
          in do
            -- Also check whether the matched leaf is HoldingPreparedCandidate so we record its obligation.
            res <- machineUnzipSubtree speculateMachine targetPolicy slotScope susp
            case res of
              Nothing -> Right Nothing
              Just (action, innerFrames) -> do
                let matchedSelected = findFirstDeferrableSelected blockerSatisfied susp
                    newObligations = case matchedSelected of
                      Just selected -> [DeferredObligation slotIdx innerFrames selected]
                      Nothing -> []
                Right (Just (action, innerFrames, newObligations))

        findFirstDeferrableSelected blockerSatisfied susp = case susp of
          SuspendedLeaf _ _ _ (LeafHeldCandidate held)
            | any blockerSatisfied (NonEmpty.toList (heldCandidateBlockers held)) ->
                case heldCandidateStage held of
                  HoldingCaptureTarget frame
                    | MatchedCapture {} : _ <- candidateFrameRemaining frame
                    , Just _ <- candidateFrameActiveCapture frame -> Nothing
                  HoldingPreparedCandidate selected _ -> Just selected
                  _ -> Nothing
          SuspendedLeaf {} -> Nothing
          SuspendedWrap _ child -> findFirstDeferrableSelected blockerSatisfied child
          SuspendedContainer _ _ _ _ childSlots ->
            firstJust
              [ findFirstDeferrableSelected blockerSatisfied child
              | ContainerSlot _ (SuspendedTree child) _ <- childSlots
              ]

        firstJust [] = Nothing
        firstJust (Just x : _) = Just x
        firstJust (Nothing : rest) = firstJust rest

    verifyDeferredObligations baseScope kind finalSlots obligations = do
      let tied = tieFrameDeclarations baseScope (collectSlotPublications finalSlots)
      allPassed <- foldM (verifyOne tied) True obligations
      if not allPassed
        then Right False
        else pure (isRight (machineAdmitEffects normalMachine baseScope (collectSlotEffects finalSlots)))
      where
        verifyOne _ False _ = Right False
        verifyOne tied True obligation =
          let idx = deferredSlotIndex obligation
          in case drop idx finalSlots of
            [] -> Right False
            slot : _ -> do
              let leftSlots = take idx finalSlots
                  (seenRev, remTied) = advanceTiedBySlots leftSlots tied
                  prefixBindings = concatMap slotBindings leftSlots
                  slotScope = machineContainerSlotScope normalMachine kind baseScope
                    seenRev remTied prefixBindings (slotKind slot)
              leafEnv <- rebaseThroughFrames slotScope (reverse (deferredInnerFrames obligation))
              verifyDeferredSelected leafEnv (deferredSelected obligation)

        rebaseThroughFrames = foldM step
          where
            step env (FrameSingle frame) = snd <$> machineRebaseSingle normalMachine env frame
            step env (FrameContainer cf) =
              let newBase = containerBaseScope (cfKind cf) env
                  allSlots = reverse (cfLeftRev cf) <> cfRightVisited cf
                  tied = if containerPublishes (cfKind cf)
                    then tieFrameDeclarations newBase (collectSlotPublications allSlots)
                    else []
                  (seenRev, remTied) = advanceTiedBySlots (reverse (cfLeftRev cf)) tied
                  prefixBindings = concatMap slotBindings (reverse (cfLeftRev cf))
              in Right (machineContainerSlotScope normalMachine (cfKind cf) newBase
                   seenRev remTied prefixBindings (cfCurrentKind cf))

        verifyDeferredSelected leafEnv selected =
          case verifyCaptures 0 (initialCandidateContinuation leafEnv) (selectedCaptures selected) of
            Nothing -> Right False
            Just (finalCont, verifiedCaptures) ->
              let rebasedEnv = candidateContinuationScope finalCont
                  withCaptures = selected
                    { selectedCaptures = verifiedCaptures
                    , selectedContinuation = finalCont
                    }
                  retObs = stackObserve operations rebasedEnv (ObserveSelectedBranch withCaptures)
                  verifiedSelected = withCaptures { selectedReturnObservation = retObs }
              in case stackDecideCandidate operations verifiedSelected of
                CandidateAccepted ->
                  pure (isRight (stackAdmitCandidate operations rebasedEnv verifiedSelected))
                _ -> Right False
          where
            candidate = selectedStructuralCandidate selected

            verifyCaptures _ cont [] = Just (cont, [])
            verifyCaptures ordinal cont (capture : rest) = do
              let contEnv = candidateContinuationScope cont
                  MatchedCapture capKind _ capExtent = completedCaptureDescriptor capture
                  capOutcome = completedCaptureOutcome capture
                  capExpr = outcomeExpression capOutcome
              verifiedCapture <- case completedCaptureDeferredTarget capture of
                Just _ ->
                  case stackExpectedHole operations contEnv candidate ordinal capKind of
                    SemanticProved expectedVal ->
                      case stackPrepareCapture operations contEnv capExtent capKind (Just expectedVal) capExpr of
                        CaptureRequiresSemantic ->
                          let actualObs = case completedCaptureActual capture of
                                SemanticProved value -> SemanticProved value
                                _ -> stackObserve operations contEnv (ObserveExpression capExpr)
                          in Just capture
                               { completedCaptureExpected = Just expectedVal
                               , completedCaptureDeferredTarget = Nothing
                               , completedCaptureActual = actualObs
                               }
                        _ -> Nothing
                    _ -> Nothing
                Nothing
                  | completedCaptureIsStructural capture -> Just capture
                  | otherwise ->
                      let actualObs = case completedCaptureActual capture of
                            SemanticPublicationBlocked _ ->
                              stackObserve operations contEnv (ObserveExpression capExpr)
                            other -> other
                      in Just capture { completedCaptureActual = actualObs }
              let blockPubs
                    | stackForwardsCapturePublications operations (completedCaptureExpected verifiedCapture) =
                        [ pub
                        | DeclarationPublished pub <-
                            outcomeDeclarationEffects (outcomeDeclarations capOutcome)
                        ]
                    | otherwise = []
                  namedBindings
                    | completedCaptureIsStructural verifiedCapture = []
                    | otherwise = stackBindingsFromObservation operations (completedCaptureActual verifiedCapture)
                  nextCont = completeCandidateContinuation blockPubs namedBindings cont
              (finalCont, verifiedRest) <- verifyCaptures (ordinal + 1) nextCont rest
              Just (finalCont, verifiedCapture : verifiedRest)

    suspendedSlotDeclaration :: SuspendedNode -> Maybe (DependentDeclaration Expression Expression)
    suspendedSlotDeclaration susp = case susp of
      SuspendedContainer (PlainContainer origExpr) _ _ _ _ -> dependentDeclaration origExpr
      SuspendedWrap (CaptureFrame {}) child -> suspendedSlotDeclaration child
      _ -> Nothing

buildMachine
  :: RewriteStackOperations failure
  -> Scope
  -> StackCompletion failure result
  -> MachineHooks failure result
buildMachine operations initialEnvironment completion = MachineHooks
  { machineEval = evalExpr
  , machineReturnTree = returnTree
  , machineCaptureCandidate = captureCandidate
  , machineCommitAccepted = commitAcceptedCandidate
  , machineRejectHeld = rejectHeldCandidate
  , machineContinueAfter = continueAfterCandidates
  , machineUnzipSubtree = unzipSuspendedSubtree
  , machineRebaseSingle = rebaseSingleFrame
  , machineContainerSlotScope = containerSlotScope
  , machineFinalizePublishing = finalizePublishingContainer
  , machineAdmitEffects = admitBlockEffects
  , machineSatisfiesDemand = declarationSatisfiesDemand
  , machineSubtreeDemands = subtreeDemands
  }
  where
    ownerIdentity owner =
      childEvaluationIdentity owner
        (rewriteEvaluationIdentity (scopeEvaluationIdentity initialEnvironment))

    freshOccurrence owner =
      (DeclarationOccurrence (DynamicScopeLabel (ownerIdentity owner)) 0, owner + 1)

    freshOwner owner = (owner, owner + 1)

    namedBindingsFor env outcome =
      let obs = case outcomeSelection outcome of
            ExactSelection selected -> selectedReturnObservation selected
            _ -> stackObserve operations env (ObserveExpression (outcomeExpression outcome))
      in stackBindingsFromObservation operations obs

    -- -----------------------------------------------------------------------
    -- Entering an expression
    -- -----------------------------------------------------------------------

    evalExpr env expr maybeOcc rejections frames nextOwner =
      case expr of
        ProviderQualifiedExpression provider body ->
          let frame = ProviderFrame env (qualifiedBody body) maybeOcc rejections
          in evalExpr env provider Nothing [] (FrameSingle frame : frames) nextOwner
        _ -> case stackEnumerateCandidates operations env expr of
          [] -> continueAfterCandidates True env expr maybeOcc rejections frames nextOwner
          candidates ->
            let search = CandidateSearch RewritePhrase candidates rejections
            in captureCandidate env expr maybeOcc search Nothing frames nextOwner
      where
        qualifiedBody (SyntaxBoundary inner) = inner
        qualifiedBody inner = inner

    -- -----------------------------------------------------------------------
    -- Candidate search & capture zipper
    -- -----------------------------------------------------------------------

    captureCandidate env expr maybeOcc search storedFrame frames nextOwner =
      case candidateSearchRemaining search of
        [] -> case candidateSearchPurpose search of
          RewritePhrase ->
            continueAfterCandidates True env expr maybeOcc
              (candidateSearchRejections search) frames nextOwner
          SelectOperand ->
            returnOperandRefuted frames nextOwner
          RewriteQualifiedPhrase provider ->
            Left (stackRejectQualifiedSource operations provider (candidateSearchRejections search))
        candidate : _ ->
          let frame = maybe (initialCandidateFrame env candidate) id storedFrame
              continuation = candidateContinuationScope (candidateFrameContinuation frame)
              progress = advanceCandidateFrameWith
                (stackForwardsCapturePublications operations)
                (stackPrepareCapture operations continuation)
                (\scope ordinal kind -> stackExpectedHole operations scope candidate ordinal kind)
                (\scope actualExpr -> stackObserve operations scope (ObserveExpression actualExpr))
                (stackBindingsFromObservation operations)
                candidate
                frame
          in case progress of
            CandidateFrameNeedsChild progressed childSource ->
              let childEnv = candidateContinuationScope (candidateFrameContinuation progressed)
                  parent = FrameSingle (CaptureFrame env expr maybeOcc search progressed)
              in evalExpr childEnv childSource Nothing [] (parent : frames) nextOwner
            CandidateFrameNeedsTerminal progressed terminalSource -> do
              let progressedEnv = candidateContinuationScope (candidateFrameContinuation progressed)
              rawTerminal <- stackFinalizeOrdinary operations (finalizeOrdinaryShape terminalSource)
              let (termOcc, nextOwner') = freshOccurrence nextOwner
                  (terminalOutcome, _) = finalizeNodeEffects progressedEnv terminalSource termOcc rawTerminal []
                  consumed = progressed
                    { candidateFrameActiveCapture =
                        Just (PendingCaptureOutcome terminalOutcome [] PendingTargetUnobserved)
                    }
              captureCandidate env expr maybeOcc search (Just consumed) frames nextOwner'
            CandidateFrameDeferred progressed missing fallback ->
              let held = HeldCandidate search (HoldingCaptureTarget progressed) (missing :| []) fallback
                  leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
              in returnTree (SuspendedTree leaf) frames nextOwner
            CandidateFrameRejected captureRejections details ->
              rejectCandidateAttempt env expr maybeOcc search details captureRejections frames nextOwner
            CandidateFrameComplete completedFrame -> do
              let completedContinuation = candidateFrameContinuation completedFrame
                  completedCaptures = candidateFrameCompletedInOrder completedFrame
                  captureRejections = candidateFrameRejections completedFrame
                  selected = SelectedCandidate
                    { selectedStructuralCandidate = candidate
                    , selectedCaptures = completedCaptures
                    , selectedExpression = stackCandidateApplication operations
                        (candidateSearchPurpose search) candidate completedCaptures
                    , selectedReturnObservation = SemanticNotRequested
                    , selectedContinuation = completedContinuation
                    }
              stackAdmitCandidate operations
                (candidateContinuationScope completedContinuation) selected
              decidePreparedCandidate env expr maybeOcc search
                (observeCandidateReturn selected) captureRejections frames nextOwner

    observeCandidateReturn selected = selected
      { selectedReturnObservation = stackObserve operations
          (candidateContinuationScope (selectedContinuation selected))
          (ObserveSelectedBranch selected)
      }

    decidePreparedCandidate env expr maybeOcc search selected captureRejections frames nextOwner =
      case stackDecideCandidate operations selected of
        CandidateAccepted
          | not (any (isJust . completedCaptureDeferredTarget) (selectedCaptures selected)) ->
              commitAcceptedCandidate env expr maybeOcc search selected frames nextOwner
        CandidateAccepted ->
          let deferredMissing =
                [ m | cap <- selectedCaptures selected, Just m <- [completedCaptureDeferredTarget cap] ]
              candidate = selectedStructuralCandidate selected
              fallback = CandidateRejectionDetails
                { candidateRejectionDeclarationBranch =
                    structuralCandidateDeclarationBranch candidate
                , candidateRejectionCaptureIndex = 0
                , candidateRejectionSource = structuralCandidateSource candidate
                , candidateRejectionExpected = Nothing
                , candidateRejectionActual = Nothing
                , candidateRejectionInputs = completedCaptureInputValues (selectedCaptures selected)
                , candidateRejectionReason = TypedHoleMismatch
                , candidateRejectionCauses = []
                , candidateRejectionBlockedPublication = Nothing
                }
          in case NonEmpty.nonEmpty deferredMissing of
            Nothing -> commitAcceptedCandidate env expr maybeOcc search selected frames nextOwner
            Just blockers ->
              let held = HeldCandidate search (HoldingPreparedCandidate selected captureRejections) blockers fallback
                  leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
              in returnTree (SuspendedTree leaf) frames nextOwner
        CandidateHeld missingList fallback -> case NonEmpty.nonEmpty missingList of
          Nothing ->
            rejectCandidateAttempt env expr maybeOcc search
              (fallback { candidateRejectionBlockedPublication = blockedPublicationFor selected })
              captureRejections frames nextOwner
          Just blockers ->
            let held = HeldCandidate search (HoldingPreparedCandidate selected captureRejections) blockers fallback
                leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
            in returnTree (SuspendedTree leaf) frames nextOwner
        CandidateRefuted details ->
          rejectCandidateAttempt env expr maybeOcc search
            (details { candidateRejectionBlockedPublication = blockedPublicationFor selected })
            captureRejections frames nextOwner

    commitAcceptedCandidate env expr maybeOcc search selected frames nextOwner = do
      rawPrefix <- stackFinalizeOrdinary operations (selectedExpression selected)
      let candidateEnv = candidateContinuationScope (selectedContinuation selected)
          prefix = rawPrefix { outcomeSelection = ExactSelection selected }
          rejections = candidateSearchRejections search
          continuation = structuralCandidateContinuation (selectedStructuralCandidate selected)
      case candidateSearchPurpose search of
        SelectOperand ->
          finishLeaf candidateEnv expr maybeOcc prefix rejections frames nextOwner
        _ -> case continuation of
          MatchDone ->
            finishLeaf candidateEnv expr maybeOcc prefix rejections frames nextOwner
          MatchApply operands ->
            continueApplication candidateEnv expr maybeOcc rejections prefix operands
              (FrameSingle (CandidateEnvFrame env (selectedContinuation selected)) : frames)
              nextOwner
          MatchSequence before after ->
            commitMatchSequence env candidateEnv expr maybeOcc rejections selected prefix before after
              frames nextOwner

    commitMatchSequence preEnv candidateEnv expr maybeOcc rejections selected prefix before after frames nextOwner =
      case frames of
        FrameContainer cf : outerFrames
          | SequenceContainer {} <- cfKind cf
          , SequenceSlot False <- cfCurrentKind cf ->
              let spliced = FrameContainer cf
                    { cfRightTodo = sequenceTodo after : cfRightTodo cf } : outerFrames
              in case before of
                [] -> finishLeaf candidateEnv expr maybeOcc prefix rejections spliced nextOwner
                _ -> continueApplication candidateEnv expr maybeOcc rejections prefix before
                      (FrameSingle (CandidateEnvFrame preEnv (selectedContinuation selected)) : spliced)
                      nextOwner
        _ ->
          let (slot0Occ, nextOwner') = freshOccurrence nextOwner
              seqFrame = ContainerFrame
                { cfKind = SequenceContainer SeqMapSequence PrefixSelection
                , cfOuterScope = preEnv
                , cfBaseScope = preEnv
                , cfOccurrence = maybeOcc
                , cfRejections = rejections
                , cfLeftRev = []
                , cfCurrentKind = SequenceSlot False
                , cfCurrentScope = preEnv
                , cfRightVisited = []
                , cfRightTodo = [sequenceTodo after]
                , cfPendingWakes = []
                }
              withSeq = FrameContainer seqFrame : frames
          in case before of
            [] -> finishLeaf candidateEnv expr (Just slot0Occ) prefix [] withSeq nextOwner'
            _ -> continueApplication candidateEnv expr (Just slot0Occ) [] prefix before
                  (FrameSingle (CandidateEnvFrame preEnv (selectedContinuation selected)) : withSeq)
                  nextOwner'

    rejectCandidateAttempt env expr maybeOcc search details childRejections frames nextOwner =
      let rejection = stackCandidateRejection operations details childRejections
          advancedSearch = search
            { candidateSearchRemaining = drop 1 (candidateSearchRemaining search)
            , candidateSearchRejections = candidateSearchRejections search <> [rejection]
            }
      in captureCandidate env expr maybeOcc advancedSearch Nothing frames nextOwner

    rejectHeldCandidate env expr maybeOcc held frames nextOwner =
      let fallback = heldCandidateFallback held
          details = fallback
            { candidateRejectionCauses = candidateRejectionCauses fallback <>
                [UnknownIdentifier name | MissingDeclaration name <- NonEmpty.toList (heldCandidateBlockers held)]
            , candidateRejectionBlockedPublication = case heldCandidateStage held of
                HoldingPreparedCandidate selected _ -> blockedPublicationFor selected
                HoldingCaptureTarget _ -> Nothing
            }
      in rejectCandidateAttempt env expr maybeOcc (heldCandidateSearch held)
          details (heldCandidateChildRejections held) frames nextOwner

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

    -- -----------------------------------------------------------------------
    -- Fallback decomposition & ordinary application
    -- -----------------------------------------------------------------------

    continueAfterCandidates allowHoldPhrase env expr maybeOcc rejections frames nextOwner =
      case stackDecomposeFallback operations expr of
        FallbackSequence before after ->
          enterLineSplit env maybeOcc before after frames nextOwner
        FallbackApply function remaining
          | allowHoldPhrase
          , any (isUnresolvedPhraseToken env) (function : remaining)
          , hasUnvisitedFrameSlot frames ->
              let leaf = SuspendedLeaf env expr maybeOcc (LeafHeldPhrase (HeldPhrase rejections))
              in returnTree (SuspendedTree leaf) frames nextOwner
          | otherwise ->
              let frame = ApplyHeadFrame env expr maybeOcc rejections remaining
              in evalExpr env function Nothing [] (FrameSingle frame : frames) nextOwner
        FallbackChildren ->
          enterChildren env expr maybeOcc rejections frames nextOwner

    enterLineSplit env maybeOcc before after frames nextOwner =
      case frames of
        FrameContainer cf : outerFrames
          | SequenceContainer {} <- cfKind cf
          , SequenceSlot False <- cfCurrentKind cf ->
              let spliced = FrameContainer cf
                    { cfRightTodo = sequenceTodo after : cfRightTodo cf } : outerFrames
              in evalExpr env before maybeOcc [] spliced nextOwner
        _ ->
          enterSequence SeqMapSequence env maybeOcc NoSelection [] [before, after] frames nextOwner

    continueApplication env origExpr maybeOcc rejections fnOutcome remaining frames nextOwner =
      case remaining of
        [] -> finishLeaf env origExpr maybeOcc fnOutcome rejections frames nextOwner
        argument : later ->
          let argEnv = extendNamedBindings (namedBindingsFor env fnOutcome) env
              suffix = unresolvedApplicationFrom remaining
          in case stackEnumerateOperandCandidates operations argEnv suffix of
            [] ->
              let frame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome RewritePlainArg later
              in evalExpr argEnv argument Nothing [] (FrameSingle frame : frames) nextOwner
            candidates ->
              let frame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome
                    (TryOperandCandidate argument) later
                  search = CandidateSearch SelectOperand candidates []
              in captureCandidate argEnv suffix Nothing search Nothing (FrameSingle frame : frames) nextOwner

    returnOperandRefuted
        (FrameSingle (ApplyArgFrame env origExpr maybeOcc rejections fnOutcome (TryOperandCandidate plainArg) later) : rest)
        nextOwner =
      let argEnv = extendNamedBindings (namedBindingsFor env fnOutcome) env
          nextFrame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome RewritePlainArg later
      in evalExpr argEnv plainArg Nothing [] (FrameSingle nextFrame : rest) nextOwner
    returnOperandRefuted _ _ = Left (stackExhausted operations)

    isUnresolvedPhraseToken env (IdentifierReference (SimpleIdentifierString name)) =
      not (scopeHasDeclarationName name env)
    isUnresolvedPhraseToken _ UnresolvedSyntaxLiteral {} = True
    isUnresolvedPhraseToken _ _ = False

    hasUnvisitedFrameSlot = any frameHasOtherPublishingSlot
      where
        frameHasOtherPublishingSlot (FrameContainer cf)
          | containerPublishes (cfKind cf) =
              any (slotCanPublish . fst) (cfRightTodo cf)
                || any slotIsSuspendedPublisher (cfLeftRev cf)
                || any slotIsSuspendedPublisher (cfRightVisited cf)
        frameHasOtherPublishingSlot _ = False
        slotIsSuspendedPublisher slot =
          slotCanPublish (slotKind slot) && treeIsSuspended (slotTree slot)

    -- -----------------------------------------------------------------------
    -- Entering AST containers (unified ContainerFrame & ScopedSource)
    -- -----------------------------------------------------------------------

    enterChildren env expr maybeOcc rejections frames nextOwner =
      case expr of
        AtlasMap entries ->
          enterUngroupedSequence SeqAtlasMap env maybeOcc rejections entries frames nextOwner
        MapSequence entries ->
          enterUngroupedSequence SeqMapSequence env maybeOcc rejections entries frames nextOwner
        FunctionBody declarations body ->
          enterFunctionBody env maybeOcc rejections declarations body frames nextOwner
        ScopedExpression sourceExpr bodyExpr ->
          let bodyIdent = scopeChildEvaluationIdentity 1 env
              frame = ScopedSourceFrame env bodyExpr maybeOcc rejections bodyIdent
          in evalExpr env sourceExpr Nothing [] (FrameSingle frame : frames) nextOwner
        _ -> case containerChildrenWithRules env expr of
          [] -> do
            raw <- stackFinalizeOrdinary operations (finalizeOrdinaryShape expr)
            finishLeaf env expr maybeOcc raw rejections frames nextOwner
          children ->
            enterContainer (PlainContainer expr) env maybeOcc rejections
              [(PlainChildSlot rule, child) | (rule, child) <- children]
              frames nextOwner

    enterUngroupedSequence kind env maybeOcc rejections entries frames nextOwner =
      case frames of
        FrameContainer cf : outerFrames
          | SequenceContainer {} <- cfKind cf
          , SequenceSlot False <- cfCurrentKind cf ->
              case entries of
                [] ->
                  -- Empty ungrouped sequence flattens away inside an enclosing sequence.
                  processContainerWakes cf outerFrames nextOwner
                firstEntry : restEntries ->
                  let (firstKind, _) = sequenceTodo firstEntry
                      spliced = FrameContainer cf
                        { cfCurrentKind = firstKind
                        , cfRightTodo = map sequenceTodo restEntries <> cfRightTodo cf
                        } : outerFrames
                  in evalExpr env firstEntry maybeOcc [] spliced nextOwner
        _ -> enterSequence kind env maybeOcc NoSelection rejections entries frames nextOwner

    enterSequence kind env maybeOcc selection rejections entries frames nextOwner =
      case entries of
        [] -> do
          let emptyExpr = case kind of
                SeqAtlasMap -> AtlasMap []
                SeqMapSequence -> MapSequence []
          raw <- stackFinalizeOrdinary operations emptyExpr
          let outcome = raw { outcomeSelection = selection }
          returnTree (ReadyTree outcome rejections) frames nextOwner
        _ ->
          enterContainer (SequenceContainer kind selection) env maybeOcc rejections
            (map sequenceTodo entries) frames nextOwner

    enterFunctionBody outerEnv maybeOcc rejections declarations body frames nextOwner =
      let (identOwner, nextOwner1) = freshOwner nextOwner
          fbIdent = scopeChildEvaluationIdentity identOwner outerEnv
          slots =
            [(FunctionDeclSlot decl, DeclarationExpression decl) | decl <- declarations]
              <> [(FunctionBodySlot, body)]
      in enterContainer (FunctionBodyContainer fbIdent) outerEnv maybeOcc rejections
          slots frames nextOwner1

    enterContainer kind outerEnv maybeOcc rejections ((firstKind, firstExpr) : restTodo) frames nextOwner =
      let base = containerBaseScope kind outerEnv
          firstScope = containerSlotScope kind base [] [] [] firstKind
          (slotOcc, nextOwner') =
            if slotGetsOccurrence firstKind
              then let (occ, n') = freshOccurrence nextOwner in (Just occ, n')
              else (Nothing, nextOwner)
          cf = ContainerFrame
            { cfKind = kind
            , cfOuterScope = outerEnv
            , cfBaseScope = base
            , cfOccurrence = maybeOcc
            , cfRejections = rejections
            , cfLeftRev = []
            , cfCurrentKind = firstKind
            , cfCurrentScope = firstScope
            , cfRightVisited = []
            , cfRightTodo = restTodo
            , cfPendingWakes = []
            }
      in evalExpr firstScope firstExpr slotOcc [] (FrameContainer cf : frames) nextOwner'
    enterContainer _ _ _ _ [] _ _ = Left (stackExhausted operations)

    sequenceTodo expr = (SequenceSlot (isGroupedEntry expr), expr)

    containerChildrenWithRules env expr = case expr of
      DeclarationExpression declaration ->
        let kids = rewriteChildren expr
        in case reverse kids of
          [] -> []
          lastKid : initRev ->
            map (PlainChildScope,) (reverse initRev) <> [(BindDeclParams declaration, lastKid)]
      MapSpecification {}
        | Just declaration <- dependentDeclaration expr
        , firstKid : restKids <- rewriteChildren expr ->
            (BindDeclParams declaration, firstKid) : map (PlainChildScope,) restKids
      MaybeThen left right ->
        [ (PlainChildScope, left)
        , (EnterLocalDeclScope (scopeChildEvaluationIdentity 1 env), right)
        ]
      _ -> map (PlainChildScope,) (rewriteChildren expr)

    applyChildScopeRule PlainChildScope env = env
    applyChildScopeRule (BindDeclParams declaration) env =
      bindDeclarationCaptureParameters declaration env
    applyChildScopeRule (EnterLocalDeclScope ident) env =
      enterDependentDeclarationScope ident env

    containerSlotScope _ base seenRev remTied prefixBindings sKind = case sKind of
      PlainChildSlot rule ->
        applyChildScopeRule rule (extendNamedBindings prefixBindings base)
      _ ->
        extendNamedBindings prefixBindings (frameLayerScopeAt base seenRev remTied)

    isGroupedEntry SyntaxBoundary {} = True
    isGroupedEntry _ = False

    -- -----------------------------------------------------------------------
    -- Leaf finalization
    -- -----------------------------------------------------------------------

    finishLeaf env origExpr maybeOcc outcome rejections frames nextOwner =
      let (occ, nextOwner') = case maybeOcc of
            Just existing -> (existing, nextOwner)
            Nothing -> freshOccurrence nextOwner
          (finalOutcome, finalRejections) =
            finalizeNodeEffects env origExpr occ outcome rejections
      in returnTree (ReadyTree finalOutcome finalRejections) frames nextOwner'

    finalizeNodeEffects env origExpr occ outcome rejections =
      let ownEffects = stackDeclarationEffects operations occ outcome
      in case ownEffects of
        _ : _ ->
          ( outcome
              { outcomeDeclarations = UnadmittedDeclarations
                  (ownEffects <> outcomeDeclarationEffects (outcomeDeclarations outcome))
              }
          , rejections
          )
        [] -> case rejections of
          _ : _ | not (outcomeHasSelection (outcomeSelection outcome)) ->
            let fallbackObs = stackObserve operations env (ObserveExpression (outcomeExpression outcome))
                filteredRejs = case origExpr of
                  UnresolvedApplication (_ : _ : _) -> case fallbackObs of
                    SemanticPublicationBlocked (MissingDeclaration name) ->
                      causedBy (UnknownIdentifier name) rejections
                    SemanticRefuted failure ->
                      causedBy failure rejections
                    _ -> []
                  _ -> rejections
                blocked =
                  [ DeclarationPublicationBlocked pub
                  | rejection <- filteredRejs
                  , Just pub <- [candidateRejectionBlockedPublication
                      (datraErrorReason (candidateRejectionDiagnostic rejection))]
                  , SemanticPublicationBlocked (MissingDeclaration name) <- [fallbackObs]
                  , blockedPublicationCause pub == UnknownIdentifier name
                  ]
                nextDecls = case blocked of
                  [] -> outcomeDeclarations outcome
                  _ -> UnadmittedDeclarations
                    (outcomeDeclarationEffects (outcomeDeclarations outcome) <> blocked)
            in (outcome { outcomeDeclarations = nextDecls }, filteredRejs)
          _ -> (outcome, rejections)
      where
        causedBy failure = filter (matches failure)
        matches failure rejection =
          failure `elem` candidateRejectionCauses
            (datraErrorReason (candidateRejectionDiagnostic rejection))
            || any (matches failure) (candidateRejectionChildren rejection)

    -- -----------------------------------------------------------------------
    -- Returning a ReadyTree or SuspendedTree up the zipper stack
    -- -----------------------------------------------------------------------

    returnTree (ReadyTree outcome rejections) [] nextOwner =
      onRootReady completion outcome rejections nextOwner
    returnTree (SuspendedTree rootSusp) [] nextOwner =
      onRootSuspended completion rootSusp nextOwner
    returnTree tree (frame : restFrames) nextOwner = case frame of
      FrameSingle single -> returnToSingle single tree restFrames nextOwner
      FrameContainer cf -> returnToContainer cf tree restFrames nextOwner

    -- -----------------------------------------------------------------------
    -- Single-child frame returns
    -- -----------------------------------------------------------------------

    returnToSingle single (SuspendedTree susp) restFrames nextOwner =
      returnTree (SuspendedTree (SuspendedWrap single susp)) restFrames nextOwner
    returnToSingle single (ReadyTree childOutcome childRejs) restFrames nextOwner =
      case single of
        ProviderFrame env body maybeOcc _ -> do
          let providerExpr = outcomeExpression childOutcome
          providerScope <- stackOpenScopedSource operations env rootScope childOutcome
          let candidates = stackEnumerateCandidates operations providerScope body
              search = CandidateSearch (RewriteQualifiedPhrase providerExpr) candidates []
          captureCandidate env body maybeOcc search Nothing restFrames nextOwner

        ScopedSourceFrame env body maybeOcc rejections bodyIdent -> do
          opened <- stackOpenScopedSource operations env env childOutcome
          let bodyEnv = enterDependentDeclarationScope bodyIdent opened
              nextFrame = ScopedBodyFrame env (outcomeExpression childOutcome)
                childOutcome maybeOcc rejections bodyIdent
          evalExpr bodyEnv body Nothing [] (FrameSingle nextFrame : restFrames) nextOwner

        ScopedBodyFrame env sourceExpr _ maybeOcc rejections _ -> do
          let expr = ScopedExpression sourceExpr (outcomeExpression childOutcome)
          raw <- stackFinalizeOrdinary operations expr
          finishLeaf env expr maybeOcc raw rejections restFrames nextOwner

        CaptureFrame env origExpr maybeOcc search frame ->
          let consumed = frame
                { candidateFrameActiveCapture =
                    Just (PendingCaptureOutcome childOutcome childRejs PendingTargetUnobserved)
                }
          in captureCandidate env origExpr maybeOcc search (Just consumed) restFrames nextOwner

        CandidateEnvFrame _ _ ->
          -- The inner application already finalized its outcome; pass straight through.
          returnTree (ReadyTree childOutcome childRejs) restFrames nextOwner

        ApplyHeadFrame env origExpr maybeOcc rejections remaining ->
          continueApplication env origExpr maybeOcc rejections
            (childOutcome { outcomeSelection = NoSelection }) remaining restFrames nextOwner

        ApplyArgFrame env origExpr maybeOcc rejections fnOutcome mode later -> do
          appliedRaw <- stackFinalizeOrdinary operations
            (FunctionApplication (outcomeExpression fnOutcome) (outcomeExpression childOutcome))
          let applied = appliedRaw
                { outcomeSelection = downgradeOutcomeSelection (outcomeSelection fnOutcome) }
          case mode of
            TryOperandCandidate _ -> case outcomeSelection childOutcome of
              ExactSelection selected ->
                case structuralCandidateContinuation (selectedStructuralCandidate selected) of
                  MatchDone ->
                    continueApplication env origExpr maybeOcc rejections applied [] restFrames nextOwner
                  MatchApply operands ->
                    continueApplication env origExpr maybeOcc rejections applied operands restFrames nextOwner
                  MatchSequence {} ->
                    Left (stackExhausted operations)
              _ -> Left (stackExhausted operations)
            RewritePlainArg ->
              continueApplication env origExpr maybeOcc rejections applied later restFrames nextOwner

    -- -----------------------------------------------------------------------
    -- Unified ContainerFrame returns, waking, advancing, and finalization
    -- -----------------------------------------------------------------------

    returnToContainer cf tree restFrames nextOwner =
      let bindings = case tree of
            ReadyTree outcome _ -> namedBindingsFor (cfCurrentScope cf) outcome
            SuspendedTree _ -> []
          slot = ContainerSlot (cfCurrentKind cf) tree bindings
          newWakes = case tree of
            ReadyTree outcome _ | slotCanPublish (cfCurrentKind cf) ->
              [ LocalFrameWake (publicationOccurrence pub)
                  (dependentDeclarationIsLet (publicationDeclaration pub))
                  False
              | DeclarationPublished pub <- outcomeDeclarationEffects (outcomeDeclarations outcome)
              ]
            _ -> []
          updated = cf
            { cfLeftRev = slot : cfLeftRev cf
            , cfPendingWakes = cfPendingWakes cf <> newWakes
            }
      in processContainerWakes updated restFrames nextOwner

    processContainerWakes cf restFrames nextOwner =
      case cfPendingWakes cf of
        [] ->
          let allLeftRev = reverse (cfRightVisited cf) <> cfLeftRev cf
              normalized = cf { cfLeftRev = allLeftRev, cfRightVisited = [] }
          in advanceContainer normalized restFrames nextOwner
        wake : remainingWakes -> do
          let allSlots = reverse (cfLeftRev cf) <> cfRightVisited cf
              tied = if containerPublishes (cfKind cf)
                then tieFrameDeclarations (cfBaseScope cf) (collectSlotPublications allSlots)
                else []
          result <- case wake of
            LocalFrameWake occ isLet rightOnly ->
              case find ((== occ) . publicationOccurrence . fst) tied of
                Nothing -> pure Nothing
                Just (_, wakeScoped) ->
                  if rightOnly
                    then
                      let (seenRev, remTied) = advanceTiedBySlots (reverse (cfLeftRev cf)) tied
                          passedInit = isLet || any (slotHasPublication occ) (cfLeftRev cf)
                          prefixBindings = concatMap slotBindings (reverse (cfLeftRev cf))
                      in wakeInContainerSlice cf wakeScoped (Just occ) passedInit
                           (cfLeftRev cf) (cfRightVisited cf) seenRev remTied prefixBindings
                           (LocalFrameWake occ isLet True : remainingWakes)
                    else
                      wakeInContainerSlice cf wakeScoped (Just occ) isLet
                        [] allSlots [] tied []
                        (LocalFrameWake occ isLet True : remainingWakes)
            InheritedOuterWake wakeScoped ->
              let (seenRev, remTied) = advanceTiedBySlots (reverse (cfLeftRev cf)) tied
                  prefixBindings = concatMap slotBindings (reverse (cfLeftRev cf))
              in wakeInContainerSlice cf wakeScoped Nothing True
                   (cfLeftRev cf) (cfRightVisited cf) seenRev remTied prefixBindings
                   (InheritedOuterWake wakeScoped : remainingWakes)
          case result of
            Just action -> action restFrames nextOwner
            Nothing ->
              processContainerWakes cf { cfPendingWakes = remainingWakes } restFrames nextOwner

    wakeInContainerSlice cf wakeScoped maybePubOcc passedInit leftRevInit rightSlots seenRevInit remTiedInit bindingsInit nextWakes =
      go leftRevInit rightSlots seenRevInit remTiedInit passedInit bindingsInit
      where
        singleDeclScope = installFrameLayer rootScope [wakeScoped]
        go _ [] _ _ _ _ = pure Nothing
        go leftRev (slot : restRight) seenRev remTied passed prefixBindings =
          case slotTree slot of
            ReadyTree outcome _ ->
              let pubs = slotReadyPublications slot outcome
                  (seenRev', remTied') = consumeTied pubs seenRev remTied
                  passed' = passed || maybe False (\occ -> any ((== occ) . publicationOccurrence) pubs) maybePubOcc
              in go (slot : leftRev) restRight seenRev' remTied' passed'
                   (prefixBindings <> slotBindings slot)
            SuspendedTree susp
              | passed
              , subtreeMatchesWake wakeScoped singleDeclScope susp -> do
                  let slotScope = containerSlotScope (cfKind cf) (cfBaseScope cf)
                        seenRev remTied prefixBindings (slotKind slot)
                  woken <- tryWakeSubtree wakeScoped singleDeclScope slotScope susp
                  case woken of
                    Just (resumeAction, innerFrames) ->
                      let resumedCF = cf
                            { cfLeftRev = leftRev
                            , cfCurrentKind = slotKind slot
                            , cfCurrentScope = slotScope
                            , cfRightVisited = restRight
                            , cfPendingWakes = nextWakes
                            }
                      in pure (Just (\outerFrames nextOwner ->
                            resumeAction (innerFrames <> (FrameContainer resumedCF : outerFrames)) nextOwner))
                    Nothing ->
                      go (slot : leftRev) restRight seenRev remTied passed prefixBindings
              | otherwise ->
                  go (slot : leftRev) restRight seenRev remTied passed prefixBindings

    advanceContainer cf restFrames nextOwner =
      let allSlots = reverse (cfLeftRev cf)
          tied = if containerPublishes (cfKind cf)
            then tieFrameDeclarations (cfBaseScope cf) (collectSlotPublications allSlots)
            else []
          prefixBindings = concatMap slotBindings allSlots
      in case cfRightTodo cf of
        (nextKind, nextExpr) : laterTodo ->
          let nextScope = containerSlotScope (cfKind cf) (cfBaseScope cf)
                (reverse tied) [] prefixBindings nextKind
              (slotOcc, nextOwner') =
                if slotGetsOccurrence nextKind
                  then let (occ, n') = freshOccurrence nextOwner in (Just occ, n')
                  else (Nothing, nextOwner)
              nextCF = cf
                { cfCurrentKind = nextKind
                , cfCurrentScope = nextScope
                , cfRightTodo = laterTodo
                }
          in evalExpr nextScope nextExpr slotOcc [] (FrameContainer nextCF : restFrames) nextOwner'
        [] -> case restFrames of
          [] | Just result <- onRootContainerFinished completion allSlots nextOwner -> result
          _ ->
            if any (treeIsSuspended . slotTree) allSlots
              then
                let susp = SuspendedContainer
                      (cfKind cf)
                      (cfOuterScope cf)
                      (cfOccurrence cf)
                      (cfRejections cf)
                      allSlots
                in returnTree (SuspendedTree susp) restFrames nextOwner
              else finalizeContainer cf allSlots restFrames nextOwner

    finalizeContainer cf allSlots restFrames nextOwner = case cfKind cf of
      PlainContainer origExpr -> do
        let childExprs = [outcomeExpression outcome | ContainerSlot _ (ReadyTree outcome _) _ <- allSlots]
            rebuilt = rebuildRewriteChildren origExpr childExprs
            finalExpr = finalizeOrdinaryShape rebuilt
        raw <- stackFinalizeOrdinary operations finalExpr
        finishLeaf (cfOuterScope cf) origExpr (cfOccurrence cf) raw (cfRejections cf)
          restFrames nextOwner
      kind -> do
        readyTree <- finalizePublishingContainer kind (cfBaseScope cf) (cfRejections cf) allSlots
        returnTree readyTree restFrames nextOwner

    finalizePublishingContainer kind baseScope rejections allSlots = case kind of
      SequenceContainer seqKind selection -> do
        let allEffects = collectSlotEffects allSlots
        admitBlockEffects baseScope allEffects
        let members = concatMap finalizedSequenceExpressions allSlots
            finalExpr = case seqKind of
              SeqAtlasMap -> sequenceFrom AtlasMap members
              SeqMapSequence -> sequenceFrom MapSequence members
        raw <- stackFinalizeOrdinary operations finalExpr
        let decls = if null allEffects
              then NoDeclarations
              else AdmittedDeclarations allEffects
            outcome = raw
              { outcomeDeclarations = decls
              , outcomeSelection = selection
              }
        Right (ReadyTree outcome rejections)

      FunctionBodyContainer _ -> do
        let allEffects = collectSlotEffects allSlots
        admitBlockEffects baseScope allEffects
        let finalDecls =
              [ case outcomeExpression outcome of
                  DeclarationExpression rewritten -> rewritten
                  _ -> origDecl
              | ContainerSlot (FunctionDeclSlot origDecl) (ReadyTree outcome _) _ <- allSlots
              ]
        bodyExpr <- case [outcomeExpression outcome | ContainerSlot FunctionBodySlot (ReadyTree outcome _) _ <- allSlots] of
          [expr] -> Right expr
          _ -> Left (stackExhausted operations)
        raw <- stackFinalizeOrdinary operations (FunctionBody finalDecls bodyExpr)
        Right (ReadyTree raw rejections)

      PlainContainer {} -> Left (stackExhausted operations)

    admitBlockEffects baseScope allEffects =
      let allPubs = [pub | DeclarationPublished pub <- allEffects]
          tied = tieFrameDeclarations baseScope allPubs
          finalScope = installFrameLayer baseScope (map snd tied)
      in stackAdmitDeclarations operations finalScope allEffects

    finalizedSequenceExpressions (ContainerSlot (SequenceSlot grouped) (ReadyTree outcome _) _)
      | grouped = [outcomeExpression outcome]
      | otherwise = case outcomeExpression outcome of
          AtlasMap inner -> inner
          MapSequence inner -> inner
          other -> [other]
    finalizedSequenceExpressions _ = []

    -- -----------------------------------------------------------------------
    -- Uniform declaration demands, wake matching, rebasing, and unzipping
    -- -----------------------------------------------------------------------

    declarationSatisfiesDemand wakeScoped singleDeclScope demand = case demand of
      DemandIdentifierName name -> declarationAcceptsName name wakeScoped
      DemandPhraseSyntax expr ->
        not (null (stackEnumerateCandidates operations singleDeclScope expr))

    leafDemands expr kind = case kind of
      LeafHeldPhrase _ -> [DemandPhraseSyntax expr]
      LeafHeldCandidate held ->
        DemandPhraseSyntax expr
          : [DemandIdentifierName name | MissingDeclaration name <- NonEmpty.toList (heldCandidateBlockers held)]

    frameDemands (CaptureFrame _ origExpr _ search _)
      | RewritePhrase <- candidateSearchPurpose search = [DemandPhraseSyntax origExpr]
    frameDemands _ = []

    subtreeDemands susp = case susp of
      SuspendedLeaf _ expr _ kind -> leafDemands expr kind
      SuspendedWrap frame child -> frameDemands frame <> subtreeDemands child
      SuspendedContainer _ _ _ _ slots ->
        concat [subtreeDemands child | ContainerSlot _ (SuspendedTree child) _ <- slots]

    subtreeMatchesWake wakeScoped singleDeclScope =
      any (declarationSatisfiesDemand wakeScoped singleDeclScope) . subtreeDemands

    frameMatchesWake wakeScoped singleDeclScope frame =
      any (declarationSatisfiesDemand wakeScoped singleDeclScope) (frameDemands frame)

    -- | One top-down suspended-subtree zipper shared by waking and settling.
    -- Rebases scopes identically along the path from root to matched leaf.
    unzipSuspendedSubtree policy = go False
      where
        go inSpec newOuter susp = case susp of
          SuspendedLeaf _ expr maybeOcc kind ->
            pure (fmap (, []) (policyMatchLeaf policy inSpec newOuter expr maybeOcc kind))

          SuspendedWrap frame child
            | Just override <- policyOverrideFrame policy newOuter frame ->
                pure (Just (override, []))
            | otherwise -> do
                (rebasedFrame, childScope) <- rebaseSingleFrame newOuter frame
                let childSpec = inSpec || frameTrapsContinuation frame
                res <- go childSpec childScope child
                pure (fmap (\(act, innerFrames) -> (act, innerFrames <> [FrameSingle rebasedFrame])) res)

          SuspendedContainer kind _ maybeOcc rejections slots -> do
            let newBase = containerBaseScope kind newOuter
                tied = if containerPublishes kind
                  then tieFrameDeclarations newBase (collectSlotPublications slots)
                  else []
                walk _ [] _ _ _ = pure Nothing
                walk leftRev (slot : restRight) seenRev remTied prefixBindings =
                  case slotTree slot of
                    ReadyTree outcome _ ->
                      let (seenRev', remTied') = consumeTied (slotReadyPublications slot outcome) seenRev remTied
                      in walk (slot : leftRev) restRight seenRev' remTied'
                           (prefixBindings <> slotBindings slot)
                    SuspendedTree childSusp
                      | policyFilterChild policy childSusp -> do
                          let slotScope = containerSlotScope kind newBase seenRev remTied prefixBindings (slotKind slot)
                          res <- go inSpec slotScope childSusp
                          case res of
                            Just (act, innerFrames) ->
                              let resumedCF = ContainerFrame
                                    { cfKind = kind
                                    , cfOuterScope = newOuter
                                    , cfBaseScope = newBase
                                    , cfOccurrence = maybeOcc
                                    , cfRejections = rejections
                                    , cfLeftRev = leftRev
                                    , cfCurrentKind = slotKind slot
                                    , cfCurrentScope = slotScope
                                    , cfRightVisited = restRight
                                    , cfRightTodo = []
                                    , cfPendingWakes = if null restRight then [] else policyContainerPendingWakes policy
                                    }
                              in pure (Just (act, innerFrames <> [FrameContainer resumedCF]))
                            Nothing ->
                              walk (slot : leftRev) restRight seenRev remTied prefixBindings
                      | otherwise ->
                          walk (slot : leftRev) restRight seenRev remTied prefixBindings
            walk [] slots [] tied []

    tryWakeSubtree wakeScoped singleDeclScope =
      unzipSuspendedSubtree SubtreeUnzipPolicy
        { policyFilterChild = subtreeMatchesWake wakeScoped singleDeclScope
        , policyOverrideFrame = \newScope frame -> case frame of
            CaptureFrame _ origExpr maybeOcc _ _
              | frameMatchesWake wakeScoped singleDeclScope frame ->
                  Just (\frames nextOwner -> evalExpr newScope origExpr maybeOcc [] frames nextOwner)
            _ -> Nothing
        , policyMatchLeaf = \_ newScope expr maybeOcc kind ->
            if declarationSatisfiesDemand wakeScoped singleDeclScope (DemandPhraseSyntax expr)
              then Just (\frames nextOwner -> evalExpr newScope expr maybeOcc [] frames nextOwner)
              else case kind of
                LeafHeldPhrase _ -> Nothing
                LeafHeldCandidate held -> tryWakeHeldCandidate wakeScoped newScope expr maybeOcc held
        , policyContainerPendingWakes = [InheritedOuterWake wakeScoped]
        }

    tryWakeHeldCandidate wakeScoped newEnv expr maybeOcc held
      | not (any (\(MissingDeclaration name) -> declarationAcceptsName name wakeScoped) (heldCandidateBlockers held)) =
          Nothing
      | otherwise = case heldCandidateStage held of
          HoldingCaptureTarget frame
            | candidate : _ <- candidateSearchRemaining search
            , MatchedCapture kind _ _ : _ <- candidateFrameRemaining frame
            , Just pending <- candidateFrameActiveCapture frame ->
                let prevMissing = NonEmpty.head (heldCandidateBlockers held)
                    rebasedCont = rebaseCandidateContinuation newEnv (candidateFrameContinuation frame)
                    captureOrdinal = length (candidateFrameCompletedRev frame)
                    obs = stackExpectedHole operations (candidateContinuationScope rebasedCont)
                      candidate captureOrdinal kind
                in if observationAdvanced prevMissing obs
                  then
                    let updatedFrame = frame
                          { candidateFrameContinuation = rebasedCont
                          , candidateFrameActiveCapture = Just pending { pendingCaptureTarget = PendingTargetObserved obs }
                          }
                    in Just (\frames nextOwner ->
                          captureCandidate newEnv expr maybeOcc search (Just updatedFrame) frames nextOwner)
                  else Nothing
            | otherwise -> Nothing

          HoldingPreparedCandidate selected captureRejections ->
            let rebasedCont = rebaseCandidateContinuation newEnv (selectedContinuation selected)
                rebasedEnv = candidateContinuationScope rebasedCont
                (capturesAdvanced, updatedCaptures) =
                  foldr (refreshCapture rebasedEnv) (False, []) (selectedCaptures selected)
                withCaptures = selected
                  { selectedContinuation = rebasedCont
                  , selectedCaptures = updatedCaptures
                  }
                (returnAdvanced, updatedSelected) = case selectedReturnObservation selected of
                  SemanticPublicationBlocked prevMissing ->
                    let obs = stackObserve operations rebasedEnv (ObserveSelectedBranch withCaptures)
                    in (observationAdvanced prevMissing obs, withCaptures { selectedReturnObservation = obs })
                  _ | capturesAdvanced ->
                    let obs = stackObserve operations rebasedEnv (ObserveSelectedBranch withCaptures)
                    in (True, withCaptures { selectedReturnObservation = obs })
                  _ -> (False, withCaptures)
            in if capturesAdvanced || returnAdvanced
              then Just (\frames nextOwner ->
                    decidePreparedCandidate newEnv expr maybeOcc search updatedSelected
                      captureRejections frames nextOwner)
              else Nothing
      where
        search = heldCandidateSearch held

        refreshCapture rebasedEnv capture (accAdvanced, accCaptures)
          | not (completedCaptureIsStructural capture)
          , SemanticPublicationBlocked prevMissing <- completedCaptureActual capture =
              let obs = stackObserve operations rebasedEnv
                    (ObserveExpression (outcomeExpression (completedCaptureOutcome capture)))
                  advanced = observationAdvanced prevMissing obs
                  updated = capture { completedCaptureActual = obs }
              in (accAdvanced || advanced, updated : accCaptures)
          | otherwise = (accAdvanced, capture : accCaptures)

        observationAdvanced prevMissing obs = case obs of
          SemanticPublicationBlocked nextMissing -> nextMissing /= prevMissing
          _ -> True

    rebaseSingleFrame newParentEnv frame = case frame of
      ProviderFrame _ body occ rejs ->
        pure (ProviderFrame newParentEnv body occ rejs, newParentEnv)
      ScopedSourceFrame _ body occ rejs ident ->
        pure (ScopedSourceFrame newParentEnv body occ rejs ident, newParentEnv)
      ScopedBodyFrame _ srcExpr srcOutcome occ rejs ident -> do
        opened <- stackOpenScopedSource operations newParentEnv newParentEnv srcOutcome
        let bodyScope = enterDependentDeclarationScope ident opened
        pure (ScopedBodyFrame newParentEnv srcExpr srcOutcome occ rejs ident, bodyScope)
      CaptureFrame _ expr occ search cframe ->
        let rebasedCont = rebaseCandidateContinuation newParentEnv (candidateFrameContinuation cframe)
            updatedFrame = cframe { candidateFrameContinuation = rebasedCont }
        in pure (CaptureFrame newParentEnv expr occ search updatedFrame, candidateContinuationScope rebasedCont)
      CandidateEnvFrame _ cont ->
        let rebasedCont = rebaseCandidateContinuation newParentEnv cont
        in pure (CandidateEnvFrame newParentEnv rebasedCont, candidateContinuationScope rebasedCont)
      ApplyHeadFrame _ expr occ rejs remaining ->
        pure (ApplyHeadFrame newParentEnv expr occ rejs remaining, newParentEnv)
      ApplyArgFrame _ expr occ rejs fnOutcome mode later ->
        let argEnv = extendNamedBindings (namedBindingsFor newParentEnv fnOutcome) newParentEnv
        in pure (ApplyArgFrame newParentEnv expr occ rejs fnOutcome mode later, argEnv)

-- ---------------------------------------------------------------------------
-- Pure publication-zipper & scope helpers (shared by runRewriteStack & buildMachine)
-- ---------------------------------------------------------------------------

rootScopeOf :: SuspendedNode -> Scope
rootScopeOf (SuspendedLeaf s _ _ _) = s
rootScopeOf (SuspendedWrap f _) = singleFrameScope f
rootScopeOf (SuspendedContainer _ s _ _ _) = s

singleFrameScope :: SingleChildFrame -> Scope
singleFrameScope (ProviderFrame s _ _ _) = s
singleFrameScope (ScopedSourceFrame s _ _ _ _) = s
singleFrameScope (ScopedBodyFrame s _ _ _ _ _) = s
singleFrameScope (CaptureFrame s _ _ _ _) = s
singleFrameScope (CandidateEnvFrame s _) = s
singleFrameScope (ApplyHeadFrame s _ _ _ _) = s
singleFrameScope (ApplyArgFrame s _ _ _ _ _ _) = s

frameTrapsContinuation :: SingleChildFrame -> Bool
frameTrapsContinuation (CaptureFrame _ _ _ search _) =
  case candidateSearchRemaining search of
    candidate : _ -> structuralCandidateContinuation candidate /= MatchDone
    [] -> False
frameTrapsContinuation _ = False

readyPublications :: RewriteOutcome -> [DeclarationPublication]
readyPublications outcome =
  [pub | DeclarationPublished pub <- outcomeDeclarationEffects (outcomeDeclarations outcome)]

slotReadyPublications :: ContainerSlot -> RewriteOutcome -> [DeclarationPublication]
slotReadyPublications slot outcome
  | slotCanPublish (slotKind slot) = readyPublications outcome
  | otherwise = []

collectSlotEffects :: [ContainerSlot] -> [RewriteDeclarationEffect]
collectSlotEffects slots =
  concat
    [ outcomeDeclarationEffects (outcomeDeclarations outcome)
    | slot <- slots
    , slotCanPublish (slotKind slot)
    , ReadyTree outcome _ <- [slotTree slot]
    ]

collectSlotPublications :: [ContainerSlot] -> [DeclarationPublication]
collectSlotPublications slots =
  concat
    [ slotReadyPublications slot outcome
    | slot <- slots
    , ReadyTree outcome _ <- [slotTree slot]
    ]

slotHasPublication :: DeclarationOccurrence -> ContainerSlot -> Bool
slotHasPublication occ slot = case slotTree slot of
  ReadyTree outcome _ ->
    any ((== occ) . publicationOccurrence) (slotReadyPublications slot outcome)
  SuspendedTree _ -> False

consumeTied
  :: [DeclarationPublication]
  -> [(DeclarationPublication, ScopedDependentDeclaration)]
  -> [(DeclarationPublication, ScopedDependentDeclaration)]
  -> ([(DeclarationPublication, ScopedDependentDeclaration)], [(DeclarationPublication, ScopedDependentDeclaration)])
consumeTied pubs seenRev remTied =
  foldl' step (seenRev, remTied) pubs
  where
    step (s, x : xs) _ = (x : s, xs)
    step pair _ = pair

advanceTiedBySlots
  :: [ContainerSlot]
  -> [(DeclarationPublication, ScopedDependentDeclaration)]
  -> ([(DeclarationPublication, ScopedDependentDeclaration)], [(DeclarationPublication, ScopedDependentDeclaration)])
advanceTiedBySlots slots tied =
  foldl' step ([], tied) slots
  where
    step (seenRev, remTied) slot = case slotTree slot of
      ReadyTree outcome _ ->
        consumeTied (slotReadyPublications slot outcome) seenRev remTied
      SuspendedTree _ -> (seenRev, remTied)

-- ---------------------------------------------------------------------------
-- Pure structural container reconstruction (zero Ints)
-- ---------------------------------------------------------------------------

rebuildRewriteChildren :: Expression -> [Expression] -> Expression
rebuildRewriteChildren parent children =
  evalState (traverseRewriteChildren nextChild parent) children
  where
    nextChild fallback = state $ \remaining -> case remaining of
      child : rest -> (preserveSequenceGrouping fallback child, rest)
      [] -> (fallback, [])
    preserveSequenceGrouping SyntaxBoundary {} child = case parent of
      AtlasMap {} -> SyntaxBoundary child
      MapSequence {} -> SyntaxBoundary child
      ArgumentativeMap {} -> SyntaxBoundary child
      _ -> child
    preserveSequenceGrouping _ child = child

finalizeOrdinaryShape :: Expression -> Expression
finalizeOrdinaryShape expressionValue = case expressionValue of
  SyntaxBoundary child -> child
  AtlasMap members -> sequenceFrom AtlasMap (concatMap sequenceMembers members)
  MapSequence members -> sequenceFrom MapSequence (concatMap sequenceMembers members)
  ArgumentativeMap members -> ArgumentativeMap (concatMap sequenceMembers members)
  MapExpansion left right -> expansionFrom left right
  _ -> expressionValue
  where
    sequenceMembers (SyntaxBoundary child) = [child]
    sequenceMembers (AtlasMap inner) = inner
    sequenceMembers (MapSequence inner) = inner
    sequenceMembers member = [member]
