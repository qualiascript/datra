module SyntaxRewriting.Stack.Suspend
  ( SubtreeUnzipPolicy (..)
  , rootScopeOf
  , declarationSatisfiesDemand
  , subtreeDemands
  , subtreeMatchesWake
  , suspendedSlotDeclaration
  , rebaseSingleFrame
  , rebaseParentFrame
  , unzipSuspendedSubtree
  , tryWakeSubtree
  ) where

import Control.Monad (guard)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.Foldable (asum)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (listToMaybe)
import DatraLanguage.AST (DependentDeclaration, Expression)
import DatraLanguage.Application (MatchContinuation (..))
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (declarationAcceptsName)
import Evaluation.Scope.Frame (enterDependentDeclarationScope)
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , CandidateState (..)
  , SelectedRefreshMode (RefreshForWake)
  , TargetResolution (TargetObserved)
  , candidatesFor
  , enumerateDeclarationStructuralCandidates
  , rebaseCandidateState
  , refreshSelectedCandidate
  )
import SyntaxRewriting.Observe
  ( expectedHole
  , namedBindingsFor
  , openFinalizedScopedSource
  )
import SyntaxRewriting.Stack.Container
  ( containerSlotCursors
  , rebaseContainerFrame
  , resumeContainerFrame
  )
import SyntaxRewriting.Stack.Monad
  ( StackM
  , askEvaluator
  , liftEither
  )
import SyntaxRewriting.Stack.Types
  ( BlockedCaptureTarget (..)
  , ContainerKind (PlainContainer)
  , ContainerSlot (..)
  , DeclarationDemand (..)
  , FrameWake (..)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , ParentFrame (..)
  , RewriteTree (..)
  , SingleChildFrame (..)
  , SlotCursor (..)
  , StackResume (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  )
import SyntaxRewriting.Types
  ( CandidateRejection
  , CandidateSearch (..)
  , CandidateSearchPurpose (..)
  , CompletedCandidateCapture (..)
  , MissingDeclaration (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , StructuralCandidate (..)
  , candidateContinuationScope
  , extendNamedBindings
  , observationAdvanced
  , rebaseCandidateContinuation
  )

data SubtreeUnzipPolicy a = SubtreeUnzipPolicy
  { policyFilterChild :: SuspendedNode -> Bool
  , policyOverrideFrame :: Scope -> SingleChildFrame -> Maybe a
  , policyMatchLeaf
      :: Bool
      -> Scope
      -> Expression
      -> Maybe DeclarationOccurrence
      -> SuspendedLeafKind
      -> StackM (Maybe a)
  , policyMatchContainer
      :: ContainerKind
      -> Scope
      -> Maybe DeclarationOccurrence
      -> [CandidateRejection]
      -> [ContainerSlot]
      -> StackM (Maybe a)
  , policyContainerPendingWakes :: [FrameWake]
  }

rootScopeOf :: SuspendedNode -> Scope
rootScopeOf (SuspendedLeaf s _ _ _) = s
rootScopeOf (SuspendedWrap f _) = singleFrameScope f
rootScopeOf (SuspendedContainer _ s _ _ _) = s

singleFrameScope :: SingleChildFrame -> Scope
singleFrameScope (ProviderFrame s _ _) = s
singleFrameScope (ScopedSourceFrame s _ _ _ _) = s
singleFrameScope (ScopedBodyFrame s _ _ _ _) = s
singleFrameScope (CaptureFrame s _ _ _ _ _) = s
singleFrameScope (CandidateEnvFrame s _) = s
singleFrameScope (ApplyHeadFrame s _ _ _ _) = s
singleFrameScope (ApplyArgFrame s _ _ _ _ _ _) = s

frameTrapsContinuation :: SingleChildFrame -> Bool
frameTrapsContinuation (CaptureFrame _ _ _ search _ _) =
  case candidateSearchRemaining search of
    candidate : _ -> structuralCandidateContinuation candidate /= MatchDone
    [] -> False
frameTrapsContinuation _ = False

leafAcceptsPhraseRestart :: SuspendedLeafKind -> Bool
leafAcceptsPhraseRestart (LeafHeldPhrase _) = True
leafAcceptsPhraseRestart (LeafHeldCandidate held) =
  case candidateSearchPurpose (heldCandidateSearch held) of
    RewritePhrase -> True
    SelectOperand -> False
    RewriteQualifiedPhrase _ -> False

declarationSatisfiesDemand
  :: ScopedDependentDeclaration
  -> Scope
  -> DeclarationDemand
  -> Bool
declarationSatisfiesDemand wakeScoped singleDeclScope demand = case demand of
  DemandIdentifierName name -> declarationAcceptsName name wakeScoped
  DemandPhraseSyntax expr ->
    not (null (candidatesFor enumerateDeclarationStructuralCandidates singleDeclScope expr))

leafDemands :: Expression -> SuspendedLeafKind -> [DeclarationDemand]
leafDemands expr kind =
  [DemandPhraseSyntax expr | leafAcceptsPhraseRestart kind]
    <> case kind of
      LeafHeldPhrase _ -> []
      LeafHeldCandidate held ->
        [DemandIdentifierName name | MissingDeclaration name <- NonEmpty.toList (heldCandidateBlockers held)]

frameDemands :: SingleChildFrame -> [DeclarationDemand]
frameDemands (CaptureFrame _ origExpr _ search _ _)
  | RewritePhrase <- candidateSearchPurpose search = [DemandPhraseSyntax origExpr]
frameDemands _ = []

subtreeDemands :: SuspendedNode -> [DeclarationDemand]
subtreeDemands susp = case susp of
  SuspendedLeaf _ expr _ kind -> leafDemands expr kind
  SuspendedWrap frame child -> frameDemands frame <> subtreeDemands child
  SuspendedContainer _ _ _ _ slots ->
    concat [subtreeDemands child | ContainerSlot _ (SuspendedTree child) _ _ <- slots]

subtreeMatchesWake
  :: ScopedDependentDeclaration
  -> Scope
  -> SuspendedNode
  -> Bool
subtreeMatchesWake wakeScoped singleDeclScope =
  any (declarationSatisfiesDemand wakeScoped singleDeclScope) . subtreeDemands

frameMatchesWake
  :: ScopedDependentDeclaration
  -> Scope
  -> SingleChildFrame
  -> Bool
frameMatchesWake wakeScoped singleDeclScope =
  any (declarationSatisfiesDemand wakeScoped singleDeclScope) . frameDemands

suspendedSlotDeclaration :: SuspendedNode -> Maybe (DependentDeclaration Expression Expression)
suspendedSlotDeclaration susp = case susp of
  SuspendedContainer (PlainContainer origExpr) _ _ _ _ -> dependentDeclaration origExpr
  SuspendedWrap (CaptureFrame {}) child -> suspendedSlotDeclaration child
  SuspendedLeaf _ _ _ (LeafHeldCandidate held) ->
    let outcomes = case heldCandidateStage held of
          HoldingCaptureTarget blocked ->
            bctOutcome blocked
              : map completedCaptureOutcome (reverse (csCompletedRev (bctState blocked)))
          HoldingPreparedCandidate selected _ ->
            map completedCaptureOutcome (selectedCaptures selected)
    in listToMaybe [decl | out <- outcomes, Just decl <- [dependentDeclaration (outcomeExpression out)]]
  _ -> Nothing

rebaseSingleFrame :: Scope -> SingleChildFrame -> StackM (SingleChildFrame, Scope)
rebaseSingleFrame newParentEnv frame = case frame of
  ProviderFrame _ body occ ->
    pure (ProviderFrame newParentEnv body occ, newParentEnv)
  ScopedSourceFrame _ body occ rejs ident ->
    pure (ScopedSourceFrame newParentEnv body occ rejs ident, newParentEnv)
  ScopedBodyFrame _ srcOutcome occ rejs ident -> do
    eval <- askEvaluator
    opened <- liftEither (openFinalizedScopedSource eval newParentEnv newParentEnv srcOutcome)
    let bodyScope = enterDependentDeclarationScope ident opened
    pure (ScopedBodyFrame newParentEnv srcOutcome occ rejs ident, bodyScope)
  CaptureFrame _ expr occ search k cstate ->
    let rebasedState = rebaseCandidateState newParentEnv cstate
    in pure
         ( CaptureFrame newParentEnv expr occ search k rebasedState
         , candidateContinuationScope (csContinuation rebasedState)
         )
  CandidateEnvFrame _ cont ->
    let rebasedCont = rebaseCandidateContinuation newParentEnv cont
    in pure (CandidateEnvFrame newParentEnv rebasedCont, candidateContinuationScope rebasedCont)
  ApplyHeadFrame _ expr occ rejs remaining ->
    pure (ApplyHeadFrame newParentEnv expr occ rejs remaining, newParentEnv)
  ApplyArgFrame _ expr occ rejs fnOutcome argMode later -> do
    eval <- askEvaluator
    let bindings = namedBindingsFor eval newParentEnv fnOutcome
        argEnv = extendNamedBindings bindings newParentEnv
    pure (ApplyArgFrame newParentEnv expr occ rejs fnOutcome argMode later, argEnv)

rebaseParentFrame :: Scope -> ParentFrame -> StackM (ParentFrame, Scope)
rebaseParentFrame newParentEnv (FrameSingle frame) = do
  (rebased, childScope) <- rebaseSingleFrame newParentEnv frame
  pure (FrameSingle rebased, childScope)
rebaseParentFrame newParentEnv (FrameContainer cf) =
  let (rebasedCF, slotScope) = rebaseContainerFrame newParentEnv cf
  in pure (FrameContainer rebasedCF, slotScope)

-- | One top-down suspended-subtree zipper shared by waking and settling.
-- Rebases scopes identically along the path from root to matched leaf or
-- innermost matched container.
unzipSuspendedSubtree
  :: SubtreeUnzipPolicy a
  -> Scope
  -> SuspendedNode
  -> StackM (Maybe (a, [ParentFrame]))
unzipSuspendedSubtree policy rootEnv rootSusp = runMaybeT (go False rootEnv rootSusp)
  where
    go inSpec newOuter susp = case susp of
      SuspendedLeaf _ expr maybeOcc kind -> do
        matched <- MaybeT (policyMatchLeaf policy inSpec newOuter expr maybeOcc kind)
        pure (matched, [])

      SuspendedWrap frame child
        | Just override <- policyOverrideFrame policy newOuter frame ->
            pure (override, [])
        | otherwise -> do
            (rebasedFrame, childScope) <- lift (rebaseSingleFrame newOuter frame)
            let childSpec = inSpec || frameTrapsContinuation frame
            (act, innerFrames) <- go childSpec childScope child
            pure (act, innerFrames <> [FrameSingle rebasedFrame])

      SuspendedContainer kind _ maybeOcc rejections slots ->
        let tryCursor cursor = case slotTree (cursorSlot cursor) of
              SuspendedTree childSusp
                | policyFilterChild policy childSusp -> do
                    (act, innerFrames) <- go inSpec (cursorScope cursor) childSusp
                    let pendingWakes = if null (cursorRight cursor) then [] else policyContainerPendingWakes policy
                        resumedCF = resumeContainerFrame kind newOuter maybeOcc rejections cursor pendingWakes
                    pure (act, innerFrames <> [FrameContainer resumedCF])
              _ -> MaybeT (pure Nothing)
            tryHere = do
              matched <- MaybeT (policyMatchContainer policy kind newOuter maybeOcc rejections slots)
              pure (matched, [])
        in asum (map tryCursor (containerSlotCursors kind newOuter slots) <> [tryHere])

tryWakeSubtree
  :: ScopedDependentDeclaration
  -> Scope
  -> Scope
  -> SuspendedNode
  -> StackM (Maybe (StackResume, [ParentFrame]))
tryWakeSubtree wakeScoped singleDeclScope rootEnv susp =
  unzipSuspendedSubtree
    SubtreeUnzipPolicy
      { policyFilterChild = subtreeMatchesWake wakeScoped singleDeclScope
      , policyOverrideFrame = \newScope frame -> case frame of
          CaptureFrame _ origExpr maybeOcc _ _ _
            | frameMatchesWake wakeScoped singleDeclScope frame ->
                Just (ResumeEval newScope origExpr maybeOcc)
          _ -> Nothing
      , policyMatchLeaf = \_ newScope expr maybeOcc kind ->
          if leafAcceptsPhraseRestart kind
            && declarationSatisfiesDemand wakeScoped singleDeclScope (DemandPhraseSyntax expr)
            then pure (Just (ResumeEval newScope expr maybeOcc))
            else case kind of
              LeafHeldPhrase _ -> pure Nothing
              LeafHeldCandidate held -> tryWakeHeldCandidate wakeScoped newScope expr maybeOcc held
      , policyMatchContainer = \_ _ _ _ _ -> pure Nothing
      , policyContainerPendingWakes = [InheritedOuterWake wakeScoped]
      }
    rootEnv
    susp

tryWakeHeldCandidate
  :: ScopedDependentDeclaration
  -> Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> HeldCandidate
  -> StackM (Maybe StackResume)
tryWakeHeldCandidate wakeScoped newEnv expr maybeOcc held = runMaybeT $ do
  guard (any (\(MissingDeclaration name) -> declarationAcceptsName name wakeScoped) (heldCandidateBlockers held))
  eval <- lift askEvaluator
  case heldCandidateStage held of
    HoldingCaptureTarget blocked -> do
      candidate : _ <- pure (candidateSearchRemaining search)
      let prevMissing = NonEmpty.head (heldCandidateBlockers held)
          rebasedState = rebaseCandidateState newEnv (bctState blocked)
          obs = expectedHole eval
            (candidateContinuationScope (csContinuation rebasedState))
            candidate
            (bctCapture blocked)
      guard (observationAdvanced prevMissing obs)
      let nextStep = runCandidateM (bctContinue blocked (TargetObserved obs)) rebasedState
      pure (ResumeCapture newEnv expr maybeOcc search (Just nextStep))

    HoldingPreparedCandidate selected captureRejections -> do
      (advanced, updatedSelected) <- MaybeT (pure (refreshSelectedCandidate RefreshForWake eval newEnv selected))
      guard advanced
      pure (ResumeDecide newEnv expr maybeOcc search updatedSelected captureRejections)
  where
    search = heldCandidateSearch held
