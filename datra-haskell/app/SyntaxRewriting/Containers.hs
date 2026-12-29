-- | AST-specific container specifications for the domain-agnostic rewrite stack.
--
-- Sole owner of Datra AST container classification (sequences/blocks,
-- named-binding-propagating maps/signatures, @MaybeThen@, declaration capture
-- scoping, plain AST nodes), publication visibility rules, line-splicing
-- policies, and container speculation hooks.
module SyntaxRewriting.Containers
  ( ExpressionContainerPlan (..)
  , classifyExpressionContainer
  , continuationSequenceContainer
  , finalizeOrdinaryShape
  ) where

import Control.Monad (guard)
import Control.Monad.Trans.State.Strict (evalState, state)
import Data.Foldable (toList)
import Data.IntMap.Strict qualified as IntMap
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (listToMaybe)
import Data.Sequence ((><))
import Data.Sequence qualified as Seq
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression (..)
  , dependentDeclarationIsLet
  , expansionFrom
  , rewriteChildren
  , sequenceFrom
  , traverseRewriteChildren
  )
import DatraLanguage.AST.Surface
  ( isGroupedSyntax
  , lowerSurfaceReverseInfix
  , openSyntaxGroup
  , openTerminatedSequence
  , terminatedSequence
  , unresolvedSequenceItems
  )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes (rootEvaluationIdentity)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration (..))
import Evaluation.Scope (isolatedScopeAt, sourceDependentDeclarationBinding)
import Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , enterDependentDeclarationScope
  , frameLayerScopeAt
  , tieFrameDeclarations
  )
import SyntaxRewriting.Admission
  ( admitBlockEffects
  , admitCandidateBlockCaptures
  , declarationEffectsForOutcome
  , finalizeNodeEffects
  )
import SyntaxRewriting.Capture (bindDeclarationCaptureParameters)
import SyntaxRewriting.Candidates (CandidateState (csCompleted))
import SyntaxRewriting.Observe
  ( bindingsFromObservation
  , finalizeOrdinary
  , finalizeOrdinaryWith
  , namedBindingsFor
  )
import SyntaxRewriting.Stack.Monad
  ( StackM
  , askEvaluator
  , freshIdentity
  , freshOccurrence
  , liftEither
  )
import SyntaxRewriting.Stack.Types
  ( BlockedCaptureTarget (..)
  , ContainerSlot (..)
  , ContainerSlotIndex
  , ContainerSpec (..)
  , ContainerSpeculation (..)
  , FinalizeMode (..)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , LineSplicePolicy (..)
  , ParentFrame
  , RewriteTree (..)
  , SingleChildFrame (CaptureFrame)
  , SlotDeferredWork (..)
  , SlotPublication (..)
  , SlotScopePlan
  , SlotSpliceability (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  )
import SyntaxRewriting.Types
  ( CandidateRejection
  , CompletedCandidateCapture (..)
  , OutcomeDeclarations (..)
  , OutcomeSelection (ExactSelection, NoSelection)
  , RewriteDeclarationEffect (DeclarationInvalidModifiers)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , extendNamedBindings
  , outcomeDeclarationEffects
  , outcomeDeclarationsWith
  , outcomePublishedDeclarations
  , publishedDeclarationEffects
  )

data ExpressionContainerPlan
  = LeafExpression Expression
  | ScopedContainer Expression Expression
  | SpliceableContainer ContainerSpec Expression [(SlotSpliceability, Expression)]
  | MultiSlotContainer ContainerSpec [(SlotSpliceability, Expression)]

sequenceEntrySpliceability :: Expression -> SlotSpliceability
sequenceEntrySpliceability expr
  | isGroupedSyntax expr = SlotOpaque
  | otherwise = SlotSpliceable

sequenceSlotEntry :: Expression -> (SlotSpliceability, Expression)
sequenceSlotEntry expr = (sequenceEntrySpliceability expr, expr)

continuationSequenceContainer
  :: OutcomeSelection
  -> [Expression]
  -> (ContainerSpec, [(SlotSpliceability, Expression)])
continuationSequenceContainer selection entries =
  (sequenceContainerSpec SequenceOpen selection, map sequenceSlotEntry entries)

data SequenceResultMode
  = SequenceOpen
  | SequenceTerminated

classifyExpressionContainer :: Expression -> StackM ExpressionContainerPlan
classifyExpressionContainer expr
  | Just inner <- openSyntaxGroup expr =
      pure (MultiSlotContainer (groupContainerSpec expr) [(SlotOpaque, inner)])
  | Just items <- openTerminatedSequence expr =
      pure (SpliceableContainer
        (sequenceContainerSpec SequenceTerminated NoSelection)
        (AtlasMap [])
        (map sequenceSlotEntry (NonEmpty.toList items)))
  | Just items <- unresolvedSequenceItems expr =
      pure (SpliceableContainer
        (sequenceContainerSpec SequenceOpen NoSelection)
        (AtlasMap [])
        (map sequenceSlotEntry (NonEmpty.toList items)))
classifyExpressionContainer expr = case expr of
  AtlasMap entries ->
    pure (SpliceableContainer
      (sequenceContainerSpec SequenceOpen NoSelection)
      (AtlasMap [])
      (map sequenceSlotEntry entries))
  ScopedExpression source body -> pure (ScopedContainer source body)
  _ -> do
    children <- childScopeTransforms expr
    pure $ case children of
      [] -> LeafExpression expr
      _ ->
        let spec
              | expressionPropagatesNamedBindings expr = namedPropagatingContainerSpec expr
              | otherwise = plainContainerSpec expr (map fst children)
        in MultiSlotContainer spec [(SlotOpaque, child) | (_, child) <- children]

expressionPropagatesNamedBindings :: Expression -> Bool
expressionPropagatesNamedBindings expr = case expr of
  ArgumentativeMap {} -> True
  MapConcatenation {} -> True
  FunctionTypeExpression {} -> True
  FunctionApplication {} -> True
  _ -> False

childScopeTransforms :: Expression -> StackM [(Scope -> Scope, Expression)]
childScopeTransforms expr = case expr of
  DeclarationExpression declaration ->
    let kids = rewriteChildren expr
    in pure $ case reverse kids of
      [] -> []
      lastKid : initRev ->
        map (id,) (reverse initRev)
          <> [(bindDeclarationCaptureParameters declaration, lastKid)]
  MapSpecification {}
    | Just declaration <- dependentDeclaration expr
    , firstKid : restKids <- rewriteChildren expr ->
        pure ((bindDeclarationCaptureParameters declaration, firstKid) : map (id,) restKids)
  MaybeThen left right -> do
    bodyIdent <- freshIdentity
    pure [(id, left), (enterDependentDeclarationScope bodyIdent, right)]
  _ -> pure (map (id,) (rewriteChildren expr))

-- ---------------------------------------------------------------------------
-- Sequence / block container specification
-- ---------------------------------------------------------------------------

sequenceContainerSpec :: SequenceResultMode -> OutcomeSelection -> ContainerSpec
sequenceContainerSpec resultMode selection = ContainerSpec
  { containerAnalyzeSlots = analyzeSequenceSlots
  , containerSlotCanPublish = const True
  , containerSlotBindings = namedBindingsFor
  , containerProvisionalPublications = const []
  , containerFinalize = finalizeSequence resultMode selection
  , containerSpeculation = Just sequenceSpeculation
  , containerLineSplice = Just (LineSplicePolicy sequenceEntrySpliceability)
  }

-- | Tie all ready publications in one pass and derive both the O(n)
-- 'SlotScopePlan' and the indexed 'SlotPublication' list from that single tie.
analyzeSequenceSlots
  :: Scope
  -> [ContainerSlot]
  -> (SlotScopePlan, [(ContainerSlotIndex, SlotPublication)])
analyzeSequenceSlots baseScope slots =
  let indexedPubs =
        [ (idx, pub)
        | (idx, slot) <- indexedSlots slots
        , ReadyTree outcome _ <- [slotTree slot]
        , pub <- outcomePublishedDeclarations outcome
        ]
      tied = tieFrameDeclarations baseScope (map snd indexedPubs)
      scopeMap = buildMap IntMap.empty [] tied Seq.empty (indexedSlots slots)
      publications =
        [ ( ownerIdx
          , SlotPublication
              { slotPublicationId = publicationOccurrence pub
              , slotPublicationBinding = scoped
              , slotPublicationVisibleTo =
                  if dependentDeclarationIsLet (publicationDeclaration pub)
                    then (/= ownerIdx)
                    else (> ownerIdx)
              }
          )
        | ((ownerIdx, _), (pub, scoped)) <- zip indexedPubs tied
        ]
  in (\idx -> IntMap.findWithDefault baseScope (slotOffset idx) scopeMap, publications)
  where
    consumeTied pubs seenRev remTied = foldl' step (seenRev, remTied) pubs
      where
        step (s, x : xs) _ = (x : s, xs)
        step pair _ = pair

    buildMap acc _ _ _ [] = acc
    buildMap acc seenRev remTied prefixBindings ((idx, slot) : rest) =
      let slotScope = extendNamedBindings (toList prefixBindings)
            (frameLayerScopeAt baseScope seenRev remTied)
          acc' = IntMap.insert (slotOffset idx) slotScope acc
      in case slotTree slot of
        ReadyTree outcome _ ->
          let (seenRev', remTied') =
                consumeTied (outcomePublishedDeclarations outcome) seenRev remTied
              nextBindings = prefixBindings >< Seq.fromList (slotBindings slot)
          in buildMap acc' seenRev' remTied' nextBindings rest
        SuspendedTree _ ->
          buildMap acc' seenRev remTied prefixBindings rest

collectSlotEffects :: [ContainerSlot] -> [RewriteDeclarationEffect]
collectSlotEffects slots =
  concat
    [ outcomeDeclarationEffects (outcomeDeclarations outcome)
    | slot <- slots
    , ReadyTree outcome _ <- [slotTree slot]
    ]

finalizeSequence
  :: SequenceResultMode
  -> OutcomeSelection
  -> FinalizeMode
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM (RewriteTree, [[ParentFrame] -> SlotDeferredWork])
finalizeSequence resultMode selection mode baseScope _maybeOcc rejections allSlots = do
  eval <- askEvaluator
  let allEffects = collectSlotEffects allSlots
      expr = sequenceExpression resultMode allSlots
  case mode of
    FinalizeNormal -> do
      liftEither (admitBlockEffects eval baseScope allEffects)
      let decls = outcomeDeclarationsWith AdmittedDeclarations allEffects
      outcome <- liftEither (finalizeOrdinaryWith decls selection expr)
      pure (ReadyTree outcome rejections, [])
    FinalizeSpeculating -> do
      let decls = outcomeDeclarationsWith UnadmittedDeclarations allEffects
      outcome <- liftEither (finalizeOrdinaryWith decls selection expr)
      let deferred = maybe [] (\ne -> [(`DeferredSequenceAdmission` ne)]) (NonEmpty.nonEmpty allEffects)
      pure (ReadyTree outcome rejections, deferred)
    FinalizeSpeculatingDirectCapture -> do
      let decls = outcomeDeclarationsWith UnadmittedSequenceDeclarations allEffects
      outcome <- liftEither (finalizeOrdinaryWith decls selection expr)
      pure (ReadyTree outcome rejections, [])

sequenceSpeculation :: ContainerSpeculation
sequenceSpeculation = ContainerSpeculation
  { speculateProvisionalPublications = \synthOcc _ susp ->
      suspendedSlotPublications synthOcc susp
  , speculateRefreshSlot = refreshSequenceSlot
  , speculateAdmitDeferred = \eval rebasedScope work -> case work of
      DeferredCandidate _ selected -> admitCandidateBlockCaptures eval rebasedScope selected
      DeferredSequenceAdmission _ effects -> admitBlockEffects eval rebasedScope (NonEmpty.toList effects)
  }

refreshSequenceSlot
  :: DeclarationOccurrence
  -> ContainerSlot
  -> [SelectedCandidate]
  -> Maybe ContainerSlot
refreshSequenceSlot synthOcc slot verifiedTopLevel =
  let cleared = slot { slotDeferred = Seq.empty }
  in case (reverse verifiedTopLevel, slotTree slot) of
    (verifiedSelected : _, ReadyTree outcome rejs)
      | ExactSelection _ <- outcomeSelection outcome -> do
          let baseOutcome = outcome { outcomeSelection = ExactSelection verifiedSelected }
          updatedOutcome <- refreshSlotDeclarations synthOcc baseOutcome
          let updatedBindings = bindingsFromObservation (selectedReturnObservation verifiedSelected)
          pure cleared
            { slotTree = ReadyTree updatedOutcome rejs
            , slotBindings = updatedBindings
            }
    _ -> Just cleared

refreshSlotDeclarations
  :: DeclarationOccurrence
  -> RewriteOutcome
  -> Maybe RewriteOutcome
refreshSlotDeclarations synthOcc outcome = do
  let existingEffects = outcomeDeclarationEffects (outcomeDeclarations outcome)
      newEffects = declarationEffectsForOutcome synthOcc outcome
      hadPublished = not (null (publishedDeclarationEffects existingEffects))
      hasNewPublished = not hadPublished && not (null (publishedDeclarationEffects newEffects))
      newInvalid =
        [ eff
        | eff@(DeclarationInvalidModifiers _ _) <- newEffects
        , not (any isInvalidModifiers existingEffects)
        ]
  guard (not hasNewPublished)
  pure $ case newInvalid of
    [] -> outcome
    firstInvalid : restInvalid ->
      outcome { outcomeDeclarations = UnadmittedDeclarations (firstInvalid :| (restInvalid <> existingEffects)) }
  where
    isInvalidModifiers DeclarationInvalidModifiers {} = True
    isInvalidModifiers _ = False

provisionalPublicationFor
  :: DeclarationOccurrence
  -> DependentDeclaration Expression Expression
  -> SlotPublication
provisionalPublicationFor synthOcc decl =
  let synthScoped = ScopedDependentDeclaration synthOcc
        (isolatedScopeAt rootEvaluationIdentity)
        (sourceDependentDeclarationBinding decl)
  in SlotPublication synthOcc synthScoped (const True)

-- | Extract provisional publications from a suspended slot during sequence
-- speculation without descending into nested blocks.
suspendedSlotPublications :: DeclarationOccurrence -> SuspendedNode -> [SlotPublication]
suspendedSlotPublications synthOcc susp = case susp of
  SuspendedContainer spec _ _ _ _ -> containerProvisionalPublications spec synthOcc
  SuspendedWrap (CaptureFrame {}) child -> suspendedSlotPublications synthOcc child
  SuspendedLeaf _ _ _ (LeafHeldCandidate held) ->
    let outcomes = case heldCandidateStage held of
          HoldingCaptureTarget blocked ->
            bctOutcome blocked
              : map completedCaptureOutcome (toList (csCompleted (bctState blocked)))
          HoldingPreparedCandidate selected _ ->
            map completedCaptureOutcome (selectedCaptures selected)
    in maybe [] (pure . provisionalPublicationFor synthOcc) $
        listToMaybe [decl | out <- outcomes, Just decl <- [dependentDeclaration (outcomeExpression out)]]
  _ -> []

-- ---------------------------------------------------------------------------
-- Plain & named-binding-propagating AST container specifications
-- ---------------------------------------------------------------------------

-- | Boundary-opening 1-slot container for explicit parenthesized grouping
-- @(inner)@. Opens the surface group on descent and returns the already-
-- finalized interior without re-wrapping, ensuring zero 'SyntaxGroup' nodes
-- survive into evaluation.
groupContainerSpec :: Expression -> ContainerSpec
groupContainerSpec origExpr = ContainerSpec
  { containerAnalyzeSlots = \baseScope _ -> (const baseScope, [])
  , containerSlotCanPublish = const False
  , containerSlotBindings = \_ _ _ -> []
  , containerProvisionalPublications = case openSyntaxGroup origExpr >>= dependentDeclaration of
      Just decl -> \synthOcc -> [provisionalPublicationFor synthOcc decl]
      Nothing -> const []
  , containerFinalize = finalizeGroup origExpr
  , containerSpeculation = Nothing
  , containerLineSplice = Nothing
  }

finalizeGroup
  :: Expression
  -> FinalizeMode
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM (RewriteTree, [[ParentFrame] -> SlotDeferredWork])
finalizeGroup origExpr mode baseScope maybeOcc rejections allSlots = case allSlots of
  [ContainerSlot _ (ReadyTree childOutcome _) _ _] -> do
    eval <- askEvaluator
    let unwrapped = case openTerminatedSequence (outcomeExpression childOutcome) of
          Just items -> sequenceFrom AtlasMap (NonEmpty.toList items)
          Nothing -> outcomeExpression childOutcome
    raw <- liftEither (finalizeOrdinary unwrapped)
    occ <- maybe freshOccurrence pure maybeOcc
    let (finalOutcome, finalRejections) = finalizeNodeEffects eval baseScope origExpr occ raw rejections
    pure (ReadyTree finalOutcome finalRejections, [])
  _ -> finalizePlain origExpr mode baseScope maybeOcc rejections allSlots

plainContainerSpec
  :: Expression
  -> [Scope -> Scope]
  -> ContainerSpec
plainContainerSpec origExpr childTransforms = ContainerSpec
  { containerAnalyzeSlots = \baseScope _ ->
      let scopeMap = IntMap.fromList
            [(slotOffset idx, transform baseScope) | (idx, transform) <- indexedSlots childTransforms]
      in (\idx -> IntMap.findWithDefault baseScope (slotOffset idx) scopeMap, [])
  , containerSlotCanPublish = const False
  , containerSlotBindings = \_ _ _ -> []
  , containerProvisionalPublications = case dependentDeclaration origExpr of
      Just decl -> \synthOcc -> [provisionalPublicationFor synthOcc decl]
      Nothing -> const []
  , containerFinalize = finalizePlain origExpr
  , containerSpeculation = Nothing
  , containerLineSplice = Nothing
  }

namedPropagatingContainerSpec :: Expression -> ContainerSpec
namedPropagatingContainerSpec origExpr = ContainerSpec
  { containerAnalyzeSlots = \baseScope slots ->
      let scopeMap = buildMap baseScope IntMap.empty Seq.empty (indexedSlots slots)
      in (\idx -> IntMap.findWithDefault baseScope (slotOffset idx) scopeMap, [])
  , containerSlotCanPublish = const False
  , containerSlotBindings = namedBindingsFor
  , containerProvisionalPublications = const []
  , containerFinalize = finalizePlain origExpr
  , containerSpeculation = Nothing
  , containerLineSplice = Nothing
  }
  where
    buildMap _ acc _ [] = acc
    buildMap baseScope acc prefixBindings ((idx, slot) : rest) =
      let slotScope = extendNamedBindings (toList prefixBindings) baseScope
          acc' = IntMap.insert (slotOffset idx) slotScope acc
          nextBindings = case slotTree slot of
            ReadyTree {} -> prefixBindings >< Seq.fromList (slotBindings slot)
            SuspendedTree _ -> prefixBindings
      in buildMap baseScope acc' nextBindings rest

finalizePlain
  :: Expression
  -> FinalizeMode
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM (RewriteTree, [[ParentFrame] -> SlotDeferredWork])
finalizePlain origExpr _ baseScope maybeOcc rejections allSlots = do
  eval <- askEvaluator
  raw <- liftEither (finalizeOrdinary (plainContainerExpression origExpr allSlots))
  occ <- maybe freshOccurrence pure maybeOcc
  let (finalOutcome, finalRejections) = finalizeNodeEffects eval baseScope origExpr occ raw rejections
  pure (ReadyTree finalOutcome finalRejections, [])

-- ---------------------------------------------------------------------------
-- Pure structural container reconstruction
-- ---------------------------------------------------------------------------

sequenceExpression :: SequenceResultMode -> [ContainerSlot] -> Expression
sequenceExpression resultMode allSlots =
  let members = concatMap finalizedSequenceExpressions allSlots
  in case resultMode of
    SequenceOpen -> sequenceFrom AtlasMap members
    SequenceTerminated -> maybe (AtlasMap []) terminatedSequence (NonEmpty.nonEmpty members)

plainContainerExpression :: Expression -> [ContainerSlot] -> Expression
plainContainerExpression origExpr allSlots =
  let childExprs = [outcomeExpression outcome | ContainerSlot _ (ReadyTree outcome _) _ _ <- allSlots]
  in finalizeOrdinaryShape (rebuildRewriteChildren origExpr childExprs)

flattenSequenceExpression :: Expression -> [Expression]
flattenSequenceExpression (AtlasMap inner) = inner
flattenSequenceExpression other = [other]

finalizedSequenceExpressions :: ContainerSlot -> [Expression]
finalizedSequenceExpressions (ContainerSlot spliceability (ReadyTree outcome _) _ _) =
  case spliceability of
    SlotOpaque -> [outcomeExpression outcome]
    SlotSpliceable -> flattenSequenceExpression (outcomeExpression outcome)
finalizedSequenceExpressions _ = []

rebuildRewriteChildren :: Expression -> [Expression] -> Expression
rebuildRewriteChildren parent children =
  evalState (traverseRewriteChildren nextChild parent) children
  where
    nextChild fallback = state $ \remaining -> case remaining of
      child : rest -> (child, rest)
      [] -> (fallback, [])

finalizeOrdinaryShape :: Expression -> Expression
finalizeOrdinaryShape expressionValue = case lowerSurfaceReverseInfix expressionValue of
  AtlasMap members -> sequenceFrom AtlasMap members
  MapExpansion left right -> expansionFrom left right
  lowered -> lowered
