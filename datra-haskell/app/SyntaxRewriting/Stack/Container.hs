module SyntaxRewriting.Stack.Container
  ( rootScopeOf
  , singleFrameScope
  , frameTrapsContinuation
  , readyPublications
  , slotReadyPublications
  , collectSlotEffects
  , collectSlotPublications
  , slotHasPublication
  , sequenceTodo
  , isGroupedEntry
  , containerChildrenWithRules
  , containerSlotScope
  , tieContainerSlots
  , SlotTraversalState
  , advanceSlotState
  , containerSlotCursorsSplit
  , containerSlotCursors
  , resumeContainerFrame
  , finalizeNodeEffects
  , finalizePublishingContainer
  , admitBlockEffects
  , rebuildRewriteChildren
  , finalizeOrdinaryShape
  ) where

import Control.Monad.Trans.State.Strict (evalState, state)
import DatraLanguage.AST
  ( Expression (..)
  , expansionFrom
  , rewriteChildren
  , sequenceFrom
  , traverseRewriteChildren
  )
import DatraLanguage.Application (MatchContinuation (..))
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraLanguage.Diagnostics (datraErrorReason)
import DatraTypes (InterpretedValue, InterpretingError (UnknownIdentifier))
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (scopeChildEvaluationIdentity)
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication (..)
  , enterDependentDeclarationScope
  , frameLayerScopeAt
  , installFrameLayer
  , tieFrameDeclarations
  )
import SyntaxRewriting.Capture (bindDeclarationCaptureParameters)
import SyntaxRewriting.Stack.Monad
  ( ChildScopeRule (..)
  , ContainerFrame (..)
  , ContainerKind (..)
  , ContainerSlot (..)
  , ContainerSlotKind (..)
  , FrameWake
  , RewriteStackOperations (..)
  , RewriteTree (..)
  , SequenceKind (..)
  , SingleChildFrame (..)
  , SlotCursor (..)
  , StackM
  , SuspendedNode (..)
  , askOps
  , containerPublishes
  , liftEither
  , slotCanPublish
  , throwExhausted
  )
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , CandidateSearch (..)
  , MissingDeclaration (..)
  , OutcomeDeclarations (..)
  , RewriteDeclarationEffect (..)
  , RewriteOutcome (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , extendNamedBindings
  , outcomeDeclarationEffects
  , outcomeHasSelection
  )

type TiedEntry = (DeclarationPublication, ScopedDependentDeclaration)
type SlotTraversalState = ([TiedEntry], [TiedEntry], [(String, InterpretedValue)])

rootScopeOf :: SuspendedNode -> Scope
rootScopeOf (SuspendedLeaf s _ _ _) = s
rootScopeOf (SuspendedWrap f _) = singleFrameScope f
rootScopeOf (SuspendedContainer _ s _ _ _) = s

singleFrameScope :: SingleChildFrame -> Scope
singleFrameScope (ProviderFrame s _ _ _) = s
singleFrameScope (ScopedSourceFrame s _ _ _ _) = s
singleFrameScope (ScopedBodyFrame s _ _ _ _ _) = s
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

isGroupedEntry :: Expression -> Bool
isGroupedEntry SyntaxBoundary {} = True
isGroupedEntry _ = False

sequenceTodo :: Expression -> (ContainerSlotKind, Expression)
sequenceTodo expr = (SequenceSlot (isGroupedEntry expr), expr)

containerChildrenWithRules :: Scope -> Expression -> [(ChildScopeRule, Expression)]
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

applyChildScopeRule :: ChildScopeRule -> Scope -> Scope
applyChildScopeRule PlainChildScope env = env
applyChildScopeRule (BindDeclParams declaration) env =
  bindDeclarationCaptureParameters declaration env
applyChildScopeRule (EnterLocalDeclScope ident) env =
  enterDependentDeclarationScope ident env

containerSlotScope
  :: ContainerKind
  -> Scope
  -> [TiedEntry]
  -> [TiedEntry]
  -> [(String, InterpretedValue)]
  -> ContainerSlotKind
  -> Scope
containerSlotScope _ base seenRev remTied prefixBindings sKind = case sKind of
  PlainChildSlot rule ->
    applyChildScopeRule rule (extendNamedBindings prefixBindings base)
  _ ->
    extendNamedBindings prefixBindings (frameLayerScopeAt base seenRev remTied)

tieContainerSlots :: ContainerKind -> Scope -> [ContainerSlot] -> [TiedEntry]
tieContainerSlots kind baseScope slots
  | containerPublishes kind = tieFrameDeclarations baseScope (collectSlotPublications slots)
  | otherwise = []

consumeTied :: [DeclarationPublication] -> [TiedEntry] -> [TiedEntry] -> ([TiedEntry], [TiedEntry])
consumeTied pubs seenRev remTied = foldl' step (seenRev, remTied) pubs
  where
    step (s, x : xs) _ = (x : s, xs)
    step pair _ = pair

advanceSlotState :: ContainerSlot -> SlotTraversalState -> SlotTraversalState
advanceSlotState slot (seenRev, remTied, bindings) = case slotTree slot of
  ReadyTree outcome _ ->
    let (seenRev', remTied') = consumeTied (slotReadyPublications slot outcome) seenRev remTied
    in (seenRev', remTied', bindings <> slotBindings slot)
  SuspendedTree _ -> (seenRev, remTied, bindings)

buildCursors
  :: ContainerKind
  -> Scope
  -> [ContainerSlot]
  -> [ContainerSlot]
  -> SlotTraversalState
  -> [ContainerSlot]
  -> ([SlotCursor], SlotTraversalState)
buildCursors kind baseScope trailing = go
  where
    go _ st [] = ([], st)
    go leftRev st@(seenRev, remTied, prefixBindings) (slot : rest) =
      let scope = containerSlotScope kind baseScope seenRev remTied prefixBindings (slotKind slot)
          cursor = SlotCursor leftRev slot (rest <> trailing) scope
          (restCursors, finalSt) = go (slot : leftRev) (advanceSlotState slot st) rest
      in (cursor : restCursors, finalSt)

-- | Split a container's slots around its focus into tied publications plus
-- lazy left/right cursor lists in one pass, without concatenating and dropping.
containerSlotCursorsSplit
  :: ContainerKind
  -> Scope
  -> [ContainerSlot]
  -> [ContainerSlot]
  -> ([TiedEntry], [SlotCursor], [SlotCursor])
containerSlotCursorsSplit kind baseScope leftRev rightSlots =
  let leftSlots = reverse leftRev
      tied = tieContainerSlots kind baseScope (leftSlots <> rightSlots)
      (leftCursors, midState) = buildCursors kind baseScope rightSlots [] ([], tied, []) leftSlots
      (rightCursors, _) = buildCursors kind baseScope [] leftRev midState rightSlots
  in (tied, leftCursors, rightCursors)

-- | Pure zipper generator over all slots of a container.
containerSlotCursors :: ContainerKind -> Scope -> [ContainerSlot] -> [SlotCursor]
containerSlotCursors kind baseScope slots =
  let (_, _, cursors) = containerSlotCursorsSplit kind baseScope [] slots
  in cursors

resumeContainerFrame
  :: ContainerKind
  -> Scope
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> SlotCursor
  -> [FrameWake]
  -> ContainerFrame
resumeContainerFrame kind outerEnv baseScope maybeOcc rejections cursor pendingWakes =
  ContainerFrame
    { cfKind = kind
    , cfOuterScope = outerEnv
    , cfBaseScope = baseScope
    , cfOccurrence = maybeOcc
    , cfRejections = rejections
    , cfLeftRev = cursorLeftRev cursor
    , cfCurrentKind = slotKind (cursorSlot cursor)
    , cfCurrentScope = cursorScope cursor
    , cfCurrentDeferred = slotDeferred (cursorSlot cursor)
    , cfRightVisited = cursorRight cursor
    , cfRightTodo = []
    , cfPendingWakes = pendingWakes
    }

-- ---------------------------------------------------------------------------
-- Leaf & publishing container finalization
-- ---------------------------------------------------------------------------

finalizeNodeEffects
  :: Scope
  -> Expression
  -> DeclarationOccurrence
  -> RewriteOutcome
  -> [CandidateRejection]
  -> StackM failure (RewriteOutcome, [CandidateRejection])
finalizeNodeEffects env origExpr occ outcome rejections = do
  ops <- askOps
  let ownEffects = stackDeclarationEffects ops occ outcome
  pure $ case ownEffects of
    _ : _ ->
      ( outcome
          { outcomeDeclarations = UnadmittedDeclarations
              (ownEffects <> outcomeDeclarationEffects (outcomeDeclarations outcome))
          }
      , rejections
      )
    [] -> case rejections of
      _ : _ | not (outcomeHasSelection (outcomeSelection outcome)) ->
        let fallbackObs = stackObserve ops env (ObserveExpression (outcomeExpression outcome))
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

admitBlockEffects :: Scope -> [RewriteDeclarationEffect] -> StackM failure ()
admitBlockEffects baseScope allEffects = do
  ops <- askOps
  let allPubs = [pub | DeclarationPublished pub <- allEffects]
      tied = tieFrameDeclarations baseScope allPubs
      finalScope = installFrameLayer baseScope (map snd tied)
  liftEither (stackAdmitDeclarations ops finalScope allEffects)

finalizePublishingContainer
  :: ContainerKind
  -> Scope
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM failure RewriteTree
finalizePublishingContainer kind baseScope rejections allSlots = do
  ops <- askOps
  case kind of
    SequenceContainer seqKind selection -> do
      let allEffects = collectSlotEffects allSlots
      admitBlockEffects baseScope allEffects
      let members = concatMap finalizedSequenceExpressions allSlots
          finalExpr = case seqKind of
            SeqAtlasMap -> sequenceFrom AtlasMap members
            SeqMapSequence -> sequenceFrom MapSequence members
      raw <- liftEither (stackFinalizeOrdinary ops finalExpr)
      let decls = if null allEffects
            then NoDeclarations
            else AdmittedDeclarations allEffects
          outcome = raw
            { outcomeDeclarations = decls
            , outcomeSelection = selection
            }
      pure (ReadyTree outcome rejections)

    FunctionBodyContainer _ -> do
      let allEffects = collectSlotEffects allSlots
      admitBlockEffects baseScope allEffects
      let finalDecls =
            [ case outcomeExpression outcome of
                DeclarationExpression rewritten -> rewritten
                _ -> origDecl
            | ContainerSlot (FunctionDeclSlot origDecl) (ReadyTree outcome _) _ _ <- allSlots
            ]
      bodyExpr <- case [outcomeExpression outcome | ContainerSlot FunctionBodySlot (ReadyTree outcome _) _ _ <- allSlots] of
        [expr] -> pure expr
        _ -> throwExhausted
      raw <- liftEither (stackFinalizeOrdinary ops (FunctionBody finalDecls bodyExpr))
      pure (ReadyTree raw rejections)

    PlainContainer {} -> throwExhausted

finalizedSequenceExpressions :: ContainerSlot -> [Expression]
finalizedSequenceExpressions (ContainerSlot (SequenceSlot grouped) (ReadyTree outcome _) _ _)
  | grouped = [outcomeExpression outcome]
  | otherwise = case outcomeExpression outcome of
      AtlasMap inner -> inner
      MapSequence inner -> inner
      other -> [other]
finalizedSequenceExpressions _ = []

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
