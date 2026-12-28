module SyntaxRewriting.Stack.Container
  ( singleDeclarationScope
  , collectSlotEffects
  , slotHasPublication
  , sequenceTodo
  , sequencePending
  , containerChildrenWithRules
  , initialContainerSlotScope
  , nextContainerSlotScope
  , rebaseContainerFrame
  , traverseContainerSlots
  , containerSlotCursorsSplit
  , containerSlotCursors
  , resumeContainerFrame
  , sequenceExpression
  , plainContainerExpression
  , finalizeOrdinaryShape
  ) where

import Control.Monad.Trans.State.Strict (evalState, state)
import DatraLanguage.Cursor (Zipper (..), zipperPositionsFrom)
import DatraLanguage.AST
  ( Expression (..)
  , expansionFrom
  , rewriteChildren
  , sequenceFrom
  , traverseRewriteChildren
  )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraTypes (BinderName, EvaluationIdentity, InterpretedValue, rootEvaluationIdentity)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (isolatedScopeAt)
import Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , enterDependentDeclarationScope
  , frameLayerScopeAt
  , installFrameLayer
  , tieFrameDeclarations
  )
import SyntaxRewriting.Capture (bindDeclarationCaptureParameters)
import SyntaxRewriting.Stack.Types
  ( ChildScopeRule (..)
  , ContainerFrame (..)
  , ContainerKind (..)
  , ContainerRightSlot (..)
  , ContainerSlot (..)
  , ContainerSlotKind (..)
  , FrameWake
  , RewriteTree (..)
  , SequenceEntryGrouping (..)
  , SequenceKind (..)
  , SlotCursor (..)
  , containerPropagatesNamedBindings
  , containerPublishes
  , slotCanPublish
  )
import SyntaxRewriting.Types
  ( CandidateRejection
  , RewriteDeclarationEffect
  , RewriteOutcome (..)
  , extendNamedBindings
  , outcomeDeclarationEffects
  , outcomePublishedDeclarations
  )

type TiedEntry = (DeclarationPublication, ScopedDependentDeclaration)
type SlotTraversalState = ([TiedEntry], [TiedEntry], [(BinderName, InterpretedValue)])

singleDeclarationScope :: ScopedDependentDeclaration -> Scope
singleDeclarationScope decl = installFrameLayer (isolatedScopeAt rootEvaluationIdentity) [decl]

slotReadyPublications :: ContainerSlot -> RewriteOutcome -> [DeclarationPublication]
slotReadyPublications slot outcome
  | slotCanPublish (slotKind slot) = outcomePublishedDeclarations outcome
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

entryGrouping :: Expression -> SequenceEntryGrouping
entryGrouping SyntaxBoundary {} = GroupedEntry
entryGrouping _ = UngroupedEntry

sequenceTodo :: Expression -> (ContainerSlotKind, Expression)
sequenceTodo expr = (SequenceSlot (entryGrouping expr), expr)

sequencePending :: Expression -> ContainerRightSlot
sequencePending expr = PendingSlot (SequenceSlot (entryGrouping expr)) expr

containerChildrenWithRules
  :: Applicative f
  => f EvaluationIdentity
  -> Expression
  -> f [(ChildScopeRule, Expression)]
containerChildrenWithRules nextIdentity expr = case expr of
  DeclarationExpression declaration ->
    let kids = rewriteChildren expr
    in pure $ case reverse kids of
      [] -> []
      lastKid : initRev ->
        map (PlainChildScope,) (reverse initRev) <> [(BindDeclParams declaration, lastKid)]
  MapSpecification {}
    | Just declaration <- dependentDeclaration expr
    , firstKid : restKids <- rewriteChildren expr ->
        pure ((BindDeclParams declaration, firstKid) : map (PlainChildScope,) restKids)
  MaybeThen left right ->
    (\bodyIdent ->
      [ (PlainChildScope, left)
      , (EnterLocalDeclScope bodyIdent, right)
      ]) <$> nextIdentity
  _ -> pure (map (PlainChildScope,) (rewriteChildren expr))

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
  -> [(BinderName, InterpretedValue)]
  -> ContainerSlotKind
  -> Scope
containerSlotScope kind base seenRev remTied prefixBindings sKind =
  let effectiveBindings =
        if containerPropagatesNamedBindings kind then prefixBindings else []
  in case sKind of
    PlainChildSlot rule ->
      applyChildScopeRule rule (extendNamedBindings effectiveBindings base)
    _ ->
      extendNamedBindings effectiveBindings (frameLayerScopeAt base seenRev remTied)

initialContainerSlotScope :: ContainerKind -> Scope -> ContainerSlotKind -> Scope
initialContainerSlotScope kind base = containerSlotScope kind base [] [] []

tieContainerSlots :: ContainerKind -> Scope -> [ContainerSlot] -> [TiedEntry]
tieContainerSlots kind baseScope slots
  | containerPublishes kind = tieFrameDeclarations baseScope (collectSlotPublications slots)
  | otherwise = []

consumeTied :: [DeclarationPublication] -> [TiedEntry] -> [TiedEntry] -> ([TiedEntry], [TiedEntry])
consumeTied pubs seenRev remTied = foldl' step (seenRev, remTied) pubs
  where
    step (s, x : xs) _ = (x : s, xs)
    step pair _ = pair

advanceSlotState :: ContainerKind -> ContainerSlot -> SlotTraversalState -> SlotTraversalState
advanceSlotState kind slot (seenRev, remTied, bindings) = case slotTree slot of
  ReadyTree outcome _ ->
    let (seenRev', remTied') = consumeTied (slotReadyPublications slot outcome) seenRev remTied
        nextBindings =
          if containerPropagatesNamedBindings kind
            then bindings <> slotBindings slot
            else bindings
    in (seenRev', remTied', nextBindings)
  SuspendedTree _ -> (seenRev, remTied, bindings)

visitedRightSlots :: [ContainerRightSlot] -> [ContainerSlot]
visitedRightSlots right = [slot | VisitedSlot slot <- right]

splitLeadingVisited :: [ContainerRightSlot] -> ([ContainerSlot], [ContainerRightSlot])
splitLeadingVisited (VisitedSlot slot : rest) =
  let (leading, trailing) = splitLeadingVisited rest
  in (slot : leading, trailing)
splitLeadingVisited rest = ([], rest)

-- | Compute the lexical scope for a slot placed between @leftRev@ (reversed)
-- and @rightSlots@ inside a container of @kind@ at @baseScope@.
nextContainerSlotScope
  :: ContainerKind
  -> Scope
  -> [ContainerSlot]
  -> [ContainerRightSlot]
  -> ContainerSlotKind
  -> Scope
nextContainerSlotScope kind baseScope leftRev rightSlots sKind =
  let leftSlots = reverse leftRev
      allSlots = leftSlots <> visitedRightSlots rightSlots
      tied = tieContainerSlots kind baseScope allSlots
      (seenRev, remTied, prefixBindings) =
        foldl' (flip (advanceSlotState kind)) ([], tied, []) leftSlots
  in containerSlotScope kind baseScope seenRev remTied prefixBindings sKind

rebaseContainerFrame :: Scope -> ContainerFrame -> (ContainerFrame, Scope)
rebaseContainerFrame newParentEnv cf =
  let slotScope = nextContainerSlotScope
        (cfKind cf) newParentEnv (cfLeftRev cf) (cfRight cf) (cfCurrentKind cf)
  in (cf { cfScope = newParentEnv, cfCurrentScope = slotScope }, slotScope)

-- | Monadic left-to-right traversal over all slots in a container, threading
-- tied publications and prefix named bindings through each slot's updated value.
traverseContainerSlots
  :: Monad m
  => ContainerKind
  -> Scope
  -> [ContainerSlot]
  -> (Scope -> ContainerSlot -> m (ContainerSlot, a))
  -> m ([ContainerSlot], [a])
traverseContainerSlots kind baseScope slots visit =
  go ([], tieContainerSlots kind baseScope slots, []) slots
  where
    go _ [] = pure ([], [])
    go st@(seenRev, remTied, prefixBindings) (slot : rest) = do
      let slotScope = containerSlotScope kind baseScope seenRev remTied prefixBindings (slotKind slot)
      (updatedSlot, extra) <- visit slotScope slot
      (restSlots, restExtras) <- go (advanceSlotState kind updatedSlot st) rest
      pure (updatedSlot : restSlots, extra : restExtras)

buildCursors
  :: ContainerKind
  -> Scope
  -> [ContainerRightSlot]
  -> [ContainerSlot]
  -> SlotTraversalState
  -> [ContainerSlot]
  -> ([SlotCursor], SlotTraversalState)
buildCursors kind baseScope trailing initialLeftRev initialState slots =
  let rightTails = drop 1 (scanr (\slot acc -> VisitedSlot slot : acc) trailing slots)
      go st [] = ([], st)
      go st@(seenRev, remTied, prefixBindings) ((z, rightTail) : rest) =
        let slot = zipperFocus z
            scope = containerSlotScope kind baseScope seenRev remTied prefixBindings (slotKind slot)
            cursor = SlotCursor (zipperLeftRev z) slot rightTail scope
            (restCursors, finalSt) = go (advanceSlotState kind slot st) rest
        in (cursor : restCursors, finalSt)
  in go initialState (zip (zipperPositionsFrom initialLeftRev slots) rightTails)

-- | Split a container's slots around its focus into tied publications,
-- left/leading-right visited cursors, leading visited right slots, and the
-- remaining right suffix (starting at the first pending slot, or empty).
containerSlotCursorsSplit
  :: ContainerKind
  -> Scope
  -> [ContainerSlot]
  -> [ContainerRightSlot]
  -> ([TiedEntry], [SlotCursor], [SlotCursor], [ContainerSlot], [ContainerRightSlot])
containerSlotCursorsSplit kind baseScope leftRev rightSlots =
  let leftSlots = reverse leftRev
      (leadingRightVisited, tailRight) = splitLeadingVisited rightSlots
      tied = tieContainerSlots kind baseScope (leftSlots <> visitedRightSlots rightSlots)
      (leftCursors, midState) = buildCursors kind baseScope rightSlots [] ([], tied, []) leftSlots
      (rightCursors, _) = buildCursors kind baseScope tailRight leftRev midState leadingRightVisited
  in (tied, leftCursors, rightCursors, leadingRightVisited, tailRight)

-- | Pure zipper generator over all slots of a container.
containerSlotCursors :: ContainerKind -> Scope -> [ContainerSlot] -> [SlotCursor]
containerSlotCursors kind baseScope slots =
  let (_, _, cursors, _, _) = containerSlotCursorsSplit kind baseScope [] (map VisitedSlot slots)
  in cursors

resumeContainerFrame
  :: ContainerKind
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> SlotCursor
  -> [FrameWake]
  -> ContainerFrame
resumeContainerFrame kind scope maybeOcc rejections cursor pendingWakes =
  ContainerFrame
    { cfKind = kind
    , cfScope = scope
    , cfOccurrence = maybeOcc
    , cfRejections = rejections
    , cfLeftRev = cursorLeftRev cursor
    , cfCurrentKind = slotKind (cursorSlot cursor)
    , cfCurrentScope = cursorScope cursor
    , cfCurrentDeferred = slotDeferred (cursorSlot cursor)
    , cfRight = cursorRight cursor
    , cfPendingWakes = pendingWakes
    }

-- ---------------------------------------------------------------------------
-- Pure structural container reconstruction (zero Ints)
-- ---------------------------------------------------------------------------

sequenceExpression :: SequenceKind -> [ContainerSlot] -> Expression
sequenceExpression seqKind allSlots =
  let members = concatMap finalizedSequenceExpressions allSlots
  in case seqKind of
    SeqAtlasMap -> sequenceFrom AtlasMap members
    SeqMapSequence -> sequenceFrom MapSequence members

plainContainerExpression :: Expression -> [ContainerSlot] -> Expression
plainContainerExpression origExpr allSlots =
  let childExprs = [outcomeExpression outcome | ContainerSlot _ (ReadyTree outcome _) _ _ <- allSlots]
  in finalizeOrdinaryShape (rebuildRewriteChildren origExpr childExprs)

flattenSequenceExpression :: Expression -> [Expression]
flattenSequenceExpression (AtlasMap inner) = inner
flattenSequenceExpression (MapSequence inner) = inner
flattenSequenceExpression other = [other]

finalizedSequenceExpressions :: ContainerSlot -> [Expression]
finalizedSequenceExpressions (ContainerSlot (SequenceSlot grouping) (ReadyTree outcome _) _ _) =
  case grouping of
    GroupedEntry -> [outcomeExpression outcome]
    UngroupedEntry -> flattenSequenceExpression (outcomeExpression outcome)
finalizedSequenceExpressions _ = []

rebuildRewriteChildren :: Expression -> [Expression] -> Expression
rebuildRewriteChildren parent children =
  evalState (traverseRewriteChildren nextChild parent) children
  where
    nextChild fallback = state $ \remaining -> case remaining of
      child : rest -> (preserveSequenceGrouping fallback child, rest)
      [] -> (fallback, [])
    preserveSequenceGrouping SyntaxBoundary {} child = case parent of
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
    sequenceMembers member = flattenSequenceExpression member
