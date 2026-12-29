{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE GADTs #-}

-- | AST-specific, shape-preserving container specifications for the
-- domain-agnostic rewrite stack.
--
-- Sole owner of Datra AST container classification (variable-length spliceable
-- sequences/blocks, typed 'DependentDeclaration' containers with bidirectional
-- @ContextualIt@ waking, 'Identity' syntax-group unwrapping, 'MaybeThenSlots',
-- and single-pass 'RewriteHoles' AST containers), publication visibility rules,
-- line-splicing policies, and container speculation hooks.
module SyntaxRewriting.Containers
  ( ExpressionContainerPlan (..)
  , classifyExpressionContainer
  , continuationSequenceContainer
  , finalizeOrdinaryShape
  ) where

import Control.Monad (guard)
import Data.Foldable (toList)
import Data.Functor.Identity (Identity (..))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe, listToMaybe)
import Data.Sequence ((><))
import Data.Sequence qualified as Seq
import Data.Traversable (mapAccumL)
import DatraLanguage.AST
  ( DependentDeclaration
  , DependentDeclarationBody (..)
  , Expression (..)
  , dependentDeclarationBody
  , dependentDeclarationHead
  , dependentDeclarationIsLet
  , expansionFrom
  , sequenceFrom
  , traverseDependentDeclaration
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt)
  , contextualSurfaceName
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
import DatraLanguage.SlotIndex (indexTraversable)
import DatraTypes
  ( BinderName
  , EvaluationIdentity
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , rootEvaluationIdentity
  )
import DatraTypes.Evaluation (SyntaxEvaluator, observeSyntaxExpression)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration (..))
import Evaluation.Scope (isolatedScopeAt, sourceDependentDeclarationBinding)
import Evaluation.Scope.Contextual (extendContextualScopeWithDeclarations)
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
  , ReadySlot (..)
  , RewriteHoles (HoleDone)
  , RewriteTree (..)
  , SingleChildFrame (CaptureFrame)
  , SlotCell (..)
  , SlotDeferredWork (..)
  , SlotPublication (..)
  , SlotSpliceability (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , collectRewriteHoles
  , fillRewriteHoles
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

data MaybeThenSlots a = MaybeThenSlots !a !a
  deriving (Functor, Foldable, Traversable)

data ExpressionContainerPlan where
  LeafExpression :: Expression -> ExpressionContainerPlan
  ScopedContainer :: Expression -> Expression -> ExpressionContainerPlan
  SpliceableContainer
    :: ContainerSpec []
    -> Expression
    -> [(SlotSpliceability, Expression)]
    -> ExpressionContainerPlan
  MultiSlotContainer
    :: Traversable f
    => ContainerSpec f
    -> f (SlotSpliceability, Expression)
    -> ExpressionContainerPlan

sequenceEntrySpliceability :: Expression -> SlotSpliceability
sequenceEntrySpliceability expr
  | isGroupedSyntax expr = SlotOpaque
  | otherwise = SlotSpliceable

sequenceSlotEntry :: Expression -> (SlotSpliceability, Expression)
sequenceSlotEntry expr = (sequenceEntrySpliceability expr, expr)

continuationSequenceContainer
  :: OutcomeSelection
  -> [Expression]
  -> (ContainerSpec [], [(SlotSpliceability, Expression)])
continuationSequenceContainer selection entries =
  (sequenceContainerSpec SequenceOpen selection, map sequenceSlotEntry entries)

data SequenceResultMode
  = SequenceOpen
  | SequenceTerminated

classifyExpressionContainer :: Expression -> StackM ExpressionContainerPlan
classifyExpressionContainer expr
  | Just inner <- openSyntaxGroup expr =
      pure (MultiSlotContainer (groupContainerSpec inner) (Identity (SlotOpaque, inner)))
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
  DeclarationExpression declaration -> do
    eval <- askEvaluator
    headId <- freshIdentity
    rhsId <- freshIdentity
    pure (MultiSlotContainer
      (declarationContainerSpec eval headId rhsId declaration)
      (fmap (SlotOpaque,) declaration))
  MaybeThen left right -> do
    bodyIdent <- freshIdentity
    pure (MultiSlotContainer
      (maybeThenContainerSpec expr bodyIdent)
      (MaybeThenSlots (SlotOpaque, left) (SlotOpaque, right)))
  _ ->
    let holes = collectRewriteHoles expr
    in pure $ case holes of
         HoleDone _ -> LeafExpression expr
         _ ->
           let spec
                 | expressionPropagatesNamedBindings expr = namedPropagatingContainerSpec expr
                 | otherwise = plainContainerSpec expr
           in MultiSlotContainer spec (fmap (SlotOpaque,) holes)

expressionPropagatesNamedBindings :: Expression -> Bool
expressionPropagatesNamedBindings expr = case expr of
  ArgumentativeMap {} -> True
  MapConcatenation {} -> True
  FunctionTypeExpression {} -> True
  FunctionApplication {} -> True
  _ -> False

-- ---------------------------------------------------------------------------
-- Sequence / block container specification (variable-length, spliceable)
-- ---------------------------------------------------------------------------

sequenceContainerSpec :: SequenceResultMode -> OutcomeSelection -> ContainerSpec []
sequenceContainerSpec resultMode selection = ContainerSpec
  { containerAnalyzeSlots = analyzeSequenceSlots
  , containerSlotCanPublish = const True
  , containerSlotBindings = namedBindingsFor
  , containerProvisionalPublications = const []
  , containerFinalize = finalizeSequence resultMode selection
  , containerSpeculation = Just sequenceSpeculation
  , containerLineSplice = Just (SequenceLineSplice sequenceEntrySpliceability)
  }

-- | Tie all ready publications in one linear pass and derive both the per-slot
-- scope list and the indexed 'SlotPublication' list from that single tie.
analyzeSequenceSlots
  :: Scope
  -> [SlotCell]
  -> ([Scope], [(ContainerSlotIndex, SlotPublication)])
analyzeSequenceSlots baseScope cells =
  let indexedPubs =
        [ (idx, pub)
        | (idx, CellVisited slot) <- toList (indexTraversable cells)
        , ReadyTree outcome _ <- [slotTree slot]
        , pub <- outcomePublishedDeclarations outcome
        ]
      tied = tieFrameDeclarations baseScope (map snd indexedPubs)
      scopes = buildScopes [] tied Seq.empty cells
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
  in (scopes, publications)
  where
    consumeTied pubs seenRev remTied = foldl' step (seenRev, remTied) pubs
      where
        step (s, x : xs) _ = (x : s, xs)
        step pair _ = pair

    buildScopes _ _ _ [] = []
    buildScopes seenRev remTied prefixBindings (cell : rest) =
      let slotScope = extendNamedBindings (toList prefixBindings)
            (frameLayerScopeAt baseScope seenRev remTied)
      in case cell of
        CellVisited slot
          | ReadyTree outcome _ <- slotTree slot ->
              let (seenRev', remTied') =
                    consumeTied (outcomePublishedDeclarations outcome) seenRev remTied
                  nextBindings = prefixBindings >< Seq.fromList (slotBindings slot)
              in slotScope : buildScopes seenRev' remTied' nextBindings rest
        _ -> slotScope : buildScopes seenRev remTied prefixBindings rest

collectSlotEffects :: [ReadySlot] -> [RewriteDeclarationEffect]
collectSlotEffects = concatMap (outcomeDeclarationEffects . outcomeDeclarations . readySlotOutcome)

finalizeSequence
  :: SequenceResultMode
  -> OutcomeSelection
  -> FinalizeMode
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ReadySlot]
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

sequenceSpeculation :: ContainerSpeculation []
sequenceSpeculation = SequenceSpeculation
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
  -> DependentDeclaration Expression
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
-- Typed DependentDeclaration container (bidirectional @ContextualIt@ waking)
-- ---------------------------------------------------------------------------

declarationRhsSlot :: DependentDeclaration a -> a
declarationRhsSlot decl = case dependentDeclarationBody decl of
  DeclaredType ann -> ann
  DeclaredValue val -> val
  DeclaredTypedValue _ val -> val

declarationContainerSpec
  :: SyntaxEvaluator
  -> EvaluationIdentity
  -> EvaluationIdentity
  -> DependentDeclaration Expression
  -> ContainerSpec DependentDeclaration
declarationContainerSpec eval headId rhsId declaration = ContainerSpec
  { containerAnalyzeSlots = analyzeDeclarationSlots eval headId rhsId (dependentDeclarationHead declaration)
  , containerSlotCanPublish = \idx -> idx == headIdx || idx == rhsIdx
  , containerSlotBindings = \_ _ _ -> []
  , containerProvisionalPublications = \synthOcc -> [provisionalPublicationFor synthOcc declaration]
  , containerFinalize = \_ -> finalizeNonPublishing
      (DeclarationExpression declaration)
      (DeclarationExpression . fmap readySlotExpr)
  , containerSpeculation = Nothing
  , containerLineSplice = Nothing
  }
  where
    indexed = indexTraversable declaration
    headIdx = fst (dependentDeclarationHead indexed)
    rhsIdx = fst (declarationRhsSlot indexed)

analyzeDeclarationSlots
  :: SyntaxEvaluator
  -> EvaluationIdentity
  -> EvaluationIdentity
  -> Expression
  -> Scope
  -> DependentDeclaration SlotCell
  -> (DependentDeclaration Scope, [(ContainerSlotIndex, SlotPublication)])
analyzeDeclarationSlots eval headId rhsId origHead baseScope declCells =
  (scopes, publications)
  where
    indexed = indexTraversable declCells
    (headIdx, headCell) = dependentDeclarationHead indexed
    (rhsIdx, rhsCell) = declarationRhsSlot indexed

    readyCellExpr (CellVisited (ContainerSlot _ (ReadyTree outcome _) _ _)) =
      Just (outcomeExpression outcome)
    readyCellExpr _ = Nothing

    headReady = readyCellExpr headCell
    rhsReady = readyCellExpr rhsCell
    pendingIt = Left (UnknownIdentifier (contextualSurfaceName ContextualIt))

    headVal = maybe pendingIt (observeSyntaxExpression eval headScope) headReady
    rhsVal = maybe pendingIt (observeSyntaxExpression eval rhsScope) rhsReady

    (headScope, headItDecls) = extendContextualScopeWithDeclarations ContextualIt rhsVal
      (enterDependentDeclarationScope headId baseScope)
    (rhsItScope, rhsItDecls) = extendContextualScopeWithDeclarations ContextualIt headVal
      (enterDependentDeclarationScope rhsId baseScope)
    rhsScope = bindDeclarationCaptureParameters (fromMaybe origHead headReady) rhsItScope

    scopes = runIdentity $ traverseDependentDeclaration
      (const (Identity headScope))
      (const (Identity rhsScope))
      (const (Identity rhsScope))
      declCells

    publications =
      [ (headIdx, SlotPublication (scopedDeclarationOccurrence s) s (/= headIdx))
      | Just _ <- [headReady]
      , s <- rhsItDecls
      ]
      <> [ (rhsIdx, SlotPublication (scopedDeclarationOccurrence s) s (== headIdx))
         | Just _ <- [rhsReady]
         , s <- headItDecls
         ]

-- ---------------------------------------------------------------------------
-- Fixed-shape non-publishing AST containers (zero rebuilding)
-- ---------------------------------------------------------------------------

nonPublishingContainerSpec
  :: (Scope -> f SlotCell -> f Scope)
  -> (SyntaxEvaluator -> Scope -> RewriteOutcome -> [(BinderName, InterpretedValue)])
  -> Maybe (DependentDeclaration Expression)
  -> (Scope -> Maybe DeclarationOccurrence -> [CandidateRejection] -> f ReadySlot -> StackM (RewriteTree, [[ParentFrame] -> SlotDeferredWork]))
  -> ContainerSpec f
nonPublishingContainerSpec analyzeScopes slotBindings maybeDecl finalize = ContainerSpec
  { containerAnalyzeSlots = \baseScope cells -> (analyzeScopes baseScope cells, [])
  , containerSlotCanPublish = const False
  , containerSlotBindings = slotBindings
  , containerProvisionalPublications = maybe (const []) (\decl synthOcc -> [provisionalPublicationFor synthOcc decl]) maybeDecl
  , containerFinalize = \_ -> finalize
  , containerSpeculation = Nothing
  , containerLineSplice = Nothing
  }

finalizeNonPublishing
  :: Expression
  -> (f ReadySlot -> Expression)
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> f ReadySlot
  -> StackM (RewriteTree, [[ParentFrame] -> SlotDeferredWork])
finalizeNonPublishing effectOrigExpr buildExpr baseScope maybeOcc rejections allSlots = do
  eval <- askEvaluator
  raw <- liftEither (finalizeOrdinary (buildExpr allSlots))
  occ <- maybe freshOccurrence pure maybeOcc
  let (finalOutcome, finalRejections) = finalizeNodeEffects eval baseScope effectOrigExpr occ raw rejections
  pure (ReadyTree finalOutcome finalRejections, [])

-- | Boundary-opening 1-slot container for explicit parenthesized grouping
-- @(inner)@. Opens the surface group on descent and returns the already-
-- finalized interior without re-wrapping, ensuring zero 'SyntaxGroup' nodes
-- survive into evaluation.
groupContainerSpec :: Expression -> ContainerSpec Identity
groupContainerSpec innerOrig =
  nonPublishingContainerSpec
    (\baseScope _ -> Identity baseScope)
    (\_ _ _ -> [])
    (dependentDeclaration innerOrig)
    (finalizeNonPublishing innerOrig (unwrapGroup . readySlotExpr . runIdentity))
  where
    unwrapGroup expr = case openTerminatedSequence expr of
      Just items -> sequenceFrom AtlasMap (NonEmpty.toList items)
      Nothing -> expr

maybeThenContainerSpec :: Expression -> EvaluationIdentity -> ContainerSpec MaybeThenSlots
maybeThenContainerSpec origExpr bodyIdent =
  nonPublishingContainerSpec
    (\baseScope _ -> MaybeThenSlots baseScope (enterDependentDeclarationScope bodyIdent baseScope))
    (\_ _ _ -> [])
    Nothing
    (finalizeNonPublishing origExpr (\(MaybeThenSlots l r) -> MaybeThen (readySlotExpr l) (readySlotExpr r)))

plainContainerSpec :: Expression -> ContainerSpec (RewriteHoles Expression)
plainContainerSpec origExpr =
  nonPublishingContainerSpec
    (\baseScope cells -> fmap (const baseScope) cells)
    (\_ _ _ -> [])
    (dependentDeclaration origExpr)
    (finalizeNonPublishing origExpr (finalizeOrdinaryShape . fillRewriteHoles . fmap readySlotExpr))

namedPropagatingContainerSpec :: Expression -> ContainerSpec (RewriteHoles Expression)
namedPropagatingContainerSpec origExpr =
  nonPublishingContainerSpec
    (\baseScope cells -> snd (mapAccumL (step baseScope) Seq.empty cells))
    namedBindingsFor
    Nothing
    (finalizeNonPublishing origExpr (finalizeOrdinaryShape . fillRewriteHoles . fmap readySlotExpr))
  where
    step baseScope prefixBindings cell =
      let slotScope = extendNamedBindings (toList prefixBindings) baseScope
          nextBindings = case cell of
            CellVisited slot | ReadyTree {} <- slotTree slot ->
              prefixBindings >< Seq.fromList (slotBindings slot)
            _ -> prefixBindings
      in (nextBindings, slotScope)

-- ---------------------------------------------------------------------------
-- Pure structural container extraction
-- ---------------------------------------------------------------------------

readySlotExpr :: ReadySlot -> Expression
readySlotExpr = outcomeExpression . readySlotOutcome

sequenceExpression :: SequenceResultMode -> [ReadySlot] -> Expression
sequenceExpression resultMode allSlots =
  let members = concatMap finalizedSequenceExpressions allSlots
  in case resultMode of
    SequenceOpen -> sequenceFrom AtlasMap members
    SequenceTerminated -> maybe (AtlasMap []) terminatedSequence (NonEmpty.nonEmpty members)

flattenSequenceExpression :: Expression -> [Expression]
flattenSequenceExpression (AtlasMap inner) = inner
flattenSequenceExpression other = [other]

finalizedSequenceExpressions :: ReadySlot -> [Expression]
finalizedSequenceExpressions (ReadySlot spliceability outcome) =
  case spliceability of
    SlotOpaque -> [outcomeExpression outcome]
    SlotSpliceable -> flattenSequenceExpression (outcomeExpression outcome)

finalizeOrdinaryShape :: Expression -> Expression
finalizeOrdinaryShape expressionValue = case lowerSurfaceReverseInfix expressionValue of
  AtlasMap members -> sequenceFrom AtlasMap members
  MapExpansion left right -> expansionFrom left right
  lowered -> lowered
