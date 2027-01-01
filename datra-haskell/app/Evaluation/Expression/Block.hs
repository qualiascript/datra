-- | Single authority for @ExpressionBlock@ construction, live-vs-closed
-- resolution, closed-block capture replay, and explicit block execution.
module Evaluation.Expression.Block
  ( BlockEntryTag
  , BlockEntrySlot
  , BlockFrameMode (..)
  , blockClosureTargetFor
  , constructExpressionBlock
  , makeOpenExpressionBlock
  , resolveExpressionBlock
  , installResolvedBlock
  , executeExpressionBlockM
  , executeExpressionBlockWithImportsM
  ) where

import Control.Applicative ((<|>))
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, modify', runStateT, state)
import DatraLanguage.AST (Expression (..))
import DatraLanguage.ContextualDeclaration (ContextualRole)
import DatraLanguage.DependentDeclaration
  ( BlockAdmission (AdmittedBlockEntry)
  , admitBlockDeclaration
  , admitBlockExpression
  )
import DatraLanguage.SlotIndex (SlotIndex, indexedSlots)
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , admitBlockFrameM
  , askScope
  , captureEval
  , evalExpression
  , freshEvalIdentity
  , inEvalContext
  , installBlockThisM
  , liftEitherEval
  , withEvalScope
  )
import DatraTypes.Scope (BlockEntry, DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Closure
  ( BlockClosureTarget (..)
  , closeExpressionBlockWithRoles
  )
import Evaluation.Scope
  ( enterScopeM
  , extendClosedBlockInputs
  , extendStrictImports
  , handoffScopeValue
  , pushLocalDeclarationGroup
  , rebindScopeActivation
  , reserveDeclarationOccurrences
  , scopeEvaluationIdentity
  )
import Evaluation.Scope.Contextual (isolateContextualScope)
import Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , frameLayerScopeAt
  , installUncheckedDeclarationGroup
  , installUncheckedDeclarationScope
  , tieFrameDeclarations
  )
import Evaluation.Scope.Lookup (SelectMember)

data BlockEntryTag
type BlockEntrySlot = SlotIndex BlockEntryTag

-- | Whether installing a resolved block runs full pairwise admission and
-- installs contextual @this@, or installs an unchecked provisional frame
-- (used only during recursive declaration head seeding).
data BlockFrameMode
  = AdmittedBlockFrame
  | UncheckedBlockFrame

data BlockSlot
  = PendingBlockSlot !DeclarationOccurrence !BlockEntrySlot !Expression
  | ResolvedBlockSlot !DeclarationPublication

data ResolutionPassState = ResolutionPassState
  { passSeenRev :: ![(DeclarationPublication, ScopedDependentDeclaration)]
  , passRemainingTied :: ![(DeclarationPublication, ScopedDependentDeclaration)]
  , passProgressed :: !Bool
  , passFirstError :: !(Maybe InterpretingError)
  }

-- | Build a 'BlockClosureTarget' directly from a resolved block origin,
-- preserving shared-vs-split scope structure.
blockClosureTargetFor :: EvaluatedExpressionBlockOrigin -> BlockClosureTarget
blockClosureTargetFor origin = BlockClosureTarget
  { blockClosureScopes = blockOriginScopes origin
  , blockClosureDeclarations = blockOriginDeclarations origin
  , blockClosureResult = blockOriginResult origin
  }

-- | Normalize a pair of captured @(declarationsScope, resultScope)@ into a
-- structural 'BlockScopes' value at the single block-construction boundary.
makeBlockScopes
  :: [BlockEntry Expression]
  -> Scope
  -> Scope
  -> BlockScopes Scope
makeBlockScopes declarations declarationScope resultScope
  | null declarations
      || scopeEvaluationIdentity declarationScope == scopeEvaluationIdentity resultScope =
      SharedBlockScope resultScope
  | otherwise = SplitBlockScopes declarationScope resultScope

-- | Construct an 'EvaluatedExpressionBlock' from captured @(Scope, Expression)@
-- slots (yield-only or block+yield), resolving declaration-producing entries
-- lazily and attaching a lazy structural closure for cross-scope replay and
-- equality.
constructExpressionBlock
  :: SelectMember
  -> [(Scope, Expression)]
  -> EvalM InterpretedValue
constructExpressionBlock select prepared = do
  entryId <- freshEvalIdentity
  evaluateEntry <- captureEval (\(slot, entryScope, entry) ->
    inEvalContext (slotEvaluationIdentity slot entryId) entryScope (evalExpression entry))
  (scopes, declarations, resultExpr) <- liftEitherEval $ case prepared of
    [(resultScope, result)] ->
      Right (SharedBlockScope resultScope, [], result)
    [(blockScope, block), (resultScope, result)] -> do
      declarations <- capturedBlockDeclarations
        (\slot s e -> evaluateEntry (slot, s, e)) blockScope block
      Right (makeBlockScopes declarations blockScope resultScope, declarations, result)
    _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  let origin = makeExpressionBlockOrigin scopes declarations resultExpr
  pure (makeEvaluatedExpressionBlockValue (closeOriginBlock [] select origin))

closeOriginBlock
  :: [ContextualRole]
  -> SelectMember
  -> EvaluatedExpressionBlockOrigin
  -> EvaluatedExpressionBlock
closeOriginBlock roles select origin =
  let lazyClosure = either (const Nothing) id
        (closeExpressionBlockWithRoles roles select (blockClosureTargetFor origin))
  in makeLiveExpressionBlock origin lazyClosure

-- | Construct an open declaration-rule 'EvaluatedExpressionBlock' over @scope@
-- with locally bound contextual @roles@ (e.g. @[ContextualIt]@).
makeOpenExpressionBlock
  :: [ContextualRole]
  -> SelectMember
  -> Scope
  -> Expression
  -> EvaluatedExpressionBlock
makeOpenExpressionBlock roles select scope expr =
  closeOriginBlock roles select
    (makeExpressionBlockOrigin (SharedBlockScope scope) [] expr)

capturedBlockDeclarations
  :: (BlockEntrySlot -> Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Expression
  -> Either InterpretingError [BlockEntry Expression]
capturedBlockDeclarations evaluateEntry blockScope block = do
  let entries = indexedSlots (blockEntries block)
      (allocated, allocatedEntries) = reserveDeclarationOccurrences entries blockScope
  initial <- traverse classify allocatedEntries
  resolveAll allocated initial
  where
    classify (occ, (slot, entry)) = case admitBlockExpression entry of
      Nothing -> Right (PendingBlockSlot occ slot entry)
      Just (AdmittedBlockEntry admitted) -> Right (ResolvedBlockSlot (DeclarationPublication occ admitted))
      Just _ -> Left OperationHasNoEffect

    resolveAll baseScope slots
      | all isResolved slots = pure [publicationEntry pub | ResolvedBlockSlot pub <- slots]
      | otherwise = do
          let resolvedPubs = [pub | ResolvedBlockSlot pub <- slots]
              tied = tieFrameDeclarations baseScope resolvedPubs
              initialPass = ResolutionPassState [] tied False Nothing
          (nextSlots, finalPass) <- runStateT (traverse (stepSlot baseScope) slots) initialPass
          if passProgressed finalPass
            then resolveAll baseScope nextSlots
            else maybe (Left OperationHasNoEffect) Left (passFirstError finalPass)

    isResolved ResolvedBlockSlot {} = True
    isResolved PendingBlockSlot {} = False

    stepSlot
      :: Scope
      -> BlockSlot
      -> StateT ResolutionPassState (Either InterpretingError) BlockSlot
    stepSlot _ slot@(ResolvedBlockSlot _) = do
      modify' $ \st -> case passRemainingTied st of
        entry : remaining -> st
          { passSeenRev = entry : passSeenRev st
          , passRemainingTied = remaining
          }
        [] -> st
      pure slot
    stepSlot baseScope slot@(PendingBlockSlot occ idxSlot entry) = do
      slotScope <- state (\st -> (frameLayerScopeAt baseScope (passSeenRev st) (passRemainingTied st), st))
      case evaluateEntry idxSlot slotScope entry of
        Right value -> case interpretedDeclarationExpression value of
          Just decl
            | AdmittedBlockEntry admitted <- admitBlockDeclaration decl -> do
                modify' (\st -> st { passProgressed = True })
                pure (ResolvedBlockSlot (DeclarationPublication occ admitted))
          _ -> lift (Left OperationHasNoEffect)
        Left err -> do
          modify' (\st -> st { passFirstError = passFirstError st <|> Just err })
          pure slot

    blockEntries (AtlasMap entries) = entries
    blockEntries entry = [entry]

-- | Reconstruct the captured declaration scope for a closed expression block
-- while preserving only contextual layers from the ambient scope.
replayClosedBlockScope
  :: EvaluationIdentity
  -> Scope
  -> EvaluatedExpressionBlockClosure
  -> Scope
replayClosedBlockScope identity scope closure =
  installUncheckedDeclarationScope
    identity
    closedInputs
    (expressionBlockCapturedDeclarations (blockClosureSource closure))
  where
    isolated = isolateContextualScope (blockClosureProviders closure) scope
    closedInputs = extendClosedBlockInputs (blockClosureInputs closure) isolated

-- | Total resolution of an 'EvaluatedExpressionBlock' to its live origin:
-- live blocks pass through unchanged (@id@), while detached closed blocks
-- replay their captured declarations into a single 'SharedBlockScope'.
resolveExpressionBlock
  :: EvaluationIdentity
  -> Scope
  -> EvaluatedExpressionBlock
  -> EvaluatedExpressionBlockOrigin
resolveExpressionBlock identity scope =
  foldEvaluatedExpressionBlock id fromClosure
  where
    fromClosure closure =
      let block = blockClosureSource closure
          capturedScope = replayClosedBlockScope identity scope closure
      in makeExpressionBlockOrigin
          (SharedBlockScope capturedScope)
          (expressionBlockBodyDeclarations block)
          (expressionBlockResultExpression block)

-- | Single unified block-frame installer shared by standalone block execution,
-- function bodies, and provisional callable seeding.
installResolvedBlock
  :: BlockFrameMode
  -> EvaluatedExpressionBlockOrigin
  -> Scope
  -> EvalM Scope
installResolvedBlock mode resolved resultBase =
  case blockOriginScopes resolved of
    SharedBlockScope _ ->
      snd <$> admitFrame resultBase decls
    SplitBlockScopes declsScope _ -> do
      declsBase <- enterScopeM declsScope
      (admittedGroup, _) <- admitFrame declsBase decls
      withThis <- installThis admittedGroup resultBase
      pure (pushLocalDeclarationGroup admittedGroup withThis)
  where
    decls = blockOriginDeclarations resolved
    admitFrame base entries = case mode of
      AdmittedBlockFrame -> admitBlockFrameM base entries
      UncheckedBlockFrame -> do
        frameId <- freshEvalIdentity
        pure (installUncheckedDeclarationGroup frameId base entries)
    installThis group target = case mode of
      AdmittedBlockFrame -> installBlockThisM group target
      UncheckedBlockFrame -> pure target

executeExpressionBlockM :: EvaluatedExpressionBlock -> EvalM InterpretedValue
executeExpressionBlockM = executeExpressionBlockWithImportsM []

executeExpressionBlockWithImportsM
  :: [InterpretedValue]
  -> EvaluatedExpressionBlock
  -> EvalM InterpretedValue
executeExpressionBlockWithImportsM strictImports evaluatedBlock = do
  scope <- askScope
  replayId <- freshEvalIdentity
  let resolved = resolveExpressionBlock replayId scope evaluatedBlock
      withImports s
        | null strictImports = s
        | otherwise = extendStrictImports strictImports s
      importedResolved = case blockOriginScopes resolved of
        SharedBlockScope s ->
          makeExpressionBlockOrigin (SharedBlockScope (withImports s))
            (blockOriginDeclarations resolved)
            (blockOriginResult resolved)
        SplitBlockScopes declsScope resultScope ->
          makeExpressionBlockOrigin
            (SplitBlockScopes (withImports declsScope) (withImports resultScope))
            (blockOriginDeclarations resolved)
            (blockOriginResult resolved)
  liveBase <- enterScopeM
    (rebindScopeActivation scope (blockResultScope (blockOriginScopes importedResolved)))
  completed <- installResolvedBlock AdmittedBlockFrame importedResolved liveBase
  result <- withEvalScope completed (evalExpression (blockOriginResult importedResolved))
  pure (handoffScopeValue completed result)
