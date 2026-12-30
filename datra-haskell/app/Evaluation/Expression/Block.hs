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
  ) where

import Control.Applicative ((<|>))
import DatraLanguage.AST
  ( Expression (..)
  )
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
  , askIdentity
  , askScope
  , captureEval
  , evalExpression
  , inEvalContext
  , installBlockThisM
  , liftEitherEval
  )
import DatraTypes.Scope (BlockEntry, Scope)
import Evaluation.Closure
  ( BlockClosureTarget (..)
  , closeExpressionBlockWithRoles
  )
import Evaluation.Scope.Static (StaticScopeContext)
import Evaluation.Scope
  ( enterScope
  , extendClosedBlockInputs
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
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)

data BlockEntryTag
type BlockEntrySlot = SlotIndex BlockEntryTag

-- | Whether installing a resolved block runs full pairwise admission and
-- installs contextual @this@, or installs an unchecked provisional frame
-- (used only during recursive declaration head seeding).
data BlockFrameMode
  = AdmittedBlockFrame
  | UncheckedBlockFrame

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
  :: StaticScopeContext
  -> [(Scope, Expression)]
  -> EvalM InterpretedValue
constructExpressionBlock staticCtx prepared = do
  entryId <- askIdentity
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
  pure (makeEvaluatedExpressionBlockValue (closeOriginBlock [] staticCtx origin))

closeOriginBlock
  :: [ContextualRole]
  -> StaticScopeContext
  -> EvaluatedExpressionBlockOrigin
  -> EvaluatedExpressionBlock
closeOriginBlock roles staticCtx origin =
  let lazyClosure = either (const Nothing) id
        (closeExpressionBlockWithRoles roles staticCtx (blockClosureTargetFor origin))
  in makeLiveExpressionBlock origin lazyClosure

-- | Construct an open declaration-rule 'EvaluatedExpressionBlock' over @scope@
-- with locally bound contextual @roles@ (e.g. @[ContextualIt]@).
makeOpenExpressionBlock
  :: [ContextualRole]
  -> StaticScopeContext
  -> Scope
  -> Expression
  -> EvaluatedExpressionBlock
makeOpenExpressionBlock roles staticCtx scope expr =
  closeOriginBlock roles staticCtx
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
      Nothing -> Right (Left (occ, slot, entry))
      Just (AdmittedBlockEntry admitted) -> Right (Right (DeclarationPublication occ admitted))
      Just _ -> Left OperationHasNoEffect

    resolveAll baseScope slots
      | null [() | Left _ <- slots] =
          pure [publicationEntry pub | Right pub <- slots]
      | otherwise = do
          let resolvedPubs = [pub | Right pub <- slots]
              tied = tieFrameDeclarations baseScope resolvedPubs
          (progressed, firstErr, nextSlots) <- pass baseScope [] tied slots
          if progressed
            then resolveAll baseScope nextSlots
            else maybe (Left OperationHasNoEffect) Left firstErr

    pass _ _ _ [] = Right (False, Nothing, [])
    pass baseScope seenRev remTied (slot : rest) = case slot of
      Right pub ->
        let (seenRev', remTied') = case remTied of
              entry : remaining -> (entry : seenRev, remaining)
              [] -> (seenRev, [])
        in do
          (progressed, firstErr, restSlots) <- pass baseScope seenRev' remTied' rest
          Right (progressed, firstErr, Right pub : restSlots)
      Left (occ, idxSlot, entry) ->
        let slotScope = frameLayerScopeAt baseScope seenRev remTied
        in case evaluateEntry idxSlot slotScope entry of
          Right value -> case interpretedDeclarationExpression value of
            Just decl
              | AdmittedBlockEntry admitted <- admitBlockDeclaration decl -> do
                  let pub = DeclarationPublication occ admitted
                  (_, firstErr, restSlots) <- pass baseScope seenRev remTied rest
                  Right (True, firstErr, Right pub : restSlots)
            _ -> Left OperationHasNoEffect
          Left err -> do
            (progressed, restErr, restSlots) <- pass baseScope seenRev remTied rest
            Right (progressed, Just err <|> restErr, Left (occ, idxSlot, entry) : restSlots)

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
-- function bodies, and provisional callable seeding. Dispatches structurally
-- on 'BlockScopes': 'SharedBlockScope' admits directly onto @resultBase@
-- (carrying any function @it@ and parameter bindings), while
-- 'SplitBlockScopes' admits declarations in their own lexical home
-- (@declsScope@) and layers the admitted 'DeclarationGroup' plus block @this@
-- onto @resultBase@.
installResolvedBlock
  :: BlockFrameMode
  -> EvaluationIdentity
  -> EvaluatedExpressionBlockOrigin
  -> Scope
  -> EvalM Scope
installResolvedBlock mode declsId resolved resultBase =
  case blockOriginScopes resolved of
    SharedBlockScope _ ->
      snd <$> admitFrame resultBase decls
    SplitBlockScopes declsScope _ -> do
      let declsBase = enterScope declsId genericContinuationHandoff declsScope
      (admittedGroup, _) <- admitFrame declsBase decls
      withThis <- installThis admittedGroup resultBase
      pure (pushLocalDeclarationGroup admittedGroup withThis)
  where
    decls = blockOriginDeclarations resolved
    admitFrame base entries = case mode of
      AdmittedBlockFrame -> admitBlockFrameM base entries
      UncheckedBlockFrame ->
        let frameId :& _ = forkIdentities (scopeEvaluationIdentity base)
        in pure (installUncheckedDeclarationGroup frameId base entries)
    installThis group target = case mode of
      AdmittedBlockFrame -> installBlockThisM group target
      UncheckedBlockFrame -> pure target

executeExpressionBlockM :: EvaluatedExpressionBlock -> EvalM InterpretedValue
executeExpressionBlockM evaluatedBlock = do
  identity <- askIdentity
  scope <- askScope
  let replayId :& resultScopeId :& declsScopeId :& resultId :& _ = forkIdentities identity
      resolved = resolveExpressionBlock replayId scope evaluatedBlock
      liveBase = enterScope resultScopeId genericContinuationHandoff
        (rebindScopeActivation scope (blockResultScope (blockOriginScopes resolved)))
  completed <- installResolvedBlock AdmittedBlockFrame declsScopeId resolved liveBase
  result <- inEvalContext resultId completed (evalExpression (blockOriginResult resolved))
  pure (handoffScopeValue completed result)
