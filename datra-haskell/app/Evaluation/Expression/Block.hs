-- | Single authority for @ExpressionBlock@ construction, live-vs-closed
-- resolution, closed-block capture replay, and explicit block execution.
module Evaluation.Expression.Block
  ( BlockEntryTag
  , BlockEntrySlot
  , BlockFrameAdmitter (..)
  , uncheckedBlockFrameAdmitter
  , blockClosureTargetFor
  , constructExpressionBlock
  , resolveExpressionBlock
  , installResolvedBlock
  , executeExpressionBlockAt
  ) where

import Control.Applicative ((<|>))
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression (..)
  , dependentDeclarationIsValid
  )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraLanguage.SlotIndex (SlotIndex, indexedSlots)
import DatraTypes
import DatraTypes.Closure (Resolver)
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter)
import DatraTypes.Scope (DeclarationGroup, Scope)
import Evaluation.Closure (BlockClosureTarget (..), closeExpressionBlockWith)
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

-- | Authority for admitting a block's declarations into its defining scope
-- and attaching the block's contextual @this@ onto the result scope.
data BlockFrameAdmitter = BlockFrameAdmitter
  { admitBlockFrame
      :: Scope
      -> [DependentDeclaration Expression Expression]
      -> Either InterpretingError (DeclarationGroup, Scope)
  , installBlockThis :: DeclarationGroup -> Scope -> Scope
  }

uncheckedBlockFrameAdmitter :: BlockFrameAdmitter
uncheckedBlockFrameAdmitter = BlockFrameAdmitter
  { admitBlockFrame = \base decls ->
      let declsId :& _ = forkIdentities (scopeEvaluationIdentity base)
      in Right (installUncheckedDeclarationGroup declsId base decls)
  , installBlockThis = \_ scope -> scope
  }

-- | Build a 'BlockClosureTarget' directly from a resolved block origin,
-- preserving shared-vs-split scope structure via 'Functor'.
blockClosureTargetFor
  :: (Scope -> Resolver effect)
  -> EvaluatedExpressionBlockOrigin
  -> BlockClosureTarget effect
blockClosureTargetFor resolve origin = BlockClosureTarget
  { blockClosureScopes = fmap resolve (blockOriginScopes origin)
  , blockClosureDeclarations = blockOriginDeclarations origin
  , blockClosureResult = blockOriginResult origin
  }

-- | Normalize a pair of captured @(declarationsScope, resultScope)@ into a
-- structural 'BlockScopes' value at the single block-construction boundary.
makeBlockScopes
  :: [DependentDeclaration Expression Expression]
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
  :: (BlockEntrySlot -> Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> (Scope -> Resolver (Either InterpretingError))
  -> [(Scope, Expression)]
  -> Either InterpretingError InterpretedValue
constructExpressionBlock evaluateEntry resolve prepared = do
  (scopes, declarations, resultExpr) <- case prepared of
    [(resultScope, result)] ->
      Right (SharedBlockScope resultScope, [], result)
    [(blockScope, block), (resultScope, result)] -> do
      declarations <- capturedBlockDeclarations evaluateEntry blockScope block
      Right (makeBlockScopes declarations blockScope resultScope, declarations, result)
    _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  let origin = makeExpressionBlockOrigin scopes declarations resultExpr
      lazyClosure = either (const Nothing) id
        (closeExpressionBlockWith (blockClosureTargetFor resolve origin))
  pure (makeEvaluatedExpressionBlockValue
    (makeLiveExpressionBlock origin lazyClosure))

capturedBlockDeclarations
  :: (BlockEntrySlot -> Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Expression
  -> Either InterpretingError [DependentDeclaration Expression Expression]
capturedBlockDeclarations evaluateEntry blockScope block = do
  let entries = indexedSlots (blockEntries block)
      (allocated, allocatedEntries) = reserveDeclarationOccurrences entries blockScope
  initial <- traverse classify allocatedEntries
  resolveAll allocated initial
  where
    classify (occ, (slot, entry)) = case dependentDeclaration entry of
      Just decl
        | dependentDeclarationIsValid decl ->
            Right (Right (DeclarationPublication occ decl))
        | otherwise -> Left OperationHasNoEffect
      Nothing -> Right (Left (occ, slot, entry))

    resolveAll baseScope slots
      | null [() | Left _ <- slots] =
          pure [publicationDeclaration pub | Right pub <- slots]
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
            Just decl | dependentDeclarationIsValid decl -> do
              let pub = DeclarationPublication occ decl
              (_, firstErr, restSlots) <- pass baseScope seenRev remTied rest
              Right (True, firstErr, Right pub : restSlots)
            _ -> Left OperationHasNoEffect
          Left err -> do
            (progressed, restErr, restSlots) <- pass baseScope seenRev remTied rest
            Right (progressed, Just err <|> restErr, Left (occ, idxSlot, entry) : restSlots)

    blockEntries (SyntaxBoundary inner) = blockEntries inner
    blockEntries (AtlasMap entries) = entries
    blockEntries (MapSequence entries) = entries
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
  :: BlockFrameAdmitter
  -> EvaluationIdentity
  -> EvaluatedExpressionBlockOrigin
  -> Scope
  -> Either InterpretingError Scope
installResolvedBlock admitter declsId resolved resultBase =
  case blockOriginScopes resolved of
    SharedBlockScope _ ->
      snd <$> admitBlockFrame admitter resultBase decls
    SplitBlockScopes declsScope _ -> do
      let declsBase = enterScope declsId genericContinuationHandoff declsScope
      (admittedGroup, _) <- admitBlockFrame admitter declsBase decls
      pure (pushLocalDeclarationGroup admittedGroup
        (installBlockThis admitter admittedGroup resultBase))
  where
    decls = blockOriginDeclarations resolved

executeExpressionBlockAt
  :: ScopedInterpreter
  -> BlockFrameAdmitter
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
executeExpressionBlockAt interpret admitter
    identity scope resolving evaluatedBlock = do
  let replayId :& resultScopeId :& declsScopeId :& resultId :& _ = forkIdentities identity
      resolved = resolveExpressionBlock replayId scope evaluatedBlock
      liveBase = enterScope resultScopeId genericContinuationHandoff
        (rebindScopeActivation scope (blockResultScope (blockOriginScopes resolved)))
  completed <- installResolvedBlock admitter declsScopeId resolved liveBase
  result <- interpret resultId completed resolving
    (blockOriginResult resolved)
  pure (handoffScopeValue completed result)
