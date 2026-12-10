-- | Single authority for @ExpressionBlock@ construction, live-vs-closed
-- resolution, closed-block capture replay, and explicit block execution.
module Evaluation.Expression.Block
  ( ResolvedExpressionBlock (..)
  , constructExpressionBlock
  , replayClosedBlockScope
  , resolveExpressionBlock
  , executeExpressionBlockAt
  ) where

import Control.Applicative ((<|>))
import Control.Monad (zipWithM)
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression (..)
  , dependentDeclarationIsValid
  )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraTypes
import DatraTypes.Closure (Resolver)
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter)
import DatraTypes.Scope
  ( DeclarationGroup (UncheckedDeclarations)
  , DeclarationLayerImportPolicy (PreferentialImport)
  , Scope (..)
  )
import Evaluation.Closure (BlockClosureTarget (..), closeExpressionBlockWith)
import Evaluation.Scope
  ( extendImportedDependentDeclarations
  , handoffScopeValue
  , reserveDeclarationOccurrences
  , scopeEvaluationIdentity
  )
import Evaluation.Scope.Contextual (isolateContextualScope)
import Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , frameLayerScopeAt
  , installUncheckedDeclarationScope
  , tieFrameDeclarations
  )
import Numeric.Natural (Natural)

type DeclarationScopeInstaller =
  EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope

data ResolvedExpressionBlock = ResolvedExpressionBlock
  { resolvedBlockDeclarationsScope :: Scope
  , resolvedBlockResultScope :: Scope
  , resolvedBlockDeclarations :: [DependentDeclaration Expression Expression]
  , resolvedBlockYielded :: Expression
  }

-- | Construct an 'EvaluatedExpressionBlock' from captured @(Scope, Expression)@
-- slots (yield-only or block+yield), resolving declaration-producing entries
-- lazily and attaching a lazy structural closure for cross-scope replay and
-- equality.
constructExpressionBlock
  :: (Natural -> Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> (Scope -> Resolver (Either InterpretingError))
  -> [(Scope, Expression)]
  -> Either InterpretingError InterpretedValue
constructExpressionBlock evaluateEntry resolve prepared = do
  (declarationScope, declarations, resultScope, yielded) <- case prepared of
    [(resultScope, result)] -> Right (resultScope, [], resultScope, result)
    [(blockScope, block), (resultScope, result)] -> do
      declarations <- capturedBlockDeclarations evaluateEntry blockScope block
      Right (blockScope, declarations, resultScope, result)
    _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  let origin = EvaluatedExpressionBlockOrigin
        { blockOriginDeclarationsScope = declarationScope
        , blockOriginResultScope = resultScope
        , blockOriginDeclarations = declarations
        , blockOriginYielded = yielded
        }
      lazyClosure = either (const Nothing) id
        (closeExpressionBlockWith BlockClosureTarget
          { blockClosureDeclarationsResolver = resolve declarationScope
          , blockClosureResultResolver = resolve resultScope
          , blockClosureDeclarations = declarations
          , blockClosureYielded = yielded
          })
  pure (makeEvaluatedExpressionBlockValue
    (EvaluatedExpressionBlock lazyClosure (Just origin)))

capturedBlockDeclarations
  :: (Natural -> Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Expression
  -> Either InterpretingError [DependentDeclaration Expression Expression]
capturedBlockDeclarations evaluateEntry blockScope block = do
  let entries = blockEntries block
      (allocated, occurrenceAt) = reserveDeclarationOccurrences (length entries) blockScope
  initial <- zipWithM classify [0 ..] (zip entries (map occurrenceAt [0 ..]))
  resolveAll allocated initial
  where
    classify index (entry, occ) = case dependentDeclaration entry of
      Just decl
        | dependentDeclarationIsValid decl ->
            Right (Right (DeclarationPublication occ decl))
        | otherwise -> Left OperationHasNoEffect
      Nothing -> Right (Left (index, entry, occ))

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
      Left (index, entry, occ) ->
        let slotScope = frameLayerScopeAt baseScope seenRev remTied
        in case evaluateEntry index slotScope entry of
          Right value -> case interpretedDeclarationExpression value of
            Just decl | dependentDeclarationIsValid decl -> do
              let pub = DeclarationPublication occ decl
              (_, firstErr, restSlots) <- pass baseScope seenRev remTied rest
              Right (True, firstErr, Right pub : restSlots)
            _ -> Left OperationHasNoEffect
          Left err -> do
            (progressed, restErr, restSlots) <- pass baseScope seenRev remTied rest
            Right (progressed, Just err <|> restErr, Left (index, entry, occ) : restSlots)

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
    closedInputs = extendImportedDependentDeclarations PreferentialImport
      (UncheckedDeclarations (blockClosureInputs closure)) isolated

-- | Resolve an 'EvaluatedExpressionBlock' to its execution scopes and body,
-- preferring its live origin in the same scope and falling back to closed-block
-- capture replay across serialization or detached scopes.
resolveExpressionBlock
  :: EvaluationIdentity
  -> Scope
  -> EvaluatedExpressionBlock
  -> Either InterpretingError ResolvedExpressionBlock
resolveExpressionBlock identity scope evaluatedBlock =
  case evaluatedExpressionBlockOrigin evaluatedBlock of
    Just origin
      | scopeEvaluationIdentity (blockOriginDeclarationsScope origin)
          == scopeEvaluationIdentity (blockOriginResultScope origin) ->
          Right ResolvedExpressionBlock
            { resolvedBlockDeclarationsScope = blockOriginDeclarationsScope origin
            , resolvedBlockResultScope = blockOriginResultScope origin
            , resolvedBlockDeclarations = blockOriginDeclarations origin
            , resolvedBlockYielded = blockOriginYielded origin
            }
    _ -> case evaluatedExpressionBlockClosure evaluatedBlock of
      Nothing -> Left OperationHasNoEffect
      Just closure ->
        let block = blockClosureSource closure
            capturedScope = replayClosedBlockScope identity scope closure
        in Right ResolvedExpressionBlock
            { resolvedBlockDeclarationsScope = capturedScope
            , resolvedBlockResultScope = capturedScope
            , resolvedBlockDeclarations = expressionBlockBodyDeclarations block
            , resolvedBlockYielded = expressionBlockYieldedExpression block
            }

executeExpressionBlockAt
  :: ScopedInterpreter
  -> DeclarationScopeInstaller
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
executeExpressionBlockAt interpret installBody
    identity scope resolving evaluatedBlock = do
  resolved <- resolveExpressionBlock (childEvaluationIdentity 0 identity) scope evaluatedBlock
  let liveBase = (resolvedBlockResultScope resolved)
        { scopeActivation = scopeActivation scope
        , scopeHandoff = scopeHandoff scope
        }
  completed <- installBody
    (childEvaluationIdentity 1 identity) liveBase resolving
    (resolvedBlockDeclarations resolved)
  yielded <- interpret (childEvaluationIdentity 2 identity)
    completed resolving
    (resolvedBlockYielded resolved)
  pure (handoffScopeValue completed yielded)
