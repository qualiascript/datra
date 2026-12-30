-- | Pure structural closure collection over expressions and expression blocks.
-- Captures are executable Datra declarations, not snapshots of an ambient scope.
module Evaluation.Closure
  ( BlockClosureTarget (..)
  , FunctionClosureTarget (..)
  , closeExpressionBlockWithRoles
  , closeFunctionBlock
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, asks, local, runReaderT)
import Control.Monad.Trans.State.Strict (StateT, gets, modify', runStateT, state)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST (Expression (FunctionTypeExpression), ProviderDepth)
import DatraLanguage.ContextualDeclaration (ContextualRole (ContextualIt, ContextualThis))
import DatraLanguage.SlotIndex (advanceSlot, zeroSlot)
import DatraTypes
  ( BlockScopes
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedExpressionBlockClosure
  , EvaluationIdentity
  , FunctionBodyIdentity
  , InterpretingError
  , NonEmptyStringLang
  , blockDeclarationsScope
  , blockResultScope
  , makeBinderName
  , makeClosedBlockBody
  , makeExpressionBlock
  , makeExpressionBlockClosure
  )
import DatraTypes.Scope
  ( BlockEntry
  , DeclarationOccurrence
  , DependentDeclarationBinding
  , OpenedDeclarationProvider (..)
  , Scope
  , ScopedDependentDeclaration
  , blockEntryIsBlockWide
  , scopedDeclarationOccurrence
  )
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( binderPlaceholderBinding
  , scopedDependentDeclarationEntry
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Static
  ( StaticScopeContext
  , StaticWalkHandlers (..)
  , blockEntryPlaceholder
  , emptyWalkScope
  , pushWalkContextuals
  , pushWalkPlaceholders
  , traverseScopedSequence
  , walkStaticBlockEntry
  , walkStaticExpression
  )

data BlockClosureTarget = BlockClosureTarget
  { blockClosureScopes :: !(BlockScopes Scope)
  , blockClosureDeclarations :: [BlockEntry Expression]
  , blockClosureResult :: Expression
  }

data FunctionClosureTarget = FunctionClosureTarget
  { functionClosureSignatureScope :: Scope
  , functionClosureBlock :: BlockClosureTarget
  , functionClosureSelf :: Maybe DeclarationOccurrence
  , functionClosureGenericNames :: [NonEmptyStringLang]
  , functionClosureParameterNames :: [NonEmptyStringLang]
  , functionClosureDomain :: Expression
  , functionClosureCodomain :: Expression
  }

-- | Insertion-ordered unique map keyed by @k@ with O(log n) lookup,
-- insertion, and in-place update, O(1) size, and O(n) first-seen traversal.
data OrderedTable k v = OrderedTable
  { orderedTableEntries :: !(Map k v)
  , orderedTableOrderRev :: ![k]
  }

emptyOrderedTable :: OrderedTable k v
emptyOrderedTable = OrderedTable Map.empty []

nullOrderedTable :: OrderedTable k v -> Bool
nullOrderedTable = Map.null . orderedTableEntries

sizeOrderedTable :: OrderedTable k v -> Int
sizeOrderedTable = Map.size . orderedTableEntries

lookupOrderedTable :: Ord k => k -> OrderedTable k v -> Maybe v
lookupOrderedTable key = Map.lookup key . orderedTableEntries

memberOrderedTable :: Ord k => k -> OrderedTable k v -> Bool
memberOrderedTable key = Map.member key . orderedTableEntries

insertOrderedTable :: Ord k => k -> v -> OrderedTable k v -> OrderedTable k v
insertOrderedTable key value table
  | Map.member key (orderedTableEntries table) = table
  | otherwise = OrderedTable
      (Map.insert key value (orderedTableEntries table))
      (key : orderedTableOrderRev table)

updateOrderedTable :: Ord k => k -> v -> OrderedTable k v -> OrderedTable k v
updateOrderedTable key value table =
  table { orderedTableEntries = Map.insert key value (orderedTableEntries table) }

orderedTableValues :: Ord k => OrderedTable k v -> [v]
orderedTableValues table =
  mapMaybe (`Map.lookup` orderedTableEntries table) (reverse (orderedTableOrderRev table))

data ClosureState = ClosureState
  { closureRequiresLiveScope :: !Bool
  , closureCollected :: !(OrderedTable DeclarationOccurrence (BlockEntry Expression))
  , closureEvaluatedInputs :: !(OrderedTable DeclarationOccurrence ScopedDependentDeclaration)
  , closureOpenedProviders :: !(OrderedTable EvaluationIdentity (ProviderDepth, OpenedDeclarationProvider))
  }

emptyClosureState :: ClosureState
emptyClosureState = ClosureState
  False
  emptyOrderedTable
  emptyOrderedTable
  emptyOrderedTable

type CloseM = ReaderT (Set DeclarationOccurrence) (StateT ClosureState (Either InterpretingError))

getsState :: (ClosureState -> a) -> CloseM a
getsState = lift . gets

modifyState :: (ClosureState -> ClosureState) -> CloseM ()
modifyState = lift . modify'

stateM :: (ClosureState -> (a, ClosureState)) -> CloseM a
stateM = lift . state

markRequiresLiveScope :: CloseM ()
markRequiresLiveScope =
  modifyState (\st -> st { closureRequiresLiveScope = True })

internOpenedProvider :: OpenedDeclarationProvider -> CloseM ProviderDepth
internOpenedProvider opened = stateM $ \st ->
  let key = openedDeclarationProviderIdentity opened
      table = closureOpenedProviders st
  in case lookupOrderedTable key table of
      Just (slot, _) -> (slot, st)
      Nothing ->
        let slot = advanceSlot (sizeOrderedTable table) zeroSlot
        in (slot, st { closureOpenedProviders = insertOrderedTable key (slot, opened) table })

closureHandlers :: StaticScopeContext -> StaticWalkHandlers CloseM
closureHandlers ctx = StaticWalkHandlers
  { onAmbientDeclaration = captureScopedDeclaration ctx
  , onAmbientContextualZero = \_ _ -> markRequiresLiveScope
  , onDynamicContextual = \_ -> markRequiresLiveScope
  , onDynamicBoundary = markRequiresLiveScope
  , onGenericIntroduction = pure ()
  , onUnresolvedBranchCaptures = markRequiresLiveScope
  , onLexicalError = lift . lift . Left
  , onEnclosingProvider = fmap Just . internOpenedProvider
  }

closeFunctionBlock
  :: StaticScopeContext
  -> FunctionClosureTarget
  -> Either InterpretingError (Maybe (FunctionBodyIdentity, [ScopedDependentDeclaration]))
closeFunctionBlock ctx target = do
  ((closedDomain, closedCodomain, closedEntries, closedResult), finalState) <-
    runStateT (runReaderT closeParts initialActive) emptyClosureState
  pure $
    if closureRequiresLiveScope finalState
        || not (nullOrderedTable (closureOpenedProviders finalState))
      then Nothing
      else
        let closedBlock = makeExpressionBlock
              (orderedTableValues (closureCollected finalState))
              closedEntries
              closedResult
            closedSignature = FunctionTypeExpression closedDomain closedCodomain
            bodyIdentity = makeClosedBlockBody closedSignature closedBlock
        in Just (bodyIdentity, orderedTableValues (closureEvaluatedInputs finalState))
  where
    handlers = closureHandlers ctx
    blockTarget = functionClosureBlock target
    initialActive = maybe Set.empty Set.singleton (functionClosureSelf target)
    sigBase = emptyWalkScope (functionClosureSignatureScope target)
    closeParts = do
      let genericPlaceholders = map (binderPlaceholderBinding . makeBinderName)
            (functionClosureGenericNames target)
          paramPlaceholders = map (binderPlaceholderBinding . makeBinderName)
            (functionClosureParameterNames target)
          bodyPlaceholders = genericPlaceholders <> paramPlaceholders
      closedDomain <- walkStaticExpression handlers ctx
        (pushWalkPlaceholders bodyPlaceholders sigBase)
        (functionClosureDomain target)
      -- Runtime codomain evaluation binds only domain generics, not ordinary parameters.
      closedCodomain <- walkStaticExpression handlers ctx
        (pushWalkPlaceholders genericPlaceholders sigBase)
        (functionClosureCodomain target)
      (closedEntries, closedResult) <-
        closeBlock ctx [ContextualIt] bodyPlaceholders blockTarget
      pure (closedDomain, closedCodomain, closedEntries, closedResult)

-- | Close an expression block with optional locally bound contextual roles
-- (e.g. @[ContextualIt]@ for open @it@-dependent declaration rules).
closeExpressionBlockWithRoles
  :: [ContextualRole]
  -> StaticScopeContext
  -> BlockClosureTarget
  -> Either InterpretingError (Maybe EvaluatedExpressionBlockClosure)
closeExpressionBlockWithRoles roles ctx target = do
  ((closedDeclarations, closedResult), finalState) <-
    runStateT (runReaderT (closeBlock ctx roles [] target) Set.empty) emptyClosureState
  pure $
    if closureRequiresLiveScope finalState
      then Nothing
      else Just $ makeExpressionBlockClosure
        (makeExpressionBlock
          (orderedTableValues (closureCollected finalState))
          closedDeclarations
          closedResult)
        (orderedTableValues (closureEvaluatedInputs finalState))
        (map snd (orderedTableValues (closureOpenedProviders finalState)))

closeBlock
  :: StaticScopeContext
  -> [ContextualRole]
  -> [DependentDeclarationBinding]
  -> BlockClosureTarget
  -> CloseM ([BlockEntry Expression], Expression)
closeBlock ctx roles extraPlaceholders target = do
  let handlers = closureHandlers ctx
      prepareScope base =
        pushWalkContextuals (ContextualThis : roles)
          (pushWalkPlaceholders extraPlaceholders (emptyWalkScope base))
      declBase = prepareScope (blockDeclarationsScope (blockClosureScopes target))
      resBase = prepareScope (blockResultScope (blockClosureScopes target))
  (closedEntries, resultPlaceholders) <- traverseScopedSequence
    blockEntryIsBlockWide
    (pure . blockEntryPlaceholder)
    (\introduced entry ->
      walkStaticBlockEntry handlers ctx (pushWalkPlaceholders introduced declBase) entry)
    (blockClosureDeclarations target)
  closedResult <- walkStaticExpression handlers ctx
    (pushWalkPlaceholders resultPlaceholders resBase)
    (blockClosureResult target)
  pure (closedEntries, closedResult)

captureScopedDeclaration :: StaticScopeContext -> ScopedDependentDeclaration -> CloseM ()
captureScopedDeclaration ctx scoped = case scopedDeclarationBinding scoped of
  SourceDeclarationBinding entry ->
    collectSourceDependency ctx
      (scopedDeclarationOccurrence scoped)
      entry
      (scopedDependentDeclarationScope scoped)
  BoundSyntaxBinding {} -> case scopedDependentDeclarationEntry scoped of
    Just entry ->
      collectSourceDependency ctx
        (scopedDeclarationOccurrence scoped)
        entry
        (scopedDependentDeclarationScope scoped)
    Nothing -> markRequiresLiveScope
  EvaluatedDeclarationBinding _ _ (InterpretedDependentDeclarationValue _) ->
    retainEvaluatedInput scoped
  EvaluatedDeclarationBinding _ _ (NativeDependentDeclarationHook _) ->
    pure ()
  BoundParameterBinding {} ->
    retainEvaluatedInput scoped
  ContextualDeclarationBinding {} ->
    markRequiresLiveScope
  CapturePlaceholderBinding {} ->
    markRequiresLiveScope

collectSourceDependency
  :: StaticScopeContext
  -> DeclarationOccurrence
  -> BlockEntry Expression
  -> Scope
  -> CloseM ()
collectSourceDependency ctx key entry depScope = do
  alreadyActive <- asks (Set.member key)
  alreadyCollected <- getsState (memberOrderedTable key . closureCollected)
  if alreadyActive || alreadyCollected
    then pure ()
    else do
      modifyState (\st -> st { closureCollected = insertOrderedTable key entry (closureCollected st) })
      closedEntry <- local (Set.insert key) $
        walkStaticBlockEntry (closureHandlers ctx) ctx (emptyWalkScope depScope) entry
      modifyState (\st -> st { closureCollected = updateOrderedTable key closedEntry (closureCollected st) })

retainEvaluatedInput :: ScopedDependentDeclaration -> CloseM ()
retainEvaluatedInput declaration = modifyState (\st -> st
  { closureEvaluatedInputs =
      insertOrderedTable (scopedDeclarationOccurrence declaration) declaration (closureEvaluatedInputs st)
  })
