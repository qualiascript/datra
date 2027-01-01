-- | Pure structural closure collection over expressions and expression blocks.
-- Captures are executable Datra declarations, not snapshots of an ambient scope.
--
-- Closure collection is lazily demanded when equality or replay inspects a
-- function or expression block, delegating lexical resolution directly to
-- 'Evaluation.Scope.Lookup.selectLexicalDeclaration' and block-capture scoping
-- to 'DatraLanguage.Scoping.traverseScopedBranchCaptures'.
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
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (..)
  , ContextualRole (ContextualIt, ContextualThis)
  , contextualAccessRole
  , contextualRoleForIdentifier
  )
import DatraLanguage.Scoping
  ( ChildScope (childScopeOpensProvider)
  , traverseScopedBlockEntry
  , traverseScopedBranchCaptures
  , traverseScopedExpressionChildren
  , traverseScopedSequence
  )
import DatraLanguage.SlotIndex (advanceSlot, zeroSlot)
import DatraTypes
  ( BlockScopes
  , Decision (..)
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedExpressionBlockClosure
  , EvaluationIdentity
  , FunctionBodyIdentity
  , InterpretingError
  , NonEmptyStringLang
  , blockDeclarationsScope
  , blockResultScope
  , makeClosedBlockBody
  , makeExpressionBlock
  , makeExpressionBlockClosure
  )
import DatraTypes.Scope
  ( BlockEntry
  , DeclarationOccurrence
  , OpenedDeclarationProvider (..)
  , Scope
  , ScopedDependentDeclaration
  , blockEntryIsBlockWide
  , scopedDeclarationOccurrence
  , scopedDependentDeclarationBranchDeclaration
  )
import Evaluation.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Expression.Recursion (isFixedPointBranch)
import Evaluation.Scope
  ( openedDeclarationProviderAt
  , resolveStaticDeclarationBranch
  , scopedDependentDeclarationEntry
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Lookup
  ( SelectMember
  , selectLexicalDeclaration
  )
import Evaluation.Scope.OpenFrame
  ( LocalBindings
  , LocalShadow
  , blockEntryLocalBindings
  , decideLocalShadow
  , emptyLocalShadow
  , enterChildLocalShadow
  , isLocalDeclHead
  , localContextualDepth
  , pushLocalBindings
  , pushLocalContextual
  , pushLocalStaticNames
  , staticLookupIdentifier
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

data ClosureEnv = ClosureEnv
  { envSelectMember :: !SelectMember
  , envScope :: !Scope
  , envActive :: !(Set DeclarationOccurrence)
  , envLocal :: !LocalShadow
  }

initialClosureEnv :: SelectMember -> Scope -> Set DeclarationOccurrence -> ClosureEnv
initialClosureEnv select scope active = ClosureEnv
  { envSelectMember = select
  , envScope = scope
  , envActive = active
  , envLocal = emptyLocalShadow
  }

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

type CloseM = ReaderT ClosureEnv (StateT ClosureState (Either InterpretingError))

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

closeFunctionBlock
  :: SelectMember
  -> FunctionClosureTarget
  -> Either InterpretingError (Maybe (FunctionBodyIdentity, [ScopedDependentDeclaration]))
closeFunctionBlock select target = do
  ((closedDomain, closedCodomain, closedEntries, closedResult), finalState) <-
    runStateT (runReaderT closeParts initialEnv) emptyClosureState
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
    blockTarget = functionClosureBlock target
    initialEnv = initialClosureEnv
      select
      (functionClosureSignatureScope target)
      (maybe Set.empty Set.singleton (functionClosureSelf target))
    closeParts = do
      let genericNames = functionClosureGenericNames target
          evaluatedParams = functionClosureParameterNames target
          bodyScopeNames = genericNames <> evaluatedParams
      closedDomain <- withStaticBound bodyScopeNames (closeExpr (functionClosureDomain target))
      -- Runtime codomain evaluation binds only domain generics, not ordinary parameters.
      closedCodomain <- withStaticBound genericNames (closeExpr (functionClosureCodomain target))
      (closedEntries, closedResult) <- withStaticBound bodyScopeNames $
        withContextual ContextualIt (closeBlock blockTarget)
      pure (closedDomain, closedCodomain, closedEntries, closedResult)

-- | Close an expression block with optional locally bound contextual roles
-- (e.g. @[ContextualIt]@ for open @it@-dependent declaration rules).
closeExpressionBlockWithRoles
  :: [ContextualRole]
  -> SelectMember
  -> BlockClosureTarget
  -> Either InterpretingError (Maybe EvaluatedExpressionBlockClosure)
closeExpressionBlockWithRoles roles select target = do
  ((closedDeclarations, closedResult), finalState) <-
    runStateT (runReaderT (foldr withContextual (closeBlock target) roles) initialEnv) emptyClosureState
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
  where
    initialEnv = initialClosureEnv
      select
      (blockDeclarationsScope (blockClosureScopes target))
      Set.empty

closeBlock
  :: BlockClosureTarget
  -> CloseM ([BlockEntry Expression], Expression)
closeBlock target = do
  (closedEntries, resultBound) <- withScope (blockDeclarationsScope (blockClosureScopes target)) $
    withContextual ContextualThis $
      closeBlockEntries (blockClosureDeclarations target)
  closedResult <- withScope (blockResultScope (blockClosureScopes target)) $
    withContextual ContextualThis $
      withLocalBindings resultBound (closeExpr (blockClosureResult target))
  pure (closedEntries, closedResult)

closeExpr :: Expression -> CloseM Expression
closeExpr expression
  | Just (role, arg) <- contextualAccessRole expression = do
      localState <- asks envLocal
      case arg of
        ContextualZeroDepth | localContextualDepth role localState > zeroSlot -> pure expression
        _ -> markRequiresLiveScope >> pure expression
closeExpr expression = case expression of
  IdentifierReference ident -> closeIdentifier ident >> pure expression
  Lookup operand -> do
    closedOperand <- closeExpr operand
    maybe markRequiresLiveScope closeIdentifier (staticLookupIdentifier operand)
    pure (Lookup closedOperand)
  DeclarationBranchApplication reference captures ->
    closeBranchApplication reference captures
  _ -> traverseScopedExpressionChildren closeScopedChild expression

closeIdentifier :: SimpleIdentifierString -> CloseM ()
closeIdentifier ident
  | Just _ <- contextualRoleForIdentifier ident = markRequiresLiveScope
  | otherwise = do
      localState <- asks envLocal
      case decideLocalShadow ident localState of
        DecisionProved () -> pure ()
        DecisionUndecidable -> markRequiresLiveScope
        DecisionRefuted -> do
          select <- asks envSelectMember
          scope <- asks envScope
          selected <- lift (lift (selectLexicalDeclaration select scope ident))
          maybe (pure ()) captureScopedDeclaration selected

captureScopedDeclaration :: ScopedDependentDeclaration -> CloseM ()
captureScopedDeclaration scoped = case scopedDeclarationBinding scoped of
  SourceDeclarationBinding entry ->
    collectSourceDependency
      (scopedDeclarationOccurrence scoped)
      entry
      (scopedDependentDeclarationScope scoped)
  BoundSyntaxBinding {} -> case scopedDependentDeclarationEntry scoped of
    Just entry ->
      collectSourceDependency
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

closeBranchApplication
  :: DeclarationBranchReference Expression
  -> [BranchCapture Expression]
  -> CloseM Expression
closeBranchApplication reference captures = do
  closedRef <- closeBranchProvider reference
  scope <- asks envScope
  closedCaptures <- case captures of
    [ExpressionBranchCapture operand] | isFixedPointBranch reference scope ->
      pure . ExpressionBranchCapture <$> withContextual ContextualThis (closeExpr operand)
    _ -> traverseScopedBranchCaptures closeScopedChild captures
  pure (DeclarationBranchApplication closedRef closedCaptures)

closeBranchProvider
  :: DeclarationBranchReference Expression
  -> CloseM (DeclarationBranchReference Expression)
closeBranchProvider reference = case declarationReferenceProvider reference of
  Nothing -> do
    localHead <- asks (isLocalDeclHead (declarationReferenceHead reference) . envLocal)
    if localHead
      then pure reference
      else do
        scope <- asks envScope
        maybe (pure ())
          (captureScopedDeclaration . scopedDependentDeclarationBranchDeclaration)
          (resolveStaticDeclarationBranch reference scope)
        pure reference
  Just (EnclosingProvider depth) -> do
    scope <- asks envScope
    case openedDeclarationProviderAt depth scope of
      Just opened -> do
        remappedSlot <- internOpenedProvider opened
        pure reference { declarationReferenceProvider = Just (EnclosingProvider remappedSlot) }
      Nothing -> pure reference
  Just (CallerProvider providerExpr) -> do
    closedProvider <- closeExpr providerExpr
    pure reference { declarationReferenceProvider = Just (CallerProvider closedProvider) }

-- | Isolated namespace children ('childScopeOpensProvider') drop all ambient
-- lexical, contextual, and retained provider layers and remain intact.
closeScopedChild :: ChildScope -> Expression -> CloseM Expression
closeScopedChild scope child
  | childScopeOpensProvider scope = pure child
  | otherwise = withChildScope scope (closeExpr child)

withChildScope :: ChildScope -> CloseM a -> CloseM a
withChildScope scope =
  local (\env -> env { envLocal = enterChildLocalShadow scope (envLocal env) })

closeBlockEntries
  :: [BlockEntry Expression]
  -> CloseM ([BlockEntry Expression], LocalBindings)
closeBlockEntries =
  traverseScopedSequence
    blockEntryIsBlockWide
    blockEntryLocalBindings
    (\introduced entry -> withLocalBindings introduced (closeBlockEntry entry))

closeBlockEntry :: BlockEntry Expression -> CloseM (BlockEntry Expression)
closeBlockEntry = traverseScopedBlockEntry closeScopedChild

collectSourceDependency
  :: DeclarationOccurrence
  -> BlockEntry Expression
  -> Scope
  -> CloseM ()
collectSourceDependency key entry depScope = do
  alreadyActive <- asks (Set.member key . envActive)
  alreadyCollected <- getsState (memberOrderedTable key . closureCollected)
  if alreadyActive || alreadyCollected
    then pure ()
    else do
      modifyState (\st -> st { closureCollected = insertOrderedTable key entry (closureCollected st) })
      closedEntry <- local
        (\env -> initialClosureEnv (envSelectMember env) depScope (Set.insert key (envActive env)))
        (closeBlockEntry entry)
      modifyState (\st -> st { closureCollected = updateOrderedTable key closedEntry (closureCollected st) })

retainEvaluatedInput :: ScopedDependentDeclaration -> CloseM ()
retainEvaluatedInput declaration = modifyState (\st -> st
  { closureEvaluatedInputs =
      insertOrderedTable (scopedDeclarationOccurrence declaration) declaration (closureEvaluatedInputs st)
  })

withLocalBindings :: LocalBindings -> CloseM a -> CloseM a
withLocalBindings bindings =
  local (\env -> env { envLocal = pushLocalBindings bindings (envLocal env) })

withStaticBound :: [NonEmptyStringLang] -> CloseM a -> CloseM a
withStaticBound names =
  local (\env -> env { envLocal = pushLocalStaticNames names (envLocal env) })

withScope :: Scope -> CloseM a -> CloseM a
withScope scope = local (\env -> env { envScope = scope })

withContextual :: ContextualRole -> CloseM a -> CloseM a
withContextual role =
  local (\env -> env { envLocal = pushLocalContextual role (envLocal env) })
