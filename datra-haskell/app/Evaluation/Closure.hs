-- | Pure structural closure collection over expressions and expression blocks.
-- Captures are executable Datra declarations, not snapshots of an ambient scope.
module Evaluation.Closure
  ( ClosureContext (..)
  , BlockClosureTarget (..)
  , FunctionClosureTarget (..)
  , LocalBindings (..)
  , ContextualDepths
  , emptyContextualDepths
  , contextualDepth
  , pushContextualDepth
  , headBindings
  , blockEntryBindings
  , declarationBindings
  , isStaticLocalName
  , hasDynamicLocalShadow
  , closeExpressionBlockWith
  , closeExpressionBlockWithRoles
  , closeFunctionBlock
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, asks, local, runReaderT)
import Control.Monad.Trans.State.Strict (StateT, gets, modify', runStateT, state)
import Data.List (find)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (..)
  , ContextualDepth
  , ContextualRole (ContextualIt, ContextualThis)
  , contextualAccessRole
  , contextualRoleForIdentifier
  , contextualSurfaceRoleForIdentifier
  )
import DatraLanguage.Scoping
  ( ChildScope (..)
  , nonStaticIdentifierBranches
  , staticIdentifierNames
  , traverseScopedBlockEntry
  , traverseScopedDeclaration
  , traverseScopedExpressionChildren
  )
import DatraLanguage.SlotIndex
  ( advanceSlot
  , nextSlot
  , zeroSlot
  , zipExact
  )
import DatraTypes
  ( BlockScopes
  , Decision (..)
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedExpressionBlockClosure
  , EvaluationIdentity
  , FunctionBodyIdentity
  , InterpretingError
  , NonEmptyStringLang
  , PreparedDependentDeclaration
  , blockDeclarationsScope
  , blockResultScope
  , isBlockCaptureTarget
  , makeClosedBlockBody
  , makeExpressionBlock
  , makeExpressionBlockClosure
  , preparedDeclarationCaptures
  , preparedDependentSlotTarget
  )
import DatraTypes.Scope
  ( BlockEntry
  , ContextualEntry (contextualEntryProvider)
  , ContextualTarget (ContextualSurface)
  , DeclarationGroup
  , DeclarationOccurrence
  , OpenedDeclarationProvider (..)
  , Scope
  , ScopedDependentDeclaration
  , ScopedDependentDeclarationBranch
  , blockEntryIsBlockWide
  , declarationGroupEntries
  , foldBlockEntry
  , scopedDeclarationOccurrence
  , scopedDependentDeclarationBranchDeclaration
  )
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope
  ( declarationAcceptsName
  , declarationBranchSkeletonLang
  , openedDeclarationProviderAt
  , resolveDeclarationBranchInGroup
  , resolveStaticDeclarationBranch
  , scopedDeclarationGroupForValue
  , scopedDependentDeclarationEntry
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Contextual (contextualEntryProviderAt)

-- | Concrete runtime capabilities supplied once from 'EvalM'. Closure
-- collection never evaluates arbitrary expressions or forces contextual value
-- thunks.
data ClosureContext = ClosureContext
  { closureSelectLexical
      :: Scope
      -> SimpleIdentifierString
      -> Either InterpretingError (Maybe ScopedDependentDeclaration)
  , closurePrepareBranch
      :: ScopedDependentDeclarationBranch
      -> Either InterpretingError PreparedDependentDeclaration
  }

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

data CaptureScoping
  = ExpressionCapture
  | BlockCapture

data ContextualDepths = ContextualDepths !ContextualDepth !ContextualDepth

emptyContextualDepths :: ContextualDepths
emptyContextualDepths = ContextualDepths zeroSlot zeroSlot

contextualDepth :: ContextualRole -> ContextualDepths -> ContextualDepth
contextualDepth ContextualThis (ContextualDepths thisDepth _) = thisDepth
contextualDepth ContextualIt (ContextualDepths _ itDepth) = itDepth

pushContextualDepth :: ContextualRole -> ContextualDepths -> ContextualDepths
pushContextualDepth ContextualThis (ContextualDepths thisDepth itDepth) =
  ContextualDepths (nextSlot thisDepth) itDepth
pushContextualDepth ContextualIt (ContextualDepths thisDepth itDepth) =
  ContextualDepths thisDepth (nextSlot itDepth)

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

-- | Locally introduced bindings within a block/child scope: exact static
-- names, non-static template/dynamic heads that could shadow outer names, and
-- normalized written heads for distinguishing local vs. ambient branch apps.
data LocalBindings = LocalBindings
  { localStaticNames :: ![NonEmptyStringLang]
  , localDynamicHeads :: ![NonEmpty (StringTemplateInterpolation Expression)]
  , localDeclHeads :: !(Set Expression)
  }

instance Semigroup LocalBindings where
  LocalBindings s1 d1 h1 <> LocalBindings s2 d2 h2 =
    LocalBindings (s1 <> s2) (d1 <> d2) (Set.union h1 h2)

instance Monoid LocalBindings where
  mempty = LocalBindings [] [] Set.empty

staticBoundNames :: [SimpleIdentifierString] -> [NonEmptyStringLang]
staticBoundNames = map (Strings.nonEmptyLangLiteral . simpleIdentifierNonEmpty)

headBindings :: Expression -> LocalBindings
headBindings headExpr = LocalBindings
  { localStaticNames = staticBoundNames (staticIdentifierNames headExpr)
  , localDynamicHeads = nonStaticIdentifierBranches headExpr
  , localDeclHeads = Set.singleton (normalizeExpression headExpr)
  }

blockEntryBindings :: BlockEntry Expression -> LocalBindings
blockEntryBindings = foldBlockEntry (\headExpr _ _ -> headBindings headExpr)

declarationBindings :: DependentDeclaration Expression -> LocalBindings
declarationBindings = headBindings . dependentDeclarationHead

isStaticLocalName :: SimpleIdentifierString -> LocalBindings -> Bool
isStaticLocalName (SimpleIdentifierString ne) bindings =
  any (\lang -> Strings.nonEmptyLangMember lang ne == DecisionProved ())
    (localStaticNames bindings)

hasDynamicLocalShadow :: SimpleIdentifierString -> LocalBindings -> Bool
hasDynamicLocalShadow (SimpleIdentifierString ne) bindings =
  any (\branch -> Strings.langMember (declarationBranchSkeletonLang (NonEmpty.toList branch)) (Just ne) /= DecisionRefuted)
    (localDynamicHeads bindings)

data ClosureEnv = ClosureEnv
  { envContext :: !ClosureContext
  , envScope :: !Scope
  , envActive :: !(Set DeclarationOccurrence)
  , envLocal :: !LocalBindings
  , envContextualDepths :: !ContextualDepths
  }

initialClosureEnv :: ClosureContext -> Scope -> Set DeclarationOccurrence -> ClosureEnv
initialClosureEnv ctx scope active = ClosureEnv
  { envContext = ctx
  , envScope = scope
  , envActive = active
  , envLocal = mempty
  , envContextualDepths = emptyContextualDepths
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
  :: ClosureContext
  -> FunctionClosureTarget
  -> Either InterpretingError (Maybe (FunctionBodyIdentity, [ScopedDependentDeclaration]))
closeFunctionBlock ctx target = do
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
      ctx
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

closeExpressionBlockWith
  :: ClosureContext
  -> BlockClosureTarget
  -> Either InterpretingError (Maybe EvaluatedExpressionBlockClosure)
closeExpressionBlockWith = closeExpressionBlockWithRoles []

-- | Close an expression block with additional locally bound contextual roles
-- (e.g. @[ContextualIt]@ for open @it@-dependent declaration rules).
closeExpressionBlockWithRoles
  :: [ContextualRole]
  -> ClosureContext
  -> BlockClosureTarget
  -> Either InterpretingError (Maybe EvaluatedExpressionBlockClosure)
closeExpressionBlockWithRoles roles ctx target = do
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
      ctx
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

isLocalContextualSurface :: SimpleIdentifierString -> CloseM Bool
isLocalContextualSurface ident = do
  depths <- asks envContextualDepths
  pure $ case contextualSurfaceRoleForIdentifier ident of
    Just role -> contextualDepth role depths > zeroSlot
    Nothing -> False

isStaticLocalBound :: SimpleIdentifierString -> CloseM Bool
isStaticLocalBound ident = asks (isStaticLocalName ident . envLocal)

closeExpr :: Expression -> CloseM Expression
closeExpr expression
  | Just (role, arg) <- contextualAccessRole expression = do
      depths <- asks envContextualDepths
      case arg of
        ContextualZeroDepth | contextualDepth role depths > zeroSlot -> pure expression
        _ -> markRequiresLiveScope >> pure expression
closeExpr expression = case expression of
  IdentifierReference ident
    | Just _ <- contextualRoleForIdentifier ident ->
        -- Bare @_this@ / @_it@ captures the entire enclosing contextual chain.
        markRequiresLiveScope >> pure expression
    | otherwise -> do
        localContextual <- isLocalContextualSurface ident
        if localContextual
          then pure expression
          else closeLexicalIdentifier ident >> pure expression
  Lookup operand -> do
    closedOperand <- closeExpr operand
    case operand of
      StringTemplate body -> case staticStringTemplate body of
        Just (Just lit) -> closeLexicalIdentifier (SimpleIdentifierString lit)
        Just Nothing -> pure ()
        Nothing -> markRequiresLiveScope
      _ -> markRequiresLiveScope
    pure (Lookup closedOperand)
  DeclarationBranchApplication reference captures ->
    closeBranchApplication reference captures
  _ -> traverseScopedExpressionChildren closeScopedChild expression

closeLexicalIdentifier :: SimpleIdentifierString -> CloseM ()
closeLexicalIdentifier ident = do
  locallyStatic <- isStaticLocalBound ident
  if locallyStatic
    then pure ()
    else do
      dynamicallyShadowed <- asks (hasDynamicLocalShadow ident . envLocal)
      if dynamicallyShadowed
        then markRequiresLiveScope
        else do
          ctx <- asks envContext
          scope <- asks envScope
          selected <- lift (lift (closureSelectLexical ctx scope ident))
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
  -> [Expression]
  -> CloseM Expression
closeBranchApplication reference captures = do
  (closedRef, mBranch) <- resolveAndCloseProvider reference
  case captures of
    [] -> pure (DeclarationBranchApplication closedRef [])
    _ -> case mBranch of
      Nothing -> do
        markRequiresLiveScope
        DeclarationBranchApplication closedRef <$> traverse closeExpr captures
      Just branch -> do
        ctx <- asks envContext
        case closurePrepareBranch ctx branch of
          Right prepared
            | Just pairs <- zipExact (preparedDeclarationCaptures prepared) captures -> do
                let classified =
                      [ ( if isBlockCaptureTarget (preparedDependentSlotTarget slot)
                            then BlockCapture
                            else ExpressionCapture
                        , expr
                        )
                      | (slot, expr) <- pairs
                      ]
                DeclarationBranchApplication closedRef <$> closeBranchCaptures classified
          _ -> do
            markRequiresLiveScope
            DeclarationBranchApplication closedRef <$> traverse closeExpr captures

resolveAndCloseProvider
  :: DeclarationBranchReference Expression
  -> CloseM (DeclarationBranchReference Expression, Maybe ScopedDependentDeclarationBranch)
resolveAndCloseProvider reference = case declarationReferenceProvider reference of
  Nothing -> do
    localHeads <- asks (localDeclHeads . envLocal)
    if Set.member (normalizeExpression (declarationReferenceHead reference)) localHeads
      then pure (reference, Nothing)
      else do
        scope <- asks envScope
        let mBranch = resolveStaticDeclarationBranch reference scope
        maybe (pure ()) (captureScopedDeclaration . scopedDependentDeclarationBranchDeclaration) mBranch
        pure (reference, mBranch)
  Just (EnclosingProvider depth) -> do
    scope <- asks envScope
    case openedDeclarationProviderAt depth scope of
      Just opened -> do
        remappedSlot <- internOpenedProvider opened
        let closedRef = reference
              { declarationReferenceProvider = Just (EnclosingProvider remappedSlot) }
            mBranch = resolveDeclarationBranchInGroup reference (openedDeclarationProviderGroup opened)
        pure (closedRef, mBranch)
      Nothing -> pure (reference, Nothing)
  Just (CallerProvider providerExpr) -> do
    closedProvider <- closeExpr providerExpr
    mGroup <- resolveStaticCallerProvider providerExpr
    let closedRef = reference
          { declarationReferenceProvider = Just (CallerProvider closedProvider) }
        mBranch = mGroup >>= resolveDeclarationBranchInGroup reference
    pure (closedRef, mBranch)

-- | Purely static resolution of @CallerProvider@ expressions to their
-- 'DeclarationGroup' without ever evaluating expressions or forcing contextual
-- value thunks.
resolveStaticCallerProvider :: Expression -> CloseM (Maybe DeclarationGroup)
resolveStaticCallerProvider providerExpr
  | Just (role, ContextualZeroDepth) <- contextualAccessRole providerExpr = do
      depths <- asks envContextualDepths
      if contextualDepth role depths > zeroSlot
        then pure Nothing
        else asks (contextualEntryProviderAt role zeroSlot . envScope)
resolveStaticCallerProvider providerExpr = case providerExpr of
  IdentifierReference ident -> do
    localContextual <- isLocalContextualSurface ident
    locallyStatic <- isStaticLocalBound ident
    if localContextual || locallyStatic
      then pure Nothing
      else do
        ctx <- asks envContext
        scope <- asks envScope
        case closureSelectLexical ctx scope ident of
          Right (Just scoped) -> pure (staticDeclarationGroup scoped)
          _ -> pure Nothing
  ScopedExpression rootExpr (IdentifierReference (SimpleIdentifierString fieldNe)) -> do
    mRootGroup <- resolveStaticCallerProvider rootExpr
    pure $ do
      group <- mRootGroup
      (scoped, _) <- find (declarationAcceptsName fieldNe . fst) (declarationGroupEntries group)
      staticDeclarationGroup scoped
  _ -> pure Nothing

staticDeclarationGroup :: ScopedDependentDeclaration -> Maybe DeclarationGroup
staticDeclarationGroup scoped = case scopedDeclarationBinding scoped of
  ContextualDeclarationBinding _ ContextualSurface chain ->
    contextualEntryProvider (NonEmpty.head chain)
  _ -> case scopedDependentDeclarationEvaluatedImplementation scoped of
    Just (InterpretedDependentDeclarationValue val) -> scopedDeclarationGroupForValue val
    _ -> Nothing

-- | Isolated namespace children ('childScopeOpensProvider') drop all ambient
-- lexical, contextual, and retained provider layers and remain intact.
closeScopedChild :: ChildScope -> Expression -> CloseM Expression
closeScopedChild scope child
  | childScopeOpensProvider scope = pure child
  | otherwise = withChildScope scope (closeExpr child)

withChildScope :: ChildScope -> CloseM a -> CloseM a
withChildScope scope =
  withLocalBindings (foldMap headBindings (childScopeBindingHeads scope))
    . flip (foldr withContextual) (childScopeContextualRoles scope)

-- | Shared block-scoping closure traversal: items flagged as block-wide (@let@)
-- are visible across the whole sequence, while sequential items become visible
-- only to later items. Returns the closed items and all introduced bindings.
closeScopedSequence
  :: (item -> Bool)
  -> (item -> LocalBindings)
  -> (item -> CloseM item)
  -> [item]
  -> CloseM ([item], LocalBindings)
closeScopedSequence isBlockWide boundOf closeItem items = step letBound items
  where
    letBound = foldMap boundOf (filter isBlockWide items)

    step introduced [] = pure ([], introduced)
    step introduced (item : rest) = do
      closedItem <- withLocalBindings introduced (closeItem item)
      let nextIntroduced
            | isBlockWide item = introduced
            | otherwise = boundOf item <> introduced
      (closedRest, finalIntroduced) <- step nextIntroduced rest
      pure (closedItem : closedRest, finalIntroduced)

closeBlockEntries
  :: [BlockEntry Expression]
  -> CloseM ([BlockEntry Expression], LocalBindings)
closeBlockEntries =
  closeScopedSequence
    blockEntryIsBlockWide
    blockEntryBindings
    closeBlockEntry

closeBlockEntry :: BlockEntry Expression -> CloseM (BlockEntry Expression)
closeBlockEntry = traverseScopedBlockEntry closeScopedChild

data BlockItem
  = BlockDecl (DependentDeclaration Expression)
  | BlockExpr Expression

toBlockItem :: Expression -> BlockItem
toBlockItem (DeclarationExpression decl) = BlockDecl decl
toBlockItem expr = BlockExpr expr

fromBlockItem :: BlockItem -> Expression
fromBlockItem (BlockDecl decl) = DeclarationExpression decl
fromBlockItem (BlockExpr expr) = expr

-- | Close block items with @let@ declarations visible across the block and
-- ordinary declarations visible to subsequent items.
closeBlockItems
  :: [BlockItem]
  -> CloseM ([BlockItem], LocalBindings)
closeBlockItems =
  closeScopedSequence isLetItem boundOf closeItem
  where
    isLetItem (BlockDecl decl) = dependentDeclarationIsLet decl
    isLetItem (BlockExpr _) = False
    boundOf (BlockDecl decl) = declarationBindings decl
    boundOf (BlockExpr _) = mempty
    closeItem (BlockDecl decl) = BlockDecl <$> closeDeclaration decl
    closeItem (BlockExpr expr) = BlockExpr <$> closeExpr expr

closeBranchCaptures :: [(CaptureScoping, Expression)] -> CloseM [Expression]
closeBranchCaptures [] = pure []
closeBranchCaptures ((ExpressionCapture, capture) : rest) = do
  closedCapture <- closeExpr capture
  closedRest <- closeBranchCaptures rest
  pure (closedCapture : closedRest)
closeBranchCaptures ((BlockCapture, capture) : rest) = do
  (closedCapture, introduced) <- withContextual ContextualThis (closeBlockCapture capture)
  closedRest <- withContextual ContextualThis (withLocalBindings introduced (closeBranchCaptures rest))
  pure (closedCapture : closedRest)

closeBlockCapture :: Expression -> CloseM (Expression, LocalBindings)
closeBlockCapture capture = case capture of
  DeclarationExpression decl -> do
    (closedItems, introduced) <- closeBlockItems [BlockDecl decl]
    case closedItems of
      [BlockDecl closedDecl] -> pure (DeclarationExpression closedDecl, introduced)
      _ -> pure (capture, introduced)
  AtlasMap entries -> do
    (closedItems, introduced) <- closeBlockItems (map toBlockItem entries)
    pure (AtlasMap (map fromBlockItem closedItems), introduced)
  _ -> do
    closed <- closeExpr capture
    pure (closed, mempty)

closeDeclaration :: DependentDeclaration Expression -> CloseM (DependentDeclaration Expression)
closeDeclaration = traverseScopedDeclaration closeScopedChild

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
        (\env -> initialClosureEnv (envContext env) depScope (Set.insert key (envActive env)))
        (closeBlockEntry entry)
      modifyState (\st -> st { closureCollected = updateOrderedTable key closedEntry (closureCollected st) })

retainEvaluatedInput :: ScopedDependentDeclaration -> CloseM ()
retainEvaluatedInput declaration = modifyState (\st -> st
  { closureEvaluatedInputs =
      insertOrderedTable (scopedDeclarationOccurrence declaration) declaration (closureEvaluatedInputs st)
  })

withLocalBindings :: LocalBindings -> CloseM a -> CloseM a
withLocalBindings bindings =
  local (\env -> env { envLocal = bindings <> envLocal env })

withStaticBound :: [NonEmptyStringLang] -> CloseM a -> CloseM a
withStaticBound [] = id
withStaticBound names = withLocalBindings (LocalBindings names [] Set.empty)

withScope :: Scope -> CloseM a -> CloseM a
withScope scope = local (\env -> env { envScope = scope })

withContextual :: ContextualRole -> CloseM a -> CloseM a
withContextual role = local (\env -> env
  { envContextualDepths = pushContextualDepth role (envContextualDepths env) })
