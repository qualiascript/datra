-- | Single static-scope expression and block-entry walker shared by closure
-- collection ('Evaluation.Closure'), occurrence dependency analysis
-- ('Evaluation.Scope.Dependency'), and inverse proofs ('Evaluation.Inverse').
--
-- Uses 'Scope' itself (extended with 'CapturePlaceholderBinding' and
-- 'extendAbstractContextualScope') as the sole lexical and contextual
-- shadowing authority, tracking only the 'DeclarationOccurrence's introduced
-- locally within the current walk.
module Evaluation.Scope.Static
  ( StaticScopeContext (..)
  , WalkScope
  , walkScopeCurrent
  , emptyWalkScope
  , pushWalkPlaceholders
  , pushWalkContextual
  , pushWalkContextuals
  , blockEntryPlaceholder
  , StaticWalkHandlers (..)
  , walkStaticExpression
  , walkStaticBlockEntry
  , traverseScopedSequence
  ) where

import Control.Monad (join)
import Data.List (find)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( DeclarationBranchProvider (..)
  , DeclarationBranchReference (..)
  , DependentDeclaration (..)
  , Expression (..)
  , ProviderDepth
  , SimpleIdentifierString (SimpleIdentifierString)
  , dependentDeclarationIsLet
  , normalizeExpression
  , staticStringTemplate
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (..)
  , ContextualRole (ContextualThis)
  , contextualAccessRole
  )
import DatraLanguage.Scoping
  ( ChildScope (..)
  , staticIdentifierNames
  , traverseScopedBlockEntry
  , traverseScopedDeclaration
  , traverseScopedExpressionChildren
  )
import DatraLanguage.SlotIndex (zeroSlot, zipExact)
import DatraTypes
import DatraTypes.Scope
  ( BlockEntry
  , ContextualEntry (contextualEntryProvider)
  , ContextualTarget (ContextualPrivate, ContextualSurface)
  , DeclarationGroup
  , DeclarationOccurrence
  , DependentDeclarationBinding
  , OpenedDeclarationProvider (openedDeclarationProviderGroup)
  , Scope
  , ScopedDependentDeclaration
  , ScopedDependentDeclarationBranch
  , declarationGroupEntries
  , foldBlockEntry
  , scopedDeclarationOccurrence
  , scopedDependentDeclarationBranchDeclaration
  )
import DatraTypes.Scope.Internal
  ( CapturePlaceholder (..)
  , DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( capturePlaceholderBinding
  , declarationAcceptsName
  , extendDependentDeclarationsWithMembers
  , openedDeclarationProviderAt
  , resolveDeclarationBranchInGroup
  , resolveStaticDeclarationBranch
  , scopeLocalDeclarationMembers
  , scopedDeclarationGroupForValue
  , scopedDependentDeclarationEvaluatedImplementation
  )
import Evaluation.Scope.Contextual
  ( contextualEntryOccurrenceAt
  , contextualEntryProviderAt
  , extendAbstractContextualScope
  )

-- | Static declaration-resolution callbacks captured once per evaluation
-- boundary so closure collection, dependency analysis, and inverse proofs
-- resolve lexical names and capture schemas without re-entering 'EvalM'.
data StaticScopeContext = StaticScopeContext
  { staticSelectLexical
      :: Scope
      -> SimpleIdentifierString
      -> Either InterpretingError (Maybe ScopedDependentDeclaration)
  , staticPrepareBranch
      :: ScopedDependentDeclarationBranch
      -> Either InterpretingError PreparedDependentDeclaration
  }

-- | 'Scope' paired with the set of 'DeclarationOccurrence's introduced locally
-- during the current static walk (distinguishing local placeholders and inner
-- contextual frames from ambient declarations in the enclosing scope).
data WalkScope = WalkScope
  { walkScopeCurrent :: !Scope
  , walkScopeLocalOccurrences :: !(Set DeclarationOccurrence)
  }

emptyWalkScope :: Scope -> WalkScope
emptyWalkScope scope = WalkScope scope Set.empty

pushWalkPlaceholder :: DependentDeclarationBinding -> WalkScope -> WalkScope
pushWalkPlaceholder binding (WalkScope scope locals) =
  let (scope', members) = extendDependentDeclarationsWithMembers [binding] scope
  in WalkScope scope' (foldr (Set.insert . scopedDeclarationOccurrence) locals members)

pushWalkPlaceholders :: [DependentDeclarationBinding] -> WalkScope -> WalkScope
pushWalkPlaceholders = flip (foldl (flip pushWalkPlaceholder))

pushWalkContextual :: ContextualRole -> WalkScope -> WalkScope
pushWalkContextual role (WalkScope scope locals) =
  let (scope', surfaceOcc) = extendAbstractContextualScope role scope
  in WalkScope scope' (Set.insert surfaceOcc locals)

pushWalkContextuals :: [ContextualRole] -> WalkScope -> WalkScope
pushWalkContextuals = flip (foldr pushWalkContextual)

enterChildWalkScope :: ChildScope -> WalkScope -> WalkScope
enterChildWalkScope childScope =
  pushWalkContextuals (childScopeContextualRoles childScope)
    . pushWalkPlaceholders (map capturePlaceholderBinding (childScopeBindingHeads childScope))

blockEntryPlaceholder :: BlockEntry Expression -> DependentDeclarationBinding
blockEntryPlaceholder = foldBlockEntry (\headExpr _ _ -> capturePlaceholderBinding headExpr)

declarationPlaceholder :: DependentDeclaration Expression -> DependentDeclarationBinding
declarationPlaceholder = capturePlaceholderBinding . dependentDeclarationHead

isLocalOccurrence :: DeclarationOccurrence -> WalkScope -> Bool
isLocalOccurrence occ = Set.member occ . walkScopeLocalOccurrences

-- | Semantic hooks supplied by each static analyzer ('Evaluation.Closure' or
-- 'Evaluation.Scope.Dependency') while 'walkStaticExpression' owns all scope
-- transitions, shadowing, @Lookup@, and @DeclarationBranchApplication@ rules.
data StaticWalkHandlers m = StaticWalkHandlers
  { onAmbientDeclaration :: ScopedDependentDeclaration -> m ()
  , onAmbientContextualZero :: ContextualRole -> DeclarationOccurrence -> m ()
  , onDynamicContextual :: ContextualRole -> m ()
  , onDynamicBoundary :: m ()
  , onGenericIntroduction :: m ()
  , onUnresolvedBranchCaptures :: m ()
  , onLexicalError :: InterpretingError -> m ()
  , onEnclosingProvider :: OpenedDeclarationProvider -> m (Maybe ProviderDepth)
  }

walkStaticBlockEntry
  :: Monad m
  => StaticWalkHandlers m
  -> StaticScopeContext
  -> WalkScope
  -> BlockEntry Expression
  -> m (BlockEntry Expression)
walkStaticBlockEntry handlers ctx walkScope =
  traverseScopedBlockEntry (walkScopedChild handlers ctx walkScope)

walkScopedChild
  :: Monad m
  => StaticWalkHandlers m
  -> StaticScopeContext
  -> WalkScope
  -> ChildScope
  -> Expression
  -> m Expression
walkScopedChild handlers ctx walkScope childScope child
  | childScopeOpensProvider childScope = pure child
  | otherwise = walkStaticExpression handlers ctx (enterChildWalkScope childScope walkScope) child

walkStaticExpression
  :: Monad m
  => StaticWalkHandlers m
  -> StaticScopeContext
  -> WalkScope
  -> Expression
  -> m Expression
walkStaticExpression handlers ctx walkScope expr
  | Just (role, accessArg) <- contextualAccessRole expr =
      case accessArg of
        ContextualZeroDepth -> do
          case contextualEntryOccurrenceAt role zeroSlot (walkScopeCurrent walkScope) of
            Just occ
              | not (isLocalOccurrence occ walkScope) ->
                  onAmbientContextualZero handlers role occ
            _ -> pure ()
          pure expr
        ContextualDynamicDepth -> do
          onDynamicContextual handlers role
          case expr of
            FunctionApplication fnExpr argExpr ->
              FunctionApplication fnExpr <$> walkStaticExpression handlers ctx walkScope argExpr
            _ -> pure expr
walkStaticExpression handlers ctx walkScope expr = case expr of
  IdentifierReference ident -> do
    walkIdentifier handlers ctx walkScope ident
    pure expr
  Lookup operand -> do
    walkedOperand <- walkStaticExpression handlers ctx walkScope operand
    maybe (onDynamicBoundary handlers) (walkIdentifier handlers ctx walkScope)
      (staticLookupIdentifier operand)
    pure (Lookup walkedOperand)
  GenericIntroductionExpression _ -> do
    onGenericIntroduction handlers
    traverseScopedExpressionChildren (walkScopedChild handlers ctx walkScope) expr
  DeclarationBranchApplication reference captures ->
    walkBranchApplication handlers ctx walkScope reference captures
  _ -> traverseScopedExpressionChildren (walkScopedChild handlers ctx walkScope) expr

walkIdentifier
  :: Monad m
  => StaticWalkHandlers m
  -> StaticScopeContext
  -> WalkScope
  -> SimpleIdentifierString
  -> m ()
walkIdentifier handlers ctx walkScope ident =
  case staticSelectLexical ctx (walkScopeCurrent walkScope) ident of
    Left err -> onLexicalError handlers err
    Right Nothing -> pure ()
    Right (Just scoped) -> case scopedDeclarationBinding scoped of
      ContextualDeclarationBinding role ContextualPrivate _ ->
        onDynamicContextual handlers role
      CapturePlaceholderBinding (SyntacticCapturePlaceholder headExpr)
        | isLocalOccurrence (scopedDeclarationOccurrence scoped) walkScope ->
            if ident `elem` staticIdentifierNames headExpr
              then pure ()
              else onDynamicBoundary handlers
      _
        | isLocalOccurrence (scopedDeclarationOccurrence scoped) walkScope ->
            pure ()
        | otherwise ->
            onAmbientDeclaration handlers scoped

-- | Extract the single non-empty static identifier targeted by a @Lookup@
-- operand, or 'Nothing' when the lookup is dynamic (or does not denote a
-- single non-empty identifier).
staticLookupIdentifier :: Expression -> Maybe SimpleIdentifierString
staticLookupIdentifier (StringTemplate body) =
  SimpleIdentifierString <$> join (staticStringTemplate body)
staticLookupIdentifier _ = Nothing

walkBranchApplication
  :: Monad m
  => StaticWalkHandlers m
  -> StaticScopeContext
  -> WalkScope
  -> DeclarationBranchReference Expression
  -> [Expression]
  -> m Expression
walkBranchApplication handlers ctx walkScope reference captures = do
  (walkedRef, mBranch) <- resolveAndWalkProvider handlers ctx walkScope reference
  case captures of
    [] -> pure (DeclarationBranchApplication walkedRef [])
    _ -> case mBranch >>= \branch -> classifyBranchCaptures ctx branch captures of
      Just classified ->
        DeclarationBranchApplication walkedRef <$>
          walkBranchCaptures handlers ctx walkScope classified
      Nothing -> do
        onUnresolvedBranchCaptures handlers
        DeclarationBranchApplication walkedRef <$>
          traverse (walkStaticExpression handlers ctx walkScope) captures

resolveAndWalkProvider
  :: Monad m
  => StaticWalkHandlers m
  -> StaticScopeContext
  -> WalkScope
  -> DeclarationBranchReference Expression
  -> m (DeclarationBranchReference Expression, Maybe ScopedDependentDeclarationBranch)
resolveAndWalkProvider handlers ctx walkScope reference =
  case declarationReferenceProvider reference of
    Nothing
      | isLocalPlaceholderHead (declarationReferenceHead reference) walkScope ->
          pure (reference, Nothing)
      | otherwise -> do
          let mBranch = resolveStaticDeclarationBranch reference (walkScopeCurrent walkScope)
          maybe (pure ())
            (onAmbientDeclaration handlers . scopedDependentDeclarationBranchDeclaration)
            mBranch
          pure (reference, mBranch)
    Just (EnclosingProvider depth) ->
      case openedDeclarationProviderAt depth (walkScopeCurrent walkScope) of
        Just opened -> do
          mRemapped <- onEnclosingProvider handlers opened
          let walkedRef = case mRemapped of
                Just remappedSlot ->
                  reference { declarationReferenceProvider = Just (EnclosingProvider remappedSlot) }
                Nothing -> reference
              mBranch = resolveDeclarationBranchInGroup reference (openedDeclarationProviderGroup opened)
          pure (walkedRef, mBranch)
        Nothing -> pure (reference, Nothing)
    Just (CallerProvider providerExpr) -> do
      walkedProvider <- walkStaticExpression handlers ctx walkScope providerExpr
      let walkedRef = reference
            { declarationReferenceProvider = Just (CallerProvider walkedProvider) }
          mBranch = resolveStaticCallerProvider ctx walkScope providerExpr
            >>= resolveDeclarationBranchInGroup reference
      pure (walkedRef, mBranch)

isLocalPlaceholderHead :: Expression -> WalkScope -> Bool
isLocalPlaceholderHead refHead walkScope =
  any matches (scopeLocalDeclarationMembers (walkScopeCurrent walkScope))
  where
    target = normalizeExpression refHead
    matches scoped =
      isLocalOccurrence (scopedDeclarationOccurrence scoped) walkScope
        && case scopedDeclarationBinding scoped of
            CapturePlaceholderBinding (SyntacticCapturePlaceholder headExpr) ->
              normalizeExpression headExpr == target
            _ -> False

resolveStaticCallerProvider
  :: StaticScopeContext
  -> WalkScope
  -> Expression
  -> Maybe DeclarationGroup
resolveStaticCallerProvider ctx walkScope = go
  where
    scope = walkScopeCurrent walkScope
    go providerExpr
      | Just (role, ContextualZeroDepth) <- contextualAccessRole providerExpr = do
          occ <- contextualEntryOccurrenceAt role zeroSlot scope
          if isLocalOccurrence occ walkScope
            then Nothing
            else contextualEntryProviderAt role zeroSlot scope
    go (IdentifierReference ident) =
      case staticSelectLexical ctx scope ident of
        Right (Just scoped)
          | not (isLocalOccurrence (scopedDeclarationOccurrence scoped) walkScope) ->
              staticDeclarationGroup scoped
        _ -> Nothing
    go (ScopedExpression rootExpr (IdentifierReference (SimpleIdentifierString fieldNe))) = do
      group <- go rootExpr
      (scoped, _) <- find (declarationAcceptsName fieldNe . fst) (declarationGroupEntries group)
      staticDeclarationGroup scoped
    go _ = Nothing

staticDeclarationGroup :: ScopedDependentDeclaration -> Maybe DeclarationGroup
staticDeclarationGroup scoped = case scopedDeclarationBinding scoped of
  ContextualDeclarationBinding _ ContextualSurface chain ->
    contextualEntryProvider (NonEmpty.head chain)
  _ -> case scopedDependentDeclarationEvaluatedImplementation scoped of
    Just (InterpretedDependentDeclarationValue val) -> scopedDeclarationGroupForValue val
    _ -> Nothing

data CaptureScoping
  = ExpressionCapture
  | BlockCapture

classifyBranchCaptures
  :: StaticScopeContext
  -> ScopedDependentDeclarationBranch
  -> [Expression]
  -> Maybe [(CaptureScoping, Expression)]
classifyBranchCaptures ctx branch captures =
  case staticPrepareBranch ctx branch of
    Right prepared
      | Just pairs <- zipExact (preparedDeclarationCaptures prepared) captures ->
          Just
            [ ( if isBlockCaptureTarget (preparedDependentSlotTarget slot)
                  then BlockCapture
                  else ExpressionCapture
              , expr
              )
            | (slot, expr) <- pairs
            ]
    _ -> Nothing

data BlockItem
  = BlockDecl (DependentDeclaration Expression)
  | BlockExpr Expression

toBlockItem :: Expression -> BlockItem
toBlockItem (DeclarationExpression decl) = BlockDecl decl
toBlockItem expr = BlockExpr expr

fromBlockItem :: BlockItem -> Expression
fromBlockItem (BlockDecl decl) = DeclarationExpression decl
fromBlockItem (BlockExpr expr) = expr

blockItemIsBlockWide :: BlockItem -> Bool
blockItemIsBlockWide (BlockDecl decl) = dependentDeclarationIsLet decl
blockItemIsBlockWide (BlockExpr _) = False

blockItemPlaceholders :: BlockItem -> [DependentDeclarationBinding]
blockItemPlaceholders (BlockDecl decl) = [declarationPlaceholder decl]
blockItemPlaceholders (BlockExpr _) = []

-- | Shared block-scoping traversal: items flagged as block-wide (@let@) are
-- visible across the entire sequence, while sequential items become visible
-- only to later items. Returns the visited results and all introduced
-- placeholder bindings.
traverseScopedSequence
  :: Applicative f
  => (item -> Bool)
  -> (item -> [DependentDeclarationBinding])
  -> ([DependentDeclarationBinding] -> item -> f result)
  -> [item]
  -> f ([result], [DependentDeclarationBinding])
traverseScopedSequence isBlockWide boundOf visit items = step letBound items
  where
    letBound = concatMap boundOf (filter isBlockWide items)

    step introduced [] = pure ([], introduced)
    step introduced (item : rest) =
      let nextIntroduced
            | isBlockWide item = introduced
            | otherwise = introduced <> boundOf item
      in (\result (restResults, finalIntroduced) -> (result : restResults, finalIntroduced))
           <$> visit introduced item
           <*> step nextIntroduced rest

walkBranchCaptures
  :: Monad m
  => StaticWalkHandlers m
  -> StaticScopeContext
  -> WalkScope
  -> [(CaptureScoping, Expression)]
  -> m [Expression]
walkBranchCaptures handlers ctx = go
  where
    go _ [] = pure []
    go ws ((ExpressionCapture, capture) : rest) =
      (:) <$> walkStaticExpression handlers ctx ws capture <*> go ws rest
    go ws ((BlockCapture, capture) : rest) = do
      let blockWs = pushWalkContextual ContextualThis ws
      (walkedCapture, introduced) <- walkBlockCapture blockWs capture
      walkedRest <- go (pushWalkPlaceholders introduced blockWs) rest
      pure (walkedCapture : walkedRest)

    walkBlockCapture ws capture = case capture of
      DeclarationExpression decl -> do
        walkedDecl <- traverseScopedDeclaration (walkScopedChild handlers ctx ws) decl
        pure (DeclarationExpression walkedDecl, [declarationPlaceholder decl])
      AtlasMap entries -> do
        (walkedItems, introduced) <- traverseScopedSequence
          blockItemIsBlockWide
          blockItemPlaceholders
          (\localDecls item ->
            let itemWs = pushWalkPlaceholders localDecls ws
            in case item of
                BlockDecl decl ->
                  BlockDecl <$> traverseScopedDeclaration (walkScopedChild handlers ctx itemWs) decl
                BlockExpr expr ->
                  BlockExpr <$> walkStaticExpression handlers ctx itemWs expr)
          (map toBlockItem entries)
        pure (AtlasMap (map fromBlockItem walkedItems), introduced)
      _ -> do
        walked <- walkStaticExpression handlers ctx ws capture
        pure (walked, [])
