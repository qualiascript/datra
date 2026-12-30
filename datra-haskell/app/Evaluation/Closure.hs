-- | Pure structural closure collection over expressions and expression blocks.
-- Captures are executable Datra declarations, not snapshots of an ambient scope.
module Evaluation.Closure
  ( DependencyPath
  , CaptureScoping (..)
  , Dependency (..)
  , ResolvedDependency (..)
  , Resolver (..)
  , BlockClosureTarget (..)
  , FunctionClosureTarget (..)
  , closeExpressionBlockWith
  , closeExpressionBlockWithRoles
  , closeFunctionBlock
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, asks, local, runReaderT)
import Control.Monad.Trans.State.Strict (StateT, get, modify', put, runStateT)
import Data.List (find)
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (..)
  , ContextualDepth
  , ContextualRole (ContextualIt, ContextualThis)
  , contextualAccess
  , contextualAccessRole
  , contextualRoleNames
  )
import DatraLanguage.SlotIndex
  ( indexedSlots
  , nextSlot
  , shiftSlot
  , slotSubtract
  , zeroSlot
  )
import DatraLanguage.Scoping
  ( ChildScope (..)
  , blockEntryStaticNames
  , declarationStaticNames
  , domainGenericHeads
  , domainParameterHeads
  , staticIdentifierNames
  , traverseScopedBlockEntry
  , traverseScopedDeclaration
  , traverseScopedExpressionChildren
  )
import DatraTypes
  ( EvaluatedExpressionBlockClosure
  , FunctionBodyIdentity
  , NonEmptyStringLang
  , blockDeclarationsScope
  , blockResultScope
  , identifierMember
  , makeClosedBlockBody
  , makeExpressionBlock
  , makeExpressionBlockClosure
  )
import DatraTypes.Closure
import DatraTypes.Scope
  ( BlockEntry
  , DeclarationOccurrence
  , OpenedDeclarationProvider (..)
  , ScopedDependentDeclaration
  , blockEntryIsBlockWide
  , scopedDeclarationOccurrence
  )
import DatraTypes.Strings qualified as Strings

data ActiveReference = ClosureSelf | ClosingCapture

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

data ClosureEnv effect = ClosureEnv
  { envActive :: [(DeclarationOccurrence, ActiveReference)]
  , envResolver :: Resolver effect
  , envBound :: [NonEmptyStringLang]
  , envProviderDepth :: !ProviderDepth
  , envContextualDepths :: ContextualDepths
  }

staticBoundNames :: [SimpleIdentifierString] -> [NonEmptyStringLang]
staticBoundNames = map (Strings.nonEmptyLangLiteral . simpleIdentifierNonEmpty)

data ClosureState = ClosureState
  { closureSelfReferenced :: Bool
  , closureHasOuterContextual :: Bool
  , closureCollected :: [(DeclarationOccurrence, BlockEntry Expression)]
  , closureEvaluatedInputs :: [ScopedDependentDeclaration]
  , closureOpenedProviders :: [OpenedDeclarationProvider]
  }

emptyClosureState :: ClosureState
emptyClosureState = ClosureState False False [] [] []

type CloseM effect = ReaderT (ClosureEnv effect) (StateT ClosureState effect)

closeFunctionBlock
  :: Monad effect
  => FunctionClosureTarget effect
  -> effect (Maybe (FunctionBodyIdentity, [ScopedDependentDeclaration]))
closeFunctionBlock target = do
  ((closedDomain, closedCodomain, closedEntries, closedResult), finalState) <-
    runStateT (runReaderT closeParts initialEnv) emptyClosureState
  pure $
    if closureHasOuterContextual finalState || not (null (closureOpenedProviders finalState))
      then Nothing
      else
        let closedBlock = makeExpressionBlock
              (map snd (closureCollected finalState))
              closedEntries
              closedResult
            closedSignature = FunctionTypeExpression closedDomain closedCodomain
            bodyIdentity = makeClosedBlockBody
              (closureSelfReferenced finalState)
              closedSignature
              closedBlock
        in Just (bodyIdentity, closureEvaluatedInputs finalState)
  where
    blockTarget = functionClosureBlock target
    initialEnv = ClosureEnv
      { envActive = [(key, ClosureSelf) | Just key <- [functionClosureSelf target]]
      , envResolver = functionClosureSignatureResolver target
      , envBound = []
      , envProviderDepth = zeroSlot
      , envContextualDepths = emptyContextualDepths
      }
    closeParts = do
      (closedDomain, closedCodomain, completedScope) <- closeFunctionSignature
        (functionClosureGenericNames target)
        (functionClosureParameterNames target)
        (functionClosureDomain target)
        (functionClosureCodomain target)
      (closedEntries, closedResult) <- withBound completedScope $
        withContextual ContextualIt (closeBlock blockTarget)
      pure (closedDomain, closedCodomain, closedEntries, closedResult)

closeExpressionBlockWith
  :: Monad effect
  => BlockClosureTarget effect
  -> effect (Maybe EvaluatedExpressionBlockClosure)
closeExpressionBlockWith = closeExpressionBlockWithRoles []

-- | Close an expression block with additional locally bound contextual roles
-- (e.g. @[ContextualIt]@ for open @it@-dependent declaration rules).
closeExpressionBlockWithRoles
  :: Monad effect
  => [ContextualRole]
  -> BlockClosureTarget effect
  -> effect (Maybe EvaluatedExpressionBlockClosure)
closeExpressionBlockWithRoles roles target = do
  ((closedDeclarations, closedResult), finalState) <-
    runStateT (runReaderT (foldr withContextual (closeBlock target) roles) initialEnv) emptyClosureState
  pure $
    if closureHasOuterContextual finalState
      then Nothing
      else Just $ makeExpressionBlockClosure
        (makeExpressionBlock
          (map snd (closureCollected finalState))
          closedDeclarations
          closedResult)
        (closureEvaluatedInputs finalState)
        (closureOpenedProviders finalState)
  where
    initialEnv = ClosureEnv
      { envActive = []
      , envResolver = blockDeclarationsScope (blockClosureScopes target)
      , envBound = []
      , envProviderDepth = zeroSlot
      , envContextualDepths = emptyContextualDepths
      }

closeFunctionSignature
  :: Monad effect
  => [NonEmptyStringLang]
  -> [NonEmptyStringLang]
  -> Expression
  -> Expression
  -> CloseM effect (Expression, Expression, [NonEmptyStringLang])
closeFunctionSignature genericNames evaluatedParams domain codomain = do
  let writtenScope =
        evaluatedParams
          <> staticBoundNames
              (concatMap staticIdentifierNames (domainParameterHeads domain <> domainGenericHeads domain))
      completedScope = genericNames <> writtenScope
  closedDomain <- withBound writtenScope (closeExpr domain)
  closedCodomain <- withBound completedScope (closeExpr codomain)
  pure (closedDomain, closedCodomain, completedScope)

closeBlock
  :: Monad effect
  => BlockClosureTarget effect
  -> CloseM effect ([BlockEntry Expression], Expression)
closeBlock target = do
  (closedEntries, resultBound) <- withResolver (blockDeclarationsScope (blockClosureScopes target)) $
    withContextual ContextualThis $
      closeBlockEntries (blockClosureDeclarations target)
  closedResult <- withResolver (blockResultScope (blockClosureScopes target)) $
    withContextual ContextualThis $
      withBound resultBound (closeExpr (blockClosureResult target))
  pure (closedEntries, closedResult)

closeExpr :: Monad effect => Expression -> CloseM effect Expression
closeExpr expression
  | Just (role, arg) <- contextualAccessRole expression = do
      depths <- asks envContextualDepths
      case arg of
        ContextualZeroDepth | contextualDepth role depths > zeroSlot -> pure expression
        _ -> do
          lift (modify' (\st -> st { closureHasOuterContextual = True }))
          pure expression
closeExpr expression = case referencePath expression of
  Just path@(rootName :| _) -> do
    locallyBound <- isLocallyBound rootName
    if locallyBound
      then pure expression
      else do
        resolver <- asks envResolver
        resolved <- lift (lift (resolveDependency resolver path))
        case resolved of
          Just (SourceDependency dependency) -> do
            replacement <- collectDependency dependency
            pure (maybe expression id replacement)
          Just (EvaluatedDependency dependency) -> do
            lift (modify' (\st -> st
              { closureEvaluatedInputs = retainEvaluatedInput dependency (closureEvaluatedInputs st) }))
            pure expression
          Just DefinitionReference -> pure expression
          Nothing -> closeChildren expression
  Nothing -> closeChildren expression

closeChildren :: Monad effect => Expression -> CloseM effect Expression
closeChildren expression = case expression of
  DeclarationBranchApplication reference [] ->
    flip DeclarationBranchApplication [] <$> closeProvider reference
  DeclarationBranchApplication reference captures -> do
    closedRef <- closeProvider reference
    resolver <- asks envResolver
    classified <- lift (lift (classifyBranchCaptures resolver reference captures))
    closedCaptures <- closeBranchCaptures classified
    pure (DeclarationBranchApplication closedRef closedCaptures)
  _ -> traverseScopedExpressionChildren closeScopedChild expression

closeScopedChild :: Monad effect => ChildScope -> Expression -> CloseM effect Expression
closeScopedChild scope = withChildScope scope . closeExpr

withChildScope :: ChildScope -> CloseM effect a -> CloseM effect a
withChildScope scope =
  withBound (staticBoundNames (childScopeLexicalNames scope))
    . (if childScopeOpensProvider scope
        then local (\env -> env { envProviderDepth = nextSlot (envProviderDepth env) })
        else id)
    . flip (foldr withContextual) (childScopeContextualRoles scope)

closeProvider
  :: Monad effect
  => DeclarationBranchReference Expression
  -> CloseM effect (DeclarationBranchReference Expression)
closeProvider reference =
  (\source -> reference { declarationReferenceProvider = source })
    <$> traverse closeAddress (declarationReferenceProvider reference)
  where
    closeAddress (CallerProvider source) = CallerProvider <$> closeExpr source
    closeAddress address@(EnclosingProvider depth) = do
      localDepth <- asks envProviderDepth
      resolver <- asks envResolver
      case slotSubtract localDepth depth >>= resolveOpenedDeclarationProvider resolver of
        Just opened -> do
          providers <- lift (closureOpenedProviders <$> get)
          case find ((== openedDeclarationProviderIdentity opened) . openedDeclarationProviderIdentity . snd) (indexedSlots providers) of
            Just (slot, _) -> pure (EnclosingProvider (shiftSlot localDepth slot))
            Nothing -> do
              let nextProviderSlot = foldr (const nextSlot) zeroSlot providers
              lift (modify' (\st -> st { closureOpenedProviders = providers <> [opened] }))
              pure (EnclosingProvider (shiftSlot localDepth nextProviderSlot))
        Nothing -> pure address

-- | Shared block-scoping closure traversal: items flagged as block-wide (@let@)
-- are visible across the whole sequence, while sequential items become visible
-- only to later items. Returns the closed items and all introduced bindings.
closeScopedSequence
  :: Monad effect
  => (item -> Bool)
  -> (item -> [NonEmptyStringLang])
  -> (item -> CloseM effect item)
  -> [item]
  -> CloseM effect ([item], [NonEmptyStringLang])
closeScopedSequence isBlockWide boundOf closeItem items = step letBound items
  where
    letBound = concatMap boundOf (filter isBlockWide items)

    step introduced [] = pure ([], introduced)
    step introduced (item : rest) = do
      closedItem <- withBound introduced (closeItem item)
      let nextIntroduced
            | isBlockWide item = introduced
            | otherwise = boundOf item <> introduced
      (closedRest, finalIntroduced) <- step nextIntroduced rest
      pure (closedItem : closedRest, finalIntroduced)

closeBlockEntries
  :: Monad effect
  => [BlockEntry Expression]
  -> CloseM effect ([BlockEntry Expression], [NonEmptyStringLang])
closeBlockEntries =
  closeScopedSequence
    blockEntryIsBlockWide
    (staticBoundNames . blockEntryStaticNames)
    closeBlockEntry

closeBlockEntry
  :: Monad effect
  => BlockEntry Expression
  -> CloseM effect (BlockEntry Expression)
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
-- ordinary declarations visible to subsequent items. Returns the closed items
-- and the lexical bindings introduced for subsequent expressions.
closeBlockItems
  :: Monad effect
  => [BlockItem]
  -> CloseM effect ([BlockItem], [NonEmptyStringLang])
closeBlockItems =
  closeScopedSequence isLetItem boundOf closeItem
  where
    isLetItem (BlockDecl decl) = dependentDeclarationIsLet decl
    isLetItem (BlockExpr _) = False
    boundOf (BlockDecl decl) = staticBoundNames (declarationStaticNames decl)
    boundOf (BlockExpr _) = []
    closeItem (BlockDecl decl) = BlockDecl <$> closeDeclaration decl
    closeItem (BlockExpr expr) = BlockExpr <$> closeExpr expr

closeBranchCaptures
  :: Monad effect
  => [(CaptureScoping, Expression)]
  -> CloseM effect [Expression]
closeBranchCaptures [] = pure []
closeBranchCaptures ((ExpressionCapture, capture) : rest) = do
  closedCapture <- closeExpr capture
  closedRest <- closeBranchCaptures rest
  pure (closedCapture : closedRest)
closeBranchCaptures ((BlockCapture, capture) : rest) = do
  (closedCapture, introduced) <- withContextual ContextualThis (closeBlockCapture capture)
  closedRest <- withContextual ContextualThis (withBound introduced (closeBranchCaptures rest))
  pure (closedCapture : closedRest)

closeBlockCapture
  :: Monad effect
  => Expression
  -> CloseM effect (Expression, [NonEmptyStringLang])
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
    pure (closed, [])

closeDeclaration
  :: Monad effect
  => DependentDeclaration Expression
  -> CloseM effect (DependentDeclaration Expression)
closeDeclaration = traverseScopedDeclaration closeScopedChild

collectDependency
  :: Monad effect
  => Dependency effect
  -> CloseM effect (Maybe Expression)
collectDependency dependency = do
  active <- asks envActive
  case lookup (dependencyKey dependency) active of
    Just ClosureSelf -> do
      lift (modify' (\st -> st { closureSelfReferenced = True }))
      pure (Just (contextualAccess ContextualThis))
    Just ClosingCapture -> pure Nothing
    Nothing -> do
      collected <- lift (closureCollected <$> get)
      if any ((== dependencyKey dependency) . fst) collected
        then pure Nothing
        else do
          let key = dependencyKey dependency
              declaration = dependencyDeclaration dependency
          lift (modify' (\st -> st { closureCollected = collected <> [(key, declaration)] }))
          closedDeclaration <- local (\env -> ClosureEnv
            { envActive = (key, ClosingCapture) : envActive env
            , envResolver = dependencyResolver dependency
            , envBound = []
            , envProviderDepth = zeroSlot
            , envContextualDepths = emptyContextualDepths
            }) (closeBlockEntry declaration)
          lift $ do
            st <- get
            put st
              { closureCollected =
                  [ if existingKey == key then (existingKey, closedDeclaration) else entry
                  | entry@(existingKey, _) <- closureCollected st
                  ]
              }
          pure Nothing

retainEvaluatedInput :: ScopedDependentDeclaration -> [ScopedDependentDeclaration] -> [ScopedDependentDeclaration]
retainEvaluatedInput declaration captured
  | any ((== scopedDeclarationOccurrence declaration) . scopedDeclarationOccurrence) captured = captured
  | otherwise = captured <> [declaration]

withBound :: [NonEmptyStringLang] -> CloseM effect a -> CloseM effect a
withBound [] = id
withBound names = local (\env -> env { envBound = names <> envBound env })

withResolver :: Resolver effect -> CloseM effect a -> CloseM effect a
withResolver resolver = local (\env -> env { envResolver = resolver })

withContextual :: ContextualRole -> CloseM effect a -> CloseM effect a
withContextual role = local (\env -> env
  { envContextualDepths = pushContextualDepth role (envContextualDepths env) })

isLocallyBound :: Monad effect => String -> CloseM effect Bool
isLocallyBound name = do
  bound <- asks envBound
  depths <- asks envContextualDepths
  pure (any (identifierMember name) bound || any (contextualRoleBound depths) [minBound .. maxBound])
  where
    contextualRoleBound depths role =
      contextualDepth role depths > zeroSlot && name `elem` contextualRoleNames role

referencePath :: Expression -> Maybe DependencyPath
referencePath (IdentifierReference (SimpleIdentifierString name)) =
  Just (Strings.nonEmptyStringToText name :| [])
referencePath (ScopedExpression source (IdentifierReference (SimpleIdentifierString name))) =
  appendSegment (Strings.nonEmptyStringToText name) <$> referencePath source
  where
    appendSegment field (root :| rest) = root :| (rest <> [field])
referencePath _ = Nothing
