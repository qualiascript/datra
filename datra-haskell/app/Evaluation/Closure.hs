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
  , closeFunctionBlock
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, asks, local, runReaderT)
import Control.Monad.Trans.State.Strict (StateT, get, modify', put, runStateT)
import Data.List (findIndex)
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt, ContextualThis)
  , contextualAccess
  , contextualAccessRole
  , contextualRoleNames
  )
import DatraLanguage.DependentDeclaration (bindingNames)
import DatraLanguage.IdentifierExpression (traverseIdentifierExpression)
import DatraTypes
  ( EvaluatedExpressionBlockClosure (..)
  , FunctionSource
  , GenericNameFamily
  , genericNameMember
  , makeBlockFunctionSource
  , makeExpressionBlock
  )
import DatraTypes.Closure
import DatraTypes.FunctionType (genericBinders, genericLiteralNames)
import DatraTypes.Scope (DeclarationOccurrence, OpenedDeclarationProvider (..), ScopedDependentDeclaration (..))
import Numeric.Natural (Natural)
import StringInterpolation (declarationCaptureNames)

data ActiveReference = ClosureSelf | ClosingCapture

data ContextualDepths = ContextualDepths !Natural !Natural

emptyContextualDepths :: ContextualDepths
emptyContextualDepths = ContextualDepths 0 0

contextualDepth :: ContextualRole -> ContextualDepths -> Natural
contextualDepth ContextualThis (ContextualDepths thisDepth _) = thisDepth
contextualDepth ContextualIt (ContextualDepths _ itDepth) = itDepth

pushContextualDepth :: ContextualRole -> ContextualDepths -> ContextualDepths
pushContextualDepth ContextualThis (ContextualDepths thisDepth itDepth) =
  ContextualDepths (thisDepth + 1) itDepth
pushContextualDepth ContextualIt (ContextualDepths thisDepth itDepth) =
  ContextualDepths thisDepth (itDepth + 1)

data BoundName
  = LexicalBound String
  | GenericNameBound GenericNameFamily
  | DeclarationProviderBound

data ClosureEnv effect = ClosureEnv
  { envActive :: [(DeclarationOccurrence, ActiveReference)]
  , envResolver :: Resolver effect
  , envBound :: [BoundName]
  , envContextualDepths :: ContextualDepths
  }

data ClosureState = ClosureState
  { closureSelfReferenced :: Bool
  , closureHasOuterContextual :: Bool
  , closureCollected :: [(DeclarationOccurrence, DependentDeclaration Expression Expression)]
  , closureEvaluatedInputs :: [ScopedDependentDeclaration]
  , closureOpenedProviders :: [OpenedDeclarationProvider]
  }

emptyClosureState :: ClosureState
emptyClosureState = ClosureState False False [] [] []

type CloseM effect = ReaderT (ClosureEnv effect) (StateT ClosureState effect)

closeFunctionBlock
  :: Monad effect
  => FunctionClosureTarget effect
  -> effect (Maybe (FunctionSource, [ScopedDependentDeclaration]))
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
            source = makeBlockFunctionSource
              (closureSelfReferenced finalState)
              closedSignature
              closedBlock
        in Just (source, closureEvaluatedInputs finalState)
  where
    blockTarget = functionClosureBlock target
    initialEnv = ClosureEnv
      { envActive = [(key, ClosureSelf) | Just key <- [functionClosureSelf target]]
      , envResolver = functionClosureSignatureResolver target
      , envBound = []
      , envContextualDepths = emptyContextualDepths
      }
    closeParts = do
      (closedDomain, closedCodomain, completedScope) <- closeFunctionSignature
        (functionClosureGenericNames target)
        (functionClosureDomain target)
        (functionClosureCodomain target)
      (closedEntries, closedResult) <- withBound completedScope $
        withContextual ContextualIt (closeBlock blockTarget)
      pure (closedDomain, closedCodomain, closedEntries, closedResult)

closeExpressionBlockWith
  :: Monad effect
  => BlockClosureTarget effect
  -> effect (Maybe EvaluatedExpressionBlockClosure)
closeExpressionBlockWith target = do
  ((closedDeclarations, closedYielded), finalState) <-
    runStateT (runReaderT (closeBlock target) initialEnv) emptyClosureState
  pure $
    if closureHasOuterContextual finalState
      then Nothing
      else Just $ EvaluatedExpressionBlockClosure
        (makeExpressionBlock
          (map snd (closureCollected finalState))
          closedDeclarations
          closedYielded)
        (closureEvaluatedInputs finalState)
        (closureOpenedProviders finalState)
  where
    initialEnv = ClosureEnv
      { envActive = []
      , envResolver = blockClosureDeclarationsResolver target
      , envBound = []
      , envContextualDepths = emptyContextualDepths
      }

closeFunctionSignature
  :: Monad effect
  => [GenericNameFamily]
  -> Expression
  -> Expression
  -> CloseM effect (Expression, Expression, [BoundName])
closeFunctionSignature genericNames domain codomain = do
  let writtenNames = parameterNames domain
        <> map simpleIdentifierStringText (concatMap genericLiteralNames (genericBinders domain))
      writtenScope = map LexicalBound writtenNames
      completedScope = map GenericNameBound genericNames <> writtenScope
  closedDomain <- withBound writtenScope (closeExpr domain)
  closedCodomain <- withBound completedScope (closeExpr codomain)
  pure (closedDomain, closedCodomain, completedScope)

closeBlock
  :: Monad effect
  => BlockClosureTarget effect
  -> CloseM effect ([DependentDeclaration Expression Expression], Expression)
closeBlock target = do
  (closedItems, resultBound) <- withResolver (blockClosureDeclarationsResolver target) $
    withContextual ContextualThis $
      closeBlockItems (map BlockDecl (blockClosureDeclarations target))
  let closedEntries = [decl | BlockDecl decl <- closedItems]
  closedResult <- withResolver (blockClosureResultResolver target) $
    withContextual ContextualThis $
      withBound resultBound (closeExpr (blockClosureYielded target))
  pure (closedEntries, closedResult)

closeExpr :: Monad effect => Expression -> CloseM effect Expression
closeExpr expression
  | Just (role, depth) <- contextualAccessRole expression = do
      depths <- asks envContextualDepths
      if depth < contextualDepth role depths
        then pure expression
        else do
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
  FunctionApplication sig body
    | Just (domain, codomain) <- functionTypeSignature sig -> do
        (closedDomain, closedCodomain, signatureScope) <- closeFunctionSignature [] domain codomain
        closedBody <- case stripSyntaxBoundary body of
          IdentifierReference {} -> closeExpr body
          _ -> withBound signatureScope (withContextual ContextualIt (closeExpr body))
        pure (FunctionApplication (FunctionTypeExpression closedDomain closedCodomain) closedBody)
  Fun operand ->
    Fun <$> withContextual ContextualThis (closeExpr operand)
  OptionalThen left right ->
    OptionalThen <$> closeExpr left <*> withContextual ContextualIt (closeExpr right)
  DependentArgument (IdentifierExpressionBody body) annotation ->
    DependentArgument
      <$> (IdentifierExpressionBody <$> withContextual ContextualIt (closeExpr body))
      <*> traverse closeExpr annotation
  ScopedExpression source body ->
    ScopedExpression <$> closeExpr source <*> withBound [DeclarationProviderBound] (closeExpr body)
  DeclarationBranchExpression reference ->
    DeclarationBranchExpression <$> closeProvider reference
  DeclarationBranchApplication reference captures -> do
    closedRef <- closeProvider reference
    resolver <- asks envResolver
    classified <- lift (lift (classifyBranchCaptures resolver reference captures))
    closedCaptures <- closeBranchCaptures classified
    pure (DeclarationBranchApplication closedRef closedCaptures)
  _ -> traverseExpressionChildren closeExpr expression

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
      bound <- asks envBound
      resolver <- asks envResolver
      let localDepth = fromIntegral (length [() | DeclarationProviderBound <- bound])
      case () of
        _ | depth >= localDepth
          , Just opened <- resolveOpenedDeclarationProvider resolver (depth - localDepth) -> do
              providers <- lift (closureOpenedProviders <$> get)
              case findIndex ((== openedDeclarationProviderIdentity opened) . openedDeclarationProviderIdentity) providers of
                Just slot -> pure (EnclosingProvider (localDepth + fromIntegral slot))
                Nothing -> do
                  lift (modify' (\st -> st { closureOpenedProviders = providers <> [opened] }))
                  pure (EnclosingProvider (localDepth + fromIntegral (length providers)))
          | otherwise -> pure address

data BlockItem
  = BlockDecl (DependentDeclaration Expression Expression)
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
  -> CloseM effect ([BlockItem], [BoundName])
closeBlockItems items = step letBound items
  where
    letBound = map LexicalBound
      (concatMap declarationBindingNames [decl | BlockDecl decl <- items, dependentDeclarationIsLet decl])

    step introduced [] = pure ([], introduced)
    step introduced (item : rest) = case item of
      BlockDecl decl -> do
        closedDecl <- withBound introduced (closeDeclaration decl)
        let nextIntroduced
              | dependentDeclarationIsLet decl = introduced
              | otherwise = map LexicalBound (declarationBindingNames decl) <> introduced
        (closedRest, finalIntroduced) <- step nextIntroduced rest
        pure (BlockDecl closedDecl : closedRest, finalIntroduced)
      BlockExpr expr -> do
        closedExpr <- withBound introduced (closeExpr expr)
        (closedRest, finalIntroduced) <- step introduced rest
        pure (BlockExpr closedExpr : closedRest, finalIntroduced)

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
  -> CloseM effect (Expression, [BoundName])
closeBlockCapture capture = case capture of
  DeclarationExpression decl -> do
    (closedItems, introduced) <- closeBlockItems [BlockDecl decl]
    case closedItems of
      [BlockDecl closedDecl] -> pure (DeclarationExpression closedDecl, introduced)
      _ -> pure (capture, introduced)
  MapSequence entries -> do
    (closedItems, introduced) <- closeBlockItems (map toBlockItem entries)
    pure (MapSequence (map fromBlockItem closedItems), introduced)
  AtlasMap entries -> do
    (closedItems, introduced) <- closeBlockItems (map toBlockItem entries)
    pure (AtlasMap (map fromBlockItem closedItems), introduced)
  SyntaxBoundary inner -> do
    (closedInner, introduced) <- closeBlockCapture inner
    pure (SyntaxBoundary closedInner, introduced)
  _ -> do
    closed <- closeExpr capture
    pure (closed, [])

closeDeclaration
  :: Monad effect
  => DependentDeclaration Expression Expression
  -> CloseM effect (DependentDeclaration Expression Expression)
closeDeclaration declaration = do
  let declarationHead = dependentDeclarationHead declaration
      parameters = map (LexicalBound . simpleIdentifierStringText)
        (declarationCaptureNames declarationHead)
      inImplScope
        | null parameters = id
        | otherwise = withBound parameters . withContextual ContextualIt
  headExpression <- traverseIdentifierExpression closeExpr declarationHead
  implementation <- inImplScope (closeExpr (dependentDeclarationImplementation declaration))
  pure declaration
    { dependentDeclarationHead = headExpression
    , dependentDeclarationImplementation = implementation
    }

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
            , envContextualDepths = emptyContextualDepths
            }) (closeDeclaration declaration)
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

withBound :: [BoundName] -> CloseM effect a -> CloseM effect a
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
  pure (any matches bound || any (contextualRoleBound depths) [minBound .. maxBound])
  where
    matches (LexicalBound localName) = name == localName
    matches (GenericNameBound names) = genericNameMember name names
    matches DeclarationProviderBound = False
    contextualRoleBound depths role =
      contextualDepth role depths > 0 && name `elem` contextualRoleNames role

referencePath :: Expression -> Maybe DependencyPath
referencePath (IdentifierReference (SimpleIdentifierString name)) =
  Just (name :| [])
referencePath (ScopedExpression source body)
  | IdentifierReference (SimpleIdentifierString name) <- stripSyntaxBoundary body =
      appendSegment name <$> referencePath source
  where
    appendSegment field (root :| rest) = root :| (rest <> [field])
referencePath _ = Nothing

parameterNames :: Expression -> [String]
parameterNames value@DependentArgument {} = bindingNames value
parameterNames value@(MapSpecification _ (DependentArgument {})) =
  bindingNames value
parameterNames value
  | Just (named, _) <- optionalIdentifierExpression value = bindingNames named
parameterNames value = concatMap parameterNames (expressionChildren value)

declarationBindingNames :: DependentDeclaration Expression Expression -> [String]
declarationBindingNames declaration =
  maybe [] (pure . simpleIdentifierStringText)
    (literalIdentifierName (dependentDeclarationHead declaration))
