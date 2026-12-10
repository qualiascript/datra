-- | Close expressions and expression blocks over exactly the root
-- declarations they reference. Captures are executable Datra declarations,
-- not snapshots of an ambient scope.
module Evaluation.Closure
  ( DependencyPath (..)
  , DependencyRoot (..)
  , Dependency (..)
  , ResolvedDependency (..)
  , Resolver (..)
  , closeExpressionBlockWith
  , closeFunctionBlock
  , closeExpression
  , closureResolver
  ) where

import DatraTypes.Closure
import DatraTypes.Scope
import Evaluation.Scope
import Evaluation.Scope.DependentDeclarations (dependentDeclarationsForValue)
import DatraTypes
  ( ClosedExpression
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedExpressionBlockClosure (..)
  , FunctionSource
  , GenericNameFamily
  , NativeDeclarationHook (ExpressionBlockDeclarationHook)
  , SyntaxCategory (BlockAST)
  , genericNameMember
  , interpretedDatraType
  , makeBlockFunctionSource
  , makeClosedExpression
  , makeExpressionBlock
  , syntaxCategoryTypeValue
  )
import DatraLanguage.DependentDeclaration
  ( bindingNames
  , dependentDeclarationBranchTemplate
  )
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
import DatraLanguage.IdentifierExpression (traverseIdentifierExpression)
import DatraTypes.FunctionType (genericBinders, genericLiteralNames)
import StringInterpolation (DependentSlot (..), captureDescriptor, declarationCaptureNames)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, get, modify', put, runStateT)
import Data.List (findIndex)
import Data.List.NonEmpty qualified as NonEmpty
import Numeric.Natural (Natural)

data ActiveReference = ClosureSelf | ClosingCapture

type References = [(DeclarationOccurrence, ActiveReference)]
type Collected =
  [ ( DeclarationOccurrence
    , DependentDeclaration Expression Expression
    )
  ]

data ClosureState = ClosureState
  { closureSelfReferenced :: Bool
  , closureCollected :: Collected
  , closureEvaluatedInputs :: [ScopedDependentDeclaration]
  , closureOpenedProviders :: [OpenedDeclarationProvider]
  }

data BoundName
  = LexicalBound String
  | GenericNameBound GenericNameFamily
  | ContextualBound ContextualRole
  | FixedThisBound
  | DeclarationProviderBound

closeExpression
  :: Monad effect
  => Resolver effect
  -> Maybe DeclarationOccurrence
  -> Bool
  -> [GenericNameFamily]
  -> Expression
  -> effect (Maybe ClosedExpression)
closeExpression resolver self explicitSelf _genericNames original = do
  (rewritten, finalState) <- runStateT
    (rewrite active resolver initiallyBound original)
    (ClosureState False [] [] [])
  let closedBody
        | explicitSelf || closureSelfReferenced finalState = Fun rewritten
        | otherwise = rewritten
  pure $ case (closureEvaluatedInputs finalState, closureOpenedProviders finalState) of
    ([], []) -> Just (makeClosedExpression (map snd (closureCollected finalState)) closedBody)
    _ -> Nothing
  where
    active = [(key, ClosureSelf) | Just key <- [self]]
    initiallyBound
      | explicitSelf = [FixedThisBound, ContextualBound ContextualThis]
      | otherwise = []

closeFunctionBlock
  :: Monad effect
  => Resolver effect
  -> Resolver effect
  -> Resolver effect
  -> Maybe DeclarationOccurrence
  -> Bool
  -> [GenericNameFamily]
  -> Expression
  -> Expression
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> effect (Maybe (FunctionSource, [ScopedDependentDeclaration]))
closeFunctionBlock sigResolver declsResolver resultResolver self explicitSelf
    genericNames domain codomain entries result = do
  ((closedDomain, closedCodomain, closedEntries, closedResult), finalState) <- runStateT
    closeParts (ClosureState False [] [] [])
  pure $ case closureOpenedProviders finalState of
    [] ->
      let closedBlock = makeExpressionBlock
            (map snd (closureCollected finalState))
            closedEntries
            closedResult
          closedSignature = FunctionTypeExpression closedDomain closedCodomain
          source = makeBlockFunctionSource
            (explicitSelf || closureSelfReferenced finalState)
            closedSignature
            closedBlock
      in Just (source, closureEvaluatedInputs finalState)
    _ -> Nothing
  where
    active = [(key, ClosureSelf) | Just key <- [self]]
    initiallyBound
      | explicitSelf = [FixedThisBound, ContextualBound ContextualThis]
      | otherwise = []
    writtenNames = parameterNames domain
      <> map simpleIdentifierStringText (concatMap genericLiteralNames (genericBinders domain))
    writtenScope = map LexicalBound writtenNames <> initiallyBound
    completedScope = map GenericNameBound genericNames <> writtenScope
    closeParts = do
      closedDomain <- rewrite active sigResolver writtenScope domain
      closedCodomain <- rewrite active sigResolver completedScope codomain
      (closedEntries, closedResult) <- rewriteBlockParts
        active declsResolver resultResolver
        (ContextualBound ContextualIt : completedScope)
        entries result
      pure (closedDomain, closedCodomain, closedEntries, closedResult)

closeExpressionBlockWith
  :: Monad effect
  => Resolver effect
  -> Resolver effect
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> effect EvaluatedExpressionBlockClosure
closeExpressionBlockWith declarationsResolver resultResolver declarations yielded = do
  ((closedDeclarations, closedYielded), finalState) <- runStateT
    (rewriteBlockParts [] declarationsResolver resultResolver [] declarations yielded)
    (ClosureState False [] [] [])
  pure (EvaluatedExpressionBlockClosure
    (makeExpressionBlock
      (map snd (closureCollected finalState))
      closedDeclarations
      closedYielded)
    (closureEvaluatedInputs finalState)
    (closureOpenedProviders finalState))

rewrite :: Monad effect => References -> Resolver effect -> [BoundName]
  -> Expression -> StateT ClosureState effect Expression
rewrite _ _ _ expression
  | FunctionApplication
      (IdentifierReference identifier)
      (EllipsisNatural _) <- expression
  , Just _ <- contextualRoleForIdentifier identifier = pure expression
rewrite active resolver bound expression = case referencePath expression of
  Just path
    | Just name <- dependencyPathLexicalName path
    , lexicalNameBound name bound -> pure expression
    | otherwise -> do
        resolved <- lift (resolveDependency resolver path)
        case resolved of
          Just (SourceDependency dependency) -> do
            replacement <- collectDependency active dependency
            pure (maybe expression id replacement)
          Just (EvaluatedDependency dependency) -> do
            modify' (\state -> state
              { closureEvaluatedInputs = retainEvaluatedInput dependency (closureEvaluatedInputs state) })
            pure expression
          Just DefinitionReference -> pure expression
          _ | dependencyPathRoot path == ContextualThisRoot -> pure expression
            | otherwise -> rewriteRest
  Nothing -> rewriteRest
  where
    rewriteRest = case expression of
      FunctionApplication sig body
        | Just (domain, codomain) <- unwrapFunctionType sig -> do
            let writtenNames = parameterNames domain
                  <> map simpleIdentifierStringText
                      (concatMap genericLiteralNames (genericBinders domain))
                writtenScope = map LexicalBound writtenNames <> bound
                bodyScope = case unwrapSyntaxBoundary body of
                  IdentifierReference {} -> bound
                  _ -> ContextualBound ContextualIt : writtenScope
            closedDomain <- rewrite active resolver writtenScope domain
            closedCodomain <- rewrite active resolver writtenScope codomain
            closedBody <- rewrite active resolver bodyScope body
            pure (FunctionApplication (FunctionTypeExpression closedDomain closedCodomain) closedBody)
      ScopedExpression source body ->
        ScopedExpression <$> recur source
          <*> rewrite active resolver (DeclarationProviderBound : bound) body
      DeclarationBranchExpression reference ->
        DeclarationBranchExpression <$> closeProvider reference
      DeclarationBranchApplication reference captures -> do
        closedRef <- closeProvider reference
        blockSlots <- lift (resolveBranchBlockSlots resolver reference (length captures))
        closedCaptures <- closeBranchCaptures active resolver bound
          (zip (blockSlots <> repeat False) captures)
        pure (DeclarationBranchApplication closedRef closedCaptures)
      _ -> traverseExpressionChildren recur expression
    recur = rewrite active resolver bound
    unwrapSyntaxBoundary (SyntaxBoundary inner) = unwrapSyntaxBoundary inner
    unwrapSyntaxBoundary inner = inner
    unwrapFunctionType (FunctionTypeExpression domain codomain) = Just (domain, codomain)
    unwrapFunctionType (SyntaxBoundary inner) = unwrapFunctionType inner
    unwrapFunctionType _ = Nothing
    closeProvider reference =
      (\source -> reference { declarationReferenceProvider = source })
        <$> traverse closeAddress (declarationReferenceProvider reference)
    closeAddress (CallerProvider source) = CallerProvider <$> recur source
    closeAddress address@(EnclosingProvider depth)
      | depth >= localDepth
      , Just opened <- resolveOpenedDeclarationProvider resolver (depth - localDepth) = do
          providers <- closureOpenedProviders <$> get
          case findIndex (sameOpen opened) providers of
            Just slot -> pure (EnclosingProvider (localDepth + fromIntegral slot))
            Nothing -> do
              modify' (\state -> state { closureOpenedProviders = providers <> [opened] })
              pure (EnclosingProvider (localDepth + fromIntegral (length providers)))
      | otherwise = pure address
      where
        localDepth = fromIntegral (length [() | DeclarationProviderBound <- bound])
        sameOpen left right = openedDeclarationProviderIdentity left == openedDeclarationProviderIdentity right

retainEvaluatedInput :: ScopedDependentDeclaration -> [ScopedDependentDeclaration] -> [ScopedDependentDeclaration]
retainEvaluatedInput declaration captured
  | any ((== scopedDeclarationOccurrence declaration) . scopedDeclarationOccurrence) captured = captured
  | otherwise = captured <> [declaration]

-- | Close captures of a declaration branch application, scoping declarations
-- only for capture positions proved to be @Block@ slots by the resolved branch.
closeBranchCaptures
  :: Monad effect
  => References
  -> Resolver effect
  -> [BoundName]
  -> [(Bool, Expression)]
  -> StateT ClosureState effect [Expression]
closeBranchCaptures active resolver = go
  where
    go _ [] = pure []
    go bound ((isBlockSlot, capture) : rest)
      | isBlockSlot = do
          (closedCapture, nextBound) <- closeBlockCapture bound capture
          closedRest <- go nextBound rest
          pure (closedCapture : closedRest)
      | otherwise = do
          closedCapture <- rewrite active resolver bound capture
          closedRest <- go bound rest
          pure (closedCapture : closedRest)

    closeBlockCapture bound capture = case capture of
      DeclarationExpression decl -> do
        (closedDecls, nextBound) <- closeBlockDecls active resolver bound [decl]
        case closedDecls of
          [closedDecl] -> pure (DeclarationExpression closedDecl, nextBound)
          _ -> pure (capture, nextBound)
      MapSequence entries -> do
        (closedEntries, nextBound) <- closeBlockEntries bound entries
        pure (MapSequence closedEntries, nextBound)
      AtlasMap entries -> do
        (closedEntries, nextBound) <- closeBlockEntries bound entries
        pure (AtlasMap closedEntries, nextBound)
      SyntaxBoundary inner -> do
        (closedInner, nextBound) <- closeBlockCapture bound inner
        pure (SyntaxBoundary closedInner, nextBound)
      _ -> do
        closed <- rewrite active resolver bound capture
        pure (closed, bound)

    closeBlockEntries bound entries = do
      let decls = [d | DeclarationExpression d <- entries]
          blockScope = map LexicalBound (concatMap declarationBindingNames (filter dependentDeclarationIsLet decls))
            <> withContextualThis bound
          step atPosition [] = pure ([], atPosition)
          step atPosition (entry : rest) = case entry of
            DeclarationExpression decl -> do
              closedDecl <- closeDeclaration active resolver atPosition decl
              let nextScope
                    | dependentDeclarationIsLet decl = atPosition
                    | otherwise = map LexicalBound (declarationBindingNames decl) <> atPosition
              (closedRest, finalScope) <- step nextScope rest
              pure (DeclarationExpression closedDecl : closedRest, finalScope)
            other -> do
              closedOther <- rewrite active resolver atPosition other
              (closedRest, finalScope) <- step atPosition rest
              pure (closedOther : closedRest, finalScope)
      step blockScope entries

    withContextualThis bound
      | any isFixedThis bound = bound
      | otherwise = ContextualBound ContextualThis : bound
    isFixedThis FixedThisBound = True
    isFixedThis _ = False

closeBlockDecls
  :: Monad effect
  => References
  -> Resolver effect
  -> [BoundName]
  -> [DependentDeclaration Expression Expression]
  -> StateT ClosureState effect
      ([DependentDeclaration Expression Expression], [BoundName])
closeBlockDecls active declarationsResolver bound entries =
  closeEntries blockScope entries
  where
    blockScope = localNames (filter dependentDeclarationIsLet entries) <> contextualBound
    contextualBound
      | any isFixedThis bound = bound
      | otherwise = ContextualBound ContextualThis : bound
    isFixedThis FixedThisBound = True
    isFixedThis _ = False
    localNames = map LexicalBound . concatMap declarationBindingNames

    closeEntries atPosition [] = pure ([], atPosition)
    closeEntries atPosition (entry : rest) = do
      closedEntry <- closeDeclaration active declarationsResolver atPosition entry
      let nextScope
            | dependentDeclarationIsLet entry = atPosition
            | otherwise = localNames [entry] <> atPosition
      (closedRest, resultScope) <- closeEntries nextScope rest
      pure (closedEntry : closedRest, resultScope)

rewriteBlockParts
  :: Monad effect
  => References
  -> Resolver effect
  -> Resolver effect
  -> [BoundName]
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> StateT ClosureState effect
      ([DependentDeclaration Expression Expression], Expression)
rewriteBlockParts active declarationsResolver resultResolver bound entries result = do
  (closedEntries, resultScope) <- closeBlockDecls active declarationsResolver bound entries
  closedResult <- rewrite active resultResolver resultScope result
  pure (closedEntries, closedResult)

closeDeclaration
  :: Monad effect => References -> Resolver effect -> [BoundName]
  -> DependentDeclaration Expression Expression
  -> StateT ClosureState effect (DependentDeclaration Expression Expression)
closeDeclaration active resolver bound declaration = do
  let declarationHead = dependentDeclarationHead declaration
      parameters = map (LexicalBound . simpleIdentifierStringText)
        (declarationCaptureNames declarationHead)
  headExpression <- traverseIdentifierExpression
    (rewrite active resolver bound) declarationHead
  implementation <- rewrite active resolver (parameters <> bound)
    (dependentDeclarationImplementation declaration)
  pure declaration
    { dependentDeclarationHead = headExpression
    , dependentDeclarationImplementation = implementation
    }

collectDependency
  :: Monad effect
  => References
  -> Dependency effect
  -> StateT ClosureState effect (Maybe Expression)
collectDependency active dependency =
  case lookup (dependencyKey dependency) active of
    Just ClosureSelf -> do
      modify' (\state -> state { closureSelfReferenced = True })
      pure (Just (contextualAccess ContextualThis))
    Just ClosingCapture -> pure Nothing
    Nothing -> do
      collected <- closureCollected <$> get
      case [ ()
           | (key, _) <- collected
           , key == dependencyKey dependency
           ] of
        _ : _ -> pure Nothing
        [] -> do
          let key = dependencyKey dependency
              declaration = dependencyDeclaration dependency
              pending = (key, declaration)
          modify' (\state -> state
            { closureCollected = collected <> [pending] })
          closedDeclaration <- closeDeclaration
            ((key, ClosingCapture) : active)
            (dependencyResolver dependency)
            []
            declaration
          state <- get
          let transitive = closureCollected state
          put state
            { closureCollected =
                [ if existingKey == key
                    then
                      ( existingKey
                      , closedDeclaration
                      )
                    else entry
                | entry@(existingKey, _) <- transitive
                ]
            }
          pure Nothing

-- A contextual level installs its surface declaration and private accessor
-- together. Closure collection gives both spellings the same lexical owner.
lexicalNameBound :: String -> [BoundName] -> Bool
lexicalNameBound name = any matches
  where
    matches bound = case bound of
      LexicalBound local -> name == local
      GenericNameBound names -> genericNameMember name names
      ContextualBound role ->
        name == contextualSurfaceName role || name == contextualPrivateName role
      FixedThisBound -> False
      DeclarationProviderBound -> False

referencePath :: Expression -> Maybe DependencyPath
referencePath
    (ScopedExpression thisValue body)
  | Just (SimpleIdentifierString name) <- scopedLiteralMemberName body
  , isContextualAccessOf ContextualThis thisValue =
      Just (DependencyPath ContextualThisRoot [name])
referencePath expression
  | FunctionApplication
      (IdentifierReference (SimpleIdentifierString name))
      (EllipsisNatural 0)
      <- expression = Just (DependencyPath AmbientRoot [name])
referencePath (IdentifierReference (SimpleIdentifierString name)) =
  Just (DependencyPath AmbientRoot [name])
referencePath (ScopedExpression source body)
  | Just (SimpleIdentifierString name) <- scopedLiteralMemberName body =
  appendPath name <$> referencePath source
  where
    appendPath field path = path
      { dependencyPathSegments = dependencyPathSegments path <> [field] }
referencePath _ = Nothing

scopedLiteralMemberName :: Expression -> Maybe SimpleIdentifierString
scopedLiteralMemberName expressionValue = case expressionValue of
  IdentifierReference name -> Just name
  SyntaxBoundary inner -> scopedLiteralMemberName inner
  _ -> Nothing

dependencyPathLexicalName :: DependencyPath -> Maybe String
dependencyPathLexicalName path = case dependencyPathSegments path of
  name : _ -> Just name
  [] -> Nothing

parameterNames :: Expression -> [String]
parameterNames value@DependentArgument {} = bindingNames value
parameterNames value@(MapSpecification _ (DependentArgument {})) =
  bindingNames value
parameterNames value
  | Just (named, _) <-
      optionalIdentifierExpression value = bindingNames named
parameterNames value = concatMap parameterNames (expressionChildren value)

declarationBindingNames :: DependentDeclaration Expression Expression -> [String]
declarationBindingNames declaration =
  maybe [] (pure . simpleIdentifierStringText)
    (literalIdentifierName (dependentDeclarationHead declaration))

closureResolver
  :: Monad effect
  => (Scope -> String -> effect (Maybe ScopedDependentDeclaration))
  -> Scope
  -> Resolver effect
closureResolver select scope =
  Resolver resolve (`openedDeclarationProviderAt` scope) resolveBlockSlots
  where
    resolve path = case rootName path of
      Nothing -> pure Nothing
      Just name -> do
        selected <- select scope name
        pure (selected >>= retain path name)

    rootName (DependencyPath ContextualThisRoot [name]) = Just name
    rootName (DependencyPath AmbientRoot [context, name])
      | context == contextualPrivateName ContextualThis = Just name
    rootName (DependencyPath AmbientRoot (name : _)) = Just name
    rootName _ = Nothing

    retain path name scoped
      | Just declaration <- scopedDependentDeclarationValue scoped =
          Just (SourceDependency Dependency
            { dependencyKey = scopedDeclarationOccurrence scoped
            , dependencyDeclaration = declaration
            , dependencyResolver = closureResolver select (scopedDependentDeclarationScope scoped)
            })
      | DependencyPath AmbientRoot (root : _) <- path
      , root == name
      , Just (InterpretedDependentDeclarationValue _) <-
          scopedDependentDeclarationEvaluatedImplementation scoped =
          Just (EvaluatedDependency scoped)
      | scopedDependentDeclarationIsDefinition scoped = Just DefinitionReference
      | otherwise = Nothing

    resolveBlockSlots reference captureCount = do
      maybeBranch <- resolveBranch reference
      case maybeBranch of
        Nothing -> pure []
        Just branch -> branchBlockSlots branch captureCount

    resolveBranch reference = case declarationReferenceProvider reference of
      Nothing -> pure (resolveDeclarationBranchReference reference scope)
      Just (EnclosingProvider depth) -> pure $ do
        opened <- openedDeclarationProviderAt depth scope
        resolveDeclarationBranchInGroup reference (openedDeclarationProviderGroup opened)
      Just (CallerProvider providerExpr) -> case unwrapProviderPath providerExpr of
        Just name -> do
          selected <- select scope name
          pure $ do
            scoped <- selected
            InterpretedDependentDeclarationValue providerVal <-
              scopedDependentDeclarationEvaluatedImplementation scoped
            group <- either (const Nothing) Just (dependentDeclarationsForValue providerVal)
            resolveDeclarationBranchInGroup reference group
        Nothing -> pure Nothing

    unwrapProviderPath (SyntaxBoundary inner) = unwrapProviderPath inner
    unwrapProviderPath (IdentifierReference (SimpleIdentifierString name)) = Just name
    unwrapProviderPath _ = Nothing

    branchBlockSlots branch captureCount = do
      let scoped = scopedDependentDeclarationBranchDeclaration branch
          branchScope = scopedDependentDeclarationScope scoped
      case scopedDependentDeclarationEvaluatedImplementation scoped of
        Just (NativeDependentDeclarationHook ExpressionBlockDeclarationHook) ->
          pure (if captureCount == 2 then [True, False] else replicate captureCount False)
        _ -> do
          let rawSlots =
                [ (isOptionalTarget target, target)
                | StringTemplateInterpolation expr <-
                    NonEmpty.toList (dependentDeclarationBranchTemplate
                      (scopedDependentDeclarationBranch branch))
                , not (isLiteral expr)
                , let target = dependentSlotTarget (captureDescriptor expr)
                ]
              alignedTargets
                | length rawSlots == captureCount = map snd rawSlots
                | otherwise =
                    let required = [target | (False, target) <- rawSlots]
                    in if length required == captureCount then required else []
          traverse (targetIsBlockAST branchScope) alignedTargets

    isLiteral AsciiStringLiteral {} = True
    isLiteral _ = False

    isOptionalTarget (SyntaxBoundary inner) = isOptionalTarget inner
    isOptionalTarget OptionalType {} = True
    isOptionalTarget (DependentArgument _ (Just ann)) = isOptionalTarget ann
    isOptionalTarget _ = False

    targetIsBlockAST branchScope target = case unwrapTarget target of
      IdentifierReference (SimpleIdentifierString name) -> do
        selected <- select branchScope name
        pure (maybe False declarationIsBlockAST selected)
      ScopedExpression (IdentifierReference (SimpleIdentifierString root)) member
        | Just (SimpleIdentifierString memberName) <- scopedLiteralMemberName member -> do
            selected <- select branchScope root
            pure $ maybe False (\scoped -> case scopedDependentDeclarationEvaluatedImplementation scoped of
              Just (InterpretedDependentDeclarationValue providerVal) ->
                case dependentDeclarationsForValue providerVal of
                  Right group ->
                    any (\decl ->
                      literalIdentifierName (dependentDeclarationBindingHead (scopedDeclarationBinding decl))
                        == Just (SimpleIdentifierString memberName)
                      && declarationIsBlockAST decl)
                      (dependentDeclarationGroupMembers group)
                  Left _ -> False
              _ -> False) selected
      _ -> pure False

    unwrapTarget (SyntaxBoundary inner) = unwrapTarget inner
    unwrapTarget (OptionalType inner) = unwrapTarget inner
    unwrapTarget (DependentArgument _ (Just ann)) = unwrapTarget ann
    unwrapTarget other = other

    declarationIsBlockAST scoped = case scopedDependentDeclarationEvaluatedImplementation scoped of
      Just (InterpretedDependentDeclarationValue val) ->
        interpretedDatraType val == interpretedDatraType (syntaxCategoryTypeValue BlockAST)
      _ -> False
