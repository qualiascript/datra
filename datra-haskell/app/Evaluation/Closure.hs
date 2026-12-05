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
  , closeExpression
  , closureResolver
  ) where

import DatraTypes.Closure
import DatraTypes.Scope
import Evaluation.Scope
import DatraTypes
  ( ClosedExpression
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedExpressionBlock (..)
  , GenericNameFamily
  , InterpretedValue
  , genericNameMember
  , makeClosedExpression
  , makeExpressionBlock
  )
import DatraLanguage.DependentDeclaration
  ( bindingNames )
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
import DatraLanguage.IdentifierExpression (traverseIdentifierExpression)
import DatraTypes.FunctionType (genericBinders, genericLiteralNames)
import StringInterpolation (declarationCaptureNames)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, get, modify', put, runStateT)
import Data.List (findIndex)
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
  , closureProviderInputs :: [(DeclarationOccurrence, (SimpleIdentifierString, InterpretedValue))]
  , closureOpenedProviders :: [OpenedDeclarationProvider]
  }

data ClosureRegion = BodySyntax | ClosureInputSyntax
  deriving (Eq)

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
closeExpression resolver self explicitSelf genericNames original = do
  (rewritten, finalState) <- runStateT closeSource (ClosureState False [] [] [])
  let closedBody
        | explicitSelf || closureSelfReferenced finalState = Fun rewritten
        | otherwise = rewritten
  pure $ case (closureProviderInputs finalState, closureOpenedProviders finalState) of
    ([], []) -> Just (makeClosedExpression (map snd (closureCollected finalState)) closedBody)
    _ -> Nothing
  where
    active = [(key, ClosureSelf) | Just key <- [self]]
    initiallyBound
      | explicitSelf = [FixedThisBound, ContextualBound ContextualThis]
      | otherwise = []
    closeSource = case original of
      FunctionApplication (FunctionTypeExpression domain codomain) (FunctionBody entries result) ->
        rewriteTypedFunction active resolver initiallyBound genericNames domain codomain entries result
      _ -> rewrite active resolver initiallyBound original

closeExpressionBlockWith
  :: Monad effect
  => Resolver effect
  -> Resolver effect
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> effect EvaluatedExpressionBlock
closeExpressionBlockWith declarationsResolver resultResolver declarations yielded = do
  ((closedDeclarations, closedYielded), finalState) <- runStateT
    (rewriteBlockParts [] declarationsResolver resultResolver [] declarations yielded)
    (ClosureState False [] [] [])
  pure (EvaluatedExpressionBlock
    (makeExpressionBlock
      (map snd (closureCollected finalState))
      closedDeclarations
      closedYielded)
    (map snd (closureProviderInputs finalState))
    (closureOpenedProviders finalState))

rewrite :: Monad effect => References -> Resolver effect -> [BoundName]
  -> Expression -> StateT ClosureState effect Expression
rewrite = rewriteInRegion BodySyntax

rewriteInRegion :: Monad effect => ClosureRegion -> References -> Resolver effect -> [BoundName]
  -> Expression -> StateT ClosureState effect Expression
rewriteInRegion _ active resolver bound expression
  | FunctionApplication
      (IdentifierReference identifier)
      (EllipsisNatural requestedDepth) <- expression
  , Just role <- contextualRoleForIdentifier identifier
  , let localDepth = contextualBoundDepth role bound =
      if requestedDepth < localDepth
        then pure expression
        else case resolveContextualDepth resolver role
            (requestedDepth - localDepth) of
          Just dependency -> do
            replacement <- collectDependency active dependency
            pure (maybe expression id replacement)
          Nothing -> pure expression
rewriteInRegion region active resolver bound expression = case referencePath expression of
  Just path
    | Just name <- dependencyPathLexicalName path
    , lexicalNameBound name bound -> pure expression
    | otherwise -> do
        resolved <- lift (resolveDependency resolver path)
        case resolved of
          Just (SourceDependency dependency) -> do
            replacement <- collectDependency active dependency
            pure (maybe expression id replacement)
          Just (EvaluatedDependency occurrence name value isDefinition)
            | region == ClosureInputSyntax -> do
                modify' (\state -> state
                  { closureProviderInputs = case lookup occurrence (closureProviderInputs state) of
                      Just _ -> closureProviderInputs state
                      Nothing -> closureProviderInputs state <> [(occurrence, (name, value))]
                  })
                pure expression
            | isDefinition -> pure expression
          Just DefinitionReference -> pure expression
          _ | dependencyPathRoot path == ContextualRoot ContextualThis -> pure expression
            | otherwise -> rewriteRest
  Nothing -> rewriteRest
  where
    rewriteRest = case expression of
      FunctionApplication
          (FunctionTypeExpression domain codomain)
          (FunctionBody entries result) ->
        rewriteTypedFunction active resolver bound [] domain codomain entries result
      FunctionBody entries result -> do
        (closedEntries, closedResult) <- rewriteBlockParts
          active resolver resolver bound entries result
        pure (FunctionBody closedEntries closedResult)
      ScopedExpression source body ->
        ScopedExpression <$> provider source
          <*> rewriteInRegion region active resolver (DeclarationProviderBound : bound) body
      DeclarationBranchExpression reference ->
        DeclarationBranchExpression <$> closeProvider reference
      DeclarationBranchApplication reference captures ->
        DeclarationBranchApplication <$> closeProvider reference <*> traverse recur captures
      _ -> traverseExpressionChildren recur expression
    recur = rewriteInRegion region active resolver bound
    provider = rewriteInRegion ClosureInputSyntax active resolver bound
    closeProvider reference =
      (\source -> reference { declarationReferenceProvider = source })
        <$> traverse closeAddress (declarationReferenceProvider reference)
    closeAddress (CallerProvider source) = CallerProvider <$> provider source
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

rewriteTypedFunction
  :: Monad effect
  => References -> Resolver effect -> [BoundName] -> [GenericNameFamily]
  -> Expression -> Expression -> [DependentDeclaration Expression Expression] -> Expression
  -> StateT ClosureState effect Expression
rewriteTypedFunction active resolver bound genericNames domain codomain entries result = do
  let writtenNames = parameterNames domain
        <> map simpleIdentifierStringText (concatMap genericLiteralNames (genericBinders domain))
      writtenScope = map LexicalBound writtenNames <> bound
      completedScope = map GenericNameBound genericNames <> writtenScope
  closedDomain <- rewrite active resolver writtenScope domain
  closedCodomain <- rewrite active resolver completedScope codomain
  body <- rewrite active resolver (ContextualBound ContextualIt : completedScope)
    (FunctionBody entries result)
  pure (FunctionApplication (FunctionTypeExpression closedDomain closedCodomain) body)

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
  (closedEntries, resultScope) <- closeEntries blockScope entries
  closedResult <- rewrite active resultResolver resultScope result
  pure (closedEntries, closedResult)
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

closeDeclaration
  :: Monad effect => References -> Resolver effect -> [BoundName]
  -> DependentDeclaration Expression Expression
  -> StateT ClosureState effect (DependentDeclaration Expression Expression)
closeDeclaration active resolver bound declaration = do
  let declarationHead = dependentDeclarationHead declaration
      parameters = map (LexicalBound . simpleIdentifierStringText)
        (declarationCaptureNames declarationHead)
  headExpression <- traverseIdentifierExpression
    (rewriteInRegion ClosureInputSyntax active resolver bound) declarationHead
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

contextualBoundDepth :: ContextualRole -> [BoundName] -> Natural
contextualBoundDepth role =
  fromIntegral . length . filter matches
  where
    matches (ContextualBound boundRole) = role == boundRole
    matches _ = False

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
      Just (DependencyPath (ContextualRoot ContextualThis) [name])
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
closureResolver select scope = Resolver resolve (\_ _ -> Nothing) (`openedDeclarationProviderAt` scope)
  where
    resolve path = case rootName path of
      Nothing -> pure Nothing
      Just name -> do
        selected <- select scope name
        pure (selected >>= retain path name)

    rootName (DependencyPath (ContextualRoot ContextualThis) [name]) = Just name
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
      , Just (InterpretedDependentDeclarationValue value) <-
          scopedDependentDeclarationEvaluatedImplementation scoped =
          Just (EvaluatedDependency (scopedDeclarationOccurrence scoped)
            (SimpleIdentifierString name) value (scopedDependentDeclarationIsDefinition scoped))
      | scopedDependentDeclarationIsDefinition scoped = Just DefinitionReference
      | otherwise = Nothing
