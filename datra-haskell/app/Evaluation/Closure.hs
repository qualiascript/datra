-- | Close expressions and expression blocks over exactly the root
-- declarations they reference. Captures are executable Datra declarations,
-- not snapshots of an ambient scope.
module Evaluation.Closure
  ( DependencyPath (..)
  , DependencyRoot (..)
  , Dependency (..)
  , Resolver (..)
  , closeExpressionBlock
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
  , InterpretedValue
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
import Control.Monad.Trans.State.Strict (State, get, modify', put, runState)
import Numeric.Natural (Natural)

data ActiveReference = ActiveReference
  { activeReferenceExpression :: Expression
  , activeReferenceIsClosureSelf :: Bool
  }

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
  }

data ClosureRegion = BodySyntax | ClosureInputSyntax

data BoundName
  = LexicalBound String
  | ContextualBound ContextualRole
  | FixedThisBound
  deriving (Eq)

closeExpression
  :: Resolver
  -> Maybe DeclarationOccurrence
  -> Bool
  -> Expression
  -> ClosedExpression
closeExpression resolver self explicitSelf original =
  makeClosedExpression definitions closedBody
  where
    expression = original
    active = maybe []
      (\key ->
        [ ( key
          , ActiveReference (contextualAccess ContextualThis) True
          )
        ]) self
    initiallyBound
      | explicitSelf = [FixedThisBound, ContextualBound ContextualThis]
      | otherwise = []
    (rewritten, ClosureState recursive collected _) =
      runState
        (rewrite active resolver initiallyBound expression)
        (ClosureState False [] [])
    definitions = dependencyDefinitions collected
    selfBound = explicitSelf || recursive
    closedBody
      | selfBound = Fun rewritten
      | otherwise = rewritten

closeExpressionBlock
  :: Resolver
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> EvaluatedExpressionBlock
closeExpressionBlock resolver = closeExpressionBlockWith resolver resolver

closeExpressionBlockWith
  :: Resolver
  -> Resolver
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> EvaluatedExpressionBlock
closeExpressionBlockWith declarationsResolver resultResolver declarations yielded =
  EvaluatedExpressionBlock
    (makeExpressionBlock
      (dependencyDefinitions (closureCollected finalState))
      closedDeclarations
      closedYielded)
    (map snd (closureProviderInputs finalState))
  where
    ((closedDeclarations, closedYielded), finalState) = runState
      (rewriteBlockParts [] declarationsResolver resultResolver []
        declarations yielded)
      (ClosureState False [] [])

rewrite :: References -> Resolver -> [BoundName]
  -> Expression -> State ClosureState Expression
rewrite = rewriteInRegion BodySyntax

rewriteInRegion :: ClosureRegion -> References -> Resolver -> [BoundName]
  -> Expression -> State ClosureState Expression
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
rewriteInRegion _ _ _ bound expression
  | Just path <- referencePath expression
  , Just lexicalName <- dependencyPathLexicalName path
  , lexicalNameBound lexicalName bound = pure expression
rewriteInRegion _ active resolver bound expression
  | Just path <- referencePath expression
  , Just lexicalName <- dependencyPathLexicalName path
  , not (lexicalNameBound lexicalName bound)
  , Just dependency <- resolveDependency resolver path = do
      replacement <- collectDependency active dependency
      pure (maybe expression id replacement)
rewriteInRegion ClosureInputSyntax _ resolver _ expression
  | Just path <- referencePath expression
  , Just (occurrence, name, value) <- resolveProviderInput resolver path = do
      modify' (\state -> state
        { closureProviderInputs = case lookup occurrence (closureProviderInputs state) of
            Just _ -> closureProviderInputs state
            Nothing -> closureProviderInputs state <> [(occurrence, (name, value))]
        })
      pure expression
rewriteInRegion _ _ _ _ expression
  | Just path <- referencePath expression
  , referencePathIsInternalContext path = pure expression
rewriteInRegion _ _ resolver _ expression
  | Just path <- referencePath expression
  , resolveDefinitionReference resolver path = pure expression

rewriteInRegion region active resolver bound expression =
  case expression of
    FunctionApplication
        (FunctionTypeExpression domain codomain)
        (FunctionBody entries result) -> do
      let parameters = parameterNames domain <>
            map simpleIdentifierStringText
              (concatMap genericLiteralNames (genericBinders domain))
      closedDomain <- rewrite active resolver
        (map LexicalBound parameters <> bound) domain
      closedCodomain <- rewrite active resolver
        (map LexicalBound parameters <> bound) codomain
      body <- rewrite active resolver
        (ContextualBound ContextualIt : map LexicalBound parameters <> bound)
        (FunctionBody entries result)
      pure (FunctionApplication
        (FunctionTypeExpression closedDomain closedCodomain)
        body)
    FunctionBody entries result -> do
      (closedEntries, closedResult) <- rewriteBlockParts
        active resolver resolver bound entries result
      pure (FunctionBody closedEntries closedResult)
    ScopedExpression source body ->
      ScopedExpression <$> provider source <*> recur body
    DeclarationBranchExpression reference ->
      DeclarationBranchExpression <$> closeProvider reference
    DeclarationBranchApplication reference captures ->
      DeclarationBranchApplication <$> closeProvider reference <*> traverse recur captures
    _ -> traverseExpressionChildren recur expression
  where
    recur = rewriteInRegion region active resolver bound
    provider = rewriteInRegion ClosureInputSyntax active resolver bound
    closeProvider reference =
      (\source -> reference { declarationReferenceProvider = source })
        <$> traverse provider (declarationReferenceProvider reference)

rewriteBlockParts
  :: References
  -> Resolver
  -> Resolver
  -> [BoundName]
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> State ClosureState
      ([DependentDeclaration Expression Expression], Expression)
rewriteBlockParts active declarationsResolver resultResolver bound entries result = do
  (closedEntries, resultScope) <- closeEntries blockScope entries
  closedResult <- rewrite active resultResolver resultScope result
  pure (closedEntries, closedResult)
  where
    blockScope = localNames (filter dependentDeclarationIsLet entries) <> contextualBound
    contextualBound
      | FixedThisBound `elem` bound = bound
      | otherwise = ContextualBound ContextualThis : bound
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
  :: References -> Resolver -> [BoundName]
  -> DependentDeclaration Expression Expression
  -> State ClosureState (DependentDeclaration Expression Expression)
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
  :: References
  -> Dependency
  -> State ClosureState (Maybe Expression)
collectDependency active dependency =
  case lookup (dependencyKey dependency) active of
    Just reference -> do
      if activeReferenceIsClosureSelf reference
        then modify' (\state -> state
          { closureSelfReferenced = True })
        else pure ()
      pure (Just (activeReferenceExpression reference))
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
              reference = declarationReference declaration
          modify' (\state -> state
            { closureCollected = collected <> [pending] })
          closedDeclaration <- closeDeclaration
            ((key, ActiveReference reference False) : active)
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

declarationReference
  :: DependentDeclaration Expression Expression
  -> Expression
declarationReference declaration = case bindingNames
    (DeclarationExpression declaration) of
  name : _ -> IdentifierReference (SimpleIdentifierString name)
  [] -> contextualAccess ContextualThis

dependencyDefinitions :: Collected -> [DependentDeclaration Expression Expression]
dependencyDefinitions = map snd

contextualBoundDepth :: ContextualRole -> [BoundName] -> Natural
contextualBoundDepth role =
  fromIntegral . length . filter (== ContextualBound role)

-- A contextual level installs its surface declaration and private accessor
-- together. Closure collection gives both spellings the same lexical owner.
lexicalNameBound :: String -> [BoundName] -> Bool
lexicalNameBound name = any matches
  where
    matches bound = case bound of
      LexicalBound local -> name == local
      ContextualBound role ->
        name == contextualSurfaceName role || name == contextualPrivateName role
      FixedThisBound -> False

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

referencePathIsInternalContext :: DependencyPath -> Bool
referencePathIsInternalContext path =
  dependencyPathRoot path == ContextualRoot ContextualThis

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

closureResolver :: Scope -> Resolver
closureResolver scope = resolver
  where
    resolver = Resolver resolve evaluatedInput contextualDepth definitionReference
    definitionReference path
      | dependencyPathRoot path == ContextualRoot ContextualThis = True
      | otherwise = case dependencyPathSegments path of
          [] -> False
          name : _ -> definitionName name
    definitionName name =
      any scopedDependentDeclarationIsDefinition
          [ scoped
          | layer <- scopeDependentDeclarationLayers scope
          , scoped <- dependentDeclarationCandidates name layer
          ]
    -- Evaluated contextual values are not reconstructed as source syntax.
    contextualDepth _ _ = Nothing
    resolve path
      | dependencyPathRoot path == ContextualRoot ContextualThis =
          case dependencyPathSegments path of
            [name] -> resolveAmbient [name]
            _ -> Nothing
      | otherwise = resolveAmbient (dependencyPathSegments path)
    resolveAmbient [] = Nothing
    resolveAmbient [context, name]
      | context == contextualPrivateName ContextualThis =
          resolveAmbient [name]
    resolveAmbient (name : _)
      | Just scoped <- dependentDeclarationByName name scope
      , Just declaration <- scopedDependentDeclarationValue scoped
      , let lexical = scopedDependentDeclarationScope scoped =
          Just Dependency
            { dependencyKey = scopedDeclarationOccurrence scoped
            , dependencyDeclaration = declaration
            , dependencyResolver = closureResolver lexical
            }
    resolveAmbient _ = Nothing
    evaluatedInput path
      | DependencyPath AmbientRoot (name : _) <- path
      , Just scoped <- dependentDeclarationByName name scope
      , Just (InterpretedDependentDeclarationValue value) <-
          scopedDependentDeclarationEvaluatedImplementation scoped =
          Just (scopedDeclarationOccurrence scoped, SimpleIdentifierString name, value)
      | otherwise = Nothing
