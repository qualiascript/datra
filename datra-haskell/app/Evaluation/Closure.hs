-- | Close a function over exactly the identifier definitions it references.
-- Dependency blocks are executable Datra, not snapshots of an ambient scope.
module Evaluation.Closure
  ( DependencyKey (..)
  , DependencyPath (..)
  , DependencyRoot (..)
  , Dependency (..)
  , Resolver (..)
  , closeExpressionBlock
  , closeFunction
  ) where

import DatraTypes.Closure
import DatraTypes
  ( ClosedExpression
  , ExpressionBlock
  , makeClosedExpression
  , makeExpressionBlock
  )
import DatraLanguage.DependentDeclaration
  ( bindingNames
  , dependentDeclarationWithImplementation
  )
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
import Control.Monad.Trans.State.Strict (State, get, modify', put, runState)
import Numeric.Natural (Natural)

data ActiveReference = ActiveReference
  { activeReferenceExpression :: Expression
  , activeReferenceIsClosureSelf :: Bool
  }

type References = [(DependencyKey, ActiveReference)]
type Collected =
  [ ( DependencyKey
    , DependentDeclaration Expression Expression
    )
  ]

data ClosureState = ClosureState
  { closureSelfReferenced :: Bool
  , closureSelfReferencedInDefinition :: Bool
  , closureCollected :: Collected
  }

data BoundName
  = LexicalBound String
  | ContextualBound ContextualRole
  | FixedThisBound
  deriving (Eq)

closeFunction
  :: Resolver
  -> Maybe DependencyKey
  -> Bool
  -> Bool
  -> Expression
  -> ClosedExpression
closeFunction resolver self explicitSelf selfIncludesDependencies expression =
  close resolver self
    explicitSelf selfIncludesDependencies expression

closeExpressionBlock
  :: Resolver
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> ExpressionBlock
closeExpressionBlock resolver declarations yielded =
  makeExpressionBlock
    (dependencyDefinitions (closureCollected finalState))
    closedDeclarations
    closedYielded
  where
    ((closedDeclarations, closedYielded), finalState) = runState
      (rewriteBlockParts False [] resolver []
        declarations yielded)
      (ClosureState False False [])

close :: Resolver
  -> Maybe DependencyKey -> Bool -> Bool -> Expression -> ClosedExpression
close resolver self
    explicitSelf _ original = makeClosedExpression definitions closedBody
  where
    expression = original
    active = maybe []
      (\key ->
        [ ( key
          , ActiveReference (contextualAccess ContextualThis) True
          )
        ]) self
    initiallyBound
      | explicitSelf =
          [ FixedThisBound
          , ContextualBound ContextualThis
          , LexicalBound (contextualPrivateName ContextualThis)
          ]
      | otherwise = []
    (rewritten, ClosureState recursive _ collected) =
      runState
        (rewrite False active resolver initiallyBound expression)
        (ClosureState False False [])
    definitions = dependencyDefinitions collected
    selfBound = explicitSelf || recursive
    closedBody
      | selfBound = Fun rewritten
      | otherwise = rewritten

rewrite :: Bool -> References -> Resolver -> [BoundName]
  -> Expression -> State ClosureState Expression
rewrite inDefinition active resolver bound
    (MapAccess thisValue index)
  | isContextualAccessOf ContextualThis thisValue
  , Just name <- resolveScopeIndex resolver index = do
      -- Pure captured selectors have a fixed result. Retain the calculation's
      -- dependencies as well as the selected declaration, without rebuilding
      -- unrelated entries of the original scope map.
      _ <- rewrite inDefinition active resolver bound index
      value <- rewrite inDefinition active resolver bound
        (IdentifierReference (SimpleIdentifierString name))
      pure (DependentArgument
        (literalIdentifierExpression (SimpleIdentifierString name))
        (Just value))
rewrite inDefinition active resolver bound expression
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
            replacement <- collectDependency inDefinition active dependency
            pure (maybe expression id replacement)
          Nothing -> pure expression
rewrite _ _ _ bound expression
  | Just path <- referencePath expression
  , Just lexicalName <- dependencyPathLexicalName path
  , LexicalBound lexicalName `elem` bound = pure expression
rewrite inDefinition active resolver bound expression
  | Just path <- referencePath expression
  , Just lexicalName <- dependencyPathLexicalName path
  , LexicalBound lexicalName `notElem` bound
  , Just dependency <- resolveDependency resolver path = do
      replacement <- collectDependency inDefinition active dependency
      pure (maybe expression id replacement)
rewrite _ _ _ _ expression
  | Just path <- referencePath expression
  , referencePathIsInternalContext path = pure expression
rewrite _ _ resolver _ expression
  | Just path <- referencePath expression
  , resolveDefinitionReference resolver path = pure expression

rewrite inDefinition active resolver bound expression =
  case expression of
    FunctionApplication
        (FunctionTypeExpression generics domain codomain)
        (FunctionBody entries result) -> do
      let parameters = parameterNames domain
      closedGenerics <- traverse
        (\binder -> do
          closedBound <- rewrite inDefinition active resolver bound
            (genericArgumentBound (genericBinderArgument binder))
          pure binder
            { genericBinderArgument =
                (genericBinderArgument binder)
                  { genericArgumentBound = closedBound
                  }
            })
        generics
      closedDomain <- rewrite inDefinition active resolver
        (map LexicalBound parameters <> bound) domain
      closedCodomain <- rewrite inDefinition active resolver
        (map LexicalBound parameters <> bound) codomain
      body <- rewrite inDefinition active resolver
        ( ContextualBound ContextualIt
        : LexicalBound (contextualPrivateName ContextualIt)
        : map LexicalBound parameters <> bound)
        (FunctionBody entries result)
      pure (FunctionApplication
        (FunctionTypeExpression closedGenerics closedDomain closedCodomain)
        body)
    FunctionBody entries result -> do
      (closedEntries, closedResult) <- rewriteBlockParts
        inDefinition active resolver bound entries result
      pure (FunctionBody closedEntries closedResult)
    _ -> traverseExpressionChildren recur expression
  where
    recur = rewrite inDefinition active resolver bound

rewriteBlockParts
  :: Bool
  -> References
  -> Resolver
  -> [BoundName]
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> State ClosureState
      ([DependentDeclaration Expression Expression], Expression)
rewriteBlockParts inDefinition active resolver bound entries result = do
  closedEntries <- traverse (traverseDependentDeclaration inside) entries
  closedResult <- inside result
  pure (closedEntries, closedResult)
  where
    names = concatMap declarationBindingNames entries
    -- A block binds its own declaration names and contextual @this@. These
    -- names are structural inputs to closing, so the result type guarantees
    -- that block traversal cannot change the outer AST form.
    contextualBound
      | FixedThisBound `elem` bound = map LexicalBound names <> bound
      | otherwise =
          ContextualBound ContextualThis
          : LexicalBound (contextualPrivateName ContextualThis)
          : map LexicalBound names <> bound
    inside = rewrite inDefinition active
      resolver { resolveScopeIndex = const Nothing }
      contextualBound

collectDependency
  :: Bool
  -> References
  -> Dependency
  -> State ClosureState (Maybe Expression)
collectDependency inDefinition active dependency =
  case lookup (dependencyKey dependency) active of
    Just reference -> do
      if activeReferenceIsClosureSelf reference
        then modify' (\state -> state
          { closureSelfReferenced = True
          , closureSelfReferencedInDefinition =
              closureSelfReferencedInDefinition state || inDefinition
          })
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
          value <- rewrite True
            ((key, ActiveReference reference False) : active)
            (dependencyResolver dependency)
            []
            (dependentDeclarationImplementation
              (dependencyDeclaration dependency))
          state <- get
          let transitive = closureCollected state
          put state
            { closureCollected =
                [ if existingKey == key
                    then
                      ( existingKey
                      , dependentDeclarationWithImplementation value declaration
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
