-- | Scope and evaluator bridge supplying 'Resolver' to 'Evaluation.Closure'.
module Evaluation.Closure.Resolver
  ( scopeClosureResolver
  ) where

import Control.Applicative ((<|>))
import Data.List (genericDrop)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (isNothing, listToMaybe)
import DatraLanguage.AST
  ( DeclarationBranchProvider (CallerProvider)
  , DeclarationBranchReference (declarationReferenceProvider)
  , DependentDeclaration (dependentDeclarationImplementation)
  , Expression (..)
  )
import DatraLanguage.ContextualDeclaration
  ( contextualPrivateName
  , isContextualAccessOf
  )
import DatraLanguage.DependentDeclaration
  ( dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate
  )
import DatraTypes
  ( DeclarationNameEvidence (declarationPreparedBranches)
  , EvaluatedDependentDeclarationImplementation
      ( InterpretedDependentDeclarationValue
      , NativeDependentDeclarationHook
      )
  , InterpretingError
  , NativeDeclarationHook (ExpressionBlockDeclarationHook)
  , PreparedDependentDeclaration (preparedDeclarationCaptures)
  , PreparedDependentSlot (preparedDependentSlotTarget)
  , evaluatedIdentifierNameDomain
  , isBlockCaptureTarget
  , literalNameDomain
  , optionalUnderlying
  , prepareGenericNameFamily
  , unionNameDomain
  )
import DatraTypes.Closure
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter)
import DatraTypes.Scope
  ( DeclarationLayerIdentity (ContextualDeclarationLayer)
  , DeclarationLayerImportPolicy (PreferentialImport)
  , DependentDeclarationLayer (dependentDeclarationLayerIdentity)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration
  , dependentDeclarationLayerMembers
  , scopedDeclarationOccurrence
  )
import Evaluation.Declaration.Branch (prepareDependentDeclarationBranchWith)
import Evaluation.Scope
  ( declarationAcceptsName
  , dependentDeclarationsForValue
  , extendImportedDependentDeclarations
  , openedDeclarationProviderAt
  , resolveDeclarationBranchInGroup
  , resolveStaticDeclarationBranch
  , StaticProviderStep (..)
  , staticProviderStep
  , scopeChildEvaluationIdentity
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationIsDefinition
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationValue
  )

scopeClosureResolver
  :: ScopedInterpreter
  -> ResolutionStack
  -> (ScopedDependentDeclaration -> ResolutionStack -> ResolutionStack)
  -> (Scope -> String -> Either InterpretingError (Maybe ScopedDependentDeclaration))
  -> Scope
  -> Resolver
scopeClosureResolver evaluate resolving seedDeclaration select scope = Resolver
  { resolveName = resolveOne
  , resolveStaticPath = resolvePathTail
  , resolveBranch = resolveStaticBranchDep
  , resolveOpenedDeclarationProvider = (`openedDeclarationProviderAt` scope)
  , classifyBranchCaptures = classifyCaptures
  , isExpressionBlockBranch = isBlockHookBranch
  , resolveContextualRole = resolveContextual
  , resolveGenericBinder = resolveGeneric
  , resolveDependentIdentifierDomain = resolveIdentifierDomain
  , evaluateStaticValue = evalStatic
  }
  where
    recurse = scopeClosureResolver evaluate resolving seedDeclaration select

    resolveOne name = case select scope name of
      Right (Just scoped) -> maybe DependencyAbsent DependencyResolved (retain scoped)
      Right Nothing -> DependencyAbsent
      Left _ -> DependencyDeferred

    resolvePathTail (rootName :| tailNames) =
      walkStaticTail [] scope (rootName : tailNames)

    walkStaticTail _ _ [] = DependencyAbsent
    walkStaticTail seen currentScope (segment : rest) =
      case select currentScope segment of
        Left _ -> DependencyDeferred
        Right Nothing -> DependencyAbsent
        Right (Just scoped)
          | null rest ->
              maybe DependencyAbsent DependencyResolved (retain scoped)
          | otherwise -> case staticProviderStep scoped of
              StaticProviderValue val ->
                case dependentDeclarationsForValue val of
                  Left _ -> DependencyAbsent
                  Right group ->
                    let opened = extendImportedDependentDeclarations
                          PreferentialImport group currentScope
                    in walkStaticTail seen opened rest
              StaticProviderAlias occ aliasScope aliasPath
                | occ `notElem` seen ->
                    walkStaticTail (occ : seen) aliasScope (aliasPath <> rest)
              _ -> DependencyDeferred

    resolveStaticBranchDep reference =
      case resolveStaticDeclarationBranch reference scope of
        Nothing -> DependencyAbsent
        Just branch ->
          maybe DependencyAbsent DependencyResolved
            (retain (scopedDependentDeclarationBranchDeclaration branch))

    retain scoped
      | Just declaration <- scopedDependentDeclarationValue scoped =
          Just (SourceDependency Dependency
            { dependencyKey = scopedDeclarationOccurrence scoped
            , dependencyDeclaration = declaration
            , dependencyResolver = recurse (scopedDependentDeclarationScope scoped)
            })
      | Just (InterpretedDependentDeclarationValue _) <-
          scopedDependentDeclarationEvaluatedImplementation scoped =
          Just (EvaluatedDependency scoped)
      | scopedDependentDeclarationIsDefinition scoped = Just DefinitionReference
      | otherwise = Nothing

    isBlockHookBranch reference =
      case resolveStaticDeclarationBranch reference scope of
        Just branch ->
          case scopedDependentDeclarationEvaluatedImplementation
                 (scopedDependentDeclarationBranchDeclaration branch) of
            Just (NativeDependentDeclarationHook ExpressionBlockDeclarationHook) -> True
            _ -> False
        Nothing -> False

    resolveContextual name = go (scopeDependentDeclarationLayers scope)
      where
        go [] = Nothing
        go (layer : rest) =
          case filter (declarationAcceptsName name) (dependentDeclarationLayerMembers layer) of
            [] -> go rest
            matches -> case dependentDeclarationLayerIdentity layer of
              Just (ContextualDeclarationLayer role)
                | any (isContextualMember role) matches -> Just role
              _ -> Nothing
        isContextualMember role scoped =
          case scopedDependentDeclarationValue scoped of
            Just decl -> isContextualAccessOf role (dependentDeclarationImplementation decl)
            Nothing -> name == contextualPrivateName role

    resolveGeneric argument =
      either (const Nothing) Just
        (prepareGenericNameFamily
          (evaluate (scopeChildEvaluationIdentity 0 scope) scope resolving)
          argument)

    resolveIdentifierDomain expr = case expr of
      SyntaxBoundary inner -> resolveIdentifierDomain inner
      OptionalType inner -> resolveIdentifierDomain inner
      IdentifierExpression inner -> resolveIdentifierDomain inner
      EitherType left right ->
        unionNameDomain <$> resolveIdentifierDomain left <*> resolveIdentifierDomain right
      AsciiStringLiteral name -> Just (literalNameDomain name)
      _ ->
        either (const Nothing) (Just . evaluatedIdentifierNameDomain)
          (evaluate (scopeChildEvaluationIdentity 0 scope) scope resolving expr)

    evalStatic expr =
      either (const Nothing) Just
        (evaluate (scopeChildEvaluationIdentity 0 scope) scope resolving expr)

    classifyCaptures reference captures =
      case lookupBranch reference of
        Nothing -> defaultCaptures
        Just branch ->
          case cachedBranch branch of
            Just prepared ->
              maybe defaultCaptures id
                (pairBranchCaptures (preparedDeclarationCaptures prepared) captures)
            Nothing ->
              let decl = scopedDependentDeclarationBranchDeclaration branch
                  familyScope = scopedDependentDeclarationFamilyScope decl
                  seededResolving = seedDeclaration decl resolving
                  template = dependentDeclarationBranchTemplate
                    (scopedDependentDeclarationBranchValue branch)
                  evaluateTarget index targetExpr = evaluate
                    (scopeChildEvaluationIdentity index familyScope)
                    familyScope seededResolving targetExpr
              in case prepareDependentDeclarationBranchWith evaluateTarget template of
                  Right prepared ->
                    maybe defaultCaptures id
                      (pairBranchCaptures (preparedDeclarationCaptures prepared) captures)
                  Left _ -> defaultCaptures
      where
        defaultCaptures = map (ExpressionCapture,) captures

        cachedBranch branch = do
          evidence <- scopedDependentDeclarationBranchEvidence branch
          let ordinal = dependentDeclarationBranchOrdinal
                (scopedDependentDeclarationBranchValue branch)
          case declarationPreparedBranches evidence of
            Right preparedBranches ->
              listToMaybe (genericDrop ordinal preparedBranches)
            Left _ -> Nothing

    lookupBranch reference = case declarationReferenceProvider reference of
      Just (CallerProvider providerExpr) ->
        case evaluate (scopeChildEvaluationIdentity 0 scope) scope resolving providerExpr of
          Right providerVal ->
            either (const Nothing) (resolveDeclarationBranchInGroup reference)
              (dependentDeclarationsForValue providerVal)
          Left _ -> Nothing
      _ -> resolveStaticDeclarationBranch reference scope

-- | Structurally align prepared template slots with supplied capture expressions.
-- Matches all slots first, then required slots when optional slots are omitted.
pairBranchCaptures
  :: [PreparedDependentSlot]
  -> [Expression]
  -> Maybe [(CaptureScoping, Expression)]
pairBranchCaptures slots captures =
  pairExact slots captures <|> pairExact requiredSlots captures
  where
    requiredSlots = filter (isNothing . optionalUnderlying . preparedDependentSlotTarget) slots

    pairExact [] [] = Just []
    pairExact (slot : restSlots) (expr : restExprs) =
      ((scopingOf slot, expr) :) <$> pairExact restSlots restExprs
    pairExact _ _ = Nothing

    scopingOf slot
      | isBlockCaptureTarget (preparedDependentSlotTarget slot) = BlockCapture
      | otherwise = ExpressionCapture
