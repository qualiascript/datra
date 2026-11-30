module Evaluation.Scope
  ( scopedDependentDeclarationScope
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationValue
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranches
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchFamilyScope
  , scopeDependentDeclarationBranches
  , scopedIdentifierBranches
  , scopedIdentifierMatchingBranches
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationEvaluatedValue
  , scopedDependentDeclarationPublicScope
  , scopedDependentDeclarationOrigin
  , scopedDependentDeclarationIsDefinition
  , dependentDeclarationSingletonName
  , dependentDeclarationLayer
  , withDeclarationLayerImportPolicy
  , extendImportedDeclarationLayer
  , dependentDeclarationCandidates
  , sourceDependentDeclarationBinding
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , extendImportedDependentDeclarations
  , replaceDependentDeclarationLayer
  , dependentDeclarationByName
  , declarationDefinitionByName
  , scopedDeclarationDefinition
  , publicScopeForValue
  , rootScope
  , enterScope
  , enterScopeWithDeclarations
  , enterScopeWithReceiver
  , handoffScopeValue
  , scopeProtectedValues
  ) where

import Control.Applicative ((<|>))
import DatraLanguage.AST
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranches
  , identifierExpressionBranches
  )
import DatraTypes
import DatraTypes.Closure (DependencyAddress)
import DatraTypes.Contextual (emptyScopeContextualLevels)
import DatraTypes.Scope
import DatraTypes.Scope.Protection
import Evaluation.Scope.Protection
import StringInterpolation (identifierExpressionMatchingBranches)

-- | One branch of one scoped source declaration. The constructor is private,
-- so a branch can only be paired with the scope of the declaration that
-- produced it.
data ScopedDependentDeclarationBranch = ScopedDependentDeclarationBranch
  ScopedDependentDeclaration
  DependentDeclarationBranch

scopedDependentDeclarationBranches
  :: ScopedDependentDeclaration
  -> [ScopedDependentDeclarationBranch]
scopedDependentDeclarationBranches scoped = case
    scopedDependentDeclarationValue scoped of
  Nothing -> []
  Just declaration ->
    [ ScopedDependentDeclarationBranch scoped branch
    | branch <- dependentDeclarationBranches declaration
    ]

scopedDependentDeclarationBranchValue
  :: ScopedDependentDeclarationBranch
  -> DependentDeclarationBranch
scopedDependentDeclarationBranchValue
    (ScopedDependentDeclarationBranch _ branch) = branch

scopedDependentDeclarationBranchFamilyScope
  :: ScopedDependentDeclarationBranch
  -> Scope
scopedDependentDeclarationBranchFamilyScope
    (ScopedDependentDeclarationBranch scoped _) =
  scopedDependentDeclarationFamilyScope scoped

scopeDependentDeclarationBranches
  :: Scope
  -> [ ( ScopedDependentDeclarationBranch
       , DeclarationLayerImportPolicy
       , Int
       )
     ]
scopeDependentDeclarationBranches scope =
  [ (branch, dependentDeclarationLayerImportPolicy layer, layerIndex)
  | (layerIndex, layer) <- zip [0 ..]
      (scopeDependentDeclarationLayers scope)
  , scoped <- dependentDeclarationLayerMembers layer
  , branch <- scopedDependentDeclarationBranches scoped
  ]

scopedDependentDeclarationScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationScope = scopedDeclarationCapturedScope

scopedDependentDeclarationFamilyScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationFamilyScope = scopedDeclarationFamilyCapturedScope

scopedDependentDeclarationValue
  :: ScopedDependentDeclaration
  -> Maybe (DependentDeclaration Expression)
scopedDependentDeclarationValue scoped = case
    scopedDependentDeclarationImplementation scoped of
  SourceDependentDeclarationImplementation implementation ->
    Just (DependentDeclaration
      (dependentDeclarationBindingHead binding)
      (dependentDeclarationBindingModifiers binding)
      implementation)
  EvaluatedDependentDeclarationImplementation _ -> Nothing
  where
    binding = scopedDeclarationBinding scoped

scopedIdentifierBranches
  :: ScopedDependentDeclaration
  -> [[StringTemplateInterpolation Expression]]
scopedIdentifierBranches = identifierExpressionBranches
  . dependentDeclarationBindingHead
  . scopedDeclarationBinding

scopedIdentifierMatchingBranches
  :: String
  -> ScopedDependentDeclaration
  -> [[StringTemplateInterpolation Expression]]
scopedIdentifierMatchingBranches requested =
  identifierExpressionMatchingBranchesFor requested
    . dependentDeclarationBindingHead
    . scopedDeclarationBinding
  where
    identifierExpressionMatchingBranchesFor name identifier =
      identifierExpressionMatchingBranches identifier name

scopedDependentDeclarationImplementation
  :: ScopedDependentDeclaration
  -> DependentDeclarationImplementation
scopedDependentDeclarationImplementation = dependentDeclarationBindingImplementation
  . scopedDeclarationBinding

scopedDependentDeclarationEvaluatedValue
  :: ScopedDependentDeclaration
  -> Maybe InterpretedValue
scopedDependentDeclarationEvaluatedValue scoped = case
    scopedDependentDeclarationImplementation scoped of
  EvaluatedDependentDeclarationImplementation value -> Just value
  SourceDependentDeclarationImplementation _ -> Nothing

scopedDependentDeclarationPublicScope
  :: ScopedDependentDeclaration
  -> Maybe Scope
scopedDependentDeclarationPublicScope = dependentDeclarationBindingPublicScope
  . scopedDeclarationBinding

scopedDependentDeclarationOrigin
  :: ScopedDependentDeclaration
  -> Maybe DependencyAddress
scopedDependentDeclarationOrigin = dependentDeclarationBindingOrigin
  . scopedDeclarationBinding

scopedDependentDeclarationIsDefinition
  :: ScopedDependentDeclaration
  -> Bool
scopedDependentDeclarationIsDefinition =
  elem DeclarationDef
    . dependentDeclarationBindingModifiers
    . scopedDeclarationBinding

dependentDeclarationSingletonName
  :: ScopedDependentDeclaration
  -> Maybe String
dependentDeclarationSingletonName scoped =
  case scopedIdentifierBranches scoped of
    [[StringTemplateInterpolation (AsciiStringLiteral name)]] -> Just name
    _ -> Nothing

dependentDeclarationLayer
  :: [ScopedDependentDeclaration]
  -> DependentDeclarationLayer
dependentDeclarationLayer =
  DependentDeclarationLayer LocalDeclarationLayer Nothing

withDeclarationLayerImportPolicy
  :: DeclarationLayerImportPolicy
  -> DependentDeclarationLayer
  -> DependentDeclarationLayer
withDeclarationLayerImportPolicy policy layer = layer
  { dependentDeclarationLayerImportPolicy = policy
  , dependentDeclarationLayerIdentity = case policy of
      LocalDeclarationLayer -> dependentDeclarationLayerIdentity layer
      PreferentialImport -> Nothing
      StrictImport -> Nothing
  }

extendImportedDeclarationLayer
  :: DeclarationLayerImportPolicy
  -> DependentDeclarationLayer
  -> Scope
  -> Scope
extendImportedDeclarationLayer policy layer scope = scope
  { scopeDependentDeclarationLayers =
      withDeclarationLayerImportPolicy policy layer
        : scopeDependentDeclarationLayers scope }

dependentDeclarationCandidates
  :: String
  -> DependentDeclarationLayer
  -> [ScopedDependentDeclaration]
dependentDeclarationCandidates name layer =
  filter
    (not . null . scopedIdentifierMatchingBranches name)
    (dependentDeclarationLayerMembers layer)

sourceDependentDeclarationBinding
  :: DependentDeclaration Expression
  -> DependentDeclarationBinding
sourceDependentDeclarationBinding declaration = DependentDeclarationBinding
  { dependentDeclarationBindingHead = dependentDeclarationHead declaration
  , dependentDeclarationBindingModifiers =
      dependentDeclarationModifierApplications declaration
  , dependentDeclarationBindingImplementation =
      SourceDependentDeclarationImplementation
        (dependentDeclarationImplementation declaration)
  , dependentDeclarationBindingOrigin = Nothing
  , dependentDeclarationBindingDefinition = Nothing
  , dependentDeclarationBindingPublicScope = Nothing
  }

evaluatedDependentDeclaration
  :: String
  -> InterpretedValue
  -> DependentDeclarationBinding
evaluatedDependentDeclaration name value = DependentDeclarationBinding
  { dependentDeclarationBindingHead = literalIdentifierExpression
      (SimpleIdentifierString name)
  , dependentDeclarationBindingModifiers = []
  , dependentDeclarationBindingImplementation =
      EvaluatedDependentDeclarationImplementation value
  , dependentDeclarationBindingOrigin = Nothing
  , dependentDeclarationBindingDefinition = Nothing
  , dependentDeclarationBindingPublicScope = Nothing
  }

extendDependentDeclarations :: [DependentDeclarationBinding] -> Scope -> Scope
extendDependentDeclarations = extendDependentDeclarationsWithPolicy
  LocalDeclarationLayer

extendImportedDependentDeclarations
  :: DeclarationLayerImportPolicy
  -> [DependentDeclarationBinding]
  -> Scope
  -> Scope
extendImportedDependentDeclarations = extendDependentDeclarationsWithPolicy

replaceDependentDeclarationLayer
  :: DeclarationLayerIdentity
  -> [DependentDeclarationBinding]
  -> Scope
  -> Scope
replaceDependentDeclarationLayer identity declarations parent = scope
  where
    scope = parent
      { scopeDependentDeclarationLayers = ownedLayer
          : filter ((/= Just identity) . dependentDeclarationLayerIdentity)
              (scopeDependentDeclarationLayers parent)
      }
    ownedLayer = (dependentDeclarationLayer
      [ ScopedDependentDeclaration scope scope declaration
      | declaration <- declarations
      ])
      { dependentDeclarationLayerIdentity = Just identity }

extendDependentDeclarationsWithPolicy
  :: DeclarationLayerImportPolicy
  -> [DependentDeclarationBinding]
  -> Scope
  -> Scope
extendDependentDeclarationsWithPolicy _ [] scope = scope
extendDependentDeclarationsWithPolicy policy declarations parent = scope
  where
    scope = parent
      { scopeDependentDeclarationLayers =
          withDeclarationLayerImportPolicy policy
            (dependentDeclarationLayer
              [ ScopedDependentDeclaration scope scope declaration
              | declaration <- declarations
              ])
            : scopeDependentDeclarationLayers parent
      }

dependentDeclarationByName
  :: String
  -> Scope
  -> Maybe ScopedDependentDeclaration
dependentDeclarationByName name scope = firstLayer
  (scopeDependentDeclarationLayers scope)
  where
    firstLayer [] = Nothing
    firstLayer (layer : remaining) =
      case dependentDeclarationCandidates name layer of
        scoped : _ -> Just scoped
        [] -> firstLayer remaining

declarationDefinitionByName
  :: Scope
  -> String
  -> Maybe (Scope, Maybe Expression, Expression)
declarationDefinitionByName scope name = firstLayer
  (scopeDependentDeclarationLayers scope)
  where
    firstLayer [] = Nothing
    firstLayer (layer : remaining) =
      case dependentDeclarationCandidates name layer of
        scoped : _ -> scopedDeclarationDefinition scoped
        [] -> firstLayer remaining

scopedDeclarationDefinition
  :: ScopedDependentDeclaration
  -> Maybe (Scope, Maybe Expression, Expression)
scopedDeclarationDefinition scoped =
  retainedDefinition <|> sourceDefinition
  where
    retainedDefinition = dependentDeclarationBindingDefinition
      (scopedDeclarationBinding scoped)
    sourceDefinition = do
      declaration <- scopedDependentDeclarationValue scoped
      pure
        ( scopedDependentDeclarationScope scoped
        , Nothing
        , dependentDeclarationImplementation declaration
        )

-- | Recover the retained declaration scope which produced an evaluated
-- namespace value.  Namespace opening is based on the selected value and its
-- declaration provenance, never on the syntactic shape of the expression
-- which selected it.  An identifier reference, an alias, and a dependent
-- declaration application therefore all use this same path.
publicScopeForValue :: InterpretedValue -> Scope -> Maybe Scope
publicScopeForValue selected scope = firstLayer
  (scopeDependentDeclarationLayers scope)
  where
    firstLayer [] = Nothing
    firstLayer (layer : outer) = case
        [ public
        | scoped <- dependentDeclarationLayerMembers layer
        , Just value <- [scopedDependentDeclarationEvaluatedValue scoped]
        , interpretedSemanticResult value == interpretedSemanticResult selected
        , Just public <- [scopedDependentDeclarationPublicScope scoped]
        ] of
      public : _ -> Just public
      [] -> firstLayer outer

rootScope :: salt -> Scope
rootScope salt = Scope
  { scopeDependentDeclarationLayers = []
  , scopeContextualLevels = emptyScopeContextualLevels
  , scopeActivation = initialScopeActivation salt
  , scopeHandoff = Nothing
  }

enterScope
  :: salt
  -> (ScopeProtectionPolicy -> ScopeHandoffDecision)
  -> Scope
  -> Scope
enterScope salt decide parent = Scope
  { scopeDependentDeclarationLayers = scopeDependentDeclarationLayers parent
  , scopeContextualLevels = scopeContextualLevels parent
  , scopeActivation = enterScopeActivation salt (scopeActivation parent)
  , scopeHandoff = Just (ScopeHandoff (scopeActivation parent) decide)
  }

enterScopeWithDeclarations
  :: salt
  -> [DependentDeclarationBinding]
  -> (ScopeProtectionPolicy -> ScopeHandoffDecision)
  -> Scope
  -> Scope
enterScopeWithDeclarations salt declarations decide parent =
  extendDependentDeclarations declarations (enterScope salt decide parent)

enterScopeWithReceiver
  :: salt
  -> ScopeActivation
  -> (ScopeProtectionPolicy -> ScopeHandoffDecision)
  -> Scope
  -> Scope
enterScopeWithReceiver salt receiver decide parent =
  (enterScope salt decide parent)
    { scopeHandoff = Just (ScopeHandoff receiver decide) }

handoffScopeValue :: Scope -> InterpretedValue -> InterpretedValue
handoffScopeValue scope value =
  case scopeHandoff scope of
    Nothing -> value
    Just handoff -> handoffProtectedValue
      (scopeActivation scope)
      (scopeHandoffReceiver handoff)
      (scopeHandoffPolicyDecision handoff)
      value

scopeProtectedValues :: Scope -> [InterpretedValue]
scopeProtectedValues scope =
  [ value
  | layer <- scopeDependentDeclarationLayers scope
  , scoped <- dependentDeclarationLayerMembers layer
  , Just value <- [scopedDependentDeclarationEvaluatedValue scoped]
  , valueIsScopeProtected value
  ]

