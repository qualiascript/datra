module Evaluation.Scope
  ( scopedDependentDeclarationScope
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationValue
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchReference
  , scopeDependentDeclarationBranches
  , resolveDeclarationBranchReference
  , scopedIdentifierBranches
  , scopedIdentifierMatchingBranches
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationIsDefinition
  , dependentDeclarationSingletonName
  , dependentDeclarationLayer
  , withDeclarationLayerImportPolicy
  , extendImportedDeclarationLayer
  , dependentDeclarationCandidates
  , sourceDependentDeclarationBinding
  , evaluatedDependentDeclaration
  , evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , extendImportedDependentDeclarations
  , replaceDependentDeclarationLayer
  , dependentDeclarationByName
  , declarationDefinitionByName
  , scopedDeclarationDefinition
  , rootScope
  , scopeEvaluationIdentity
  , scopeChildEvaluationIdentity
  , enterScope
  , enterScopeWithDeclarations
  , enterScopeWithReceiver
  , handoffScopeValue
  , scopeProtectedValues
  ) where

import DatraLanguage.AST
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationHeadBranches
  , identifierExpressionBranches
  )
import DatraLanguage.IdentifierExpression (mapIdentifierExpression)
import Data.List (find)
import Data.Map.Strict qualified as Map
import DatraTypes
import DatraTypes.Contextual (emptyScopeContextualLevels)
import DatraTypes.Scope
import DatraTypes.Scope.Protection
import Evaluation.Scope.Protection
import StringInterpolation (identifierExpressionMatchingBranches)
import Data.List.NonEmpty (NonEmpty (..))
import Numeric.Natural (Natural)

-- | One branch of one scoped source declaration. The constructor is private,
-- so a branch can only be paired with the scope of the declaration that
-- produced it.
data ScopedDependentDeclarationBranch = ScopedDependentDeclarationBranch
  ScopedDependentDeclaration
  DependentDeclarationBranch
  Natural

scopedDependentDeclarationBranchValue
  :: ScopedDependentDeclarationBranch
  -> DependentDeclarationBranch
scopedDependentDeclarationBranchValue
    (ScopedDependentDeclarationBranch _ branch _) = branch

scopedDependentDeclarationBranchDeclaration
  :: ScopedDependentDeclarationBranch
  -> ScopedDependentDeclaration
scopedDependentDeclarationBranchDeclaration
    (ScopedDependentDeclarationBranch scoped _ _) = scoped

scopedDependentDeclarationBranchReference
  :: ScopedDependentDeclarationBranch
  -> DeclarationBranchReference Expression
scopedDependentDeclarationBranchReference
    (ScopedDependentDeclarationBranch _ branch occurrence) =
  DeclarationBranchReference
    (mapIdentifierExpression normalizeExpression (dependentDeclarationBranchHead branch))
    occurrence
    (fromIntegral (dependentDeclarationBranchOrdinal branch))

scopeDependentDeclarationBranches
  :: Scope
  -> [ScopedDependentDeclarationBranch]
scopeDependentDeclarationBranches = branches Map.empty
  . concatMap dependentDeclarationLayerMembers . scopeDependentDeclarationLayers
  where
    branches _ [] = []
    branches occurrences (scoped : remaining) =
      map (\branch -> ScopedDependentDeclarationBranch scoped branch occurrence)
        (dependentDeclarationHeadBranches headExpression)
      <> branches (Map.insert normalizedHead (occurrence + 1) occurrences) remaining
      where
        headExpression = dependentDeclarationBindingHead (scopedDeclarationBinding scoped)
        normalizedHead = mapIdentifierExpression normalizeExpression headExpression
        occurrence = Map.findWithDefault 0 normalizedHead occurrences

resolveDeclarationBranchReference
  :: DeclarationBranchReference Expression
  -> Scope
  -> Maybe ScopedDependentDeclarationBranch
resolveDeclarationBranchReference reference =
  find ((== normalized) . scopedDependentDeclarationBranchReference)
    . scopeDependentDeclarationBranches
  where
    normalized = reference { declarationReferenceHead =
      mapIdentifierExpression normalizeExpression (declarationReferenceHead reference) }

scopedDependentDeclarationScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationScope = scopedDeclarationCapturedScope

scopedDependentDeclarationFamilyScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationFamilyScope = scopedDeclarationFamilyCapturedScope

scopedDependentDeclarationValue
  :: ScopedDependentDeclaration
  -> Maybe (DependentDeclaration Expression Expression)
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
  -> [NonEmpty (StringTemplateInterpolation Expression)]
scopedIdentifierBranches = identifierExpressionBranches
  . dependentDeclarationBindingHead
  . scopedDeclarationBinding

scopedIdentifierMatchingBranches
  :: String
  -> ScopedDependentDeclaration
  -> [NonEmpty (StringTemplateInterpolation Expression)]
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

scopedDependentDeclarationEvaluatedImplementation
  :: ScopedDependentDeclaration
  -> Maybe EvaluatedDependentDeclarationImplementation
scopedDependentDeclarationEvaluatedImplementation scoped = case
    scopedDependentDeclarationImplementation scoped of
  EvaluatedDependentDeclarationImplementation evaluated -> Just evaluated
  SourceDependentDeclarationImplementation _ -> Nothing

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
    [StringTemplateInterpolation (AsciiStringLiteral name) :| []] -> Just name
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
  :: DependentDeclaration Expression Expression
  -> DependentDeclarationBinding
sourceDependentDeclarationBinding declaration = DependentDeclarationBinding
  { dependentDeclarationBindingHead = dependentDeclarationHead declaration
  , dependentDeclarationBindingModifiers =
      dependentDeclarationModifierApplications declaration
  , dependentDeclarationBindingImplementation =
      SourceDependentDeclarationImplementation
        (dependentDeclarationImplementation declaration)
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
      EvaluatedDependentDeclarationImplementation
        (InterpretedDependentDeclarationValue value)
  }

evaluatedDependentDeclarationBinding
  :: EvaluatedDependentDeclaration
  -> DependentDeclarationBinding
evaluatedDependentDeclarationBinding declaration = DependentDeclarationBinding
  { dependentDeclarationBindingHead =
      dependentDeclarationHead declaration
  , dependentDeclarationBindingModifiers =
      dependentDeclarationModifierApplications declaration
  , dependentDeclarationBindingImplementation =
      EvaluatedDependentDeclarationImplementation
        (dependentDeclarationImplementation declaration)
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
  do
    declaration <- scopedDependentDeclarationValue scoped
    pure
      ( scopedDependentDeclarationScope scoped
      , Nothing
      , dependentDeclarationImplementation declaration
      )

rootScope :: Scope
rootScope = Scope
  { scopeDependentDeclarationLayers = []
  , scopeContextualLevels = emptyScopeContextualLevels
  , scopeActivation = initialScopeActivation
  , scopeHandoff = Nothing
  }

scopeEvaluationIdentity :: Scope -> EvaluationIdentity
scopeEvaluationIdentity scope =
  case currentScopeLabel (scopeActivation scope) of
    DynamicScopeLabel identity -> identity

scopeChildEvaluationIdentity :: Natural -> Scope -> EvaluationIdentity
scopeChildEvaluationIdentity occurrence scope =
  childEvaluationIdentity occurrence (scopeEvaluationIdentity scope)

enterScope
  :: EvaluationIdentity
  -> (ScopeProtectionPolicy -> ScopeHandoffDecision)
  -> Scope
  -> Scope
enterScope identity decide parent = Scope
  { scopeDependentDeclarationLayers = scopeDependentDeclarationLayers parent
  , scopeContextualLevels = scopeContextualLevels parent
  , scopeActivation = enterScopeActivation identity (scopeActivation parent)
  , scopeHandoff = Just (ScopeHandoff (scopeActivation parent) decide)
  }

enterScopeWithDeclarations
  :: EvaluationIdentity
  -> [DependentDeclarationBinding]
  -> (ScopeProtectionPolicy -> ScopeHandoffDecision)
  -> Scope
  -> Scope
enterScopeWithDeclarations identity declarations decide parent =
  extendDependentDeclarations declarations (enterScope identity decide parent)

enterScopeWithReceiver
  :: EvaluationIdentity
  -> ScopeActivation
  -> (ScopeProtectionPolicy -> ScopeHandoffDecision)
  -> Scope
  -> Scope
enterScopeWithReceiver identity receiver decide parent =
  (enterScope identity decide parent)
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
  , Just (InterpretedDependentDeclarationValue value) <-
      [scopedDependentDeclarationEvaluatedImplementation scoped]
  , valueIsScopeProtected value
  ]

