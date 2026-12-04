module Evaluation.Scope
  ( scopedDependentDeclarationScope
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationValue
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopeDependentDeclarationBranches
  , resolveDeclarationBranchReference
  , scopedIdentifierBranches
  , scopedIdentifierMatchingBranches
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationIsDefinition
  , dependentDeclarationSingletonName
  , dependentDeclarationLayer
  , reserveDeclarationOccurrences
  , withDeclarationLayerImportPolicy
  , extendImportedDeclarationLayer
  , dependentDeclarationCandidates
  , sourceDependentDeclarationBinding
  , evaluatedDependentDeclaration
  , evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , extendImportedDependentDeclarations
  , extendOpenedDependentDeclarations
  , replaceDependentDeclarationLayer
  , dependentDeclarationByName
  , isDeclarationCaptureParameter
  , boundDeclarationSyntax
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
  (Maybe Expression)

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

scopedDependentDeclarationBranchProvider
  :: ScopedDependentDeclarationBranch
  -> Maybe Expression
scopedDependentDeclarationBranchProvider
    (ScopedDependentDeclarationBranch _ _ provider) = provider

scopeDependentDeclarationBranches
  :: Scope
  -> [ScopedDependentDeclarationBranch]
scopeDependentDeclarationBranches = concatMap branchesInLayer
  . scopeDependentDeclarationLayers

branchesInLayer :: DependentDeclarationLayer -> [ScopedDependentDeclarationBranch]
branchesInLayer layer = concatMap (branchesOf (dependentDeclarationLayerProvider layer))
  (dependentDeclarationLayerMembers layer)

branchesOf :: Maybe Expression -> ScopedDependentDeclaration -> [ScopedDependentDeclarationBranch]
branchesOf provider scoped = case scopedDependentDeclarationImplementation scoped of
  DeclarationCaptureParameter -> []
  BoundDeclarationSyntax {} -> []
  _ -> map (\branch -> ScopedDependentDeclarationBranch scoped branch provider)
    (dependentDeclarationHeadBranches
      (dependentDeclarationBindingHead (scopedDeclarationBinding scoped)))

resolveDeclarationBranchReference
  :: DeclarationBranchReference Expression
  -> Scope
  -> Maybe ScopedDependentDeclarationBranch
resolveDeclarationBranchReference reference scope = find matches
  (concatMap branchesInLayer selectedLayers)
  where
    selectedLayers = case declarationReferenceProvider reference of
      Nothing -> scopeDependentDeclarationLayers scope
      Just provider -> filter ((== Just (normalizeExpression provider))
        . fmap normalizeExpression . dependentDeclarationLayerProvider)
        (scopeDependentDeclarationLayers scope)
    normalizeHead = mapIdentifierExpression normalizeExpression
    wantedHead = normalizeHead (declarationReferenceHead reference)
    matches selected =
      let branch = scopedDependentDeclarationBranchValue selected
      in normalizeHead (dependentDeclarationBranchHead branch) == wantedHead
        && fromIntegral (dependentDeclarationBranchOrdinal branch) == declarationReferenceBranch reference

scopedDependentDeclarationScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationScope scoped = case scopedDependentDeclarationImplementation scoped of
  BoundDeclarationSyntax captured _ -> captured
  _ -> scopedDeclarationCapturedScope scoped

scopedDependentDeclarationFamilyScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationFamilyScope = scopedDeclarationFamilyCapturedScope

scopedDependentDeclarationValue
  :: ScopedDependentDeclaration
  -> Maybe (DependentDeclaration Expression Expression)
scopedDependentDeclarationValue scoped = case
    scopedDependentDeclarationImplementation scoped of
  SourceDependentDeclarationImplementation implementation ->
    Just (declaration implementation)
  BoundDeclarationSyntax _ implementation -> Just (declaration implementation)
  EvaluatedDependentDeclarationImplementation _ -> Nothing
  DeclarationCaptureParameter -> Nothing
  where
    binding = scopedDeclarationBinding scoped
    declaration = DependentDeclaration
      (dependentDeclarationBindingHead binding)
      (dependentDeclarationBindingModifiers binding)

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
  DeclarationCaptureParameter -> Nothing
  BoundDeclarationSyntax {} -> Nothing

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
  DependentDeclarationLayer LocalDeclarationLayer Nothing Nothing

reserveDeclarationOccurrences :: Int -> Scope -> (Scope, Int -> DeclarationOccurrence)
reserveDeclarationOccurrences count scope =
  (scope { scopeNextDeclarationSlot = first + fromIntegral count },
    \offset -> DeclarationOccurrence owner (first + fromIntegral offset))
  where
    owner = scopeActivationLabel (scopeActivation scope)
    first = scopeNextDeclarationSlot scope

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

extendOpenedDependentDeclarations
  :: Expression -> [DependentDeclarationBinding] -> Scope -> Scope
extendOpenedDependentDeclarations _ [] scope = scope
extendOpenedDependentDeclarations source declarations scope =
  installDependentDeclarationLayer PreferentialImport Nothing (Just source) declarations scope

replaceDependentDeclarationLayer
  :: DeclarationLayerIdentity
  -> [DependentDeclarationBinding]
  -> Scope
  -> Scope
replaceDependentDeclarationLayer identity =
  installDependentDeclarationLayer LocalDeclarationLayer (Just identity) Nothing

extendDependentDeclarationsWithPolicy
  :: DeclarationLayerImportPolicy
  -> [DependentDeclarationBinding]
  -> Scope
  -> Scope
extendDependentDeclarationsWithPolicy _ [] scope = scope
extendDependentDeclarationsWithPolicy policy declarations scope =
  installDependentDeclarationLayer policy Nothing Nothing declarations scope

installDependentDeclarationLayer
  :: DeclarationLayerImportPolicy
  -> Maybe DeclarationLayerIdentity
  -> Maybe Expression
  -> [DependentDeclarationBinding]
  -> Scope
  -> Scope
installDependentDeclarationLayer policy identity provider declarations parent = scope
  where
    (allocated, occurrenceAt) = reserveDeclarationOccurrences (length declarations) parent
    scope = allocated
      { scopeDependentDeclarationLayers = layer : remainingLayers }
    layer = DependentDeclarationLayer policy identity provider members
    members = zipWith
      (\position -> ScopedDependentDeclaration (occurrenceAt position) scope scope)
      [0 ..] declarations
    remainingLayers = case identity of
      Nothing -> scopeDependentDeclarationLayers parent
      Just owned -> filter ((/= Just owned) . dependentDeclarationLayerIdentity)
        (scopeDependentDeclarationLayers parent)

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

isDeclarationCaptureParameter :: Scope -> Expression -> Bool
isDeclarationCaptureParameter scope expressionValue = case expressionValue of
  IdentifierReference (SimpleIdentifierString name)
    | Just scoped <- dependentDeclarationByName name scope
    , DeclarationCaptureParameter <- scopedDependentDeclarationImplementation scoped -> True
  SyntaxBoundary inner -> isDeclarationCaptureParameter scope inner
  _ -> False

boundDeclarationSyntax :: Scope -> Expression -> Maybe (Scope, Expression)
boundDeclarationSyntax scope expressionValue = case expressionValue of
  IdentifierReference (SimpleIdentifierString name)
    | Just scoped <- dependentDeclarationByName name scope
    , BoundDeclarationSyntax captured expression <- scopedDependentDeclarationImplementation scoped ->
        Just (captured, expression)
  SyntaxBoundary inner -> boundDeclarationSyntax scope inner
  _ -> Nothing

rootScope :: Scope
rootScope = Scope
  { scopeDependentDeclarationLayers = []
  , scopeContextualLevels = emptyScopeContextualLevels
  , scopeActivation = initialScopeActivation
  , scopeNextDeclarationSlot = 0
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
  , scopeNextDeclarationSlot = 0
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

