module Evaluation.Scope
  ( scopedDependentDeclarationScope
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationValue
  , sourceDeclarationFromBinding
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchEvidence
  , cachedPreparedDeclarationBranch
  , scopeDependentDeclarationBranches
  , resolveLocalDeclarationBranch
  , scopeLocalDeclarationMembers
  , resolveDeclarationBranchInGroup
  , resolveStaticDeclarationBranch
  , openedDeclarationProviderAt
  , scopedIdentifierBranches
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationIsDefinition
  , scopedDependentDeclarationIsRule
  , scopedDependentDeclarationIsCanonicalValue
  , scopedDeclarationHasNoCaptures
  , dependentDeclarationLayer
  , reserveDeclarationOccurrences
  , dependentDeclarationsForValue
  , openDeclarationProvider
  , dependentDeclarationFamilyValue
  , dependentDeclarationCandidates
  , declarationBranchSkeletonLang
  , identifierHeadAcceptsName
  , declarationAcceptsName
  , scopeHasDeclarationName
  , sourceDependentDeclarationBinding
  , bindBinderName
  , bindParameterSlot
  , evaluatedDependentDeclaration
  , evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , extendImportedDependentDeclarations
  , replaceDependentDeclarationLayer
  , rootScope
  , scopeEvaluationIdentity
  , scopeChildEvaluationIdentity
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
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationHeadBranches
  , identifierExpressionBranches
  )
import DatraLanguage.IdentifierExpression (mapIdentifierExpression)
import DatraLanguage.SlotIndex (listSlotAt)
import Data.List (find)
import Data.Maybe (isNothing)
import DatraTypes
import DatraTypes.Contextual (emptyScopeContextualLevels)
import DatraTypes.Scope
import DatraTypes.Scope.Protection
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.Protection
import StringInterpolation (declarationNameSegment)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Numeric.Natural (Natural)

-- | One branch of one scoped source declaration. The constructor is private,
-- so a branch can only be paired with the scope of the declaration that
-- produced it.
data ScopedDependentDeclarationBranch = ScopedDependentDeclarationBranch
  ScopedDependentDeclaration
  DependentDeclarationBranch
  (Maybe Natural)
  (Maybe DeclarationNameEvidence)

scopedDependentDeclarationBranchValue
  :: ScopedDependentDeclarationBranch
  -> DependentDeclarationBranch
scopedDependentDeclarationBranchValue
    (ScopedDependentDeclarationBranch _ branch _ _) = branch

scopedDependentDeclarationBranchDeclaration
  :: ScopedDependentDeclarationBranch
  -> ScopedDependentDeclaration
scopedDependentDeclarationBranchDeclaration
    (ScopedDependentDeclarationBranch scoped _ _ _) = scoped

scopedDependentDeclarationBranchProvider
  :: ScopedDependentDeclarationBranch
  -> Maybe Natural
scopedDependentDeclarationBranchProvider
    (ScopedDependentDeclarationBranch _ _ provider _) = provider

scopedDependentDeclarationBranchEvidence
  :: ScopedDependentDeclarationBranch
  -> Maybe DeclarationNameEvidence
scopedDependentDeclarationBranchEvidence
    (ScopedDependentDeclarationBranch _ _ _ evidence) = evidence

cachedPreparedDeclarationBranch
  :: ScopedDependentDeclarationBranch
  -> Maybe (Either InterpretingError PreparedDependentDeclaration)
cachedPreparedDeclarationBranch selected = do
  evidence <- scopedDependentDeclarationBranchEvidence selected
  listSlotAt
    (dependentDeclarationBranchOrdinal (scopedDependentDeclarationBranchValue selected))
    (declarationPreparedBranches evidence)

scopeDependentDeclarationBranches
  :: Scope
  -> [ScopedDependentDeclarationBranch]
scopeDependentDeclarationBranches = go 0 . scopeDependentDeclarationLayers
  where
    go _ [] = []
    go depth (layer : outer) = case dependentDeclarationLayerProvider layer of
      Nothing -> branchesInLayer Nothing layer <> go depth outer
      Just _ -> branchesInLayer (Just depth) layer <> go (depth + 1) outer

branchesInLayer :: Maybe Natural -> DependentDeclarationLayer -> [ScopedDependentDeclarationBranch]
branchesInLayer depth layer = concatMap (uncurry (branchesOf depth))
  (declarationGroupEntries (dependentDeclarationLayerGroup layer))

branchesOf
  :: Maybe Natural
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> [ScopedDependentDeclarationBranch]
branchesOf provider scoped evidence = case scopedDependentDeclarationImplementation scoped of
  DeclarationCaptureParameter -> []
  BoundDeclarationSyntax {} -> []
  BoundEvaluatedValue names _
    | Nothing <- Strings.nonEmptyLangSingleLiteral names -> []
  _ -> map (\branch -> ScopedDependentDeclarationBranch scoped branch provider evidence)
    (dependentDeclarationHeadBranches
      (dependentDeclarationBindingHead (scopedDeclarationBinding scoped)))

-- | Resolve a local declaration branch against the live local layers in scope
-- without walking or rebuilding candidate structures. Opened-provider branches
-- and branches from outer already-finalized scopes are returned unchanged.
resolveLocalDeclarationBranch
  :: Scope
  -> ScopedDependentDeclarationBranch
  -> ScopedDependentDeclarationBranch
resolveLocalDeclarationBranch scope branch@(ScopedDependentDeclarationBranch scoped declBranch provider evidence)
  | Just _ <- provider = branch
  | otherwise = case find matching (scopeLocalDeclarationEntries scope) of
      Just (current, currentEvidence) ->
        ScopedDependentDeclarationBranch current declBranch provider (currentEvidence <|> evidence)
      Nothing -> branch
  where
    occurrence = scopedDeclarationOccurrence scoped
    matching (candidate, _) = scopedDeclarationOccurrence candidate == occurrence

scopeLocalDeclarationEntries :: Scope -> [(ScopedDependentDeclaration, Maybe DeclarationNameEvidence)]
scopeLocalDeclarationEntries scope = concat
  [ declarationGroupEntries (dependentDeclarationLayerGroup layer)
  | layer <- scopeDependentDeclarationLayers scope
  , dependentDeclarationLayerImportPolicy layer == LocalDeclarationLayer
  ]

scopeLocalDeclarationMembers :: Scope -> [ScopedDependentDeclaration]
scopeLocalDeclarationMembers = map fst . scopeLocalDeclarationEntries

resolveDeclarationBranchReference
  :: DeclarationBranchReference Expression
  -> Scope
  -> Maybe ScopedDependentDeclarationBranch
resolveDeclarationBranchReference reference =
  find (matchesDeclarationBranch reference) . scopeDependentDeclarationBranches

resolveDeclarationBranchInGroup
  :: DeclarationBranchReference Expression
  -> DeclarationGroup
  -> Maybe ScopedDependentDeclarationBranch
resolveDeclarationBranchInGroup reference =
  find (matchesDeclarationBranch reference)
    . concatMap (uncurry (branchesOf Nothing))
    . declarationGroupEntries

-- | Resolve a declaration branch reference whose provider is statically
-- addressed (ambient lexical scope or an enclosing opened provider).
resolveStaticDeclarationBranch
  :: DeclarationBranchReference Expression
  -> Scope
  -> Maybe ScopedDependentDeclarationBranch
resolveStaticDeclarationBranch reference scope =
  case declarationReferenceProvider reference of
    Nothing -> resolveDeclarationBranchReference reference scope
    Just (EnclosingProvider depth) ->
      openedDeclarationProviderAt depth scope
        >>= resolveDeclarationBranchInGroup reference . openedDeclarationProviderGroup
    Just (CallerProvider _) -> Nothing

matchesDeclarationBranch
  :: DeclarationBranchReference Expression -> ScopedDependentDeclarationBranch -> Bool
matchesDeclarationBranch reference selected =
  normalizeHead (dependentDeclarationBranchHead branch) == wantedHead
    && fromIntegral (dependentDeclarationBranchOrdinal branch) == declarationReferenceBranch reference
  where
    normalizeHead = mapIdentifierExpression normalizeExpression
    wantedHead = normalizeHead (declarationReferenceHead reference)
    branch = scopedDependentDeclarationBranchValue selected

openedDeclarationProviderAt :: Natural -> Scope -> Maybe OpenedDeclarationProvider
openedDeclarationProviderAt depth scope = listSlotAt depth providers
  where
    providers =
      [ OpenedDeclarationProvider identity (dependentDeclarationLayerGroup layer)
      | layer <- scopeDependentDeclarationLayers scope
      , Just identity <- [dependentDeclarationLayerProvider layer]
      ] <> scopeRetainedDeclarationProviders scope

scopedDependentDeclarationScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationScope scoped = case scopedDependentDeclarationImplementation scoped of
  BoundDeclarationSyntax _ captured _ -> captured
  _ -> scopedDeclarationCapturedScope scoped

scopedDependentDeclarationFamilyScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationFamilyScope = scopedDeclarationCapturedScope

scopedDependentDeclarationValue
  :: ScopedDependentDeclaration
  -> Maybe (DependentDeclaration Expression Expression)
scopedDependentDeclarationValue scoped = case
    scopedDependentDeclarationImplementation scoped of
  SourceDependentDeclarationImplementation implementation ->
    Just (declaration implementation)
  BoundDeclarationSyntax _ _ implementation -> Just (declaration implementation)
  EvaluatedDependentDeclarationImplementation _ -> Nothing
  BoundEvaluatedValue {} -> Nothing
  DeclarationCaptureParameter -> Nothing
  where
    declaration = sourceDeclarationFromBinding (scopedDeclarationBinding scoped)

sourceDeclarationFromBinding
  :: DependentDeclarationBinding -> Expression -> DependentDeclaration Expression Expression
sourceDeclarationFromBinding binding = DependentDeclaration
  (dependentDeclarationBindingHead binding) (dependentDeclarationBindingModifiers binding)

scopedIdentifierBranches
  :: ScopedDependentDeclaration
  -> [NonEmpty (StringTemplateInterpolation Expression)]
scopedIdentifierBranches = identifierExpressionBranches
  . dependentDeclarationBindingHead
  . scopedDeclarationBinding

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
  BoundEvaluatedValue _ value -> Just (InterpretedDependentDeclarationValue value)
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

scopedDependentDeclarationIsRule
  :: ScopedDependentDeclaration
  -> Bool
scopedDependentDeclarationIsRule =
  elem DeclarationRule
    . dependentDeclarationBindingModifiers
    . scopedDeclarationBinding

scopedDependentDeclarationIsCanonicalValue
  :: ScopedDependentDeclaration
  -> Bool
scopedDependentDeclarationIsCanonicalValue scoped
  | scopedDependentDeclarationIsRule scoped = False
  | otherwise = case scopedDependentDeclarationImplementation scoped of
      SourceDependentDeclarationImplementation _ -> True
      EvaluatedDependentDeclarationImplementation
          (InterpretedDependentDeclarationValue _) -> True
      EvaluatedDependentDeclarationImplementation
          (NativeDependentDeclarationHook _) -> False
      BoundEvaluatedValue {} -> False
      DeclarationCaptureParameter -> False
      BoundDeclarationSyntax {} -> False

-- | Whether every branch of this declaration is a literal with no capture
-- slots (so its implementation does not depend on captured arguments).
scopedDeclarationHasNoCaptures :: ScopedDependentDeclaration -> Bool
scopedDeclarationHasNoCaptures scoped =
  case scopedIdentifierBranches scoped of
    [] -> False
    branches -> all (all isLiteralSegment) branches
  where
    isLiteralSegment (TemplateLiteral _) = True
    isLiteralSegment _ = False

dependentDeclarationLayer
  :: DeclarationGroup
  -> DependentDeclarationLayer
dependentDeclarationLayer =
  DependentDeclarationLayer LocalDeclarationLayer Nothing Nothing

reserveDeclarationOccurrences :: [a] -> Scope -> (Scope, [(DeclarationOccurrence, a)])
reserveDeclarationOccurrences items scope =
  ( scope { scopeNextDeclarationSlot = first + fromIntegral (length items) }
  , zipWith (\offset item -> (DeclarationOccurrence owner (first + offset), item)) [0 ..] items
  )
  where
    owner = scopeActivationLabel (scopeActivation scope)
    first = scopeNextDeclarationSlot scope

extendImportedDeclarationLayer
  :: DeclarationLayerImportPolicy
  -> Maybe EvaluationIdentity
  -> DeclarationGroup
  -> Scope
  -> Scope
extendImportedDeclarationLayer _ provider declarations scope
  | isNothing provider, null (declarationGroupMembers declarations) = scope
extendImportedDeclarationLayer policy provider declarations scope = scope
  { scopeDependentDeclarationLayers =
      DependentDeclarationLayer policy Nothing provider declarations
        : scopeDependentDeclarationLayers scope }

dependentDeclarationCandidates
  :: String
  -> DependentDeclarationLayer
  -> [ScopedDependentDeclaration]
dependentDeclarationCandidates name layer =
  filter (declarationAcceptsName name) (dependentDeclarationLayerMembers layer)

declarationBranchSkeletonLang
  :: [StringTemplateInterpolation Expression]
  -> Strings.StringLang
declarationBranchSkeletonLang parts =
  Strings.declarationSkeletonLang
    [ case declarationNameSegment part of
        Right literal -> Left literal
        Left _ -> Right ()
    | part <- parts
    ]

identifierHeadAcceptsName :: String -> IdentifierExpression Expression -> Bool
identifierHeadAcceptsName name headExpression =
  case Strings.nonEmptyFromText name of
    Nothing -> False
    Just candidate -> any
      (\branch -> Strings.langMember
        (declarationBranchSkeletonLang (NonEmpty.toList branch)) (Just candidate)
          /= DecisionRefuted)
      (identifierExpressionBranches headExpression)

declarationAcceptsName :: String -> ScopedDependentDeclaration -> Bool
declarationAcceptsName name scoped = case scopedDependentDeclarationImplementation scoped of
  BoundEvaluatedValue names _ -> identifierMember name names
  BoundDeclarationSyntax names _ _ -> identifierMember name names
  _ -> identifierHeadAcceptsName name
    (dependentDeclarationBindingHead (scopedDeclarationBinding scoped))

scopeHasDeclarationName :: String -> Scope -> Bool
scopeHasDeclarationName name =
  any (not . null . dependentDeclarationCandidates name) . scopeDependentDeclarationLayers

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

bindBinderName
  :: IdentifierExpression Expression
  -> BinderName
  -> InterpretedValue
  -> DependentDeclarationBinding
bindBinderName writtenHead binderName value = DependentDeclarationBinding
  { dependentDeclarationBindingHead = writtenHead
  , dependentDeclarationBindingModifiers = []
  , dependentDeclarationBindingImplementation =
      BoundEvaluatedValue (binderNameLanguage binderName) value
  }

bindParameterSlot
  :: BinderName
  -> InterpretedValue
  -> DependentDeclarationBinding
bindParameterSlot binderName =
  bindBinderName
    (literalIdentifierExpression (SimpleIdentifierString (binderNameDiagnosticLabel binderName)))
    binderName

-- | Internal evaluated binding for fixed concrete runtime names (such as
-- contextual @_this@ / @_it@). Uses 'BoundEvaluatedValue' so internal bindings
-- never hijack their value's canonical presentation or require injectivity
-- proofs, while remaining ordinary non-@rule@ bindings visible to @~@ lookup.
evaluatedDependentDeclaration
  :: String
  -> InterpretedValue
  -> DependentDeclarationBinding
evaluatedDependentDeclaration name value =
  case Strings.nonEmptyFromText name of
    Just literal ->
      bindBinderName
        (literalIdentifierExpression (SimpleIdentifierString name))
        (makeBinderName (Strings.nonEmptyLangLiteral literal))
        value
    Nothing -> error ("invalid empty runtime declaration name: " <> show name)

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
extendDependentDeclarations [] scope = scope
extendDependentDeclarations declarations scope =
  installLocalDeclarationLayer Nothing declarations scope

extendImportedDependentDeclarations
  :: DeclarationLayerImportPolicy
  -> DeclarationGroup
  -> Scope
  -> Scope
extendImportedDependentDeclarations policy =
  extendImportedDeclarationLayer policy Nothing

extendOpenedDependentDeclarations
  :: DeclarationGroup -> Scope -> Scope
extendOpenedDependentDeclarations declarations scope =
  extendImportedDeclarationLayer PreferentialImport
    (Just (scopeEvaluationIdentity scope)) declarations scope

replaceDependentDeclarationLayer
  :: DeclarationLayerIdentity
  -> [DependentDeclarationBinding]
  -> Scope
  -> Scope
replaceDependentDeclarationLayer identity =
  installLocalDeclarationLayer (Just identity)

installLocalDeclarationLayer
  :: Maybe DeclarationLayerIdentity
  -> [DependentDeclarationBinding]
  -> Scope
  -> Scope
installLocalDeclarationLayer identity declarations parent = scope
  where
    (allocated, allocatedDeclarations) = reserveDeclarationOccurrences declarations parent
    scope = allocated
      { scopeDependentDeclarationLayers = layer : remainingLayers }
    layer = DependentDeclarationLayer LocalDeclarationLayer identity Nothing (UncheckedDeclarations members)
    members =
      [ ScopedDependentDeclaration occ scope declaration
      | (occ, declaration) <- allocatedDeclarations
      ]
    remainingLayers = case identity of
      Nothing -> scopeDependentDeclarationLayers parent
      Just owned -> filter ((/= Just owned) . dependentDeclarationLayerIdentity)
        (scopeDependentDeclarationLayers parent)

rootScope :: Scope
rootScope = Scope
  { scopeDependentDeclarationLayers = []
  , scopeRetainedDeclarationProviders = []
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
  , scopeRetainedDeclarationProviders = scopeRetainedDeclarationProviders parent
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

-- | The one value-level scope-opening boundary. A value is openable exactly
-- when it carries the declaration-family capability produced by @this@ (or a
-- value-preserving projection of it). Its entries already retain their scopes.
dependentDeclarationsForValue
  :: InterpretedValue
  -> Either InterpretingError DeclarationGroup
dependentDeclarationsForValue value =
  maybe
    (Left (NamedAccessFailed NamedFieldMapNotInspectable))
    (Right . dependentDeclarationFamilyDeclarations)
    (interpretedDependentDeclarationFamily value)

openDeclarationProvider :: InterpretedValue -> Scope -> Either InterpretingError Scope
openDeclarationProvider value scope = do
  declarations <- dependentDeclarationsForValue value
  pure (extendOpenedDependentDeclarations declarations scope)

-- | Construct the ordinary Datra value carried by a complete declaration
-- family. The family remains the authority and the named projection stays
-- lazy; constructing contextual @this@ must not enumerate declarations or
-- evaluate their capture schemas. Consumers that explicitly need a manifest
-- can coalize the attached named view at that boundary.
dependentDeclarationFamilyValue
  :: DependentDeclarationFamily
  -> Either InterpretingError InterpretedValue
dependentDeclarationFamilyValue family =
  case dependentDeclarationFamilyNamedView family of
    Nothing -> Right (attach (makeAtlasMap 0 []))
    Just view -> Right
      (attach (withNamedMapView view (makeAtlasMap 0 [])))
  where
    attach = withDependentDeclarationFamily family

