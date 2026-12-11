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
  , scopeDependentDeclarationBranches
  , resolveLocalDeclarationBranch
  , scopeLocalDeclarationMembers
  , resolveDeclarationBranchInGroup
  , resolveStaticDeclarationBranch
  , StaticProviderStep (..)
  , staticProviderStep
  , openedDeclarationProviderAt
  , scopedIdentifierBranches
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationIsDefinition
  , scopedDependentDeclarationIsRule
  , scopedDependentDeclarationIsCanonicalValue
  , dependentDeclarationSingletonName
  , scopedDeclarationHasNoCaptures
  , dependentDeclarationLayer
  , reserveDeclarationOccurrences
  , dependentDeclarationsForValue
  , openDeclarationProvider
  , dependentDeclarationFamilyValue
  , dependentDeclarationCandidates
  , declarationAcceptsName
  , scopeHasDeclarationName
  , sourceDependentDeclarationBinding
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

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration (contextualAccessRole)
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationHeadBranches
  , identifierExpressionBranches
  )
import DatraLanguage.IdentifierExpression (mapIdentifierExpression)
import Data.List (find, genericDrop)
import Data.Maybe (isNothing)
import DatraTypes
import DatraTypes.Contextual
  ( ContextualLevel (..)
  , contextualLevelsFor
  , emptyScopeContextualLevels
  )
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
  BoundGenericWitness {} -> []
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
  | otherwise = case find matching (scopeLocalDeclarationMembers scope) of
      Just current -> ScopedDependentDeclarationBranch current declBranch provider evidence
      Nothing -> branch
  where
    occurrence = scopedDeclarationOccurrence scoped
    matching candidate = scopedDeclarationOccurrence candidate == occurrence

scopeLocalDeclarationMembers :: Scope -> [ScopedDependentDeclaration]
scopeLocalDeclarationMembers scope = concat
  [ dependentDeclarationLayerMembers layer
  | layer <- scopeDependentDeclarationLayers scope
  , dependentDeclarationLayerImportPolicy layer == LocalDeclarationLayer
  ]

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
-- addressed (ambient lexical scope, an enclosing opened provider, or a static
-- path to an already-evaluated provider / zero-capture alias chain).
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
    Just (CallerProvider providerExpr) ->
      resolveEvaluatedStaticProvider providerExpr scope
        >>= resolveDeclarationBranchInGroup reference

-- | Lazy static inspection of a provider declaration without forcing
-- unevaluated payloads.
data StaticProviderStep
  = StaticProviderValue InterpretedValue
  | StaticProviderAlias DeclarationOccurrence Scope [String]
  | StaticProviderUnresolved

staticPathSegments :: Expression -> Maybe [String]
staticPathSegments (SyntaxBoundary inner) = staticPathSegments inner
staticPathSegments (IdentifierReference (SimpleIdentifierString name)) = Just [name]
staticPathSegments (ScopedExpression left right) =
  (<>) <$> staticPathSegments left <*> staticPathSegments right
staticPathSegments _ = Nothing

staticProviderStep :: ScopedDependentDeclaration -> StaticProviderStep
staticProviderStep scoped =
  case scopedDependentDeclarationEvaluatedImplementation scoped of
    Just (InterpretedDependentDeclarationValue val) -> StaticProviderValue val
    _
      | Just decl <- scopedDependentDeclarationValue scoped
      , scopedDeclarationHasNoCaptures scoped ->
          let impl = dependentDeclarationImplementation decl
              declScope = scopedDependentDeclarationScope scoped
          in case contextualAccessRole impl of
            Just (role, depth) ->
              case genericDrop depth (contextualLevelsFor role (scopeContextualLevels declScope)) of
                ContextualLevel (Right val) : _ -> StaticProviderValue val
                _ -> StaticProviderUnresolved
            Nothing -> case staticPathSegments impl of
              Just aliasPath ->
                StaticProviderAlias (scopedDeclarationOccurrence scoped) declScope aliasPath
              Nothing -> StaticProviderUnresolved
      | otherwise -> StaticProviderUnresolved

resolveEvaluatedStaticProvider
  :: Expression
  -> Scope
  -> Maybe DeclarationGroup
resolveEvaluatedStaticProvider providerExpr initialScope =
  staticPathSegments providerExpr >>= walk [] initialScope
  where
    walk _ _ [] = Nothing
    walk seen currentScope (segment : rest) =
      case firstLayerMatches segment currentScope of
        [scoped] -> case staticProviderStep scoped of
          StaticProviderValue val ->
            descend seen currentScope val rest
          StaticProviderAlias occ aliasScope aliasPath
            | occ `notElem` seen ->
                walk (occ : seen) aliasScope (aliasPath <> rest)
          _ -> Nothing
        _ -> Nothing

    descend seen currentScope val rest = case dependentDeclarationsForValue val of
      Right group
        | null rest -> Just group
        | otherwise ->
            walk seen (extendImportedDependentDeclarations PreferentialImport group currentScope) rest
      Left _ -> Nothing

    firstLayerMatches segment currentScope =
      case filter (not . null)
             (map (dependentDeclarationCandidates segment)
               (scopeDependentDeclarationLayers currentScope)) of
        matches : _ -> matches
        [] -> []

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
openedDeclarationProviderAt depth scope = case genericDrop depth providers of
  provider : _ -> Just provider
  [] -> Nothing
  where
    providers =
      [ OpenedDeclarationProvider identity (dependentDeclarationLayerGroup layer)
      | layer <- scopeDependentDeclarationLayers scope
      , Just identity <- [dependentDeclarationLayerProvider layer]
      ] <> scopeRetainedDeclarationProviders scope

scopedDependentDeclarationScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationScope scoped = case scopedDependentDeclarationImplementation scoped of
  BoundDeclarationSyntax captured _ -> captured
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
  BoundDeclarationSyntax _ implementation -> Just (declaration implementation)
  EvaluatedDependentDeclarationImplementation _ -> Nothing
  BoundGenericWitness {} -> Nothing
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
  BoundGenericWitness _ witness -> Just (InterpretedDependentDeclarationValue witness)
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
      DeclarationCaptureParameter -> False
      BoundDeclarationSyntax {} -> False
      BoundGenericWitness {} -> False

dependentDeclarationSingletonName
  :: ScopedDependentDeclaration
  -> Maybe String
dependentDeclarationSingletonName scoped =
  case scopedIdentifierBranches scoped of
    [StringTemplateInterpolation (AsciiStringLiteral name) :| []] -> Just name
    _ -> Nothing

-- | Whether every branch of this declaration is a literal with no capture
-- slots (so its implementation does not depend on captured arguments).
scopedDeclarationHasNoCaptures :: ScopedDependentDeclaration -> Bool
scopedDeclarationHasNoCaptures scoped =
  case scopedIdentifierBranches scoped of
    [] -> False
    branches -> all (all isLiteralSegment) branches
  where
    isLiteralSegment (StringTemplateInterpolation (AsciiStringLiteral _)) = True
    isLiteralSegment _ = False

dependentDeclarationLayer
  :: DeclarationGroup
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

declarationAcceptsName :: String -> ScopedDependentDeclaration -> Bool
declarationAcceptsName name scoped = case scopedDependentDeclarationImplementation scoped of
  BoundGenericWitness names _ -> genericNameMember name names
  _ -> not (null (scopedIdentifierMatchingBranches name scoped))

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

-- | Internal evaluated binding (function parameter, declaration capture slot,
-- rewrite named binding, contextual primitive). Marked with @rule@ so internal
-- bindings never hijack their value's canonical presentation or require
-- declaration injectivity proofs.
evaluatedDependentDeclaration
  :: String
  -> InterpretedValue
  -> DependentDeclarationBinding
evaluatedDependentDeclaration name value = DependentDeclarationBinding
  { dependentDeclarationBindingHead = literalIdentifierExpression
      (SimpleIdentifierString name)
  , dependentDeclarationBindingModifiers = [DeclarationRule]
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
    (allocated, occurrenceAt) = reserveDeclarationOccurrences (length declarations) parent
    scope = allocated
      { scopeDependentDeclarationLayers = layer : remainingLayers }
    layer = DependentDeclarationLayer LocalDeclarationLayer identity Nothing (UncheckedDeclarations members)
    members = zipWith
      (\position -> ScopedDependentDeclaration (occurrenceAt position) scope)
      [0 ..] declarations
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

