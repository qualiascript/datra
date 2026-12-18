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
  , scopedDeclarationGroupForValue
  , dependentDeclarationFamilyLayerContent
  , openIsolatedProvider
  , dependentDeclarationFamilyValue
  , dependentDeclarationCandidates
  , declarationBranchSkeletonLang
  , declarationGroupSkeletonLang
  , identifierHeadAcceptsName
  , declarationAcceptsName
  , layerExposesName
  , scopeHasDeclarationName
  , sourceDependentDeclarationBinding
  , bindBinderName
  , bindParameterSlot
  , bindSyntaxSlot
  , evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , extendImportedDependentDeclarations
  , extendImportedLayerContent
  , isolatedScopeAt
  , declarationGroupScope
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
import DatraLanguage.ContextualDeclaration
  ( contextualSurfaceDeclaration
  , contextualSurfaceName
  )
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationHeadBranches
  , identifierExpressionBranches
  )
import DatraLanguage.Identifier (isPrivateIdentifier)
import DatraLanguage.IdentifierExpression (mapIdentifierExpression)
import DatraLanguage.SlotIndex (indexedSlots, listSlotAt, slotOffset)
import Data.List (find)
import DatraTypes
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
    go depth (layer : outer) = case layer of
      OpenedProviderLayer _ group -> branchesInGroup (Just depth) group <> go (depth + 1) outer
      _ -> maybe [] (branchesInGroup Nothing) (layerDeclarationGroup layer) <> go depth outer

branchesInGroup :: Maybe Natural -> DeclarationGroup -> [ScopedDependentDeclarationBranch]
branchesInGroup depth = concatMap (uncurry (branchesOf depth)) . declarationGroupEntries

branchesOf
  :: Maybe Natural
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> [ScopedDependentDeclarationBranch]
branchesOf provider scoped evidence = case scopedDependentDeclarationImplementation scoped of
  DeclarationCaptureParameter -> []
  BoundDeclarationSyntax {} -> []
  ContextualSurfaceBinding {} -> []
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
  [ declarationGroupEntries group
  | LocalDeclarationLayer group <- scopeDependentDeclarationLayers scope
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
      [ OpenedDeclarationProvider identity group
      | OpenedProviderLayer identity group <- scopeDependentDeclarationLayers scope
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
  ContextualSurfaceBinding role _ -> Just (contextualSurfaceDeclaration role)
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
  ContextualSurfaceBinding {} -> Nothing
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
      ContextualSurfaceBinding {} -> False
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
dependentDeclarationLayer = LocalDeclarationLayer

reserveDeclarationOccurrences :: [a] -> Scope -> (Scope, [(DeclarationOccurrence, a)])
reserveDeclarationOccurrences items scope =
  ( scope { scopeNextDeclarationSlot = first + fromIntegral (length items) }
  , [ (DeclarationOccurrence owner (first + slotOffset slot), item)
    | (slot, item) <- indexedSlots items
    ]
  )
  where
    owner = scopeActivationLabel (scopeActivation scope)
    first = scopeNextDeclarationSlot scope

extendImportedLayerContent
  :: DeclarationLayerImportPolicy
  -> DependentDeclarationLayerContent
  -> Scope
  -> Scope
extendImportedLayerContent policy content scope
  | layerContentIsEmpty content = scope
  | otherwise = scope
      { scopeDependentDeclarationLayers =
          ImportedLayer policy content : scopeDependentDeclarationLayers scope
      }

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

declarationGroupSkeletonLang :: DeclarationGroup -> Strings.StringLang
declarationGroupSkeletonLang group = Strings.langUnion
  [ entryLang scoped
  | scoped <- declarationGroupMembers group
  ]
  where
    entryLang scoped = case scopedDependentDeclarationImplementation scoped of
      BoundEvaluatedValue names _ -> Strings.nonEmptyLangToLang names
      BoundDeclarationSyntax names _ _ -> Strings.nonEmptyLangToLang names
      ContextualSurfaceBinding role _ ->
        maybe Strings.langEmpty Strings.langLiteral
          (Strings.nonEmptyFromText (contextualSurfaceName role))
      _ -> Strings.langUnion
        [ declarationBranchSkeletonLang (NonEmpty.toList branch)
        | branch <- scopedIdentifierBranches scoped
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
  ContextualSurfaceBinding role _ -> name == contextualSurfaceName role
  _ -> identifierHeadAcceptsName name
    (dependentDeclarationBindingHead (scopedDeclarationBinding scoped))

-- | Single visibility rule across direct lookup, @~@ lookup, and canonical
-- presentation: local layers expose all names (including local @_private@),
-- while opened and imported layers expose only public names.
layerExposesName :: DependentDeclarationLayer -> String -> Bool
layerExposesName layer name = layerIsLocal layer || not (isPrivateIdentifier name)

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

bindSyntaxSlot
  :: Maybe (IdentifierExpression Expression)
  -> BinderName
  -> Scope
  -> Expression
  -> DependentDeclarationBinding
bindSyntaxSlot writtenHead binderName origin expressionValue = DependentDeclarationBinding
  { dependentDeclarationBindingHead =
      maybe
        (literalIdentifierExpression (SimpleIdentifierString (binderNameDiagnosticLabel binderName)))
        id
        writtenHead
  , dependentDeclarationBindingModifiers = []
  , dependentDeclarationBindingImplementation =
      BoundDeclarationSyntax (binderNameLanguage binderName) origin expressionValue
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
extendDependentDeclarations [] parent = parent
extendDependentDeclarations declarations parent = scope
  where
    (allocated, allocatedDeclarations) = reserveDeclarationOccurrences declarations parent
    scope = allocated
      { scopeDependentDeclarationLayers =
          LocalDeclarationLayer (UncheckedDeclarations members)
            : scopeDependentDeclarationLayers parent
      }
    members =
      [ ScopedDependentDeclaration occ scope declaration
      | (occ, declaration) <- allocatedDeclarations
      ]

extendImportedDependentDeclarations
  :: DeclarationLayerImportPolicy
  -> DeclarationGroup
  -> Scope
  -> Scope
extendImportedDependentDeclarations policy =
  extendImportedLayerContent policy . DeclarationGroupLayer

emptySeedScope :: Scope
emptySeedScope = Scope
  { scopeDependentDeclarationLayers = []
  , scopeRetainedDeclarationProviders = []
  , scopeActivation = initialScopeActivation
  , scopeNextDeclarationSlot = 0
  , scopeHandoff = Nothing
  }

-- | Fresh isolated scope anchored at an explicit 'EvaluationIdentity' (used
-- for standalone family construction and bootstrapping 'DatraHost').
isolatedScopeAt :: EvaluationIdentity -> Scope
isolatedScopeAt identity = emptySeedScope
  { scopeActivation = enterScopeActivation identity initialScopeActivation }

-- | Isolated single-layer scope holding one 'DeclarationGroup' (used for
-- syntax candidate enumeration on @provider@(body)@ and demand matching).
declarationGroupScope :: DeclarationGroup -> Scope
declarationGroupScope group = emptySeedScope
  { scopeDependentDeclarationLayers =
      [OpenedProviderLayer rootEvaluationIdentity group]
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

-- | Extract the lexical 'DeclarationGroup' required by syntax qualification
-- (@provider@(body)@) and module preparation.
scopedDeclarationGroupForValue :: InterpretedValue -> Maybe DeclarationGroup
scopedDeclarationGroupForValue value =
  interpretedDependentDeclarationFamily value >>= dependentDeclarationFamilyDeclarations

-- | Project any value's 'DependentDeclarationFamily' into a layer content for
-- @with@ imports (non-family values project to an empty namespace).
dependentDeclarationFamilyLayerContent :: InterpretedValue -> DependentDeclarationLayerContent
dependentDeclarationFamilyLayerContent value =
  case interpretedDependentDeclarationFamily value of
    Nothing -> ValueNamespaceLayer emptyNamedNamespace
    Just family -> case dependentDeclarationFamilyDeclarations family of
      Just group -> DeclarationGroupLayer group
      Nothing -> ValueNamespaceLayer (dependentDeclarationFamilyNamespace family)

-- | Isolated namespace projection for @source.body@ (@a.b === a.(b)@): drops
-- all ambient lexical, contextual, and imported layers while preserving the
-- caller's activation and handoff policy for @^T@ protection.
openIsolatedProvider :: InterpretedValue -> Scope -> Scope
openIsolatedProvider value scope = scope
  { scopeDependentDeclarationLayers = openedLayers
  , scopeRetainedDeclarationProviders = []
  , scopeNextDeclarationSlot = 0
  }
  where
    openedLayers = case interpretedDependentDeclarationFamily value of
      Nothing -> []
      Just family -> case dependentDeclarationFamilyDeclarations family of
        Just group -> [OpenedProviderLayer (scopeEvaluationIdentity scope) group]
        Nothing ->
          let content = ValueNamespaceLayer (dependentDeclarationFamilyNamespace family)
          in [ImportedLayer PreferentialImport content | not (layerContentIsEmpty content)]

-- | Construct the ordinary Datra value carried by a complete declaration
-- family without forcing declarations or capture schemas.
dependentDeclarationFamilyValue
  :: DependentDeclarationFamily
  -> InterpretedValue
dependentDeclarationFamilyValue family =
  withDependentDeclarationFamily family (makeAtlasMap 0 [])

