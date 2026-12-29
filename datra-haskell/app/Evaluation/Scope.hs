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
  , declarationParticipatesInPairwiseAdmission
  , declarationIsShadowProtected
  , declarationIsCanonicalValue
  , declarationVisibleToDynamicLookup
  , scopedDeclarationHasNoCaptures
  , contextualTargetName
  , reserveDeclarationOccurrences
  , syntheticDeclarationOccurrence
  , scopedDeclarationGroupForValue
  , openIsolatedProvider
  , dependentDeclarationFamilyValue
  , declarationBranchSkeletonLang
  , declarationStaticNameLang
  , declarationGroupSkeletonLang
  , identifierHeadAcceptsName
  , declarationAcceptsName
  , layerExposesName
  , scopeVisibleDeclarationCandidates
  , scopeHasDeclarationName
  , scopeHasForwardedSyntax
  , sourceDependentDeclarationBinding
  , bindBinderName
  , bindParameterSlot
  , bindSyntaxSlot
  , evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , uncheckedDeclarationGroup
  , pushLocalDeclarationGroup
  , pushEmptyLocalLayer
  , replaceLocalOccurrences
  , isolateLocalBindings
  , extendStrictImports
  , extendPreferentialGroup
  , extendClosedBlockInputs
  , retainPreparedModuleWrapper
  , withDetachedActivation
  , rebindScopeActivation
  , isolatedScopeAt
  , declarationGroupScope
  , scopeEvaluationIdentity
  , occurrenceEvaluationIdentity
  , enterScope
  , enterScopeWithDeclarations
  , enterScopeWithReceiver
  , handoffScopeValue
  , scopeProtectedValues
  ) where

import Control.Applicative ((<|>))
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole
  , contextualPrivateName
  , contextualSurfaceDeclaration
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
import DatraLanguage.SlotIndex (advanceSlot, listSlotAt, zeroSlot)
import Data.List (find)
import DatraTypes
import DatraTypes.Scope
import Evaluation.Value
  ( DeclarationGroup (..)
  , DeclarationLayerImportPolicy (..)
  , DeclarationOccurrence (..)
  , DependentDeclarationLayer (..)
  , DependentDeclarationLayerContent (..)
  , Scope (..)
  , ScopeHandoff (..)
  , dependentDeclarationLayerMembers
  , layerContentIsEmpty
  , layerDeclarationGroup
  , layerIsLocal
  )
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
  ContextualBinding {} -> []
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
  ContextualBinding role ContextualSurface _ -> Just (contextualSurfaceDeclaration role)
  ContextualBinding _ ContextualPrivate _ -> Nothing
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
  ContextualBinding {} -> Nothing
  SourceDependentDeclarationImplementation _ -> Nothing
  DeclarationCaptureParameter -> Nothing
  BoundDeclarationSyntax {} -> Nothing

-- | Single-authority declaration modifier policies consumed across admission,
-- lookup, presentation, and closure analysis.
declarationHasModifier :: DeclarationModifier -> ScopedDependentDeclaration -> Bool
declarationHasModifier modifier =
  elem modifier . dependentDeclarationBindingModifiers . scopedDeclarationBinding

declarationParticipatesInPairwiseAdmission :: ScopedDependentDeclaration -> Bool
declarationParticipatesInPairwiseAdmission = not . declarationHasModifier DeclarationRule

declarationIsShadowProtected :: ScopedDependentDeclaration -> Bool
declarationIsShadowProtected = declarationHasModifier DeclarationDef

declarationIsCanonicalValue :: ScopedDependentDeclaration -> Bool
declarationIsCanonicalValue scoped
  | declarationHasModifier DeclarationRule scoped = False
  | otherwise = case scopedDependentDeclarationImplementation scoped of
      SourceDependentDeclarationImplementation _ -> True
      EvaluatedDependentDeclarationImplementation
          (InterpretedDependentDeclarationValue _) -> True
      EvaluatedDependentDeclarationImplementation
          (NativeDependentDeclarationHook _) -> False
      BoundEvaluatedValue {} -> False
      ContextualBinding {} -> False
      DeclarationCaptureParameter -> False
      BoundDeclarationSyntax {} -> False

declarationVisibleToDynamicLookup :: ScopedDependentDeclaration -> Bool
declarationVisibleToDynamicLookup = not . declarationHasModifier DeclarationRule

contextualTargetName :: ContextualRole -> ContextualTarget -> String
contextualTargetName role ContextualSurface = contextualSurfaceName role
contextualTargetName role ContextualPrivate = contextualPrivateName role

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

reserveDeclarationOccurrences :: [a] -> Scope -> (Scope, [(DeclarationOccurrence, a)])
reserveDeclarationOccurrences items scope =
  ( scope { scopeNextDeclarationSlot = advanceSlot (length items) first }
  , [ (DeclarationOccurrence owner slot, item)
    | (slot, item) <- zip [first ..] items
    ]
  )
  where
    owner = scopeActivationLabel (scopeActivation scope)
    first = scopeNextDeclarationSlot scope

syntheticDeclarationOccurrence :: EvaluationIdentity -> DeclarationOccurrence
syntheticDeclarationOccurrence identity =
  DeclarationOccurrence (DynamicScopeLabel identity) zeroSlot

pushLocalDeclarationGroup :: DeclarationGroup -> Scope -> Scope
pushLocalDeclarationGroup group base
  | null (declarationGroupMembers group) = base
  | otherwise = base
      { scopeDependentDeclarationLayers =
          LocalDeclarationLayer group : scopeDependentDeclarationLayers base
      }

pushEmptyLocalLayer :: Scope -> Scope
pushEmptyLocalLayer base = base
  { scopeDependentDeclarationLayers =
      LocalDeclarationLayer (UncheckedDeclarations []) : scopeDependentDeclarationLayers base
  }

replaceLocalOccurrences :: [DeclarationOccurrence] -> Scope -> Scope
replaceLocalOccurrences occurrences parent = parent
  { scopeDependentDeclarationLayers =
      concatMap stripLayer (scopeDependentDeclarationLayers parent)
  }
  where
    isReplaced = (`elem` occurrences) . scopedDeclarationOccurrence
    stripLayer layer = case layer of
      LocalDeclarationLayer (UncheckedDeclarations members) ->
        stripWith UncheckedDeclarations id members
      LocalDeclarationLayer (AdmittedDeclarations entries) ->
        stripWith AdmittedDeclarations fst entries
      _ -> [layer]
      where
        stripWith wrap project items
          | any (isReplaced . project) items =
              let kept = filter (not . isReplaced . project) items
              in [LocalDeclarationLayer (wrap kept) | not (null kept)]
          | otherwise = [layer]

isolateLocalBindings
  :: ([ScopedDependentDeclaration] -> [ScopedDependentDeclaration])
  -> [OpenedDeclarationProvider]
  -> Scope
  -> Scope
isolateLocalBindings selectLocals providers scope = scope
  { scopeDependentDeclarationLayers =
      [LocalDeclarationLayer (UncheckedDeclarations kept) | not (null kept)]
  , scopeRetainedDeclarationProviders = providers
  }
  where
    kept = selectLocals (scopeLocalDeclarationMembers scope)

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

extendStrictImports :: [InterpretedValue] -> Scope -> Scope
extendStrictImports values base =
  foldl
    (\acc value -> extendImportedLayerContent StrictImport (dependentDeclarationFamilyLayerContent value) acc)
    base
    values

extendPreferentialGroup :: DeclarationGroup -> Scope -> Scope
extendPreferentialGroup group =
  extendImportedLayerContent PreferentialImport (DeclarationGroupLayer group)

extendClosedBlockInputs :: [ScopedDependentDeclaration] -> Scope -> Scope
extendClosedBlockInputs inputs =
  extendPreferentialGroup (UncheckedDeclarations inputs)

retainPreparedModuleWrapper
  :: DeclarationGroup
  -> ScopedDependentDeclaration
  -> InterpretedValue
  -> DeclarationGroup
retainPreparedModuleWrapper group declaration value = case group of
  AdmittedDeclarations [(_, evidence)] ->
    AdmittedDeclarations [(wrapper, clearDeclarationCanonicalEvidence evidence)]
  _ -> UncheckedDeclarations [wrapper]
  where
    wrapper = declaration
      { scopedDeclarationBinding = (scopedDeclarationBinding declaration)
          { dependentDeclarationBindingImplementation =
              EvaluatedDependentDeclarationImplementation
                (InterpretedDependentDeclarationValue value)
          }
      }

withDetachedActivation :: ScopeActivation -> Scope -> Scope
withDetachedActivation activation scope = scope
  { scopeActivation = activation
  , scopeHandoff = Nothing
  }

rebindScopeActivation :: Scope -> Scope -> Scope
rebindScopeActivation carrier target = target
  { scopeActivation = scopeActivation carrier
  , scopeHandoff = scopeHandoff carrier
  }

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

-- | Static exact name language for declarations whose name set does not depend
-- on evaluating capture schemas ('BoundEvaluatedValue', 'BoundDeclarationSyntax',
-- 'ContextualBinding').
declarationStaticNameLang :: ScopedDependentDeclaration -> Maybe Strings.StringLang
declarationStaticNameLang scoped = case scopedDependentDeclarationImplementation scoped of
  BoundEvaluatedValue names _ -> Just (Strings.nonEmptyLangToLang names)
  BoundDeclarationSyntax names _ _ -> Just (Strings.nonEmptyLangToLang names)
  ContextualBinding role target _ ->
    Just (maybe Strings.langEmpty Strings.langLiteral
      (Strings.nonEmptyFromText (contextualTargetName role target)))
  _ -> Nothing

declarationGroupSkeletonLang :: DeclarationGroup -> Strings.StringLang
declarationGroupSkeletonLang = Strings.langUnion . map entryLang . declarationGroupMembers
  where
    entryLang scoped = case declarationStaticNameLang scoped of
      Just lang -> lang
      Nothing -> Strings.langUnion
        [ declarationBranchSkeletonLang (NonEmpty.toList branch)
        | branch <- scopedIdentifierBranches scoped
        ]

identifierHeadAcceptsName :: Strings.NonEmptyDatraString -> IdentifierExpression Expression -> Bool
identifierHeadAcceptsName candidate headExpression = any
  (\branch -> decisionNotRefuted
    (Strings.langMember (declarationBranchSkeletonLang (NonEmpty.toList branch)) (Just candidate)))
  (identifierExpressionBranches headExpression)

declarationAcceptsName :: Strings.NonEmptyDatraString -> ScopedDependentDeclaration -> Bool
declarationAcceptsName candidate scoped = case scopedDependentDeclarationImplementation scoped of
  BoundEvaluatedValue names _ -> decisionProved (Strings.nonEmptyLangMember names candidate)
  BoundDeclarationSyntax names _ _ -> decisionProved (Strings.nonEmptyLangMember names candidate)
  ContextualBinding role target _ ->
    Strings.nonEmptyStringToText candidate == contextualTargetName role target
  _ -> identifierHeadAcceptsName candidate
    (dependentDeclarationBindingHead (scopedDeclarationBinding scoped))

-- | Single visibility rule across direct lookup, @~@ lookup, syntax capture,
-- and canonical presentation: local layers expose all names (including local
-- @_private@), while opened and imported layers expose only public names.
layerExposesName :: DependentDeclarationLayer -> String -> Bool
layerExposesName layer name = layerIsLocal layer || not (isPrivateIdentifier name)

scopeVisibleDeclarationCandidates :: String -> Scope -> [ScopedDependentDeclaration]
scopeVisibleDeclarationCandidates name scope = case Strings.nonEmptyFromText name of
  Nothing -> []
  Just candidate ->
    [ decl
    | layer <- scopeDependentDeclarationLayers scope
    , layerExposesName layer name
    , decl <- dependentDeclarationLayerMembers layer
    , declarationAcceptsName candidate decl
    ]

scopeHasDeclarationName :: String -> Scope -> Bool
scopeHasDeclarationName name = not . null . scopeVisibleDeclarationCandidates name

scopeHasForwardedSyntax :: String -> Scope -> Bool
scopeHasForwardedSyntax name = any isForwarded . scopeVisibleDeclarationCandidates name
  where
    isForwarded candidate = case scopedDependentDeclarationImplementation candidate of
      BoundDeclarationSyntax {} -> True
      _ -> False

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
    scope = pushLocalDeclarationGroup (UncheckedDeclarations members) allocated
    members =
      [ ScopedDependentDeclaration occ scope declaration
      | (occ, declaration) <- allocatedDeclarations
      ]

-- | Build an unadmitted, lazily-tied 'DeclarationGroup' in a fresh isolated
-- scope without forcing the tail of the bindings list.
uncheckedDeclarationGroup
  :: EvaluationIdentity
  -> [DependentDeclarationBinding]
  -> DeclarationGroup
uncheckedDeclarationGroup identity bindings = group
  where
    (allocated, allocatedBindings) =
      reserveDeclarationOccurrences bindings (isolatedScopeAt identity)
    scope = pushLocalDeclarationGroup group allocated
    group = UncheckedDeclarations
      [ ScopedDependentDeclaration occ scope binding
      | (occ, binding) <- allocatedBindings
      ]

emptySeedScope :: Scope
emptySeedScope = Scope
  { scopeDependentDeclarationLayers = []
  , scopeRetainedDeclarationProviders = []
  , scopeActivation = initialScopeActivation
  , scopeNextDeclarationSlot = zeroSlot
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

occurrenceEvaluationIdentity :: DeclarationOccurrence -> EvaluationIdentity
occurrenceEvaluationIdentity (DeclarationOccurrence (DynamicScopeLabel owner) slot) =
  slotEvaluationIdentity slot owner

enterScope
  :: EvaluationIdentity
  -> (ScopeProtectionPolicy -> ScopeHandoffDecision)
  -> Scope
  -> Scope
enterScope identity decide parent = Scope
  { scopeDependentDeclarationLayers = scopeDependentDeclarationLayers parent
  , scopeRetainedDeclarationProviders = scopeRetainedDeclarationProviders parent
  , scopeActivation = enterScopeActivation identity (scopeActivation parent)
  , scopeNextDeclarationSlot = zeroSlot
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
  , scopeNextDeclarationSlot = zeroSlot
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
  withDependentDeclarationFamily family emptyAtlasMap

