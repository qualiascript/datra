module Evaluation.Scope
  ( scopedDependentDeclarationScope
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationHead
  , scopedDependentDeclarationSource
  , scopedDependentDeclarationImpl
  , scopedDependentDeclarationEntry
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , cachedPreparedDeclarationBranch
  , cachedBranchSlotTarget
  , scopeDependentDeclarationBranches
  , scopeMatcherLayers
  , resolveLocalDeclarationBranch
  , scopeLocalDeclarationMembers
  , resolveDeclarationBranchInGroup
  , resolveStaticDeclarationBranch
  , openedDeclarationProviderAt
  , scopedIdentifierBranches
  , scopedDependentDeclarationEvaluatedImplementation
  , declarationRole
  , declarationIsCanonicalValue
  , scopedDeclarationHasNoCaptures
  , contextualTargetName
  , contextualTargetNonEmpty
  , reserveDeclarationOccurrence
  , reserveDeclarationOccurrences
  , syntheticDeclarationOccurrence
  , AccessReceiverView (..)
  , accessReceiverView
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
  , blockEntryBinding
  , evaluatedDeclarationBinding
  , evaluatedRuleHookBinding
  , capturePlaceholderBinding
  , isCapturePlaceholderDeclaration
  , provisionalScopedDeclaration
  , bindBinderName
  , bindParameterSlot
  , extendParameterBindings
  , bindOpenInhabitant
  , bindSyntaxSlot
  , syntaxBindingHead
  , syntaxBindingBinder
  , extendDependentDeclarations
  , extendDependentDeclarationsWithMembers
  , extendAllocatedDeclarations
  , uncheckedDeclarationGroupIn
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
  , withDeclarationEvidencePolicy
  , declarationGroupScope
  , scopeEvaluationIdentity
  , occurrenceEvaluationIdentity
  , enterScopeAt
  , enterScopeM
  , enterScopeWithDeclarationsM
  , enterScopeWithReceiverM
  , handoffScopeValue
  , scopeProtectedValues
  ) where

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole
  , contextualPrivateName
  , contextualSurfaceIdentifier
  , contextualSurfaceName
  )
import DatraLanguage.DependentDeclaration
  ( BlockAdmission (AdmittedBlockEntry)
  , admitBlockDeclaration
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , identifierExpressionBranches
  )
import DatraLanguage.Identifier (isPrivateIdentifier)
import DatraLanguage.Scoping (isLiteralBranch)
import DatraLanguage.SlotIndex (atSlot, nextSlot, zeroSlot)
import Data.List (find)
import DatraTypes
import DatraTypes.Evaluation (EvalM, freshEvalIdentity)
import DatraTypes.Scope
import Evaluation.Scope.Internal
import DatraTypes.Strings qualified as Strings
import StringInterpolation (CaptureSlot, DeclarativeCapture)
import StringInterpolation.Matching (MatcherIndex)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (listToMaybe, mapMaybe)

cachedPreparedDeclarationBranch
  :: ScopedDependentDeclarationBranch
  -> Maybe (Either InterpretingError PreparedDependentDeclaration)
cachedPreparedDeclarationBranch selected = do
  evidence <- scopedDeclarationEvidence (scopedDependentDeclarationBranchDeclaration selected)
  atSlot
    (dependentDeclarationBranchOrdinal (scopedDependentDeclarationBranchValue selected))
    (declarationPreparedBranches evidence)

cachedBranchSlotTarget
  :: ScopedDependentDeclarationBranch
  -> CaptureSlot
  -> Maybe (Either InterpretingError PreparedDependentSlot)
cachedBranchSlotTarget selected slot = do
  evidence <- scopedDeclarationEvidence (scopedDependentDeclarationBranchDeclaration selected)
  declarationBranchSlotTarget
    (dependentDeclarationBranchOrdinal (scopedDependentDeclarationBranchValue selected))
    slot
    evidence

scopeDependentDeclarationBranches
  :: Scope
  -> [ScopedDependentDeclarationBranch]
scopeDependentDeclarationBranches = go zeroSlot . scopeDependentDeclarationLayers
  where
    go _ [] = []
    go depth (layer : outer) = case layer of
      OpenedProviderLayer _ group -> branchesInGroup (Just depth) group <> go (nextSlot depth) outer
      _ -> maybe [] (branchesInGroup Nothing) (layerDeclarationGroup layer) <> go depth outer

scopeMatcherLayers
  :: Scope
  -> [(Maybe ProviderDepth, MatcherIndex ScopedDependentDeclarationBranch DeclarativeCapture)]
scopeMatcherLayers = go zeroSlot . scopeDependentDeclarationLayers
  where
    go _ [] = []
    go depth (layer : outer) = case layer of
      OpenedProviderLayer _ group ->
        (Just depth, declarationGroupMatcherIndex group) : go (nextSlot depth) outer
      _ -> case layerDeclarationGroup layer of
        Just group -> (Nothing, declarationGroupMatcherIndex group) : go depth outer
        Nothing -> go depth outer

branchesInGroup :: Maybe ProviderDepth -> DeclarationGroup -> [ScopedDependentDeclarationBranch]
branchesInGroup depth = concatMap (declarationBranchesOf depth) . declarationGroupMembers

-- | Resolve a local declaration branch against the live local layers in O(log N)
-- per layer without walking or rebuilding candidate structures. Opened-provider
-- branches and branches from outer already-finalized scopes are returned unchanged.
resolveLocalDeclarationBranch
  :: Scope
  -> ScopedDependentDeclarationBranch
  -> ScopedDependentDeclarationBranch
resolveLocalDeclarationBranch scope branch@(ScopedDependentDeclarationBranch scoped declBranch provider)
  | Just _ <- provider = branch
  | otherwise =
      case listToMaybe
        (mapMaybe (declarationGroupLookupOccurrence occurrence)
          [group | LocalDeclarationLayer group <- scopeDependentDeclarationLayers scope]) of
        Just current -> ScopedDependentDeclarationBranch current declBranch provider
        Nothing -> branch
  where
    occurrence = scopedDeclarationOccurrence scoped

scopeLocalDeclarationMembers :: Scope -> [ScopedDependentDeclaration]
scopeLocalDeclarationMembers scope = concat
  [ declarationGroupMembers group
  | LocalDeclarationLayer group <- scopeDependentDeclarationLayers scope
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
    . branchesInGroup Nothing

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
  normalizeExpression (dependentDeclarationBranchHead branch) == wantedHead
    && dependentDeclarationBranchOrdinal branch == declarationReferenceBranch reference
  where
    wantedHead = normalizeExpression (declarationReferenceHead reference)
    branch = scopedDependentDeclarationBranchValue selected

openedDeclarationProviderAt :: ProviderDepth -> Scope -> Maybe OpenedDeclarationProvider
openedDeclarationProviderAt depth scope = atSlot depth providers
  where
    providers =
      [ OpenedDeclarationProvider identity group
      | OpenedProviderLayer identity group <- scopeDependentDeclarationLayers scope
      ] <> scopeRetainedDeclarationProviders scope

scopedDependentDeclarationScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationScope scoped = case scopedDeclarationBinding scoped of
  BoundSyntaxBinding _ _ captured _ -> captured
  _ -> scopedDeclarationCapturedScope scoped

scopedDependentDeclarationFamilyScope :: ScopedDependentDeclaration -> Scope
scopedDependentDeclarationFamilyScope = scopedDeclarationCapturedScope

scopedDependentDeclarationHead :: ScopedDependentDeclaration -> Maybe Expression
scopedDependentDeclarationHead scoped = case scopedDeclarationBinding scoped of
  SourceDeclarationBinding entry -> foldBlockEntry (\headExpr _ _ -> Just headExpr) entry
  EvaluatedDeclarationBinding headExpr _ _ -> Just headExpr
  BoundParameterBinding writtenHead _ _ -> writtenHead
  BoundSyntaxBinding writtenHead _ _ _ -> writtenHead
  ContextualDeclarationBinding role ContextualSurface _ ->
    Just (literalIdentifierExpression (contextualSurfaceIdentifier role))
  ContextualDeclarationBinding _ ContextualPrivate _ -> Nothing
  CapturePlaceholderBinding headExpr -> Just headExpr

-- | Source-backed declaration payload @(maybeProtectionAnnotation, impl)@
-- for bindings evaluated from source syntax rather than pre-evaluated values.
scopedDependentDeclarationSource
  :: ScopedDependentDeclaration
  -> Maybe (Maybe Expression, Expression)
scopedDependentDeclarationSource scoped = case scopedDeclarationBinding scoped of
  SourceDeclarationBinding entry ->
    foldBlockEntry (\_ mods impl -> Just (protectionAnnotation (declProtection mods), impl)) entry
  BoundSyntaxBinding _ _ _ impl -> Just (Nothing, impl)
  ContextualDeclarationBinding {} -> Nothing
  EvaluatedDeclarationBinding {} -> Nothing
  BoundParameterBinding {} -> Nothing
  CapturePlaceholderBinding {} -> Nothing

scopedDependentDeclarationImpl :: ScopedDependentDeclaration -> Maybe Expression
scopedDependentDeclarationImpl = fmap snd . scopedDependentDeclarationSource

scopedDependentDeclarationEntry
  :: ScopedDependentDeclaration
  -> Maybe (BlockEntry Expression)
scopedDependentDeclarationEntry scoped = case scopedDeclarationBinding scoped of
  SourceDeclarationBinding entry -> Just entry
  BoundSyntaxBinding writtenHead binder _ impl ->
    let headExpr = maybe (binderHead binder) id writtenHead
    in Just (valueBlockEntry headExpr impl)
  ContextualDeclarationBinding {} -> Nothing
  EvaluatedDeclarationBinding {} -> Nothing
  BoundParameterBinding {} -> Nothing
  CapturePlaceholderBinding {} -> Nothing
  where
    binderHead = literalIdentifierExpression
      . SimpleIdentifierString
      . Strings.nonEmptyLangRepresentative
      . binderNameLanguage

scopedIdentifierBranches
  :: ScopedDependentDeclaration
  -> [NonEmpty (StringTemplateInterpolation Expression)]
scopedIdentifierBranches scoped = case scopedDeclarationBinding scoped of
  SourceDeclarationBinding entry ->
    foldBlockEntry (\headExpr _ _ -> identifierExpressionBranches headExpr) entry
  EvaluatedDeclarationBinding headExpr _ _ -> identifierExpressionBranches headExpr
  BoundParameterBinding (Just headExpr) _ _ -> identifierExpressionBranches headExpr
  BoundParameterBinding Nothing binder _ ->
    [TemplateLiteral (Strings.nonEmptyLangRepresentative (binderNameLanguage binder)) :| []]
  BoundSyntaxBinding (Just headExpr) _ _ _ -> identifierExpressionBranches headExpr
  BoundSyntaxBinding Nothing binder _ _ ->
    [TemplateLiteral (Strings.nonEmptyLangRepresentative (binderNameLanguage binder)) :| []]
  ContextualDeclarationBinding role target _ ->
    [TemplateLiteral (contextualTargetNonEmpty role target) :| []]
  CapturePlaceholderBinding headExpr -> identifierExpressionBranches headExpr

scopedDependentDeclarationEvaluatedImplementation
  :: ScopedDependentDeclaration
  -> Maybe EvaluatedDependentDeclarationImplementation
scopedDependentDeclarationEvaluatedImplementation scoped = case scopedDeclarationBinding scoped of
  EvaluatedDeclarationBinding _ _ evaluated -> Just evaluated
  BoundParameterBinding _ _ value -> Just (InterpretedDependentDeclarationValue value)
  ContextualDeclarationBinding {} -> Nothing
  SourceDeclarationBinding {} -> Nothing
  CapturePlaceholderBinding {} -> Nothing
  BoundSyntaxBinding {} -> Nothing

-- | Single-authority declaration modifier policies consumed across admission,
-- lookup, presentation, and closure analysis.
declarationRole :: ScopedDependentDeclaration -> DeclarationRole
declarationRole scoped = case scopedDeclarationBinding scoped of
  SourceDeclarationBinding entry -> foldBlockEntry (\_ mods _ -> declRole mods) entry
  EvaluatedDeclarationBinding _ mods _ -> declRole mods
  _ -> ValueDeclaration

declarationIsCanonicalValue :: ScopedDependentDeclaration -> Bool
declarationIsCanonicalValue scoped
  | declarationRole scoped == SyntaxRuleDeclaration = False
  | otherwise = case scopedDeclarationBinding scoped of
      SourceDeclarationBinding {} -> True
      EvaluatedDeclarationBinding _ _ (InterpretedDependentDeclarationValue _) -> True
      EvaluatedDeclarationBinding _ _ (NativeDependentDeclarationHook _) -> False
      BoundParameterBinding {} -> False
      ContextualDeclarationBinding {} -> False
      CapturePlaceholderBinding {} -> False
      BoundSyntaxBinding {} -> False

contextualTargetName :: ContextualRole -> ContextualTarget -> String
contextualTargetName role ContextualSurface = contextualSurfaceName role
contextualTargetName role ContextualPrivate = contextualPrivateName role

-- | Whether every branch of this declaration is a literal with no capture
-- slots (so its implementation does not depend on captured arguments).
scopedDeclarationHasNoCaptures :: ScopedDependentDeclaration -> Bool
scopedDeclarationHasNoCaptures scoped =
  case scopedIdentifierBranches scoped of
    [] -> False
    branches -> all isLiteralBranch branches

reserveDeclarationOccurrence :: Scope -> (DeclarationOccurrence, Scope)
reserveDeclarationOccurrence scope =
  ( DeclarationOccurrence (currentScopeLabel (scopeActivation scope)) first
  , scope { scopeNextDeclarationSlot = nextSlot first }
  )
  where
    first = scopeNextDeclarationSlot scope

reserveDeclarationOccurrences :: [a] -> Scope -> (Scope, [(DeclarationOccurrence, a)])
reserveDeclarationOccurrences [] scope = (scope, [])
reserveDeclarationOccurrences (item : rest) scope =
  let (occ, nextScope) = reserveDeclarationOccurrence scope
      (finalScope, restAllocated) = reserveDeclarationOccurrences rest nextScope
  in (finalScope, (occ, item) : restAllocated)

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
      LocalDeclarationLayer emptyDeclarationGroup : scopeDependentDeclarationLayers base
  }

replaceLocalOccurrences :: [DeclarationOccurrence] -> Scope -> Scope
replaceLocalOccurrences occurrences parent = parent
  { scopeDependentDeclarationLayers =
      concatMap stripLayer (scopeDependentDeclarationLayers parent)
  }
  where
    isReplaced = (`elem` occurrences) . scopedDeclarationOccurrence
    stripLayer layer = case layer of
      LocalDeclarationLayer group
        | any isReplaced members ->
            let updated = mapDeclarationGroup (filter (not . isReplaced)) group
            in [LocalDeclarationLayer updated | not (null (declarationGroupMembers updated))]
        where
          members = declarationGroupMembers group
      _ -> [layer]

isolateLocalBindings
  :: ([ScopedDependentDeclaration] -> [ScopedDependentDeclaration])
  -> [OpenedDeclarationProvider]
  -> Scope
  -> Scope
isolateLocalBindings selectLocals providers scope = scope
  { scopeDependentDeclarationLayers =
      [LocalDeclarationLayer (makeDeclarationGroup GroupUnchecked kept) | not (null kept)]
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
  extendPreferentialGroup (makeDeclarationGroup GroupUnchecked inputs)

retainPreparedModuleWrapper
  :: DeclarationGroup
  -> ScopedDependentDeclaration
  -> InterpretedValue
  -> DeclarationGroup
retainPreparedModuleWrapper group declaration value =
  mapDeclarationGroup (const [wrapper]) group
  where
    wrapper = declaration
      { scopedDeclarationBinding = case scopedDeclarationBinding declaration of
          SourceDeclarationBinding entry ->
            foldBlockEntry (\headExpr mods _ ->
              EvaluatedDeclarationBinding headExpr
                (mods { declProtection = eraseProtectionAnnotation (declProtection mods) })
                (InterpretedDependentDeclarationValue value))
              entry
          EvaluatedDeclarationBinding headExpr mods _ ->
            EvaluatedDeclarationBinding headExpr mods (InterpretedDependentDeclarationValue value)
          BoundParameterBinding writtenHead binder _ ->
            BoundParameterBinding writtenHead binder value
          other -> other
      , scopedDeclarationEvidence =
          clearDeclarationDerivedEvidence <$> scopedDeclarationEvidence declaration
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

declarationGroupSkeletonLang :: DeclarationGroup -> Strings.StringLang
declarationGroupSkeletonLang = Strings.langUnion . map entryLang . declarationGroupMembers
  where
    entryLang scoped = case declarationStaticNameLang scoped of
      Just lang -> Strings.nonEmptyLangToLang lang
      Nothing -> Strings.langUnion
        [ declarationBranchSkeletonLang (NonEmpty.toList branch)
        | branch <- scopedIdentifierBranches scoped
        ]

-- | Single visibility rule across direct lookup, @~@ lookup, syntax capture,
-- and canonical presentation: local layers expose all names (including local
-- @_private@), while opened and imported layers expose only public names.
layerExposesName :: DependentDeclarationLayer -> Strings.NonEmptyDatraString -> Bool
layerExposesName layer candidate =
  layerIsLocal layer || not (isPrivateIdentifier candidate)

scopeVisibleDeclarationCandidatesFor :: Strings.NonEmptyDatraString -> Scope -> [ScopedDependentDeclaration]
scopeVisibleDeclarationCandidatesFor candidate scope =
  [ decl
  | layer <- scopeDependentDeclarationLayers scope
  , layerExposesName layer candidate
  , Just group <- [layerDeclarationGroup layer]
  , decl <- declarationGroupNameCandidates candidate group
  ]

scopeVisibleDeclarationCandidates :: String -> Scope -> [ScopedDependentDeclaration]
scopeVisibleDeclarationCandidates name scope = case Strings.nonEmptyFromText name of
  Nothing -> []
  Just candidate -> scopeVisibleDeclarationCandidatesFor candidate scope

scopeHasDeclarationName :: String -> Scope -> Bool
scopeHasDeclarationName name = not . null . scopeVisibleDeclarationCandidates name

scopeHasForwardedSyntax :: Strings.NonEmptyDatraString -> Scope -> Bool
scopeHasForwardedSyntax name scope = any hasInLayer (scopeDependentDeclarationLayers scope)
  where
    hasInLayer layer =
      layerExposesName layer name
        && case layerDeclarationGroup layer of
            Just group
              | declarationGroupHasForwardedSyntax group ->
                  any isForwarded (declarationGroupNameCandidates name group)
            _ -> False
    isForwarded candidate = case scopedDeclarationBinding candidate of
      BoundSyntaxBinding {} -> True
      _ -> False

blockEntryBinding :: BlockEntry Expression -> DependentDeclarationBinding
blockEntryBinding = SourceDeclarationBinding

evaluatedDeclarationBinding
  :: Expression
  -> InterpretedValue
  -> DependentDeclarationBinding
evaluatedDeclarationBinding headExpr value =
  EvaluatedDeclarationBinding headExpr defaultBlockModifiers
    (InterpretedDependentDeclarationValue value)

evaluatedRuleHookBinding
  :: Expression
  -> NativeDeclarationHook
  -> DependentDeclarationBinding
evaluatedRuleHookBinding headExpr hook =
  EvaluatedDeclarationBinding headExpr
    (defaultBlockModifiers { declRole = SyntaxRuleDeclaration })
    (NativeDependentDeclarationHook hook)

capturePlaceholderBinding :: Expression -> DependentDeclarationBinding
capturePlaceholderBinding = CapturePlaceholderBinding

isCapturePlaceholderDeclaration :: ScopedDependentDeclaration -> Bool
isCapturePlaceholderDeclaration scoped = case scopedDeclarationBinding scoped of
  CapturePlaceholderBinding {} -> True
  _ -> False

provisionalScopedDeclaration
  :: DeclarationOccurrence
  -> DependentDeclaration Expression
  -> Maybe ScopedDependentDeclaration
provisionalScopedDeclaration occ decl = case admitBlockDeclaration decl of
  AdmittedBlockEntry entry ->
    Just (ScopedDependentDeclaration occ (isolatedScopeAt rootEvaluationIdentity) (SourceDeclarationBinding entry) Nothing)
  _ -> Nothing

bindBinderName
  :: Expression
  -> BinderName
  -> InterpretedValue
  -> DependentDeclarationBinding
bindBinderName writtenHead = BoundParameterBinding (Just writtenHead)

bindParameterSlot
  :: BinderName
  -> InterpretedValue
  -> DependentDeclarationBinding
bindParameterSlot = BoundParameterBinding Nothing

-- | Extend @scope@ with concrete parameter bindings in one local layer,
-- returning @scope@ unchanged when the list is empty.
extendParameterBindings
  :: [(BinderName, InterpretedValue)]
  -> Scope
  -> Scope
extendParameterBindings [] scope = scope
extendParameterBindings bindings scope =
  extendDependentDeclarations (map (uncurry bindParameterSlot) bindings) scope

-- | Bind an open inhabitant of @bound@ under @binder@ in @parent@, allocating
-- a fresh 'DeclarationOccurrence' and registering its declared bound in
-- 'ScopeConstraints'.
bindOpenInhabitant
  :: BinderName
  -> InterpretedValue
  -> Scope
  -> Either InterpretingError (Scope, DeclarationOccurrence)
bindOpenInhabitant binder bound parent = do
  let (occ, allocated) = reserveDeclarationOccurrence parent
      inhabitant = makeOccurrenceInhabitant occ bound
      binding = BoundParameterBinding Nothing binder inhabitant
      (scope0, _) = extendAllocatedDeclarations [(occ, binding)] allocated
  constraints' <- registerOccurrenceBound occ bound (scopeConstraints scope0)
  pure (withScopeConstraints constraints' scope0, occ)

bindSyntaxSlot
  :: Maybe Expression
  -> BinderName
  -> Scope
  -> Expression
  -> DependentDeclarationBinding
bindSyntaxSlot = BoundSyntaxBinding

syntaxBindingHead :: DependentDeclarationBinding -> Maybe Expression
syntaxBindingHead (BoundSyntaxBinding writtenHead _ _ _) = writtenHead
syntaxBindingHead _ = Nothing

syntaxBindingBinder :: DependentDeclarationBinding -> Maybe BinderName
syntaxBindingBinder (BoundSyntaxBinding _ binder _ _) = Just binder
syntaxBindingBinder _ = Nothing

-- | Install bindings with pre-reserved 'DeclarationOccurrence's onto @parent@
-- (used when occurrences must be referenced by 'ScopeProtection' before the
-- final bindings are assembled, e.g. existential generic witnesses).
extendAllocatedDeclarations
  :: [(DeclarationOccurrence, DependentDeclarationBinding)]
  -> Scope
  -> (Scope, [ScopedDependentDeclaration])
extendAllocatedDeclarations [] parent = (parent, [])
extendAllocatedDeclarations allocatedDeclarations parent = (scope, members)
  where
    policy = scopeEvidencePolicy parent
    scope = pushLocalDeclarationGroup (makeDeclarationGroup GroupUnchecked members) parent
    members =
      [ let scoped = ScopedDependentDeclaration occ scope declaration
              (applyDeclarationEvidencePolicy policy scoped)
        in scoped
      | (occ, declaration) <- allocatedDeclarations
      ]

extendDependentDeclarationsWithMembers
  :: [DependentDeclarationBinding]
  -> Scope
  -> (Scope, [ScopedDependentDeclaration])
extendDependentDeclarationsWithMembers [] parent = (parent, [])
extendDependentDeclarationsWithMembers declarations parent =
  let (allocated, allocatedDeclarations) = reserveDeclarationOccurrences declarations parent
  in extendAllocatedDeclarations allocatedDeclarations allocated

extendDependentDeclarations :: [DependentDeclarationBinding] -> Scope -> Scope
extendDependentDeclarations declarations =
  fst . extendDependentDeclarationsWithMembers declarations

-- | Build an unadmitted, lazily-tied 'DeclarationGroup' in @base@ without
-- forcing the tail of the bindings list, inheriting @base@'s evidence policy.
uncheckedDeclarationGroupIn
  :: Scope
  -> [DependentDeclarationBinding]
  -> DeclarationGroup
uncheckedDeclarationGroupIn base bindings = group
  where
    policy = scopeEvidencePolicy base
    (allocated, allocatedBindings) = reserveDeclarationOccurrences bindings base
    scope = pushLocalDeclarationGroup group allocated
    group = makeDeclarationGroup GroupUnchecked
      [ let scoped = ScopedDependentDeclaration occ scope binding
              (applyDeclarationEvidencePolicy policy scoped)
        in scoped
      | (occ, binding) <- allocatedBindings
      ]

emptySeedScope :: Scope
emptySeedScope = Scope
  { scopeDependentDeclarationLayers = []
  , scopeRetainedDeclarationProviders = []
  , scopeActivation = initialScopeActivation
  , scopeNextDeclarationSlot = zeroSlot
  , scopeHandoff = Nothing
  , scopeConstraints = emptyScopeConstraints
  , scopeEvidencePolicy = noDeclarationEvidence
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

-- | Guarantee a newly entered child activation never reuses an ancestor
-- 'DynamicScopeLabel' (preventing 'DeclarationOccurrence' collisions across
-- chained evaluations).
freshActivationIdentity :: EvaluationIdentity -> ScopeActivation -> EvaluationIdentity
freshActivationIdentity initial parentActivation = go initial
  where
    go candidate
      | activationContains (DynamicScopeLabel candidate) parentActivation =
          go (slotEvaluationIdentity zeroSlot candidate)
      | otherwise = candidate

-- | Pure scope entry for non-'EvalM' boundaries ('SyntaxRewriting' and
-- closed-block replay). Evaluation code inside 'EvalM' should always use
-- 'enterScopeM', 'enterScopeWithDeclarationsM', or 'enterScopeWithReceiverM'.
enterScopeAt
  :: EvaluationIdentity
  -> Scope
  -> Scope
enterScopeAt identity parent = Scope
  { scopeDependentDeclarationLayers = scopeDependentDeclarationLayers parent
  , scopeRetainedDeclarationProviders = scopeRetainedDeclarationProviders parent
  , scopeActivation = enterScopeActivation freshId (scopeActivation parent)
  , scopeNextDeclarationSlot = zeroSlot
  , scopeHandoff = Just (scopeActivation parent)
  , scopeConstraints = scopeConstraints parent
  , scopeEvidencePolicy = scopeEvidencePolicy parent
  }
  where
    freshId = freshActivationIdentity identity (scopeActivation parent)

enterScopeM :: Scope -> EvalM Scope
enterScopeM parent = (`enterScopeAt` parent) <$> freshEvalIdentity

enterScopeWithDeclarationsM
  :: [DependentDeclarationBinding]
  -> Scope
  -> EvalM Scope
enterScopeWithDeclarationsM declarations parent =
  extendDependentDeclarations declarations <$> enterScopeM parent

enterScopeWithReceiverM
  :: ScopeActivation
  -> Scope
  -> EvalM Scope
enterScopeWithReceiverM receiver parent = do
  entered <- enterScopeM parent
  pure entered { scopeHandoff = Just receiver }

handoffScopeValue :: Scope -> InterpretedValue -> InterpretedValue
handoffScopeValue scope value =
  case scopeHandoff scope of
    Nothing -> value
    Just receiver -> handoffProtectedValue (scopeActivation scope) receiver value

scopeProtectedValues :: Scope -> [InterpretedValue]
scopeProtectedValues scope =
  [ value
  | layer <- scopeDependentDeclarationLayers scope
  , scoped <- dependentDeclarationLayerMembers layer
  , Just (InterpretedDependentDeclarationValue value) <-
      [scopedDependentDeclarationEvaluatedImplementation scoped]
  , valueIsScopeProtected value
  ]

-- | Explicit two-view classification of an @@ receiver value: either a lexical
-- syntax provider carrying a 'DeclarationGroup' or an ordinary map receiver.
-- Because 'DeclarationGroup' lives on 'annotationDeclarationGroup' strictly
-- separately from 'DependentDeclarationFamily', coalized and projected row maps
-- can never carry or impersonate lexical syntax providers.
data AccessReceiverView
  = ProviderReceiverView !DeclarationGroup
  | MapReceiverView

accessReceiverView :: InterpretedValue -> AccessReceiverView
accessReceiverView = maybe MapReceiverView ProviderReceiverView . interpretedDeclarationGroup

-- | Extract the lexical 'DeclarationGroup' required by syntax qualification
-- (@provider@(body)@) and module preparation.
scopedDeclarationGroupForValue :: InterpretedValue -> Maybe DeclarationGroup
scopedDeclarationGroupForValue = interpretedDeclarationGroup

-- | Project any value's declaration group or 'DependentDeclarationFamily' into
-- a layer content for @with@ imports (non-family values project to an empty
-- namespace).
dependentDeclarationFamilyLayerContent :: InterpretedValue -> DependentDeclarationLayerContent
dependentDeclarationFamilyLayerContent value =
  case interpretedDeclarationGroup value of
    Just group -> DeclarationGroupLayer group
    Nothing -> case interpretedDependentDeclarationFamily value of
      Nothing -> ValueNamespaceLayer emptyNamedNamespace
      Just family -> ValueNamespaceLayer (dependentDeclarationFamilyNamespace family)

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
    openedLayers = case interpretedDeclarationGroup value of
      Just group -> [OpenedProviderLayer (scopeEvaluationIdentity scope) group]
      Nothing -> case interpretedDependentDeclarationFamily value of
        Nothing -> []
        Just family ->
          let content = ValueNamespaceLayer (dependentDeclarationFamilyNamespace family)
          in [ImportedLayer PreferentialImport content | not (layerContentIsEmpty content)]

-- | Construct the ordinary Datra provider value carried by a complete
-- declaration group and family without forcing declarations or capture schemas.
dependentDeclarationFamilyValue
  :: DeclarationGroup
  -> DependentDeclarationFamily
  -> InterpretedValue
dependentDeclarationFamilyValue group family =
  withDeclarationGroup group (withDependentDeclarationFamily family emptyAtlasMap)

