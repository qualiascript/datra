-- | Declaration-expression values, prepared dependent declaration branches,
-- native declaration hooks, indexed declaration groups, layers, and family
-- annotations.
module Evaluation.Value.Declaration
  ( makeDeclarationExpressionValue
  , declarationExpressionTypeValue
  , interpretedDeclarationExpression
  , CapturedSyntaxExpression
  , capturedSyntaxOrigin
  , capturedSyntaxExpression
  , makeSyntaxExpressionValue
  , interpretedSyntaxExpression
  , preparedDependentSlotName
  , preparedDependentSlotOptional
  , preparedDeclarationCaptures
  , preparedDeclarationTemplate
  , makePreparedBranchCache
  , preparedBranchCacheValue
  , makeDeclarationNameEvidence
  , withDeclarationDerivedEvidence
  , declarationPreparedBranches
  , declarationBranchSlotTarget
  , withBranchProvider
  , decideSourceWitnessEquality
  , clearDeclarationDerivedEvidence
  , makeDependentDeclarationBranchValue
  , interpretedNativeDeclarationHook
  , withDeclarationGroup
  , interpretedDeclarationGroup
  , withDependentDeclarationFamily
  , interpretedDependentDeclarationFamily
  , withCanonicalValueWitness
  , withoutCanonicalValueWitness
  , contextualTargetNonEmpty
  , declarationBranchSkeletonLang
  , declarationStaticNameLang
  , identifierHeadAcceptsName
  , declarationAcceptsName
  , declarationBranchesOf
  , makeDeclarationGroup
  , emptyDeclarationGroup
  , mapDeclarationGroup
  , declarationGroupIsAdmitted
  , declarationGroupMembers
  , declarationGroupNameCandidates
  , declarationGroupExactNameCandidates
  , declarationGroupLookupOccurrence
  , declarationGroupMatcherIndex
  , declarationGroupHasProtected
  , declarationGroupHasForwardedSyntax
  , layerDeclarationGroup
  , layerContent
  , layerIsLocal
  , layerContentIsEmpty
  , dependentDeclarationLayerMembers
  ) where

import Control.Applicative ((<|>))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict qualified as Map
import DatraLanguage.AST
  ( BranchIndex
  , DependentDeclaration
  , Expression (EitherType)
  , ProviderDepth
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation
  , literalIdentifierExpression
  , normalizeExpression
  )
import DatraLanguage.ContextualRole
  ( ContextualRole
  , contextualPrivateNonEmpty
  , contextualSurfaceNonEmpty
  )
import DatraLanguage.DependentDeclaration
  ( BlockDeclarationModifiers (declProtection)
  , dependentDeclarationHeadBranches
  , foldBlockEntry
  , identifierExpressionBranches
  , isShadowProtected
  )
import DatraLanguage.SlotIndex
  ( atSlot
  , buildPriorityKeyIndex
  , queryPriorityKeyIndex
  , slotOffset
  , zipExact
  )
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook)
import DatraTypes.Strings.Internal.Lang
  ( NonEmptyStringLang
  , StringLang
  , declarationSkeletonLang
  , langIsEmpty
  , langMember
  , langSingleLiteral
  , langUnion
  , nonEmptyLangFiniteKeys
  , nonEmptyLangLiteral
  , nonEmptyLangMember
  , nonEmptyLangToLang
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledTemplateResult (..)
  , CompiledTemplateSegment (..)
  , compiledTemplateResultSegments
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import Evaluation.Error (InterpretingError)
import Evaluation.Slot
  ( BinderName
  , binderNameLanguage
  , slotBindingIsOptional
  , slotBindingName
  )
import Evaluation.Specification.Decision
  ( Decision (..)
  , decideAll
  , decisionNotRefuted
  , decisionProved
  , mapDecision
  )
import Evaluation.Value.Semantics (DeclarationOccurrence, ValueSemantics (..))
import Evaluation.Value.Types
import StringInterpolation (CaptureSlot, DeclarativeCapture, declarationNameSegment)
import StringInterpolation.Matching
  ( MatcherIndex
  , buildMatcherIndex
  , compileDeclarationBranchMatcher
  )

makeDeclarationExpressionValue
  :: DependentDeclaration Expression
  -> InterpretedValue
makeDeclarationExpressionValue declaration =
  makeOpaqueSingletonValue
    (DeclarationExpressionForm declaration)
    (DeclarationExpressionSemantics declaration)

-- | The Datra value denoting the family of all declaration expressions.
declarationExpressionTypeValue :: InterpretedValue
declarationExpressionTypeValue = makeOpenTypeValue
  DeclarationExpressionTypeForm
  DeclarationExpressionTypeSemantics

interpretedDeclarationExpression
  :: InterpretedValue
  -> Maybe (DependentDeclaration Expression)
interpretedDeclarationExpression value = case valueSourceForm value of
  DeclarationExpressionForm declaration -> Just declaration
  DependentDeclarationValueForm decl ->
    interpretedDeclarationExpression (declarationEffectivePayload decl)
  _ -> Nothing

makeSyntaxExpressionValue
  :: Scope
  -> Expression
  -> InterpretedValue
makeSyntaxExpressionValue origin expression =
  makeOpaqueSingletonValue
    (SyntaxExpressionForm (CapturedSyntaxExpression origin expression))
    (SyntaxExpressionSemantics (normalizeExpression expression))

interpretedSyntaxExpression
  :: InterpretedValue
  -> Maybe CapturedSyntaxExpression
interpretedSyntaxExpression value = case valueSourceForm value of
  SyntaxExpressionForm captured -> Just captured
  DependentDeclarationValueForm decl ->
    interpretedSyntaxExpression (declarationEffectivePayload decl)
  SequentialMapForm [single] ->
    interpretedSyntaxExpression single
  _ -> Nothing

preparedDependentSlotName :: PreparedDependentSlot -> Maybe BinderName
preparedDependentSlotName = slotBindingName . preparedDependentSlotBinding

preparedDependentSlotOptional :: PreparedDependentSlot -> Bool
preparedDependentSlotOptional = slotBindingIsOptional . preparedDependentSlotBinding

preparedDeclarationCaptures :: PreparedDependentDeclaration -> [PreparedDependentSlot]
preparedDeclarationCaptures (LiteralDeclarationBranch _) = []
preparedDeclarationCaptures (ParameterizedDeclarationBranch captures _) = NonEmpty.toList captures

preparedDeclarationTemplate
  :: PreparedDependentDeclaration
  -> CompiledTemplateResult InterpretedValue
preparedDeclarationTemplate (LiteralDeclarationBranch literal) =
  StaticTemplateLiteral (Just literal)
preparedDeclarationTemplate (ParameterizedDeclarationBranch _ template) =
  ParameterizedTemplate template

makePreparedBranchCache
  :: [Either InterpretingError PreparedDependentSlot]
  -> Either InterpretingError PreparedDependentDeclaration
  -> PreparedBranchCache
makePreparedBranchCache = PreparedBranchCache

preparedBranchCacheValue
  :: PreparedBranchCache
  -> Either InterpretingError PreparedDependentDeclaration
preparedBranchCacheValue = branchPrepared

makeDeclarationNameEvidence
  :: DeclarationNameSelector
  -> [PreparedBranchCache]
  -> DeclarationNameEvidence
makeDeclarationNameEvidence selector caches =
  DeclarationNameEvidence selector caches Nothing Nothing

withDeclarationDerivedEvidence
  :: Maybe (Either InterpretingError DeclarationCanonicalEvidence)
  -> Maybe (Either InterpretingError InterpretedValue)
  -> DeclarationNameEvidence
  -> DeclarationNameEvidence
withDeclarationDerivedEvidence canonical memo evidence = evidence
  { declarationCanonicalEvidence = canonical
  , declarationMemoizedImplementation = memo
  }

declarationPreparedBranches
  :: DeclarationNameEvidence
  -> [Either InterpretingError PreparedDependentDeclaration]
declarationPreparedBranches = map branchPrepared . declarationBranchCaches

declarationBranchSlotTarget
  :: BranchIndex
  -> CaptureSlot
  -> DeclarationNameEvidence
  -> Maybe (Either InterpretingError PreparedDependentSlot)
declarationBranchSlotTarget branchIdx slotIdx evidence = do
  cache <- atSlot branchIdx (declarationBranchCaches evidence)
  atSlot slotIdx (branchSlotTargets cache)

withBranchProvider
  :: Maybe ProviderDepth
  -> ScopedDependentDeclarationBranch
  -> ScopedDependentDeclarationBranch
withBranchProvider provider branch =
  branch { scopedDependentDeclarationBranchProvider = provider }

decideSourceWitnessEquality
  :: DeclarationSourceWitness
  -> DeclarationSourceWitness
  -> Decision ()
decideSourceWitnessEquality left right
  | sourceWitnessBranchOrdinal left /= sourceWitnessBranchOrdinal right =
      DecisionRefuted
  | otherwise = case zipExact (sourceWitnessValues left) (sourceWitnessValues right) of
      Nothing -> DecisionRefuted
      Just pairs -> mapDecision (const ()) (decideAll (map (uncurry decideValueEquality) pairs))

clearDeclarationDerivedEvidence :: DeclarationNameEvidence -> DeclarationNameEvidence
clearDeclarationDerivedEvidence evidence = evidence
  { declarationCanonicalEvidence = Nothing
  , declarationMemoizedImplementation = Nothing
  }

-- | Project an evaluated declaration branch into its runtime value.
-- Interpreted implementations remain semantically transparent as their own
-- value; native hooks produce a dedicated 'DeclarationBranchForm'.
makeDependentDeclarationBranchValue
  :: EvaluatedDependentDeclarationBranch
  -> InterpretedValue
makeDependentDeclarationBranchValue branch =
  case evaluatedDependentDeclarationBranchImplementation branch of
    InterpretedDependentDeclarationValue value -> value
    NativeDependentDeclarationHook hook ->
      makeOpenTypeValue
        (DeclarationBranchForm
          (evaluatedDependentDeclarationBranchCaptures branch)
          hook)
        (nativeDependentDeclarationBranchSemantics hook branch)

nativeDependentDeclarationBranchSemantics
  :: NativeDeclarationHook
  -> EvaluatedDependentDeclarationBranch
  -> ValueSemantics
nativeDependentDeclarationBranchSemantics hook branch =
  NativeDependentDeclarationBranchSemantics hook template captures
  where
    template = foldr ((:) . segment) []
      (compiledTemplateResultSegments
        (evaluatedDependentDeclarationBranchTemplate branch))
    segment value = case value of
      CompiledTemplateLiteral literal -> Left literal
      CompiledTemplateCapture slot _ _ -> Right (slotOffset slot)
    captures =
      [ ( binderNameLanguage <$> preparedDependentSlotName capture
        , interpretedSemantics (preparedDependentSlotTarget capture)
        , interpretedSemantics (preparedDependentSlotPositionalDomain capture)
        )
      | capture <- evaluatedDependentDeclarationBranchCaptures branch
      ]

interpretedNativeDeclarationHook
  :: InterpretedValue
  -> Maybe ([PreparedDependentSlot], NativeDeclarationHook)
interpretedNativeDeclarationHook value = case exactValueForm value of
  Just (DeclarationBranchForm slots hook) -> Just (slots, hook)
  _ -> Nothing

-- | Attach lexical syntax-provider authority ('DeclarationGroup') directly to
-- a provider value (@Datra@, block @this@). Strictly separate from
-- 'withDependentDeclarationFamily' so coalized and projected row maps can never
-- inherit lexical provider authority.
withDeclarationGroup
  :: DeclarationGroup
  -> InterpretedValue
  -> InterpretedValue
withDeclarationGroup group =
  modifyAnnotations (\anns -> anns { annotationDeclarationGroup = Just group })

interpretedDeclarationGroup :: InterpretedValue -> Maybe DeclarationGroup
interpretedDeclarationGroup = annotationDeclarationGroup . interpretedAnnotations

withDependentDeclarationFamily
  :: DependentDeclarationFamily
  -> InterpretedValue
  -> InterpretedValue
withDependentDeclarationFamily family =
  modifyAnnotations (\anns -> anns { annotationDeclarationFamily = Just family })

interpretedDependentDeclarationFamily :: InterpretedValue -> Maybe DependentDeclarationFamily
interpretedDependentDeclarationFamily value =
  annotationDeclarationFamily (interpretedAnnotations value)
    <|> (externalCoalizedOrdinalValue value >>= interpretedDependentDeclarationFamily)

-- | Attach the complete canonical-value witness produced by a non-@rule@
-- declaration without forcing presentation formatting or altering semantic
-- equality, specification, or subfederation.
withCanonicalValueWitness
  :: DeclarationCanonicalWitness
  -> InterpretedValue
  -> InterpretedValue
withCanonicalValueWitness witness =
  modifyAnnotations (\anns -> anns { annotationCanonicalWitness = Just witness })

withoutCanonicalValueWitness :: InterpretedValue -> InterpretedValue
withoutCanonicalValueWitness =
  modifyAnnotations (\anns -> anns { annotationCanonicalWitness = Nothing })

contextualTargetNonEmpty :: ContextualRole -> ContextualTarget -> NonEmptyDatraString
contextualTargetNonEmpty role ContextualSurface = contextualSurfaceNonEmpty role
contextualTargetNonEmpty role ContextualPrivate = contextualPrivateNonEmpty role

declarationBranchSkeletonLang
  :: [StringTemplateInterpolation Expression]
  -> StringLang
declarationBranchSkeletonLang parts =
  declarationSkeletonLang
    [ case declarationNameSegment part of
        Right literal -> Left literal
        Left _ -> Right ()
    | part <- parts
    ]

-- | Single projection of a declaration's static/skeleton name source across
-- all 'DependentDeclarationBinding' variants so acceptance testing and group
-- indexing share one dispatch.
data DeclarationNameSource
  = ExactNameSource !NonEmptyDatraString
  | StaticLangNameSource !NonEmptyStringLang
  | HeadExprNameSource !Expression

declarationNameSource :: ScopedDependentDeclaration -> DeclarationNameSource
declarationNameSource scoped = case scopedDeclarationBinding scoped of
  ContextualDeclarationBinding role target _ ->
    ExactNameSource (contextualTargetNonEmpty role target)
  BoundParameterBinding _ binder _ -> StaticLangNameSource (binderNameLanguage binder)
  BoundSyntaxBinding _ binder _ _ -> StaticLangNameSource (binderNameLanguage binder)
  SourceDeclarationBinding entry ->
    foldBlockEntry (\headExpr _ _ -> HeadExprNameSource headExpr) entry
  EvaluatedDeclarationBinding headExpr _ _ -> HeadExprNameSource headExpr
  CapturePlaceholderBinding headExpr -> HeadExprNameSource headExpr

-- | Static exact name language for declarations whose name set does not depend
-- on evaluating capture schemas ('BoundParameterBinding', 'BoundSyntaxBinding',
-- 'ContextualDeclarationBinding').
declarationStaticNameLang :: ScopedDependentDeclaration -> Maybe NonEmptyStringLang
declarationStaticNameLang scoped = case declarationNameSource scoped of
  ExactNameSource exact -> Just (nonEmptyLangLiteral exact)
  StaticLangNameSource lang -> Just lang
  HeadExprNameSource _ -> Nothing

identifierHeadAcceptsName :: NonEmptyDatraString -> Expression -> Bool
identifierHeadAcceptsName candidate headExpression = any
  (\branch -> decisionNotRefuted
    (langMember (declarationBranchSkeletonLang (NonEmpty.toList branch)) (Just candidate)))
  (identifierExpressionBranches headExpression)

declarationAcceptsName :: NonEmptyDatraString -> ScopedDependentDeclaration -> Bool
declarationAcceptsName candidate scoped = case declarationNameSource scoped of
  ExactNameSource exact -> candidate == exact
  StaticLangNameSource lang -> decisionProved (nonEmptyLangMember lang candidate)
  HeadExprNameSource headExpr -> identifierHeadAcceptsName candidate headExpr

declarationBranchesOf
  :: Maybe ProviderDepth
  -> ScopedDependentDeclaration
  -> [ScopedDependentDeclarationBranch]
declarationBranchesOf provider scoped =
  map (\branch -> ScopedDependentDeclarationBranch scoped branch provider) $
    case scopedDeclarationBinding scoped of
      SourceDeclarationBinding entry ->
        foldBlockEntry (\headExpr _ _ -> dependentDeclarationHeadBranches headExpr) entry
      EvaluatedDeclarationBinding headExpr _ _ ->
        dependentDeclarationHeadBranches headExpr
      BoundParameterBinding (Just headExpr) _ _ ->
        dependentDeclarationHeadBranches headExpr
      BoundParameterBinding Nothing binder _ ->
        case nonEmptyLangFiniteKeys (binderNameLanguage binder) of
          Just (first : rest) ->
            let headExpr = foldr (EitherType . literalIdentifierExpression . SimpleIdentifierString)
                  (literalIdentifierExpression (SimpleIdentifierString first))
                  rest
            in dependentDeclarationHeadBranches headExpr
          _ -> []
      BoundSyntaxBinding {} -> []
      ContextualDeclarationBinding {} -> []
      CapturePlaceholderBinding {} -> []

-- | Single constructor for opaque indexed 'DeclarationGroup's. The index is
-- lazily attached so cyclic knot-tying never forces the declaration list.
makeDeclarationGroup
  :: GroupAdmissionStatus
  -> [ScopedDependentDeclaration]
  -> DeclarationGroup
makeDeclarationGroup status declarations =
  DeclarationGroup status declarations (buildDeclarationGroupIndex declarations)

emptyDeclarationGroup :: DeclarationGroup
emptyDeclarationGroup = makeDeclarationGroup GroupUnchecked []

-- | Transform the declarations in a 'DeclarationGroup' while preserving its
-- 'GroupAdmissionStatus' without round-tripping through a boolean.
mapDeclarationGroup
  :: ([ScopedDependentDeclaration] -> [ScopedDependentDeclaration])
  -> DeclarationGroup
  -> DeclarationGroup
mapDeclarationGroup transform group =
  makeDeclarationGroup (declarationGroupAdmission group)
    (transform (declarationGroupMemberList group))

buildDeclarationGroupIndex :: [ScopedDependentDeclaration] -> DeclarationGroupIndex
buildDeclarationGroupIndex declarations = DeclarationGroupIndex
  { groupIndexNames = buildPriorityKeyIndex classifyDecl declarations
  , groupIndexBranches = buildMatcherIndex
      [ (scopedBranch, compileDeclarationBranchMatcher (scopedDependentDeclarationBranchValue scopedBranch))
      | decl <- declarations
      , scopedBranch <- declarationBranchesOf Nothing decl
      ]
  , groupIndexByOccurrence = Map.fromList
      [(scopedDeclarationOccurrence decl, decl) | decl <- declarations]
  , groupIndexHasProtected = any declarationIsProtected declarations
  , groupIndexHasForwardedSyntax = any declarationIsForwardedSyntax declarations
  }
  where
    classifyDecl decl = case declarationNameSource decl of
      ExactNameSource exact -> ([exact], Nothing, decl)
      StaticLangNameSource lang -> case nonEmptyLangFiniteKeys lang of
        Just keys -> (keys, Nothing, decl)
        Nothing -> ([], Just (nonEmptyLangToLang lang), decl)
      HeadExprNameSource headExpr ->
        let (exacts, pats) = foldr classifyBranch ([], []) (identifierExpressionBranches headExpr)
            mPattern = case pats of
              [] -> Nothing
              _ -> Just (langUnion pats)
        in (exacts, mPattern, decl)
    classifyBranch branch (exacts, pats) =
      let skel = declarationBranchSkeletonLang (NonEmpty.toList branch)
      in case langSingleLiteral skel of
          Just (Just lit) -> (lit : exacts, pats)
          _ -> (exacts, skel : pats)

declarationIsProtected :: ScopedDependentDeclaration -> Bool
declarationIsProtected scoped = case scopedDeclarationBinding scoped of
  SourceDeclarationBinding entry ->
    foldBlockEntry (\_ mods _ -> isShadowProtected (declProtection mods)) entry
  EvaluatedDeclarationBinding _ mods _ ->
    isShadowProtected (declProtection mods)
  _ -> False

declarationIsForwardedSyntax :: ScopedDependentDeclaration -> Bool
declarationIsForwardedSyntax scoped = case scopedDeclarationBinding scoped of
  BoundSyntaxBinding {} -> True
  _ -> False

declarationGroupIsAdmitted :: DeclarationGroup -> Bool
declarationGroupIsAdmitted group = case declarationGroupAdmission group of
  GroupAdmitted -> True
  GroupUnchecked -> False

declarationGroupMembers :: DeclarationGroup -> [ScopedDependentDeclaration]
declarationGroupMembers = declarationGroupMemberList

-- | O(log N) exact lookup merged with precomputed pattern skeletons in exact
-- declaration order via 'PriorityKeyIndex'.
declarationGroupNameCandidates
  :: NonEmptyDatraString
  -> DeclarationGroup
  -> [ScopedDependentDeclaration]
declarationGroupNameCandidates candidate group =
  queryPriorityKeyIndex
    (Just candidate)
    (\skel -> decisionNotRefuted (langMember skel (Just candidate)))
    (groupIndexNames (declarationGroupIndex group))

-- | O(log N) exact-literal lookup ignoring parameterized/wildcard declarations
-- (e.g. @$"%(NaturalLiteral)"@) so non-forcing static resolution never lets an
-- unrelated wildcard pattern shadow or ambiguate an exact identifier.
declarationGroupExactNameCandidates
  :: NonEmptyDatraString
  -> DeclarationGroup
  -> [ScopedDependentDeclaration]
declarationGroupExactNameCandidates candidate group =
  queryPriorityKeyIndex
    (Just candidate)
    (const False)
    (groupIndexNames (declarationGroupIndex group))

declarationGroupLookupOccurrence
  :: DeclarationOccurrence
  -> DeclarationGroup
  -> Maybe ScopedDependentDeclaration
declarationGroupLookupOccurrence occ group =
  Map.lookup occ (groupIndexByOccurrence (declarationGroupIndex group))

declarationGroupMatcherIndex
  :: DeclarationGroup
  -> MatcherIndex ScopedDependentDeclarationBranch DeclarativeCapture
declarationGroupMatcherIndex = groupIndexBranches . declarationGroupIndex

declarationGroupHasProtected :: DeclarationGroup -> Bool
declarationGroupHasProtected = groupIndexHasProtected . declarationGroupIndex

declarationGroupHasForwardedSyntax :: DeclarationGroup -> Bool
declarationGroupHasForwardedSyntax = groupIndexHasForwardedSyntax . declarationGroupIndex

layerDeclarationGroup :: DependentDeclarationLayer -> Maybe DeclarationGroup
layerDeclarationGroup layer = case layer of
  LocalDeclarationLayer group -> Just group
  OpenedProviderLayer _ group -> Just group
  ImportedLayer _ (DeclarationGroupLayer group) -> Just group
  ImportedLayer _ (ValueNamespaceLayer _) -> Nothing

layerContent :: DependentDeclarationLayer -> DependentDeclarationLayerContent
layerContent layer = case layer of
  LocalDeclarationLayer group -> DeclarationGroupLayer group
  OpenedProviderLayer _ group -> DeclarationGroupLayer group
  ImportedLayer _ content -> content

layerIsLocal :: DependentDeclarationLayer -> Bool
layerIsLocal (LocalDeclarationLayer _) = True
layerIsLocal _ = False

layerContentIsEmpty :: DependentDeclarationLayerContent -> Bool
layerContentIsEmpty (DeclarationGroupLayer group) = null (declarationGroupMembers group)
layerContentIsEmpty (ValueNamespaceLayer ns) = langIsEmpty (namedNamespaceKeyDomain ns)

dependentDeclarationLayerMembers :: DependentDeclarationLayer -> [ScopedDependentDeclaration]
dependentDeclarationLayerMembers = maybe [] declarationGroupMembers . layerDeclarationGroup
