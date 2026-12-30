-- | Evaluated identifier expressions, identifier federations, sealed
-- 'BinderName' capabilities, and opaque standalone dependent declaration values.
--
-- Single authority for non-empty identifier values and federations
-- ('NonEmptyDatraString' / 'NonEmptyStringLang'), 'NamedSlotBinding', and
-- 'EvaluatedDependentDeclarationValue' (unifying constant and bidirectional-@it@
-- heads/bodies, required and optional names, and typed/assigned declarations).
module Evaluation.Identifier
  ( -- * Opaque binder-name capabilities (no Eq — prevents raw equality checks)
    NamePrivacy (..)
  , BinderName
  , makeBinderName
  , binderNameLanguage
  , binderNamePrivacy
  , binderNameDiagnosticLabel
  , binderNameMatchesReference
  , binderNameAdmitsSupplied
  , binderNamesOverlap
  , binderNameTypeValue
  , requirePublicOptionalBinder
  , SlotNameRequirement (..)
  , NamedSlotBinding
  , makeNamedSlotBinding
  , requiredNamedSlotBinding
  , namedSlotBinder
  , namedSlotRequirement
  , namedSlotIsOptional
  , namedSlotIsPrivate
  , foldNamedSlotBinding
  , SlotBinding (..)
  , slotBindingNamed
  , requiredSlotBinding
  , slotBindingName
  , slotBindingIsOptional
  , slotBindingIsPrivate
  , evaluateIdentifierHead
  , classifyEvaluatedIdentifierHead
  , evaluateStaticIdentifierName
    -- * Identifier expressions & federations
  , makeIdentifierFederationValue
  , makeIdentifierExpressionFromString
  , identifierExpressionLang
  , identifierValueFromStringValue
  , identifierMember
  , identifierIsPrivate
  , identifierHasPrivateMember
  , requireNonPrivateOptionalName
  , identifierRepresentative
    -- * Opaque standalone dependent declaration values & views
  , constantHeadRule
  , dependentHeadRule
  , constantBodyRule
  , dependentBodyRule
  , DeclarationSlotView (..)
  , declarationSlotView
  , extractSlotFromValue
  , DeclarationWrapper (..)
  , classifyDeclarationWrapper
  , DeclarationOrdinalView (..)
  , declarationOrdinalView
  , declarationConcreteMemberPair
  , makeDependentDeclarationValue
  , makeAssignedDeclarationValue
  , namedSlotTypeValue
  , namedSlotAssignedValue
  , identifierTypeValue
  , evaluatedDeclarationValue
  , declarationFixedBinding
  , declarationFixedNames
  , declarationIsPrivate
  , declarationHeadMemberKind
  , declarationHeadNamesFor
  , declarationBodyFor
  , declarationHeadIdentifierValue
  , declarationTargetPayloadFor
  , declarationArgumentAlternatives
  , evaluatedIdentifierNameAndUnderlying
  , identifierNameLang
  , identifierUnderlyingValue
  , stripSourceIdentifierPayload
  , decideDeclarationHeadSubfederation
  , decideDeclarationSubfederation
  , decideDeclarationHeadDisjointness
  , stripOuterIdentifierValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression
      ( PrimitiveAtlasMapFederation
      )
  )
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (isJust, isNothing)
import DatraLanguage.AST
  ( Expression
  , SimpleIdentifierString (..)
  )
import DatraLanguage.ConcreteSyntax (privateIdentifierPrefixByte)
import DatraTypes.Strings.Internal.Lang
  ( nonEmptyLangHasBytePrefix
  , nonEmptyLangInhabitation
  , nonEmptyLangIsSubset
  , nonEmptyLangLiteral
  , nonEmptyLangMember
  , nonEmptyLangOverlapWitness
  , nonEmptyLangRepresentative
  , nonEmptyLangSingleLiteral
  , nonEmptyLangStartsWithByte
  , nonEmptyLangToLang
  , nonEmptyLangUnion
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromCharString
  , nonEmptyStringToText
  )
import DatraTypes.Strings.Value
  ( nonEmptyStringValue
  , requireNonEmptyStringLang
  , stringFederationValue
  , stringLanguageOf
  , validateNonEmptyDatraString
  )
import Evaluation.Construction (makeIdentifierExpression)
import Evaluation.Error
  ( InterpretingError
      ( LookupRequiresString
      , PrivateParameterCannotBeOptional
      )
  )
import Evaluation.Inhabitation
  ( FederationInhabitation (..)
  , productInhabitation
  , unionInhabitation
  )
import Evaluation.Namespace (singletonNamedNamespace, valueDeclarationFamily)
import Evaluation.Specification.Decision (Decision (..), decisionProved)
import Evaluation.Value

binderNameDiagnosticLabel :: BinderName -> String
binderNameDiagnosticLabel = identifierRepresentative . binderNameLanguage

binderNameMatchesReference :: BinderName -> SimpleIdentifierString -> Bool
binderNameMatchesReference binder (SimpleIdentifierString name) =
  decisionProved (nonEmptyLangMember (binderNameLanguage binder) name)

binderNameAdmitsSupplied :: BinderName -> NonEmptyStringLang -> Bool
binderNameAdmitsSupplied binder supplied =
  decisionProved (nonEmptyLangIsSubset supplied (binderNameLanguage binder))

binderNamesOverlap :: BinderName -> BinderName -> Decision String
binderNamesOverlap left right =
  fmap nonEmptyStringToText
    (nonEmptyLangOverlapWitness (binderNameLanguage left) (binderNameLanguage right))

binderNameTypeValue :: BinderName -> InterpretedValue -> InterpretedValue
binderNameTypeValue = namedSlotTypeValue . requiredNamedSlotBinding

requirePublicOptionalBinder :: BinderName -> Either InterpretingError ()
requirePublicOptionalBinder = requireNonPrivateOptionalName . binderNameLanguage

-- | Single smart constructor for 'NamedSlotBinding', enforcing
-- 'requirePublicOptionalBinder' once on optional names.
makeNamedSlotBinding
  :: BinderName
  -> SlotNameRequirement
  -> Either InterpretingError NamedSlotBinding
makeNamedSlotBinding binder requirement = case requirement of
  OptionalSlotName -> do
    requirePublicOptionalBinder binder
    Right (PublicNamedSlot binder OptionalSlotName)
  RequiredSlotName -> Right (requiredNamedSlotBinding binder)

-- | Total constructor for a required (non-optional) named slot binding.
requiredNamedSlotBinding :: BinderName -> NamedSlotBinding
requiredNamedSlotBinding binder = case binderNamePrivacy binder of
  PrivateName -> PrivateNamedSlot binder
  PublicName -> PublicNamedSlot binder RequiredSlotName

-- | Total constructor for a required (non-optional) slot binding.
requiredSlotBinding :: Maybe BinderName -> SlotBinding
requiredSlotBinding = maybe UnnamedSlot (NamedSlot . requiredNamedSlotBinding)

-- | Single semantic authority for evaluating an optional or required
-- identifier head expression (supporting static @$a?@ and dynamic @(opt)@
-- where @opt := $a?@ uniformly). Returns @Right Nothing@ only for @Never@.
evaluateIdentifierHead
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> Either InterpretingError (Maybe NamedSlotBinding)
evaluateIdentifierHead evaluate headExpr =
  evaluate headExpr >>= classifyEvaluatedIdentifierHead

classifyEvaluatedIdentifierHead
  :: InterpretedValue
  -> Either InterpretingError (Maybe NamedSlotBinding)
classifyEvaluatedIdentifierHead raw =
  case maybeUnderlying raw of
    Just present -> do
      evaluated <- identifierValueFromStringValue present
      traverse (`makeNamedSlotBinding` OptionalSlotName)
        (makeBinderName <$> identifierExpressionLang evaluated)
    Nothing -> do
      evaluated <- identifierValueFromStringValue raw
      pure (requiredNamedSlotBinding . makeBinderName <$> identifierExpressionLang evaluated)

-- | Evaluate an identifier head expression to its sealed 'BinderName',
-- returning @Right Nothing@ only for @Never@.
evaluateStaticIdentifierName
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> Either InterpretingError (Maybe BinderName)
evaluateStaticIdentifierName evaluate =
  fmap (fmap namedSlotBinder) . evaluateIdentifierHead evaluate

-- | Materialize a strictly nonempty identifier language into its tightest
-- evaluated identifier value (singleton 'IdentifierExpressionForm' or
-- 'IdentifierFederationForm').
makeIdentifierFederationValue :: NonEmptyStringLang -> InterpretedValue
makeIdentifierFederationValue nonEmptyLang =
  case nonEmptyLangSingleLiteral nonEmptyLang of
    Just literal -> makeIdentifierExpression literal
    Nothing ->
      makeOpaqueFederationValue
        (IdentifierFederationForm nonEmptyLang)
        (makeIdentifierExpression <$> nonEmptyLangInhabitation nonEmptyLang)
        (IdentifierFederationSemantics nonEmptyLang)

makeIdentifierExpressionFromString :: String -> Either InterpretingError InterpretedValue
makeIdentifierExpressionFromString =
  fmap makeIdentifierExpression . validateNonEmptyDatraString

-- | Extract the strictly nonempty identifier language of an evaluated
-- identifier expression or identifier federation (including unions like @$A | $B@).
identifierExpressionLang :: InterpretedValue -> Maybe NonEmptyStringLang
identifierExpressionLang value = case valueFederationForm value of
  IdentifierExpressionForm text -> Just (nonEmptyLangLiteral text)
  IdentifierFederationForm lang -> Just lang
  EitherForm alternatives ->
    (\l r -> nonEmptyLangUnion (l :| [r]))
      <$> identifierExpressionLang (evaluatedEitherLeft alternatives)
      <*> identifierExpressionLang (evaluatedEitherRight alternatives)
  _ -> Nothing

-- | Single authority for evaluating @$expr@: converts a string or string
-- federation into a strictly nonempty identifier expression or federation
-- (idempotent on already-evaluated identifier expressions/federations like @$A | $B@).
identifierValueFromStringValue :: InterpretedValue -> Either InterpretingError InterpretedValue
identifierValueFromStringValue value
  | NeverForm <- valueFederationForm value = Right neverValue
  | Just _ <- identifierExpressionLang value = Right value
  | Just lang <- stringLanguageOf value =
      maybe neverValue makeIdentifierFederationValue <$> requireNonEmptyStringLang lang
  | otherwise = Left (LookupRequiresString (interpretedValueKind value))

identifierMember :: String -> NonEmptyStringLang -> Bool
identifierMember name lang = case fromCharString name of
  Right (Just candidate) -> decisionProved (nonEmptyLangMember lang candidate)
  _ -> False

-- | Universal privacy: every member of the name family starts with @_@.
identifierIsPrivate :: NonEmptyStringLang -> Bool
identifierIsPrivate = nonEmptyLangStartsWithByte privateIdentifierPrefixByte

-- | Existential privacy: returns the shortest violating private member if any
-- member of the name family starts with @_@.
identifierHasPrivateMember :: NonEmptyStringLang -> Maybe NonEmptyDatraString
identifierHasPrivateMember = nonEmptyLangHasBytePrefix privateIdentifierPrefixByte

-- | Single semantic enforcement authority for optional-private rejection.
requireNonPrivateOptionalName :: NonEmptyStringLang -> Either InterpretingError ()
requireNonPrivateOptionalName lang =
  case identifierHasPrivateMember lang of
    Just witness -> Left (PrivateParameterCannotBeOptional (nonEmptyStringToText witness))
    Nothing -> Right ()

identifierRepresentative :: NonEmptyStringLang -> String
identifierRepresentative = nonEmptyStringToText . nonEmptyLangRepresentative

-- | Smart constructors for unified 'DeclarationRule's.
constantHeadRule :: NamedSlotBinding -> DeclarationHeadRule
constantHeadRule binding = DeclarationRule
  { ruleValue = Just binding
  , ruleDependence = Nothing
  , ruleInstantiate = const (Right (Just binding))
  }

dependentHeadRule
  :: EvaluatedExpressionBlock
  -> Maybe NamedSlotBinding
  -> (InterpretedValue -> Either InterpretingError (Maybe NamedSlotBinding))
  -> DeclarationHeadRule
dependentHeadRule block binding headAt = DeclarationRule
  { ruleValue = binding
  , ruleDependence = Just (makeEvaluatedExpressionBlockValue block)
  , ruleInstantiate = headAt
  }

constantBodyRule :: InterpretedValue -> DeclarationBodyRule
constantBodyRule bodyVal = DeclarationRule
  { ruleValue = bodyVal
  , ruleDependence = Nothing
  , ruleInstantiate = const (Right bodyVal)
  }

dependentBodyRule
  :: EvaluatedExpressionBlock
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> DeclarationBodyRule
dependentBodyRule block bodyVal bodyAt = DeclarationRule
  { ruleValue = bodyVal
  , ruleDependence = Just (makeEvaluatedExpressionBlockValue block)
  , ruleInstantiate = bodyAt
  }

nonEmptyLangNameValue :: NonEmptyStringLang -> InterpretedValue
nonEmptyLangNameValue names = case nonEmptyLangSingleLiteral names of
  Just literal -> nonEmptyStringValue literal
  Nothing -> stringFederationValue (nonEmptyLangToLang names)

headRuleNameValue :: DeclarationHeadRule -> InterpretedValue
headRuleNameValue rule = case (ruleDependence rule, ruleValue rule) of
  (Nothing, Just binding) ->
    nonEmptyLangNameValue (binderNameLanguage (namedSlotBinder binding))
  (Just _, Just binding) ->
    makeIdentifierFederationValue (binderNameLanguage (namedSlotBinder binding))
  (_, Nothing) -> neverValue

headRuleImageLang :: DeclarationHeadRule -> Maybe NonEmptyStringLang
headRuleImageLang = fmap (binderNameLanguage . namedSlotBinder) . ruleValue

headRuleImageSemantics :: DeclarationHeadRule -> ValueSemantics
headRuleImageSemantics rule = case headRuleImageLang rule of
  Nothing -> NeverSemantics
  Just lang -> interpretedSemantics (makeIdentifierFederationValue lang)

-- | Read-only slot view of a constant-head declaration value (required or
-- optional, unassigned or assigned), consumed by 'Evaluation.Overload',
-- 'ValueImage', and diagnostic mismatch reporting without exposing internals.
data DeclarationSlotView = DeclarationSlotView
  { declSlotBinding  :: !NamedSlotBinding
  , declSlotBody     :: !InterpretedValue
  , declSlotAssigned :: !(Maybe InterpretedValue)
  }

declarationSlotView :: InterpretedValue -> Maybe DeclarationSlotView
declarationSlotView value = case valueView value of
  ExactValue (DependentDeclarationValueForm decl) -> do
    binding <- declarationFixedBinding decl
    pure (DeclarationSlotView binding (declarationBodyValue decl) (declarationAssignedValue decl))
  SpecifiedValue (DirectSpecification spec) _ -> do
    targetSlot <- declarationSlotView (evaluatedSpecificationTarget spec)
    sourceSlot <- declarationSlotView (evaluatedSpecificationSourceValue spec)
    let sourceLang = binderNameLanguage (namedSlotBinder (declSlotBinding sourceSlot))
    if binderNameAdmitsSupplied (namedSlotBinder (declSlotBinding targetSlot)) sourceLang
      then Just DeclarationSlotView
        { declSlotBinding = declSlotBinding targetSlot
        , declSlotBody = declSlotBody targetSlot
        , declSlotAssigned =
            Just (maybe (declSlotBody sourceSlot) id (declSlotAssigned sourceSlot))
        }
      else Nothing
  _ -> Nothing

-- | Single authority extracting a validated 'SlotBinding', underlying
-- annotation type (inheriting scope protection), and optional default value
-- from an evaluated named or optional-named expression.
extractSlotFromValue
  :: InterpretedValue
  -> Maybe (SlotBinding, InterpretedValue, Maybe InterpretedValue)
extractSlotFromValue current = do
  slot <- declarationSlotView current
  pure
    ( NamedSlot (declSlotBinding slot)
    , inheritScopeProtection current (declSlotBody slot)
    , declSlotAssigned slot
    )
-- wrapper, carrying its effective payload (assigned value if assigned,
-- otherwise body).
data DeclarationWrapper
  = UnnamedValue !InterpretedValue
  | PrivateDeclarationValue !EvaluatedDependentDeclarationValue !InterpretedValue
  | PublicRequiredDeclarationValue !EvaluatedDependentDeclarationValue !InterpretedValue
  | PublicOptionalDeclarationValue !EvaluatedDependentDeclarationValue !InterpretedValue

classifyDeclarationWrapper :: InterpretedValue -> DeclarationWrapper
classifyDeclarationWrapper value = case evaluatedDeclarationValue value of
  Nothing -> UnnamedValue value
  Just decl ->
    let payload = declarationEffectivePayload decl
    in if declarationIsPrivate decl
        then PrivateDeclarationValue decl payload
        else case declarationHeadRequirement decl of
          OptionalSlotName -> PublicOptionalDeclarationValue decl payload
          RequiredSlotName -> PublicRequiredDeclarationValue decl payload

-- | Opaque ordinal-indexing view of a declaration's head, keeping
-- 'DeclarationRule' internals private from 'Evaluation.OrdinalIndexedFamily'.
data DeclarationOrdinalView
  = StaticOrdinalHead !NonEmptyStringLang
  | DynamicOrdinalHead !(InterpretedValue -> Maybe InterpretedValue)

declarationOrdinalView
  :: EvaluatedDependentDeclarationValue
  -> DeclarationOrdinalView
declarationOrdinalView decl =
  let headRule = evaluatedDeclHead decl
  in case (ruleDependence headRule, headRuleImageLang headRule) of
      (Nothing, Just lang) -> StaticOrdinalHead lang
      _ -> DynamicOrdinalHead $ \underlying -> do
        binding <- either (const Nothing) id (ruleInstantiate headRule underlying)
        pure (makeDependentDeclarationValue
          (constantHeadRule (requiredNamedSlotBinding (namedSlotBinder binding)))
          (constantBodyRule underlying))

-- | Project a concrete single-literal declaration member to @(headIdentifier, payload)@
-- for ordinal position lookup without exposing 'nonEmptyLangSingleLiteral'.
declarationConcreteMemberPair
  :: InterpretedValue
  -> Maybe (InterpretedValue, InterpretedValue)
declarationConcreteMemberPair value = do
  decl <- evaluatedDeclarationValue value
  lit <- declarationFixedNames decl >>= nonEmptyLangSingleLiteral
  pure (makeIdentifierExpression lit, declarationEffectivePayload decl)

evaluatedDeclarationValue
  :: InterpretedValue
  -> Maybe EvaluatedDependentDeclarationValue
evaluatedDeclarationValue value = case valueFederationForm value of
  DependentDeclarationValueForm decl -> Just decl
  _ -> Nothing

declarationFixedBinding
  :: EvaluatedDependentDeclarationValue
  -> Maybe NamedSlotBinding
declarationFixedBinding decl
  | isNothing (ruleDependence (evaluatedDeclHead decl)) =
      ruleValue (evaluatedDeclHead decl)
  | otherwise = Nothing

declarationFixedNames
  :: EvaluatedDependentDeclarationValue
  -> Maybe NonEmptyStringLang
declarationFixedNames =
  fmap (binderNameLanguage . namedSlotBinder) . declarationFixedBinding

declarationIsPrivate :: EvaluatedDependentDeclarationValue -> Bool
declarationIsPrivate decl =
  maybe False namedSlotIsPrivate (declarationFixedBinding decl)

-- | Whether a target declaration has a constant single-literal head (delegating
-- specification projections to its underlying member) vs. a multi-name or
-- @it@-dependent head (projecting @[selectedName, underlying]@).
declarationHeadMemberKind
  :: EvaluatedDependentDeclarationValue
  -> DeclarationMemberKind
declarationHeadMemberKind decl
  | isJust (declarationFixedNames decl >>= nonEmptyLangSingleLiteral) =
      FixedNameDeclarationMember
  | otherwise = SelectedNameDeclarationMember

-- | Instantiate a declaration's head rule at a concrete underlying value.
declarationHeadNamesFor
  :: EvaluatedDependentDeclarationValue
  -> InterpretedValue
  -> Either InterpretingError (Maybe NamedSlotBinding)
declarationHeadNamesFor = ruleInstantiate . evaluatedDeclHead

-- | Instantiate a declaration's body rule at a concrete identifier value.
declarationBodyFor
  :: EvaluatedDependentDeclarationValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
declarationBodyFor = ruleInstantiate . evaluatedDeclBody

-- | Single authority for the identifier value passed as @it@ when instantiating
-- a counterpart's @it@-dependent body rule.
declarationHeadIdentifierValue
  :: EvaluatedDependentDeclarationValue
  -> InterpretedValue
declarationHeadIdentifierValue decl = case headRuleImageLang (evaluatedDeclHead decl) of
  Just names -> makeIdentifierFederationValue names
  Nothing -> evaluatedDeclNameValue decl

-- | Single authority resolving a target declaration's expected payload for a
-- given source declaration (returning any assigned target value directly, or
-- instantiating an @it@-dependent target body at the source's head identifier).
declarationTargetPayloadFor
  :: EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> Either InterpretingError InterpretedValue
declarationTargetPayloadFor sourceDecl targetDecl =
  case declarationAssignedValue targetDecl of
    Just assignedVal -> Right assignedVal
    Nothing -> declarationBodyFor targetDecl (declarationHeadIdentifierValue sourceDecl)

-- | Expand an optional-name declaration slot into its required-named and
-- positional-type branches solely for building an argumentative map's
-- permutation union. Preserves any validated 'DeclarationAssignment'.
declarationArgumentAlternatives
  :: EvaluatedDependentDeclarationValue
  -> Maybe [InterpretedValue]
declarationArgumentAlternatives decl
  | declarationIsOptional decl =
      let headRule = evaluatedDeclHead decl
          toRequired = requiredNamedSlotBinding . namedSlotBinder
          reqHead = DeclarationRule
            { ruleValue = toRequired <$> ruleValue headRule
            , ruleDependence = ruleDependence headRule
            , ruleInstantiate = fmap (fmap toRequired) . ruleInstantiate headRule
            }
          requiredBranch = buildDeclarationValue reqHead (evaluatedDeclBody decl) (evaluatedDeclAssignment decl)
      in Just [requiredBranch, declarationBodyValue decl]
  | otherwise = Nothing

identifierTypeValue :: NonEmptyStringLang -> InterpretedValue -> InterpretedValue
identifierTypeValue = binderNameTypeValue . makeBinderName

namedSlotTypeValue :: NamedSlotBinding -> InterpretedValue -> InterpretedValue
namedSlotTypeValue binding =
  makeDependentDeclarationValue (constantHeadRule binding) . constantBodyRule

namedSlotAssignedValue
  :: NamedSlotBinding
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
namedSlotAssignedValue binding bodyVal =
  makeAssignedDeclarationValue (constantHeadRule binding) (constantBodyRule bodyVal)

identifierNameLang :: InterpretedValue -> Maybe NonEmptyStringLang
identifierNameLang value =
  evaluatedDeclarationValue value >>= declarationFixedNames

evaluatedIdentifierNameAndUnderlying
  :: InterpretedValue
  -> Maybe (NonEmptyStringLang, InterpretedValue)
evaluatedIdentifierNameAndUnderlying value = do
  slot <- declarationSlotView value
  pure (binderNameLanguage (namedSlotBinder (declSlotBinding slot)), declSlotBody slot)

identifierUnderlyingValue :: InterpretedValue -> Maybe InterpretedValue
identifierUnderlyingValue value =
  declarationEffectivePayload <$> evaluatedDeclarationValue value

-- | Strip outer declaration and specification wrappers to recover the
-- underlying payload value.
stripSourceIdentifierPayload :: InterpretedValue -> InterpretedValue
stripSourceIdentifierPayload source = case valueView source of
  SpecifiedValue spec _ ->
    stripSourceIdentifierPayload (valueSpecificationSourceValue spec)
  ExactValue (DependentDeclarationValueForm decl) ->
    declarationEffectivePayload decl
  ExactValue _ -> source

-- | Single authority deciding whether @source@'s head (optionality + name rule)
-- is a subfederation of @target@'s head.
--
-- * Constant target head: checks @headImage(source) ⊆ headImage(target)@ via
--   'nonEmptyLangIsSubset' (handling both constant-into-constant and
--   dependent-into-constant soundly).
-- * Both @it@-dependent: reflexivity via existing 'EvaluatedExpressionBlock'
--   equality ('valuesProveEqual'), otherwise instantiation on a total source
--   payload or 'DecisionUndecidable'.
-- * Constant source into @it@-dependent target: instantiates the target head
--   only when the source payload is a total value; otherwise 'DecisionUndecidable'
--   (never conflating Cartesian products with dependent graphs).
decideDeclarationHeadSubfederation
  :: EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> Decision ()
decideDeclarationHeadSubfederation source target =
  case (declarationHeadRequirement source, declarationHeadRequirement target) of
    (OptionalSlotName, RequiredSlotName) -> DecisionRefuted
    _ -> case (ruleDependence (evaluatedDeclHead source), ruleDependence (evaluatedDeclHead target)) of
      (_, Nothing) ->
        case (headRuleImageLang (evaluatedDeclHead source), headRuleImageLang (evaluatedDeclHead target)) of
          (Just srcNames, Just tgtNames) -> nonEmptyLangIsSubset srcNames tgtNames
          (Nothing, _) -> DecisionProved ()
          (Just _, Nothing) -> DecisionRefuted
      (Just srcDep, Just tgtDep)
        | valuesProveEqual srcDep tgtDep -> DecisionProved ()
        | otherwise -> decideInstantiatedAgainstTarget
      (Nothing, Just _) -> decideInstantiatedAgainstTarget
  where
    decideInstantiatedAgainstTarget
      | interpretedValueHasTotalMap (declarationEffectivePayload source)
      , Just srcNames <- headRuleImageLang (evaluatedDeclHead source) =
          case declarationHeadNamesFor target (declarationEffectivePayload source) of
            Right (Just tgtBinding) ->
              nonEmptyLangIsSubset srcNames (binderNameLanguage (namedSlotBinder tgtBinding))
            Right Nothing -> DecisionRefuted
            Left _ -> DecisionUndecidable
      | otherwise = DecisionUndecidable

-- | Single authority deciding full subfederation between two standalone
-- declaration values (combining head subfederation and body/assigned
-- subfederation without leaking 'DeclarationRule' internals).
decideDeclarationSubfederation
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> Decision ()
decideDeclarationSubfederation decideSub source target =
  case decideDeclarationHeadSubfederation source target of
    DecisionProved () -> bodyDecision
    DecisionRefuted -> DecisionRefuted
    DecisionUndecidable ->
      case bodyDecision of
        DecisionRefuted -> DecisionRefuted
        _ -> DecisionUndecidable
  where
    bodyDecision = case (declarationAssignedValue source, declarationAssignedValue target) of
      (Just srcVal, Just tgtVal) ->
        case decideSub srcVal tgtVal of
          DecisionProved () -> decideSub (declarationBodyValue source) (declarationBodyValue target)
          other -> other
      (Just _, Nothing) ->
        decideAgainstTargetBody (declarationBodyValue source)
      (Nothing, Just tgtVal) ->
        decideSub (declarationBodyValue source) tgtVal
      (Nothing, Nothing) -> case (ruleDependence (evaluatedDeclBody source), ruleDependence (evaluatedDeclBody target)) of
        (_, Nothing) -> decideSub (declarationBodyValue source) (declarationBodyValue target)
        (Just srcDep, Just tgtDep)
          | valuesProveEqual srcDep tgtDep -> DecisionProved ()
          | otherwise -> decideAgainstTargetBody (declarationBodyValue source)
        (Nothing, Just _) -> decideAgainstTargetBody (declarationBodyValue source)

    decideAgainstTargetBody srcBody = case ruleDependence (evaluatedDeclBody target) of
      Nothing -> decideSub srcBody (declarationBodyValue target)
      Just _ ->
        case headRuleImageLang (evaluatedDeclHead source) of
          Just srcNames
            | isJust (nonEmptyLangSingleLiteral srcNames) ->
                case declarationBodyFor target (declarationHeadIdentifierValue source) of
                  Right tgtBody -> decideSub srcBody tgtBody
                  Left _ -> DecisionRefuted
          _ -> DecisionUndecidable

-- | Single authority deciding whether two standalone declaration head rules
-- overlap. Optional declarations overlap on unnamed members whenever both are
-- optional; otherwise disjointness reduces to head-image overlap (sound
-- over-approximation: disjoint images prove disjointness).
decideDeclarationHeadDisjointness
  :: EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> Decision (Maybe NonEmptyDatraString)
decideDeclarationHeadDisjointness left right
  | declarationIsOptional left && declarationIsOptional right =
      DecisionProved Nothing
  | otherwise = case (headRuleImageLang (evaluatedDeclHead left), headRuleImageLang (evaluatedDeclHead right)) of
      (Just leftNames, Just rightNames) ->
        case nonEmptyLangOverlapWitness leftNames rightNames of
          DecisionRefuted -> DecisionRefuted
          DecisionProved witness
            | isNothing (ruleDependence (evaluatedDeclHead left))
            , isNothing (ruleDependence (evaluatedDeclHead right)) ->
                DecisionProved (Just witness)
            | Just lDep <- ruleDependence (evaluatedDeclHead left)
            , Just rDep <- ruleDependence (evaluatedDeclHead right)
            , valuesProveEqual lDep rDep ->
                DecisionProved Nothing
            | otherwise -> DecisionUndecidable
          DecisionUndecidable -> DecisionUndecidable
      _ -> DecisionRefuted

-- | Total smart constructor for unassigned standalone declarations
-- (@a : T@, @a? : T@, @a := v@, @a? := v@).
makeDependentDeclarationValue
  :: DeclarationHeadRule
  -> DeclarationBodyRule
  -> InterpretedValue
makeDependentDeclarationValue headRule bodyRule =
  buildDeclarationValue headRule bodyRule Nothing

-- | Smart constructor for typed/assigned standalone declarations
-- (@a : T := v@ and @a? : T := v@) after @assignedVal@ has been validated
-- against @bodyRule@ (producing @specifiedVal@ for dot projection).
makeAssignedDeclarationValue
  :: DeclarationHeadRule
  -> DeclarationBodyRule
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
makeAssignedDeclarationValue headRule bodyRule assignedVal specifiedVal =
  buildDeclarationValue headRule bodyRule (Just (DeclarationAssignment assignedVal specifiedVal))

-- | Single private value-assembly authority shared by both assigned and
-- unassigned standalone declaration constructors.
buildDeclarationValue
  :: DeclarationHeadRule
  -> DeclarationBodyRule
  -> Maybe DeclarationAssignment
  -> InterpretedValue
buildDeclarationValue headRule bodyRule mAssignment =
  maybe value (`withDependentDeclarationFamily` value) family
  where
    nameVal = headRuleNameValue headRule
    evaluated = EvaluatedDependentDeclarationValue headRule bodyRule mAssignment nameVal
    bodyVal = declarationBodyValue evaluated
    payloadVal = declarationEffectivePayload evaluated
    req = declarationHeadRequirement evaluated
    semantics = DependentDeclarationSemantics
      req
      (headRuleImageSemantics headRule)
      (interpretedSemantics <$> ruleDependence headRule)
      (interpretedSemantics bodyVal)
      (interpretedSemantics <$> ruleDependence bodyRule)
      (interpretedSemantics . assignedRawValue <$> mAssignment)
    finalValues = ordinalSequenceFromList [nameVal, payloadVal]
    valueMap =
      InterpretedMap
        flatAtlasPages
        finalValues
        (Right . ordinalSequenceValueAt finalValues)
        [ interpretedSemantics nameVal
        , interpretedSemantics payloadVal
        ]
    familyMember = maybe bodyVal assignedSpecifiedValue mAssignment
    family = declarationValueFamily headRule familyMember
    isTotalUnassigned =
      case mAssignment of
        Just _ -> False
        Nothing ->
          isNothing (ruleDependence headRule)
            && isNothing (ruleDependence bodyRule)
            && not (declarationIsOptional evaluated)
            && interpretedValueHasTotalMap nameVal
            && interpretedValueHasTotalMap bodyVal
    value
      | isTotalUnassigned =
          makeTotalMapValue
            (DependentDeclarationValueForm evaluated)
            NoInsertion
            valueMap
            DefinedInterpretedMapLength
            NoOrderedView
            semantics
      | otherwise =
          let inhabitation = case mAssignment of
                Just _ -> UniqueInhabitant value
                Nothing -> unassignedInhabitation
          in makeFederationMapValue
              (DependentDeclarationValueForm evaluated)
              NoInsertion
              valueMap
              (PrimitiveAtlasMapFederation (DependentDeclarationAtlasMapFederation evaluated))
              inhabitation
              DefinedInterpretedMapLength
              NoOrderedView
              semantics
    unassignedInhabitation =
      let namedInhabitation = case (ruleDependence headRule, headRuleImageLang headRule) of
            (Nothing, Just names) ->
              productInhabitation
                (\lit u -> identifierTypeValue (nonEmptyLangLiteral lit) u)
                (nonEmptyLangInhabitation names)
                (interpretedValueInhabitation bodyVal)
            (Nothing, Nothing) -> Uninhabited
            (Just _, _) ->
              let wrapMember u = case ruleInstantiate headRule u of
                    Right (Just binding) ->
                      Just (identifierTypeValue (binderNameLanguage (namedSlotBinder binding)) u)
                    _ -> Nothing
              in case interpretedValueInhabitation bodyVal of
                Uninhabited -> Uninhabited
                UniqueInhabitant u ->
                  maybe UnknownInhabitation interpretedValueInhabitation (wrapMember u)
                MultipleInhabitants u1 u2 -> case (wrapMember u1, wrapMember u2) of
                  (Just v1, Just v2) -> MultipleInhabitants v1 v2
                  (Just v1, Nothing) -> Inhabited v1
                  (Nothing, Just v2) -> Inhabited v2
                  _ -> UnknownInhabitation
                Inhabited u -> maybe UnknownInhabitation Inhabited (wrapMember u)
                UnknownInhabitation -> UnknownInhabitation
      in if declarationIsOptional evaluated
          then unionInhabitation decideValueEquality namedInhabitation (interpretedValueInhabitation bodyVal)
          else namedInhabitation

declarationValueFamily
  :: DeclarationHeadRule
  -> InterpretedValue
  -> Maybe DependentDeclarationFamily
declarationValueFamily headRule memberVal = do
  lang <- headRuleImageLang headRule
  pure (valueDeclarationFamily
    (singletonNamedNamespace (nonEmptyLangToLang lang)
      (\k -> Right (NamedMember (nonEmptyStringToText k) memberVal))))

-- | Remove one declaration wrapper around the complete value. This does not
-- erase declarations nested inside an argumentative map.
stripOuterIdentifierValue :: InterpretedValue -> Maybe InterpretedValue
stripOuterIdentifierValue value = case valueView value of
  SpecifiedValue (DirectSpecification specification) _
    | isDeclaration (evaluatedSpecificationTarget specification) ->
        Just (evaluatedSpecificationSourceValue specification)
  ExactValue (DependentDeclarationValueForm decl) ->
    Just (declarationEffectivePayload decl)
  _ -> Nothing
  where
    isDeclaration candidate = case exactValueForm candidate of
      Just (DependentDeclarationValueForm _) -> True
      _ -> False
