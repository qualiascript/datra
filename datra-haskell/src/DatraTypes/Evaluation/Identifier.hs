-- | Evaluated identifier expressions, identifier federations, sealed
-- 'BinderName' capabilities, and opaque standalone dependent declaration values.
--
-- Single authority for non-empty identifier values and federations
-- ('NonEmptyDatraString' / 'NonEmptyStringLang'), 'NamedSlotBinding', and
-- 'EvaluatedDependentDeclarationValue' (unifying static and bidirectional-@it@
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
  , DeclarationSlotView (..)
  , declarationSlotView
  , DeclarationWrapper (..)
  , classifyDeclarationWrapper
  , makeDependentDeclarationValue
  , makeAssignedDeclarationValue
  , namedSlotTypeValue
  , namedSlotAssignedValue
  , identifierTypeValue
  , evaluatedDeclarationValue
  , declarationFixedBinding
  , declarationFixedNames
  , declarationSingleLiteral
  , declarationIsPrivate
  , declarationHeadNamesFor
  , declarationBodyFor
  , declarationValueAtUnderlying
  , declarationRequiredView
  , evaluatedIdentifierNameAndUnderlying
  , identifierNameLang
  , identifierUnderlyingValue
  , stripSourceIdentifierPayload
  , decideDeclarationHeadSubfederation
  , decideDeclarationHeadDisjointness
  , stripOuterIdentifierValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression
      ( PrimitiveAtlasMapFederation
      )
  )
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (isNothing)
import DatraLanguage.AST
  ( Expression
  , SimpleIdentifierString (..)
  )
import DatraLanguage.ConcreteSyntax (privateIdentifierPrefixByte)
import DatraTypes.Strings.Internal.Lang
  ( langIsEmpty
  , nonEmptyLangHasBytePrefix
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
  , nonEmptyStringLang
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromCharString
  , nonEmptyStringToText
  )
import DatraTypes.Strings.Value
  ( emptyIdentifierError
  , nonEmptyStringValue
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
  case optionalUnderlying raw of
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
      if langIsEmpty lang
        then Right neverValue
        else maybe (Left emptyIdentifierError) (Right . makeIdentifierFederationValue)
          (nonEmptyStringLang lang)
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

nonEmptyLangNameValue :: NonEmptyStringLang -> InterpretedValue
nonEmptyLangNameValue names = case nonEmptyLangSingleLiteral names of
  Just literal -> nonEmptyStringValue literal
  Nothing -> stringFederationValue (nonEmptyLangToLang names)

headRuleNameValue :: DeclarationHeadRule -> InterpretedValue
headRuleNameValue rule = case rule of
  StaticDeclarationHead binding ->
    nonEmptyLangNameValue (binderNameLanguage (namedSlotBinder binding))
  DynamicDeclarationHead _ rawHead _ ->
    maybe rawHead id (optionalUnderlying rawHead)

-- | Read-only slot view of a fixed-name declaration value (required or optional,
-- unassigned or assigned), consumed by 'Evaluation.Overload', 'ValueImage', and
-- diagnostic mismatch reporting without exposing raw constructors or 'Either'.
data DeclarationSlotView = DeclarationSlotView
  { declSlotBinding  :: !NamedSlotBinding
  , declSlotBody     :: !InterpretedValue
  , declSlotAssigned :: !(Maybe InterpretedValue)
  }

declarationSlotView :: InterpretedValue -> Maybe DeclarationSlotView
declarationSlotView value = case valueView value of
  ExactValue (DependentDeclarationValueForm decl) -> do
    binding <- declarationFixedBinding decl
    pure (DeclarationSlotView binding (declarationBodyValue decl) (evaluatedDeclAssigned decl))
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

-- | Total 4-way classification of an evaluated value's outer declaration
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

evaluatedDeclarationValue
  :: InterpretedValue
  -> Maybe EvaluatedDependentDeclarationValue
evaluatedDeclarationValue value = case valueFederationForm value of
  DependentDeclarationValueForm decl -> Just decl
  _ -> Nothing

declarationFixedBinding
  :: EvaluatedDependentDeclarationValue
  -> Maybe NamedSlotBinding
declarationFixedBinding decl = case evaluatedDeclHead decl of
  StaticDeclarationHead binding -> Just binding
  DynamicDeclarationHead {} -> Nothing

declarationFixedNames
  :: EvaluatedDependentDeclarationValue
  -> Maybe NonEmptyStringLang
declarationFixedNames =
  fmap (binderNameLanguage . namedSlotBinder) . declarationFixedBinding

declarationSingleLiteral
  :: EvaluatedDependentDeclarationValue
  -> Maybe NonEmptyDatraString
declarationSingleLiteral decl =
  declarationFixedNames decl >>= nonEmptyLangSingleLiteral

declarationIsPrivate :: EvaluatedDependentDeclarationValue -> Bool
declarationIsPrivate decl = case evaluatedDeclHead decl of
  StaticDeclarationHead binding -> namedSlotIsPrivate binding
  DynamicDeclarationHead {} -> False

-- | Instantiate a declaration's head rule at a concrete underlying value.
declarationHeadNamesFor
  :: EvaluatedDependentDeclarationValue
  -> InterpretedValue
  -> Either InterpretingError (Maybe NamedSlotBinding)
declarationHeadNamesFor decl supplied = case evaluatedDeclHead decl of
  StaticDeclarationHead binding -> Right (Just binding)
  DynamicDeclarationHead _ _ headAt -> headAt supplied

-- | Instantiate a declaration's body rule at a concrete identifier value.
declarationBodyFor
  :: EvaluatedDependentDeclarationValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
declarationBodyFor decl suppliedHead = case evaluatedDeclBody decl of
  StaticDeclarationBody bodyVal -> Right bodyVal
  DynamicDeclarationBody _ _ bodyAt -> bodyAt suppliedHead

-- | Instantiate a declaration family at a concrete underlying value,
-- producing its concrete required-named member.
declarationValueAtUnderlying
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe InterpretedValue
declarationValueAtUnderlying family underlying = do
  decl <- evaluatedDeclarationValue family
  case evaluatedDeclHead decl of
    StaticDeclarationHead binding ->
      pure (makeDependentDeclarationValue
        (StaticDeclarationHead (requiredNamedSlotBinding (namedSlotBinder binding)))
        (StaticDeclarationBody underlying))
    DynamicDeclarationHead closedId _ headAt -> do
      binding <- either (const Nothing) id (headAt underlying)
      let nameVal = makeIdentifierFederationValue (binderNameLanguage (namedSlotBinder binding))
      pure (makeDependentDeclarationValue
        (DynamicDeclarationHead closedId nameVal headAt)
        (StaticDeclarationBody underlying))

-- | Convert an optional-name declaration (@a? : T@ or @a? : T := v@) into its
-- required-name counterpart (@a : T@ or @a : T := v@) while preserving any
-- assigned value and head/body rules.
declarationRequiredView
  :: EvaluatedDependentDeclarationValue
  -> InterpretedValue
declarationRequiredView decl =
  let reqHead = case evaluatedDeclHead decl of
        StaticDeclarationHead binding ->
          StaticDeclarationHead (requiredNamedSlotBinding (namedSlotBinder binding))
        DynamicDeclarationHead closedId rawHead headAt ->
          let presentHead = maybe rawHead id (optionalUnderlying rawHead)
          in DynamicDeclarationHead closedId presentHead
               (fmap (fmap (requiredNamedSlotBinding . namedSlotBinder)) . headAt)
  in case evaluatedDeclAssigned decl of
      Nothing -> makeDependentDeclarationValue reqHead (evaluatedDeclBody decl)
      Just assignedVal ->
        let bodyVal = declarationBodyValue decl
        in makeAssignedDeclarationValue reqHead (evaluatedDeclBody decl) assignedVal bodyVal

identifierTypeValue :: NonEmptyStringLang -> InterpretedValue -> InterpretedValue
identifierTypeValue = binderNameTypeValue . makeBinderName

namedSlotTypeValue :: NamedSlotBinding -> InterpretedValue -> InterpretedValue
namedSlotTypeValue binding =
  makeDependentDeclarationValue (StaticDeclarationHead binding) . StaticDeclarationBody

namedSlotAssignedValue
  :: NamedSlotBinding
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
namedSlotAssignedValue binding bodyVal =
  makeAssignedDeclarationValue (StaticDeclarationHead binding) (StaticDeclarationBody bodyVal)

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

observedHeadLang :: EvaluatedDependentDeclarationValue -> Maybe NonEmptyStringLang
observedHeadLang decl = case evaluatedDeclHead decl of
  StaticDeclarationHead binding -> Just (binderNameLanguage (namedSlotBinder binding))
  DynamicDeclarationHead {}
    | interpretedValueHasTotalMap (declarationEffectivePayload decl) ->
        either (const Nothing) identifierExpressionLang
          (identifierValueFromStringValue (evaluatedDeclNameValue decl))
    | otherwise -> Nothing

-- | Single authority deciding whether @source@'s head (name rule + optionality)
-- is a subfederation of @target@'s head.
decideDeclarationHeadSubfederation
  :: EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> Decision ()
decideDeclarationHeadSubfederation source target =
  case (declarationHeadRequirement source, declarationHeadRequirement target) of
    -- Optional name admits unnamed values; required name does not.
    (OptionalSlotName, RequiredSlotName) -> DecisionRefuted
    _ -> decideNames
  where
    decideNames
      | headIdentitiesCompatible
          (declarationHeadIdentity (evaluatedDeclHead source))
          (declarationHeadIdentity (evaluatedDeclHead target)) = DecisionProved ()
      | Just sourceNames <- declarationFixedNames source
      , Just targetNames <- declarationFixedNames target =
          nonEmptyLangIsSubset sourceNames targetNames
      | Just sourceNames <- observedHeadLang source
      , Right (Just targetBinding) <- declarationHeadNamesFor target (declarationEffectivePayload source) =
          nonEmptyLangIsSubset sourceNames (binderNameLanguage (namedSlotBinder targetBinding))
      | otherwise = DecisionUndecidable

-- | Single authority deciding whether two standalone declaration head rules
-- overlap. Optional declarations overlap on unnamed members whenever both are
-- optional; otherwise disjointness reduces to head-name overlap.
decideDeclarationHeadDisjointness
  :: EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> Decision (Maybe NonEmptyDatraString)
decideDeclarationHeadDisjointness left right
  | declarationHeadRequirement left == OptionalSlotName
  , declarationHeadRequirement right == OptionalSlotName = DecisionProved Nothing
  | Just leftNames <- declarationFixedNames left
  , Just rightNames <- declarationFixedNames right =
      Just <$> nonEmptyLangOverlapWitness leftNames rightNames
  | headIdentitiesCompatible
      (declarationHeadIdentity (evaluatedDeclHead left))
      (declarationHeadIdentity (evaluatedDeclHead right)) = DecisionProved Nothing
  | Just leftNames <- observedHeadLang left
  , Just rightNames <- observedHeadLang right =
      Just <$> nonEmptyLangOverlapWitness leftNames rightNames
  | otherwise = DecisionUndecidable

-- | Total smart constructor for unassigned standalone declarations
-- (@a : T@, @a? : T@, @a := v@, @a? := v@).
makeDependentDeclarationValue
  :: DeclarationHeadRule
  -> DeclarationBodyRule
  -> InterpretedValue
makeDependentDeclarationValue headRule bodyRule =
  maybe base (`withDependentDeclarationFamily` base) family
  where
    nameVal = headRuleNameValue headRule
    evaluated = EvaluatedDependentDeclarationValue headRule bodyRule Nothing nameVal
    bodyVal = declarationBodyValue evaluated
    req = declarationHeadRequirement evaluated
    isRequired = req == RequiredSlotName
    isTotal = isRequired
      && interpretedValueHasTotalMap nameVal
      && interpretedValueHasTotalMap bodyVal
    semantics = DependentDeclarationSemantics
      req
      (declarationHeadIdentity headRule)
      (declarationBodyIdentity bodyRule)
      Nothing
    base
      | isTotal =
          makeTotalMapValue
            (DependentDeclarationValueForm evaluated)
            NoInsertion
            valueMap
            DefinedInterpretedMapLength
            NoOrderedView
            semantics
      | otherwise =
          makeFederationMapValue
            (DependentDeclarationValueForm evaluated)
            NoInsertion
            valueMap
            (PrimitiveAtlasMapFederation (DependentDeclarationAtlasMapFederation evaluated))
            nonTotalInhabitation
            DefinedInterpretedMapLength
            NoOrderedView
            semantics
    namedInhabitation = case headRule of
      StaticDeclarationHead binding ->
        productInhabitation
          (\lit u -> identifierTypeValue (nonEmptyLangLiteral lit) u)
          (nonEmptyLangInhabitation (binderNameLanguage (namedSlotBinder binding)))
          (interpretedValueInhabitation bodyVal)
      DynamicDeclarationHead _ _ headAt ->
        let wrapMember u = case headAt u of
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
    nonTotalInhabitation = case req of
      RequiredSlotName -> namedInhabitation
      OptionalSlotName -> unionInhabitation namedInhabitation (interpretedValueInhabitation bodyVal)
    family = declarationValueFamily headRule nameVal (Right bodyVal)
    finalValues = ordinalSequenceFromList [nameVal, bodyVal]
    valueMap =
      InterpretedMap
        flatAtlasPages
        finalValues
        (Right . ordinalSequenceValueAt finalValues)
        [ interpretedSemantics nameVal
        , interpretedSemantics bodyVal
        ]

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
  maybe result (`withDependentDeclarationFamily` result) family
  where
    nameVal = headRuleNameValue headRule
    evaluated = EvaluatedDependentDeclarationValue headRule bodyRule (Just assignedVal) nameVal
    req = declarationHeadRequirement evaluated
    semantics = DependentDeclarationSemantics
      req
      (declarationHeadIdentity headRule)
      (declarationBodyIdentity bodyRule)
      (Just (interpretedSemantics assignedVal))
    finalValues = ordinalSequenceFromList [nameVal, assignedVal]
    valueMap =
      InterpretedMap
        flatAtlasPages
        finalValues
        (Right . ordinalSequenceValueAt finalValues)
        [ interpretedSemantics nameVal
        , interpretedSemantics assignedVal
        ]
    result = makeFederationMapValue
      (DependentDeclarationValueForm evaluated)
      NoInsertion
      valueMap
      (PrimitiveAtlasMapFederation (DependentDeclarationAtlasMapFederation evaluated))
      (UniqueInhabitant result)
      DefinedInterpretedMapLength
      NoOrderedView
      semantics
    family = declarationValueFamily headRule nameVal (Right specifiedVal)

declarationValueFamily
  :: DeclarationHeadRule
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
  -> Maybe DependentDeclarationFamily
declarationValueFamily headRule nameVal memberVal = case headRule of
  StaticDeclarationHead binding ->
    let lang = nonEmptyLangToLang (binderNameLanguage (namedSlotBinder binding))
    in Just (valueDeclarationFamily (singletonNamedNamespace lang (\k -> NamedMember k <$> memberVal)))
  DynamicDeclarationHead _ rawHead _ ->
    let langM =
          (nonEmptyLangToLang <$> identifierExpressionLang nameVal)
            <|> stringLanguageOf nameVal
            <|> (nonEmptyLangToLang <$> (optionalUnderlying rawHead >>= identifierExpressionLang))
    in (\lang -> valueDeclarationFamily (singletonNamedNamespace lang (\k -> NamedMember k <$> memberVal)))
         <$> langM
  where
    (<|>) :: Maybe a -> Maybe a -> Maybe a
    Just x <|> _ = Just x
    Nothing <|> y = y

-- | Remove one declaration wrapper around the complete value. This does not
-- erase declarations nested inside an argumentative map.
stripOuterIdentifierValue :: InterpretedValue -> Maybe InterpretedValue
stripOuterIdentifierValue value = case valueView value of
  SpecifiedValue (DirectSpecification specification) _
    | isDeclaration (evaluatedSpecificationTarget specification) ->
        Just (evaluatedSpecificationSourceValue specification)
  ExactValue (DependentDeclarationValueForm decl)
    | isNothing (evaluatedDeclAssigned decl) ->
        Just (declarationBodyValue decl)
    | otherwise ->
        evaluatedDeclAssigned decl
  _ -> Nothing
  where
    isDeclaration candidate = case exactValueForm candidate of
      Just (DependentDeclarationValueForm _) -> True
      _ -> False
