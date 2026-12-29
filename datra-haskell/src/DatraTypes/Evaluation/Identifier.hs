-- | Evaluated identifier expressions, identifier federations, sealed
-- 'BinderName' capabilities, and dependent/constant identifier types.
--
-- Single authority for non-empty identifier values and federations
-- ('NonEmptyDatraString' / 'NonEmptyStringLang'), centralizing the AST
-- simple-name hot path ('evaluateStaticIdentifierName'), identifier
-- unwrapping, universal/existential privacy, and name-rule comparisons.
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
  , SlotBinding (..)
  , requiredSlotBinding
  , slotBindingName
  , slotBindingIsOptional
  , slotBindingIsPrivate
    -- * Opaque evaluated identifier heads (single optionality & privacy authority)
  , EvaluatedIdentifierHead
  , evaluateIdentifierHead
  , classifyEvaluatedIdentifierHead
  , identifierHeadBinder
  , identifierHeadRequirement
  , identifierHeadIsOptional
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
    -- * Dependent argument types & centralized unwrapping/comparison
  , IdentifierWrapper (..)
  , classifyIdentifierWrapper
  , identifierTypeValue
  , dependentArgumentTemplateTypeValue
  , identifierNameLangFor
  , identifierFixedNames
  , identifierValueAtUnderlying
  , evaluatedIdentifierType
  , evaluatedIdentifierNameAndUnderlying
  , evaluatedIdentifierSingleLiteral
  , evaluatedIdentifierIsPrivate
  , identifierNameLang
  , identifierUnderlyingValue
  , stripSourceIdentifierPayload
  , decideIdentifierNameSubfederation
  , decideIdentifierNameDisjointness
  , stripOuterIdentifierValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression
      ( PrimitiveAtlasMapFederation
      )
  )
import Data.List.NonEmpty (NonEmpty (..))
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
binderNameTypeValue = identifierTypeValue . binderNameLanguage

requirePublicOptionalBinder :: BinderName -> Either InterpretingError ()
requirePublicOptionalBinder = requireNonPrivateOptionalName . binderNameLanguage

-- | Total constructor for a required (non-optional) slot binding.
requiredSlotBinding :: Maybe BinderName -> SlotBinding
requiredSlotBinding Nothing = UnnamedSlot
requiredSlotBinding (Just binder) = case binderNamePrivacy binder of
  PrivateName -> PrivateSlot binder
  PublicName -> PublicSlot binder RequiredSlotName

-- | Opaque semantic result of evaluating any declaration head or generic
-- binder name expression. Enforces 'requirePublicOptionalBinder' once on
-- optional heads so downstream consumers never sniff AST 'OptionalType'.
data EvaluatedIdentifierHead
  = EmptyIdentifierHead
  | RequiredIdentifierHead !BinderName
  | OptionalIdentifierHead !BinderName
  deriving (Show)

identifierHeadBinder :: EvaluatedIdentifierHead -> Maybe BinderName
identifierHeadBinder EmptyIdentifierHead = Nothing
identifierHeadBinder (RequiredIdentifierHead binder) = Just binder
identifierHeadBinder (OptionalIdentifierHead binder) = Just binder

identifierHeadRequirement :: EvaluatedIdentifierHead -> SlotNameRequirement
identifierHeadRequirement OptionalIdentifierHead {} = OptionalSlotName
identifierHeadRequirement _ = RequiredSlotName

identifierHeadIsOptional :: EvaluatedIdentifierHead -> Bool
identifierHeadIsOptional OptionalIdentifierHead {} = True
identifierHeadIsOptional _ = False

-- | Single semantic authority for evaluating an optional or required
-- identifier head expression (supporting static @$a?@ and dynamic @(opt)@
-- where @opt := $a?@ uniformly).
evaluateIdentifierHead
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> Either InterpretingError EvaluatedIdentifierHead
evaluateIdentifierHead evaluate headExpr =
  evaluate headExpr >>= classifyEvaluatedIdentifierHead

classifyEvaluatedIdentifierHead
  :: InterpretedValue
  -> Either InterpretingError EvaluatedIdentifierHead
classifyEvaluatedIdentifierHead raw =
  case optionalUnderlying raw of
    Just present -> do
      evaluated <- identifierValueFromStringValue present
      case identifierExpressionLang evaluated of
        Nothing -> Right EmptyIdentifierHead
        Just lang -> do
          let binder = makeBinderName lang
          requirePublicOptionalBinder binder
          Right (OptionalIdentifierHead binder)
    Nothing -> do
      evaluated <- identifierValueFromStringValue raw
      pure $ maybe EmptyIdentifierHead (RequiredIdentifierHead . makeBinderName)
        (identifierExpressionLang evaluated)

-- | Evaluate an identifier head expression to its sealed 'BinderName',
-- returning @Right Nothing@ only for @Never@.
evaluateStaticIdentifierName
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> Either InterpretingError (Maybe BinderName)
evaluateStaticIdentifierName evaluate =
  fmap identifierHeadBinder . evaluateIdentifierHead evaluate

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

-- | Construct a fixed-name dependent argument type value from any
-- 'NonEmptyStringLang' (taking the O(1) 'NonEmptyLangSingle' path for
-- singleton names).
identifierTypeValue :: NonEmptyStringLang -> InterpretedValue -> InterpretedValue
identifierTypeValue names =
  makeDependentArgumentTypeValue (FixedIdentifierNames names) (nonEmptyLangNameValue names)

dependentArgumentTemplateTypeValue
  :: Maybe Expression
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
dependentArgumentTemplateTypeValue identity names nameFamily =
  makeDependentArgumentTypeValue (SourceIdentifierNames identity nameFamily) names

-- | Evaluate a dependent argument type's name family at a supplied underlying
-- value, normalizing the result to 'NonEmptyStringLang'.
identifierNameLangFor
  :: EvaluatedDependentArgumentType
  -> InterpretedValue
  -> Either InterpretingError (Maybe NonEmptyStringLang)
identifierNameLangFor identifier supplied = case evaluatedIdentifierNameRule identifier of
  FixedIdentifierNames names -> Right (Just names)
  SourceIdentifierNames _ nameFor -> do
    raw <- nameFor supplied
    evaluated <- identifierValueFromStringValue raw
    pure (identifierExpressionLang evaluated)

identifierFixedNames :: EvaluatedDependentArgumentType -> Maybe NonEmptyStringLang
identifierFixedNames identifier = case evaluatedIdentifierNameRule identifier of
  FixedIdentifierNames names -> Just names
  SourceIdentifierNames {} -> Nothing

identifierValueAtUnderlying
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe InterpretedValue
identifierValueAtUnderlying family underlying = do
  identifier <- evaluatedIdentifierType family
  case evaluatedIdentifierNameRule identifier of
    FixedIdentifierNames names ->
      pure (identifierTypeValue names underlying)
    SourceIdentifierNames identity nameFor -> do
      names <- either (const Nothing) id (identifierNameLangFor identifier underlying)
      pure (makeDependentArgumentTypeValue
        (SourceIdentifierNames identity nameFor)
        (nonEmptyLangNameValue names)
        underlying)

-- | Total 3-way classification of an evaluated value's outer dependent-argument
-- wrapper. Exhaustive matching makes missing (Unnamed, Public) refutations or
-- inconsistent private-unwrapping rules unrepresentable.
data IdentifierWrapper
  = UnnamedValue !InterpretedValue
  | PrivateNamedValue !EvaluatedDependentArgumentType !InterpretedValue
  | PublicNamedValue !EvaluatedDependentArgumentType !InterpretedValue

classifyIdentifierWrapper :: InterpretedValue -> IdentifierWrapper
classifyIdentifierWrapper value = case evaluatedIdentifierType value of
  Nothing -> UnnamedValue value
  Just identifier
    | evaluatedIdentifierIsPrivate identifier ->
        PrivateNamedValue identifier (evaluatedIdentifierUnderlying identifier)
    | otherwise ->
        PublicNamedValue identifier (evaluatedIdentifierUnderlying identifier)

evaluatedIdentifierType
  :: InterpretedValue
  -> Maybe EvaluatedDependentArgumentType
evaluatedIdentifierType value = case valueFederationForm value of
  DependentArgumentTypeForm identifier -> Just identifier
  _ -> Nothing

evaluatedIdentifierSingleLiteral
  :: EvaluatedDependentArgumentType
  -> Maybe NonEmptyDatraString
evaluatedIdentifierSingleLiteral identifier =
  identifierFixedNames identifier >>= nonEmptyLangSingleLiteral

evaluatedIdentifierIsPrivate :: EvaluatedDependentArgumentType -> Bool
evaluatedIdentifierIsPrivate identifier =
  maybe False identifierIsPrivate (identifierFixedNames identifier)

identifierNameLang :: InterpretedValue -> Maybe NonEmptyStringLang
identifierNameLang value =
  evaluatedIdentifierType value >>= identifierFixedNames

evaluatedIdentifierNameAndUnderlying
  :: InterpretedValue
  -> Maybe (NonEmptyStringLang, InterpretedValue)
evaluatedIdentifierNameAndUnderlying value = do
  identifier <- evaluatedIdentifierType value
  names <- identifierFixedNames identifier
  pure (names, evaluatedIdentifierUnderlying identifier)

identifierUnderlyingValue :: InterpretedValue -> Maybe InterpretedValue
identifierUnderlyingValue value =
  evaluatedIdentifierUnderlying <$> evaluatedIdentifierType value

-- | Strip outer dependent-argument and specification/assignment source wrappers
-- to recover the underlying payload value.
stripSourceIdentifierPayload :: InterpretedValue -> InterpretedValue
stripSourceIdentifierPayload source = case valueView source of
  SpecifiedValue spec _ ->
    stripSourceIdentifierPayload (valueSpecificationSourceValue spec)
  ExactValue (DependentArgumentTypeForm identifier) ->
    evaluatedIdentifierUnderlying identifier
  ExactValue _ -> source

observedIdentifierNameLang :: EvaluatedDependentArgumentType -> Maybe NonEmptyStringLang
observedIdentifierNameLang identifier = case evaluatedIdentifierNameRule identifier of
  FixedIdentifierNames names -> Just names
  SourceIdentifierNames {}
    | interpretedValueHasTotalMap (evaluatedIdentifierUnderlying identifier) ->
        either (const Nothing) identifierExpressionLang
          (identifierValueFromStringValue (evaluatedIdentifierName identifier))
    | otherwise -> Nothing

-- | Single authority deciding whether @source@'s identifier name rule is a
-- subfederation of @target@'s identifier name rule.
decideIdentifierNameSubfederation
  :: EvaluatedDependentArgumentType
  -> EvaluatedDependentArgumentType
  -> Decision ()
decideIdentifierNameSubfederation source target
  | identifierIdentitiesCompatible
      (evaluatedIdentifierIdentity source)
      (evaluatedIdentifierIdentity target) = DecisionProved ()
  | Just sourceNames <- identifierFixedNames source
  , Just targetNames <- identifierFixedNames target =
      nonEmptyLangIsSubset sourceNames targetNames
  | Just sourceNames <- observedIdentifierNameLang source
  , Right (Just targetNames) <- identifierNameLangFor target (evaluatedIdentifierUnderlying source) =
      nonEmptyLangIsSubset sourceNames targetNames
  | otherwise = DecisionUndecidable

-- | Single authority deciding whether two dependent-argument name rules
-- overlap. Returns 'DecisionRefuted' when provably disjoint,
-- 'DecisionProved (Just witness)' when a concrete shared name is exhibited,
-- 'DecisionProved Nothing' when proved overlapping without a concrete name,
-- or 'DecisionUndecidable'.
decideIdentifierNameDisjointness
  :: EvaluatedDependentArgumentType
  -> EvaluatedDependentArgumentType
  -> Decision (Maybe NonEmptyDatraString)
decideIdentifierNameDisjointness left right
  | Just leftNames <- identifierFixedNames left
  , Just rightNames <- identifierFixedNames right =
      Just <$> nonEmptyLangOverlapWitness leftNames rightNames
  | identifierIdentitiesCompatible
      (evaluatedIdentifierIdentity left)
      (evaluatedIdentifierIdentity right) = DecisionProved Nothing
  | Just leftNames <- observedIdentifierNameLang left
  , Just rightNames <- observedIdentifierNameLang right =
      Just <$> nonEmptyLangOverlapWitness leftNames rightNames
  | otherwise = DecisionUndecidable

makeDependentArgumentTypeValue
  :: IdentifierNameRule
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
makeDependentArgumentTypeValue nameRule identifierStringValue underlying =
  maybe base (`withDependentDeclarationFamily` base) family
  where
    base
      | isTotal =
          makeTotalMapValue
            (DependentArgumentTypeForm evaluated)
            NoInsertion
            valueMap
            DefinedInterpretedMapLength
            NoOrderedView
            semantics
      | otherwise =
          makeFederationMapValue
            (DependentArgumentTypeForm evaluated)
            NoInsertion
            valueMap
            (PrimitiveAtlasMapFederation (DependentArgumentTypeAtlasMapFederation evaluated))
            nonTotalInhabitation
            DefinedInterpretedMapLength
            NoOrderedView
            semantics
    semantics =
      DependentArgumentTypeSemantics
        (evaluatedIdentifierIdentity evaluated)
        (interpretedSemantics underlying)
        isTotal
    nonTotalInhabitation = case nameRule of
      FixedIdentifierNames names ->
        productInhabitation
          (\lit u -> identifierTypeValue (nonEmptyLangLiteral lit) u)
          (nonEmptyLangInhabitation names)
          (interpretedValueInhabitation underlying)
      SourceIdentifierNames _ nameFamily ->
        let wrapMember u = case nameFamily u of
              Right named
                | Just lang <- identifierExpressionLang named ->
                    Just (identifierTypeValue lang u)
              _ -> Nothing
        in case interpretedValueInhabitation underlying of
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
    family = case nameRule of
      FixedIdentifierNames names ->
        Just (valueDeclarationFamily
          (singletonNamedNamespace (nonEmptyLangToLang names) (\k -> Right (NamedMember k underlying))))
      SourceIdentifierNames {} ->
        case nonEmptyLangToLang <$> identifierExpressionLang identifierStringValue of
          Just lang -> Just (valueDeclarationFamily
            (singletonNamedNamespace lang (\k -> Right (NamedMember k underlying))))
          Nothing -> case stringLanguageOf identifierStringValue of
            Just lang -> Just (valueDeclarationFamily
              (singletonNamedNamespace lang (\k -> Right (NamedMember k underlying))))
            Nothing -> Nothing
    evaluated = EvaluatedDependentArgumentType nameRule identifierStringValue underlying
    isTotal = interpretedValueHasTotalMap underlying && interpretedValueHasTotalMap identifierStringValue
    finalValues = ordinalSequenceFromList [identifierStringValue, underlying]
    valueMap =
      InterpretedMap
        flatAtlasPages
        finalValues
        (Right . ordinalSequenceValueAt finalValues)
        [ interpretedSemantics identifierStringValue
        , interpretedSemantics underlying
        ]

-- | Remove one identifier wrapped around the complete value. This does not
-- erase identifiers nested inside an argumentative map.
stripOuterIdentifierValue :: InterpretedValue -> Maybe InterpretedValue
stripOuterIdentifierValue value = case valueView value of
  SpecifiedValue (DirectSpecification specification) _
    | isIdentifier (evaluatedSpecificationTarget specification) ->
        Just (evaluatedSpecificationSourceValue specification)
  SpecifiedValue (AssignmentSpecification specification) _
    | isIdentifier (evaluatedSpecificationTarget specification) ->
        Just (evaluatedSpecificationSourceValue specification)
  ExactValue (DependentArgumentTypeForm identifier) ->
    Just (evaluatedIdentifierUnderlying identifier)
  _ -> Nothing
  where
    isIdentifier candidate = case exactValueForm candidate of
      Just (DependentArgumentTypeForm _) -> True
      _ -> False
