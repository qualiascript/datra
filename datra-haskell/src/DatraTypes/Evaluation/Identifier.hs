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
    -- * Centralized AST simple-name hot-path evaluator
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
  , privateIdentifierUnderlying
  , decideIdentifierNameSubfederation
  , decideIdentifierNameDisjointness
  , stripOuterIdentifierValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression
      ( PrimitiveAtlasMapFederation
      , SingletonAtlasMapFederation
      )
  )
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( Expression
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , literalIdentifierName
  )
import DatraLanguage.Identifier (privateIdentifierPrefixCharacter)
import DatraTypes.Strings.Internal.Byte (DatraByte, datraByteFromChar)
import DatraTypes.Strings.Internal.Lang
  ( langIsEmpty
  , langOverlapWitness
  , nonEmptyLangHasBytePrefix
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
  , stringLangValue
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
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

privatePrefixByte :: Maybe DatraByte
privatePrefixByte = datraByteFromChar privateIdentifierPrefixCharacter

-- | Construct an opaque 'BinderName', precomputing its structural privacy
-- once via universal 'identifierIsPrivate'.
makeBinderName :: NonEmptyStringLang -> BinderName
makeBinderName lang =
  BinderName
    { binderNameLanguage = lang
    , binderNamePrivacy =
        if identifierIsPrivate lang then PrivateName else PublicName
    }

binderNameDiagnosticLabel :: BinderName -> String
binderNameDiagnosticLabel = identifierRepresentative . binderNameLanguage

binderNameMatchesReference :: BinderName -> SimpleIdentifierString -> Bool
binderNameMatchesReference binder (SimpleIdentifierString name) =
  identifierMember name (binderNameLanguage binder)

binderNameAdmitsSupplied :: BinderName -> NonEmptyStringLang -> Bool
binderNameAdmitsSupplied binder supplied =
  nonEmptyLangIsSubset supplied (binderNameLanguage binder) == DecisionProved ()

binderNamesOverlap :: BinderName -> BinderName -> Decision String
binderNamesOverlap left right =
  fmap nonEmptyStringToText
    (nonEmptyLangOverlapWitness (binderNameLanguage left) (binderNameLanguage right))

binderNameTypeValue :: BinderName -> InterpretedValue -> InterpretedValue
binderNameTypeValue = identifierTypeValue . binderNameLanguage

requirePublicOptionalBinder :: BinderName -> Either InterpretingError ()
requirePublicOptionalBinder = requireNonPrivateOptionalName . binderNameLanguage

-- | Centralized AST simple-name hot path: short-circuits standalone literal
-- identifier heads directly to 'NonEmptyLangSingle' without invoking the
-- expression evaluator, and routes general/dynamic heads through @evaluate@
-- and 'identifierValueFromStringValue'. Returns @Right Nothing@ only for
-- @Never@.
evaluateStaticIdentifierName
  :: (Expression -> Either InterpretingError InterpretedValue)
  -> IdentifierExpression Expression
  -> Either InterpretingError (Maybe BinderName)
evaluateStaticIdentifierName evaluate nameExpr =
  case literalIdentifierName nameExpr of
    Just (SimpleIdentifierString raw) ->
      Just . makeBinderName . nonEmptyLangLiteral <$> validateNonEmptyDatraString raw
    Nothing -> case nameExpr of
      IdentifierExpressionBody body -> do
        raw <- evaluate body
        evaluated <- identifierValueFromStringValue raw
        pure (makeBinderName <$> identifierExpressionLang evaluated)

-- | Materialize a strictly nonempty identifier language into its tightest
-- evaluated identifier value (singleton 'IdentifierExpressionForm' or
-- 'IdentifierFederationForm').
makeIdentifierFederationValue :: NonEmptyStringLang -> InterpretedValue
makeIdentifierFederationValue nonEmptyLang =
  case nonEmptyLangSingleLiteral nonEmptyLang of
    Just literal -> makeIdentifierExpression literal
    Nothing ->
      makeInterpretedValue
        structuralDatraType
        (IdentifierFederationForm nonEmptyLang)
        NoInsertion
        emptyInterpretedMap
        (SingletonAtlasMapFederation emptyInterpretedMap)
        NonTotalInterpretedMap
        IndeterminateInterpretedMapLength
        (IdentifierFederationSemantics nonEmptyLang)

makeIdentifierExpressionFromString :: String -> Either InterpretingError InterpretedValue
makeIdentifierExpressionFromString =
  fmap makeIdentifierExpression . validateNonEmptyDatraString

-- | Extract the strictly nonempty identifier language of an evaluated
-- identifier expression or identifier federation (including unions like @$A | $B@).
identifierExpressionLang :: InterpretedValue -> Maybe NonEmptyStringLang
identifierExpressionLang value = case interpretedForm value of
  IdentifierExpressionForm text -> Just (nonEmptyLangLiteral text)
  IdentifierFederationForm lang -> Just lang
  EitherForm alternatives ->
    (\l r -> nonEmptyLangUnion (l :| [r]))
      <$> identifierExpressionLang (evaluatedEitherLeft alternatives)
      <*> identifierExpressionLang (evaluatedEitherRight alternatives)
  SpecificationForm specification ->
    identifierExpressionLang (evaluatedSpecificationTarget specification)
  AssignmentForm specification ->
    identifierExpressionLang (evaluatedSpecificationTarget specification)
  _ -> Nothing

-- | Single authority for evaluating @$expr@: converts a string or string
-- federation into a strictly nonempty identifier expression or federation
-- (idempotent on already-evaluated identifier expressions/federations like @$A | $B@).
identifierValueFromStringValue :: InterpretedValue -> Either InterpretingError InterpretedValue
identifierValueFromStringValue value
  | NeverForm <- interpretedForm value = Right neverValue
  | Just _ <- identifierExpressionLang value = Right value
  | Just lang <- stringLanguageOf value
  , langIsEmpty lang = Right neverValue
  | Just lang <- stringLanguageOf value =
      case nonEmptyStringLang lang of
        Just nonEmptyLang -> Right (makeIdentifierFederationValue nonEmptyLang)
        Nothing -> Left emptyIdentifierError
  | otherwise = Left (LookupRequiresString (interpretedValueKind value))

identifierMember :: String -> NonEmptyStringLang -> Bool
identifierMember name lang = case fromCharString name of
  Right (Just candidate) -> nonEmptyLangMember lang candidate == DecisionProved ()
  _ -> False

-- | Universal privacy: every member of the name family starts with @_@.
identifierIsPrivate :: NonEmptyStringLang -> Bool
identifierIsPrivate lang =
  maybe False (`nonEmptyLangStartsWithByte` lang) privatePrefixByte

-- | Existential privacy: returns the shortest violating private member if any
-- member of the name family starts with @_@.
identifierHasPrivateMember :: NonEmptyStringLang -> Maybe NonEmptyDatraString
identifierHasPrivateMember lang =
  privatePrefixByte >>= (`nonEmptyLangHasBytePrefix` lang)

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
  Nothing -> stringLangValue (nonEmptyLangToLang names)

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

evaluatedIdentifierType
  :: InterpretedValue
  -> Maybe EvaluatedDependentArgumentType
evaluatedIdentifierType value =
  case interpretedForm value of
    DependentArgumentTypeForm identifier -> Just identifier
    AssignmentForm specification ->
      evaluatedIdentifierType (evaluatedSpecificationTarget specification)
    SpecificationForm specification ->
      evaluatedIdentifierType (evaluatedSpecificationTarget specification)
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

privateIdentifierUnderlying :: InterpretedValue -> Maybe InterpretedValue
privateIdentifierUnderlying value = do
  identifier <- evaluatedIdentifierType value
  if evaluatedIdentifierIsPrivate identifier
    then Just (evaluatedIdentifierUnderlying identifier)
    else Nothing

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
  | interpretedValueHasTotalMap sourceUnderlying =
      case (evaluatedSourceLang, identifierNameLangFor target sourceUnderlying) of
        (Just sourceNames, Right (Just targetNames)) ->
          nonEmptyLangIsSubset sourceNames targetNames
        _ -> DecisionUndecidable
  | otherwise = DecisionUndecidable
  where
    sourceUnderlying = evaluatedIdentifierUnderlying source
    evaluatedSourceLang = case identifierFixedNames source of
      Just names -> Just names
      Nothing ->
        either (const Nothing) identifierExpressionLang
          (identifierValueFromStringValue (evaluatedIdentifierName source))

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
      case nonEmptyLangOverlapWitness leftNames rightNames of
        DecisionProved witness -> DecisionProved (Just witness)
        DecisionRefuted -> DecisionRefuted
        DecisionUndecidable -> DecisionUndecidable
  | identifierIdentitiesCompatible
      (evaluatedIdentifierIdentity left)
      (evaluatedIdentifierIdentity right) = DecisionProved Nothing
  | Just leftLang <- observedLang left
  , Just rightLang <- observedLang right =
      case langOverlapWitness leftLang rightLang of
        DecisionRefuted -> DecisionRefuted
        DecisionProved (Just witness) -> DecisionProved (Just witness)
        DecisionProved Nothing -> DecisionProved Nothing
        DecisionUndecidable -> DecisionUndecidable
  | otherwise = DecisionUndecidable
  where
    observedLang identifier = case evaluatedIdentifierNameRule identifier of
      FixedIdentifierNames names -> Just (nonEmptyLangToLang names)
      SourceIdentifierNames {}
        | interpretedValueHasTotalMap (evaluatedIdentifierUnderlying identifier) ->
            let observed = evaluatedIdentifierName identifier
            in case identifierExpressionLang observed of
                Just names -> Just (nonEmptyLangToLang names)
                Nothing -> stringLanguageOf observed
        | otherwise -> Nothing

makeDependentArgumentTypeValue
  :: IdentifierNameRule
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
makeDependentArgumentTypeValue nameRule identifierStringValue underlying =
  makeInterpretedValue
    structuralDatraType
    (DependentArgumentTypeForm evaluated)
    NoInsertion
    valueMap
    (if isTotal
      then SingletonAtlasMapFederation valueMap
      else PrimitiveAtlasMapFederation (DependentArgumentTypeAtlasMapFederation evaluated))
    (if isTotal then TotalInterpretedMap else NonTotalInterpretedMap)
    DefinedInterpretedMapLength
    (DependentArgumentTypeSemantics
      (evaluatedIdentifierIdentity evaluated)
      (interpretedSemantics underlying)
      isTotal)
  where
    evaluated = EvaluatedDependentArgumentType nameRule identifierStringValue underlying
    isTotal = interpretedValueHasTotalMap underlying && interpretedValueHasTotalMap identifierStringValue
    finalValues =
      appendOrdinalOrderedValues
        (singletonOrdinalOrderedValues identifierStringValue)
        (singletonOrdinalOrderedValues underlying)
    valueMap =
      InterpretedMap
        2
        finalValues
        (Right . ordinalOrderedValueAt finalValues)
        [ interpretedSemantics identifierStringValue
        , interpretedSemantics underlying
        ]

-- | Remove one identifier wrapped around the complete value. This does not
-- erase identifiers nested inside an argumentative map.
stripOuterIdentifierValue :: InterpretedValue -> Maybe InterpretedValue
stripOuterIdentifierValue value = case interpretedForm value of
  AssignmentForm specification
    | isIdentifier (evaluatedSpecificationTarget specification) ->
        Just (evaluatedSpecificationSourceValue specification)
  SpecificationForm specification
    | isIdentifier (evaluatedSpecificationTarget specification) ->
        Just (evaluatedSpecificationSourceValue specification)
  DependentArgumentTypeForm identifier ->
    Just (evaluatedIdentifierUnderlying identifier)
  _ -> Nothing
  where
    isIdentifier candidate = case interpretedForm candidate of
      DependentArgumentTypeForm _ -> True
      _ -> False
