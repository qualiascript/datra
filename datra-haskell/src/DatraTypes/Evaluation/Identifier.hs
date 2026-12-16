-- | Evaluated identifier expressions, identifier federations, generic name
-- families, and dependent/constant identifier types.
--
-- Single authority for non-empty identifier values and federations
-- ('NonEmptyDatraString' / 'NonEmptyStringLang'), keeping callers like
-- 'Function/Generics', 'Overload', and 'FunctionArguments' decoupled from
-- 'DatraTypes.Strings'.
module Evaluation.Identifier
  ( makeIdentifierFederationValue
  , makeIdentifierExpressionFromString
  , identifierExpressionLang
  , identifierValueFromStringValue
  , identifierMember
  , identifierIsPrivate
  , identifierRepresentative
  , identifierSingletonSimpleName
  , identifierFiniteKeys
  , identifierOverlap
  , identifierLangOverlap
  , identifierAsArgumentType
  , dependentArgumentTemplateTypeValue
  , identifierTemplateTypeValue
  , identifierNameFederationFor
  , identifierFixedNames
  , identifierObservedNames
  , identifierValueAtUnderlying
  , evaluatedIdentifierType
  , simpleIdentifierName
  , identifierUnderlyingValue
  , privateSimpleIdentifier
  , privateIdentifierUnderlying
  , simpleIdentifierTypeValue
  , inferredIdentifierAssignmentValue
  , valueProducesIdentifiers
  , identifierNameLanguage
  , stripOuterIdentifierValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression
      ( PrimitiveAtlasMapFederation
      , SingletonAtlasMapFederation
      )
  )
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe)
import DatraLanguage.AST (Expression)
import DatraLanguage.Identifier
  ( isIdentifierValue
  , isPrivateIdentifier
  , privateIdentifierPrefixCharacter
  )
import DatraTypes.Strings.Internal.Byte (datraByteFromChar)
import DatraTypes.Strings.Internal.Lang
  ( StringLang
  , langEmpty
  , langOverlapWitness
  , langSingleLiteral
  , nonEmptyLangFiniteKeys
  , nonEmptyLangLiteral
  , nonEmptyLangMember
  , nonEmptyLangRepresentative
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
  , emptyStringValue
  , maybeStringValue
  , stringLangValue
  , stringLanguageOf
  , validateNonEmptyDatraString
  , valueNonEmptyString
  , valueString
  )
import Evaluation.Construction (makeIdentifierExpression)
import Evaluation.Error
  ( InterpretingError (LookupRequiresString)
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

-- | Materialize a strictly nonempty identifier language into its tightest
-- evaluated identifier value (singleton 'IdentifierExpressionForm' or
-- 'IdentifierFederationForm').
makeIdentifierFederationValue :: NonEmptyStringLang -> InterpretedValue
makeIdentifierFederationValue nonEmptyLang =
  case langSingleLiteral (nonEmptyLangToLang nonEmptyLang) of
    Just (Just literal) -> makeIdentifierExpression literal
    _ ->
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
makeIdentifierExpressionFromString = fmap makeIdentifierExpression . validateNonEmptyDatraString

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
  | Just (Just text) <- valueString value = Right (makeIdentifierExpression text)
  | Just Nothing <- valueString value = Left emptyIdentifierError
  | Just lang <- stringLanguageOf value
  , lang == langEmpty = Right neverValue
  | Just lang <- stringLanguageOf value =
      case nonEmptyStringLang lang of
        Just nonEmptyLang -> Right (makeIdentifierFederationValue nonEmptyLang)
        Nothing -> Left emptyIdentifierError
  | otherwise = Left (LookupRequiresString (interpretedValueKind value))

identifierMember :: String -> NonEmptyStringLang -> Bool
identifierMember name lang = case fromCharString name of
  Right (Just candidate) -> nonEmptyLangMember lang candidate == DecisionProved ()
  _ -> False

identifierIsPrivate :: NonEmptyStringLang -> Bool
identifierIsPrivate lang =
  maybe False (`nonEmptyLangStartsWithByte` lang)
    (datraByteFromChar privateIdentifierPrefixCharacter)

identifierRepresentative :: NonEmptyStringLang -> String
identifierRepresentative = nonEmptyStringToText . nonEmptyLangRepresentative

identifierSingletonSimpleName :: NonEmptyStringLang -> Maybe String
identifierSingletonSimpleName lang = case langSingleLiteral (nonEmptyLangToLang lang) of
  Just (Just literal) ->
    let raw = nonEmptyStringToText literal
    in if isIdentifierValue raw then Just raw else Nothing
  _ -> Nothing

identifierFiniteKeys :: NonEmptyStringLang -> [NonEmptyDatraString]
identifierFiniteKeys = fromMaybe [] . nonEmptyLangFiniteKeys

identifierOverlap :: NonEmptyStringLang -> StringLang -> Decision (Maybe String)
identifierOverlap lang otherLang =
  fmap (fmap nonEmptyStringToText)
    (langOverlapWitness (nonEmptyLangToLang lang) otherLang)

identifierLangOverlap :: NonEmptyStringLang -> NonEmptyStringLang -> Decision (Maybe String)
identifierLangOverlap left right = identifierOverlap left (nonEmptyLangToLang right)

identifierAsArgumentType :: NonEmptyStringLang -> InterpretedValue -> InterpretedValue
identifierAsArgumentType lang = case langSingleLiteral (nonEmptyLangToLang lang) of
  Just (Just literal) -> simpleIdentifierTypeValue (nonEmptyStringToText literal)
  _ -> identifierTemplateTypeValue (stringLangValue (nonEmptyLangToLang lang))

-- | Whether every member of the value's federation is an evaluated identifier
-- expression (for example @$up@, @$up | $down@, or @$("up" | "down")@).
valueProducesIdentifiers :: InterpretedValue -> Bool
valueProducesIdentifiers value = case interpretedForm value of
  IdentifierExpressionForm _ -> True
  IdentifierFederationForm _ -> True
  EitherForm alternatives ->
    valueProducesIdentifiers (evaluatedEitherLeft alternatives)
      && valueProducesIdentifiers (evaluatedEitherRight alternatives)
  SpecificationForm specification ->
    valueProducesIdentifiers (evaluatedSpecificationTarget specification)
  AssignmentForm specification ->
    valueProducesIdentifiers (evaluatedSpecificationTarget specification)
  _ -> False

-- | Extract the exact regular string language of an identifier family's
-- observed names, or 'Nothing' when the name family is not a known string federation.
identifierNameLanguage :: InterpretedValue -> Maybe StringLang
identifierNameLanguage value =
  evaluatedIdentifierType value >>= identifierObservedNames >>= stringLanguageOf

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

simpleIdentifierName :: InterpretedValue -> Maybe String
simpleIdentifierName = interpretedSimpleIdentifierName

identifierUnderlyingValue :: InterpretedValue -> Maybe InterpretedValue
identifierUnderlyingValue value =
  evaluatedIdentifierUnderlying <$> evaluatedIdentifierType value

privateSimpleIdentifier :: EvaluatedDependentArgumentType -> Bool
privateSimpleIdentifier identifier =
  case evaluatedIdentifierDependency identifier of
    SimpleIdentifierDependency name -> isPrivateIdentifier name
    DependentArgumentDependency {} -> False

privateIdentifierUnderlying :: InterpretedValue -> Maybe InterpretedValue
privateIdentifierUnderlying value = do
  identifier <- evaluatedIdentifierType value
  if privateSimpleIdentifier identifier
    then Just (evaluatedIdentifierUnderlying identifier)
    else Nothing

dependentArgumentTemplateTypeValue
  :: Maybe Expression
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
dependentArgumentTemplateTypeValue identity names nameFamily =
  makeDependentArgumentTypeValue (SourceIdentifierNames identity nameFamily) names

identifierTemplateTypeValue
  :: InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
identifierTemplateTypeValue names =
  makeDependentArgumentTypeValue (FixedIdentifierNames names) names

identifierNameFederationFor
  :: EvaluatedDependentArgumentType
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
identifierNameFederationFor identifier supplied = case evaluatedIdentifierNameRule identifier of
  LiteralIdentifierName name -> Right (literalNameValue name)
  FixedIdentifierNames names -> Right names
  SourceIdentifierNames _ nameFor -> nameFor supplied

identifierFixedNames :: EvaluatedDependentArgumentType -> Maybe InterpretedValue
identifierFixedNames identifier = case evaluatedIdentifierNameRule identifier of
  LiteralIdentifierName _ -> Just (evaluatedIdentifierName identifier)
  FixedIdentifierNames names -> Just names
  _ -> Nothing

identifierObservedNames :: EvaluatedDependentArgumentType -> Maybe InterpretedValue
identifierObservedNames identifier = case identifierFixedNames identifier of
  Just names -> Just names
  Nothing
    | interpretedValueHasTotalMap (evaluatedIdentifierUnderlying identifier) ->
        Just (evaluatedIdentifierName identifier)
    | otherwise -> Nothing

identifierValueAtUnderlying
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe InterpretedValue
identifierValueAtUnderlying family underlying = do
  identifier <- evaluatedIdentifierType family
  identifierStringValue <- either (const Nothing) Just
    (identifierNameFederationFor identifier underlying)
  pure (makeDependentArgumentTypeValue
    (evaluatedIdentifierNameRule identifier) identifierStringValue underlying)

simpleIdentifierTypeValue
  :: String
  -> InterpretedValue
  -> InterpretedValue
simpleIdentifierTypeValue identifierString underlying =
  makeDependentArgumentTypeValue
    (LiteralIdentifierName identifierString)
    (literalNameValue identifierString)
    underlying

inferredIdentifierAssignmentValue
  :: String
  -> InterpretedValue
  -> InterpretedValue
inferredIdentifierAssignmentValue identifierString underlying =
  withInterpretedSemantics
    (AssignmentSemantics
      identifierString
      (interpretedSemantics underlying)
      (interpretedSemantics underlying))
    (makeDependentArgumentTypeValue
      (LiteralIdentifierName identifierString)
      (literalNameValue identifierString)
      underlying)

literalNameValue :: String -> InterpretedValue
literalNameValue name =
  either (const emptyStringValue) maybeStringValue (fromCharString name)

makeDependentArgumentTypeValue
  :: IdentifierNameRule
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
makeDependentArgumentTypeValue nameRule identifierStringValue underlying = value
  where
    evaluated = EvaluatedDependentArgumentType nameRule identifierStringValue underlying
    isTotal = interpretedValueHasTotalMap underlying && interpretedValueHasTotalMap identifierStringValue
    dependency
      | isTotal
      , Just name <- nonEmptyStringToText <$> valueNonEmptyString identifierStringValue =
          SimpleIdentifierDependency name
      | otherwise = evaluatedIdentifierDependency evaluated
    finalValues =
      appendOrdinalOrderedValues
        (singletonOrdinalOrderedValues identifierStringValue)
        (singletonOrdinalOrderedValues underlying)
    semantics =
      DependentArgumentTypeSemantics
        dependency
        (interpretedSemantics underlying)
        isTotal
    valueMap =
      InterpretedMap
        2
        finalValues
        (Right . ordinalOrderedValueAt finalValues)
        [ interpretedSemantics identifierStringValue
        , interpretedSemantics underlying
        ]
    value =
      makeEvaluatedIdentifierValue
        structuralDatraType
        (DependentArgumentTypeForm evaluated)
        (DependentArgumentTypeAtlasMapFederation evaluated)
        isTotal
        DefinedInterpretedMapLength
        valueMap
        semantics

makeEvaluatedIdentifierValue
  :: DatraType
  -> ValueForm
  -> InterpretedAtlasMapFederationPrimitive
  -> Bool
  -> InterpretedValueLength
  -> InterpretedMap
  -> ValueSemantics
  -> InterpretedValue
makeEvaluatedIdentifierValue canonicalType form primitive isTotal
    lengthCapability valueMap semantics =
  makeInterpretedValue
    canonicalType
    form
    NoInsertion
    valueMap
    (if isTotal
      then SingletonAtlasMapFederation valueMap
      else PrimitiveAtlasMapFederation primitive)
    (if isTotal
      then TotalInterpretedMap
      else NonTotalInterpretedMap)
    lengthCapability
    semantics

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
