-- | Evaluated dependent and constant identifier types.
module Evaluation.Identifier
  ( dependentArgumentTypeValue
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
  , finiteIdentifierFederationMembers
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression
      ( PrimitiveAtlasMapFederation
      , SingletonAtlasMapFederation
      )
  )
import Evaluation.Construction (makeAsciiString)
import DatraLanguage.AST (Expression, SimpleIdentifierString)
import Evaluation.Error (InterpretingError)
import Evaluation.Value
import DatraLanguage.Identifier (isPrivateIdentifier)

-- | Whether every member of the value's federation is an evaluated identifier
-- expression (for example @$up@ or @$up | $down@).
valueProducesIdentifiers :: InterpretedValue -> Bool
valueProducesIdentifiers value = case interpretedForm value of
  IdentifierExpressionForm _ -> True
  EitherForm alternatives ->
    valueProducesIdentifiers (evaluatedEitherLeft alternatives)
      && valueProducesIdentifiers (evaluatedEitherRight alternatives)
  SpecificationForm specification ->
    valueProducesIdentifiers (evaluatedSpecificationTarget specification)
  AssignmentForm specification ->
    valueProducesIdentifiers (evaluatedSpecificationTarget specification)
  _ -> False

-- | Enumerate the finite identifier members of a closed identifier federation.
finiteIdentifierFederationMembers :: InterpretedValue -> Maybe [SimpleIdentifierString]
finiteIdentifierFederationMembers value = case interpretedForm value of
  NeverForm -> Just []
  IdentifierExpressionForm identifier -> Just [identifier]
  EitherForm alternatives -> (<>)
    <$> finiteIdentifierFederationMembers (evaluatedEitherLeft alternatives)
    <*> finiteIdentifierFederationMembers (evaluatedEitherRight alternatives)
  SpecificationForm specification ->
    finiteIdentifierFederationMembers (evaluatedSpecificationTarget specification)
  AssignmentForm specification ->
    finiteIdentifierFederationMembers (evaluatedSpecificationTarget specification)
  _ -> Nothing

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

dependentArgumentTypeValue
  :: (CanonicalResult -> String)
  -> InterpretedValue
  -> InterpretedValue
dependentArgumentTypeValue identifierStringFor underlying =
  makeDependentArgumentTypeValue
    (HostIdentifierNames identifierStringFor)
    (makeAsciiString (identifierStringFor (interpretedSemanticResult underlying)))
    False underlying

-- | A source name retains the current projection and the rule that computes
-- names for narrower witnesses. A closed expression can identify the rule.
dependentArgumentTemplateTypeValue
  :: Maybe Expression
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
dependentArgumentTemplateTypeValue identity names nameFamily =
  makeDependentArgumentTypeValue (SourceIdentifierNames identity nameFamily) names True

identifierTemplateTypeValue
  :: InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
identifierTemplateTypeValue names =
  makeDependentArgumentTypeValue (FixedIdentifierNames names) names True

identifierNameFederationFor
  :: EvaluatedDependentArgumentType
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
identifierNameFederationFor identifier supplied = case evaluatedIdentifierNameRule identifier of
  LiteralIdentifierName name -> Right (makeAsciiString name)
  FixedIdentifierNames names -> Right names
  HostIdentifierNames nameFor -> Right (makeAsciiString (nameFor (interpretedSemanticResult supplied)))
  SourceIdentifierNames _ nameFor -> nameFor supplied

identifierFixedNames :: EvaluatedDependentArgumentType -> Maybe InterpretedValue
identifierFixedNames identifier = case evaluatedIdentifierNameRule identifier of
  LiteralIdentifierName _ -> Just (evaluatedIdentifierName identifier)
  FixedIdentifierNames names -> Just names
  _ -> Nothing

-- | Read the full name image of a fixed rule or the name projected at a
-- single, already-selected underlying witness.
identifierObservedNames :: EvaluatedDependentArgumentType -> Maybe InterpretedValue
identifierObservedNames identifier = case identifierFixedNames identifier of
  Just names -> Just names
  Nothing
    | interpretedValueHasTotalMap (evaluatedIdentifierUnderlying identifier) ->
        Just (evaluatedIdentifierName identifier)
    | otherwise -> Nothing

-- | Select one underlying member of an identifier family without erasing
-- the identifier that distinguishes that member. Canonical aliases are
-- resolved before reaching this operation; values that still have an
-- identifier form therefore denote identifier-family members themselves.
identifierValueAtUnderlying
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe InterpretedValue
identifierValueAtUnderlying family underlying = do
  identifier <- evaluatedIdentifierType family
  isCanonical <- case interpretedSemantics family of
    DependentArgumentTypeSemantics _ _ _ canonical -> Just canonical
    _ -> Nothing
  identifierStringValue <- either (const Nothing) Just
    (identifierNameFederationFor identifier underlying)
  pure (makeDependentArgumentTypeValue
    (evaluatedIdentifierNameRule identifier) identifierStringValue isCanonical underlying)

simpleIdentifierTypeValue
  :: String
  -> InterpretedValue
  -> InterpretedValue
simpleIdentifierTypeValue identifierString underlying =
  makeDependentArgumentTypeValue
    (LiteralIdentifierName identifierString)
    (makeAsciiString identifierString)
    True
    underlying

-- | An inferred assignment may bind a non-total value such as a type.  Its
-- federation remains the dependent argument family, while its canonical
-- presentation records that the value was explicitly supplied.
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
      (makeAsciiString identifierString)
      True
      underlying)

makeDependentArgumentTypeValue
  :: IdentifierNameRule
  -> InterpretedValue
  -> Bool
  -> InterpretedValue
  -> InterpretedValue
makeDependentArgumentTypeValue nameRule identifierStringValue isCanonical underlying = value
  where
    evaluated = EvaluatedDependentArgumentType nameRule identifierStringValue underlying
    isTotal = interpretedValueHasTotalMap underlying && interpretedValueHasTotalMap identifierStringValue
    dependency
      | isTotal
      , CanonicalAsciiString name <- interpretedSemanticResult identifierStringValue =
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
        isCanonical
    valueMap =
      InterpretedMap
        2
        finalValues
        (Right . ordinalOrderedValueAt finalValues)
        [ interpretedSemantics identifierStringValue
        , interpretedSemantics underlying
        ]
    base =
      makeEvaluatedIdentifierValue
        canonicalType
        (DependentArgumentTypeForm evaluated)
        (DependentArgumentTypeAtlasMapFederation evaluated)
        isTotal
        DefinedInterpretedMapLength
        valueMap
        semantics
    value = base
    canonicalType = structuralDatraType

-- | Totality is established by the caller from every component of the
-- identifier's two-position map. This is also the exact boundary between its
-- singleton and primitive federation representations.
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
