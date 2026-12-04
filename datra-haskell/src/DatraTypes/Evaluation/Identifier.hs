-- | Evaluated dependent and constant identifier types.
module Evaluation.Identifier
  ( dependentArgumentTypeValue
  , dependentArgumentTemplateTypeValue
  , identifierTemplateTypeValue
  , identifierNameFederationFor
  , identifierValueAtUnderlying
  , evaluatedIdentifierType
  , simpleIdentifierName
  , identifierUnderlyingValue
  , privateSimpleIdentifier
  , privateIdentifierUnderlying
  , simpleIdentifierTypeValue
  , inferredIdentifierAssignmentValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression
      ( PrimitiveAtlasMapFederation
      , SingletonAtlasMapFederation
      )
  )
import Evaluation.Construction (makeAsciiString)
import Evaluation.Error (InterpretingError (OperationHasNoEffect))
import Evaluation.Value
import DatraLanguage.Identifier (isPrivateIdentifier)

evaluatedIdentifierType
  :: InterpretedValue
  -> Maybe EvaluatedDependentArgumentType
evaluatedIdentifierType value =
  case interpretedForm value of
    DependentArgumentTypeForm identifier -> Just identifier
    IdentifierStringProjectionForm identifier -> Just identifier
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
  :: InterpretedValue
  -> (CanonicalResult -> String)
  -> InterpretedValue
  -> InterpretedValue
dependentArgumentTypeValue familyWitness identifierStringFor underlying =
  makeDependentArgumentTypeValue
    (DependentArgumentDependency
      (DependentArgumentIdentity
        (interpretedSemanticResult familyWitness))
      (Just identifierStringFor))
    (makeAsciiString
      (identifierStringFor (interpretedSemanticResult underlying)))
    Nothing
    Nothing
    False
    underlying

-- | A source-level identifier string expression evaluated with its supplied
-- specification as contextual @it@.  The already-instantiated federation is
-- retained for ordinary map access; the family evaluator is retained for
-- matching against narrower supplied specifications.
dependentArgumentTemplateTypeValue
  :: InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
dependentArgumentTemplateTypeValue nameFederation nameFamily =
  makeDependentArgumentTypeValue
    (DependentArgumentDependency
      (DependentArgumentIdentity
        (interpretedSemanticResult nameFederation))
      Nothing)
    nameFederation
    (Just nameFederation)
    (Just nameFamily)
    True

-- | An identifier whose spelling is selected from an ordinary string
-- federation. The evaluated federation is both its name capability and its
-- typed semantic identity.
identifierTemplateTypeValue
  :: InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
identifierTemplateTypeValue nameFederation =
  makeDependentArgumentTypeValue
    (DependentArgumentDependency
      (DependentArgumentIdentity
        (interpretedSemanticResult nameFederation))
      Nothing)
    nameFederation
    (Just nameFederation)
    (Just (const (Right nameFederation)))
    True

-- | Instantiate an identifier's name federation at the supplied
-- specification.  Constant identifiers and host-defined dependent arguments
-- use the same interface as source-level string-expression families.
identifierNameFederationFor
  :: EvaluatedDependentArgumentType
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
identifierNameFederationFor identifier supplied =
  case evaluatedIdentifierNameFamily identifier of
    Just nameFamily -> nameFamily supplied
    Nothing -> case evaluatedIdentifierNameFederation identifier of
      Just nameFederation -> Right nameFederation
      Nothing -> case identifierDependencyStringFor
          (evaluatedIdentifierDependency identifier)
          (interpretedSemanticResult supplied) of
        Just identifierString -> Right (makeAsciiString identifierString)
        Nothing -> Left OperationHasNoEffect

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
  let nameFederation = case evaluatedIdentifierDependency identifier of
        SimpleIdentifierDependency _ -> Nothing
        DependentArgumentDependency {} -> Just identifierStringValue
  pure (makeDependentArgumentTypeValue
    (evaluatedIdentifierDependency identifier)
    identifierStringValue
    nameFederation
    (evaluatedIdentifierNameFamily identifier)
    isCanonical
    underlying)

simpleIdentifierTypeValue
  :: String
  -> InterpretedValue
  -> InterpretedValue
simpleIdentifierTypeValue identifierString underlying =
  makeDependentArgumentTypeValue
    (SimpleIdentifierDependency identifierString)
    (makeAsciiString identifierString)
    Nothing
    Nothing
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
      (SimpleIdentifierDependency identifierString)
      (makeAsciiString identifierString)
      Nothing
      Nothing
      True
      underlying)

makeDependentArgumentTypeValue
  :: IdentifierDependency
  -> InterpretedValue
  -> Maybe InterpretedValue
  -> Maybe (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Bool
  -> InterpretedValue
  -> InterpretedValue
makeDependentArgumentTypeValue
    dependency identifierStringValue nameFederation nameFamily
    isCanonical underlying = value
  where
    evaluated = EvaluatedDependentArgumentType
      dependency underlying nameFederation nameFamily
    isTotal = interpretedValueHasTotalMap underlying
      && maybe True interpretedValueHasTotalMap nameFederation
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
