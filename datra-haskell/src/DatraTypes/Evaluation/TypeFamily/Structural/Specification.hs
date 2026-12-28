-- | Specification and assignment rules owned by structural Datra types.
module Evaluation.TypeFamily.Structural.Specification
  ( assignIdentifierValues
  , specifyStructural
  ) where

import Evaluation.Arguments (argumentAlternatives, makeDistinctUnion)
import Evaluation.Error
  ( AtlasMapFederationOperation
      ( AtlasMapFederationSpecification
      , AtlasMapFederationSubfederation
      )
  , AtlasMapFederationRefutation
      ( AtlasMapFederationSpecificationHasNoMatchingMember
      , AtlasMapFederationSubfederationHasMissingMember
      )
  , AtlasMapFederationUncertainty
      (NoAtlasMapFederationDecisionProcedure)
  , InterpretingError (..)
  , FunctionFailure (ExpectedFunctionType)
  )
import DatraTypes.Strings.Internal.Lang
  ( nonEmptyLangIsSubset
  , nonEmptyLangSingleLiteral
  , nonEmptyLangToLang
  )
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)
import Evaluation.Identifier (identifierTypeValue)
import Evaluation.Inhabitation (FederationInhabitation (UnknownInhabitation))
import Evaluation.Map (concatenateValues)
import Evaluation.Namespace
  ( singletonNamedNamespace
  , specifyDependentDeclarationFamily
  , unionDependentDeclarationFamilies
  , valueDeclarationFamily
  )
import Evaluation.Specification.Composition (selectFederationMember)
import Evaluation.Specification.Decision
import Evaluation.Value

type Specifier =
  InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue

type SubfederationDecider =
  InterpretedValue -> InterpretedValue -> Decision ()

specifyStructural
  :: Specifier
  -> SubfederationDecider
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyStructural specify decideSubfederation source target
  | Just _ <- interpretedFunction source =
      Left (FunctionEvaluationFailed ExpectedFunctionType)
  | valuesProveEqual source target =
      Right source
  | otherwise =
      specifyValuesWithoutIdentity
        specify decideSubfederation source target

specifyValuesWithoutIdentity
  :: Specifier
  -> SubfederationDecider
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyValuesWithoutIdentity specify decideSubfederation source target =
  case identifierStringMismatch source target of
    Just (expected, given) ->
      Left
        (IdentifierStringMismatch
          { expectedIdentifierString = expected
          , givenIdentifierString = given
          })
    Nothing ->
      case valueView source of
        SpecifiedValue (FederationSpecification originalSource previousTarget branches) _ ->
          case decideSubfederation previousTarget target of
            DecisionProved () ->
              specifyFamily specify originalSource branches target
            DecisionRefuted ->
              Left (AtlasMapFederationOperationRefuted
                AtlasMapFederationSubfederationHasMissingMember)
            DecisionUndecidable ->
              Left (AtlasMapFederationOperationUndecidable
                (NoAtlasMapFederationDecisionProcedure
                  AtlasMapFederationSubfederation))
        SpecifiedValue (DirectSpecification specification) _ ->
          widenSpecification specify decideSubfederation source specification target
        SpecifiedValue (AssignmentSpecification specification) _ ->
          widenSpecification specify decideSubfederation source specification target
        ExactValue form -> case form of
          ArgumentativeMapForm _ underlying ->
            specifyFamily specify source (argumentAlternatives underlying) target
          EitherForm _
            | Nothing <- concreteOptionalAssignmentSource source ->
                specifyFamily specify source (argumentAlternatives source) target
          DependentArgumentTypeForm _
            | Just (DependentArgumentTypeForm _) <- exactValueForm target
            , not (interpretedValueHasTotalMap source) ->
                case decideSubfederation source target of
                  DecisionProved () -> Right (withSpecificationTargetEvidence target source)
                  DecisionRefuted -> Left (AtlasMapFederationOperationRefuted
                    AtlasMapFederationSubfederationHasMissingMember)
                  DecisionUndecidable -> Left (AtlasMapFederationOperationUndecidable
                    (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSubfederation))
          ConcatenatedMapForm _ _ -> do
            presentations <- concatenatedSourcePresentations source
            case presentations of
              Just branches -> specifyFamily specify source branches target
              Nothing -> specifyTotalAtlasMap specify source target
          _ -> specifyTotalAtlasMap specify source target

-- Concatenation preserves each operand's family of presentations. Distribute
-- finite alternatives through its retained tree before requiring a total
-- source, then certify every resulting concatenation against the target.
concatenatedSourcePresentations
  :: InterpretedValue
  -> Either InterpretingError (Maybe [InterpretedValue])
concatenatedSourcePresentations value =
  case exactValueForm value of
    Just (ArgumentativeMapForm _ underlying) ->
      Right (Just (argumentAlternatives underlying))
    Just (EitherForm _)
      | Nothing <- concreteOptionalAssignmentSource value ->
          Right (Just (argumentAlternatives value))
    Just (ConcatenatedMapForm left right) -> do
      leftPresentations <- concatenatedSourcePresentations left
      rightPresentations <- concatenatedSourcePresentations right
      case (leftPresentations, rightPresentations) of
        (Nothing, Nothing) -> Right Nothing
        _ -> Just <$> sequence
          [ concatenateValues leftSource rightSource
          | leftSource <- maybe [left] id leftPresentations
          , rightSource <- maybe [right] id rightPresentations
          ]
    _ -> Right Nothing

specifyFamily
  :: Specifier
  -> InterpretedValue
  -> [InterpretedValue]
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyFamily specify source branches target = do
  specified <- traverse (`specify` target) branches
  let family = unionDependentDeclarationFamilies makeDistinctUnion
        (map interpretedDependentDeclarationFamily specified)
  pure
    (maybe id withDependentDeclarationFamily family
      (withValueSpecification
        (FederationSpecification source target specified)
        (makeFederationMapValue
          (composedStructuralDatraType
            (map interpretedDatraType [source, target]))
          (valueSourceForm source)
          NoInsertion
          emptyInterpretedMap
          (interpretedAtlasMapFederation target)
          (NonTotalInterpretedMap UnknownInhabitation)
          DefinedInterpretedMapLength
          (SpecificationSemantics
            (interpretedSemantics source) (interpretedSemantics target)))))

identifierStringMismatch
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (String, String)
identifierStringMismatch source target = do
  givenNames <- identifierNamesFromSemantics (interpretedSemantics source)
  expectedNames <- identifierNamesFromSemantics (interpretedSemantics target)
  case nonEmptyLangIsSubset givenNames expectedNames of
    DecisionRefuted -> do
      givenLit <- nonEmptyLangSingleLiteral givenNames
      expectedLit <- nonEmptyLangSingleLiteral expectedNames
      Just (nonEmptyStringToText expectedLit, nonEmptyStringToText givenLit)
    _ -> Nothing

identifierNamesFromSemantics :: ValueSemantics -> Maybe NonEmptyStringLang
identifierNamesFromSemantics semantics =
  case semantics of
    DependentArgumentTypeSemantics
        (FixedIdentifierNameIdentity names) _ _ -> Just names
    AssignmentSemantics names _ _ -> Just names
    SpecificationSemantics source target -> do
      sourceNames <- identifierNamesFromSemantics source
      targetNames <- identifierNamesFromSemantics target
      case nonEmptyLangIsSubset sourceNames targetNames of
        DecisionProved () -> Just sourceNames
        _ -> Nothing
    _ -> Nothing

-- | Assignment is specification between two fixed-name identifier types,
-- but remains marked for canonical assignment rendering even when its source
-- and target coincide.
assignIdentifierValues
  :: Specifier
  -> SubfederationDecider
  -> NonEmptyStringLang
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
assignIdentifierValues
    specify
    decideSubfederation
    names
    typeAnnotation
    givenValue = do
  let source = identifierTypeValue names givenValue
      target = identifierTypeValue names typeAnnotation
  specified <-
    specifyValuesWithoutIdentity
      specify decideSubfederation source target
  case interpretedSpecification specified of
    Just (DirectSpecification specification) ->
      let assignmentFamily = valueDeclarationFamily
            (singletonNamedNamespace (nonEmptyLangToLang names) (\k ->
              NamedMember k <$> specify givenValue typeAnnotation))
      in Right
        (withDependentDeclarationFamily assignmentFamily
          (withValueSpecification
            (AssignmentSpecification specification)
            (makeFederationMapValue
              (composedStructuralDatraType
                (map interpretedDatraType [typeAnnotation, givenValue]))
              (valueSourceForm (evaluatedSpecificationSourceValue specification))
              NoInsertion
              (interpretedMap specified)
              (interpretedAtlasMapFederation specified)
              (NonTotalInterpretedMap UnknownInhabitation)
              DefinedInterpretedMapLength
              (AssignmentSemantics
                names
                (interpretedSemantics typeAnnotation)
                (interpretedSemantics givenValue)))))
    _ -> Right specified

specifyTotalAtlasMap
  :: Specifier
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyTotalAtlasMap specify source target = do
  (selectionSource, _) <-
    case concreteOptionalAssignmentSource source of
      Just concreteSource -> Right concreteSource
      Nothing ->
        case interpretedTotalAtlasMap source of
          Just totalMap -> Right (source, totalMap)
          Nothing -> Left (ExpectedTotalAtlasMap (interpretedValueKind source))
  case selectFederationMember selectionSource target of
    DecisionProved member -> do
      let selectedSource = case member of
            EvaluatedArgumentativeMapMember prepared _ -> prepared
            _ -> selectionSource
      selectedTotal <- maybe
        (Left (ExpectedTotalAtlasMap
          (interpretedValueKind selectedSource)))
        Right
        (interpretedTotalAtlasMap selectedSource)
      Right
        (specifiedValue
          specify
          selectedSource
          selectedTotal
          (interpretedSemantics selectedSource)
          target
          member)
    DecisionRefuted ->
      Left
        (AtlasMapFederationOperationRefuted
          AtlasMapFederationSpecificationHasNoMatchingMember)
    DecisionUndecidable ->
      Left
        (AtlasMapFederationOperationUndecidable
          (NoAtlasMapFederationDecisionProcedure
            AtlasMapFederationSpecification))

concreteOptionalAssignmentSource
  :: InterpretedValue
  -> Maybe (InterpretedValue, InterpretedTotalAtlasMap)
concreteOptionalAssignmentSource source = do
  alternatives <-
    case exactValueForm source of
      Just (EitherForm value) -> Just value
      _ -> Nothing
  let present = evaluatedEitherLeft alternatives
      missing = evaluatedEitherRight alternatives
  assignment <-
    case interpretedSpecification present of
      Just (AssignmentSpecification value) -> Just value
      _ -> Nothing
  case interpretedSemanticResult present of
    CanonicalAssignment _ typeAnnotation _
      | canonicalResultsProveEqual typeAnnotation (interpretedSemanticResult missing) ->
          Just
            ( evaluatedSpecificationSourceValue assignment
            , evaluatedSpecificationSource assignment
            )
    _ -> Nothing

widenSpecification
  :: Specifier
  -> SubfederationDecider
  -> InterpretedValue
  -> EvaluatedSpecification
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
widenSpecification specify decideSubfederation source specification target =
  if valuesProveEqual (evaluatedSpecificationTarget specification) target
    then Right source
    else
      case decideSubfederation
          (evaluatedSpecificationTarget specification)
          target of
        DecisionProved () ->
          case selectFederationMember
              (evaluatedSpecificationSourceValue specification) target of
            DecisionProved member ->
              Right
                (specifiedValue
                  specify
                  (evaluatedSpecificationSourceValue specification)
                  (evaluatedSpecificationSource specification)
                  (originalSpecificationSourceSemantics source)
                  target
                  member)
            _ ->
              Left (AtlasMapFederationOperationUndecidable
                (NoAtlasMapFederationDecisionProcedure
                  AtlasMapFederationSpecification))
        DecisionRefuted ->
          Left
            (AtlasMapFederationOperationRefuted
              AtlasMapFederationSubfederationHasMissingMember)
        DecisionUndecidable ->
          Left
            (AtlasMapFederationOperationUndecidable
              (NoAtlasMapFederationDecisionProcedure
                AtlasMapFederationSubfederation))

specifiedValue
  :: Specifier
  -> InterpretedValue
  -> InterpretedTotalAtlasMap
  -> ValueSemantics
  -> InterpretedValue
  -> EvaluatedAtlasMapFederationMember
  -> InterpretedValue
specifiedValue specify sourceValue totalSource sourceCanonical target member =
  maybe id withDependentDeclarationFamily
    (specifyDependentDeclarationFamily specify sourceValue target member)
    (withValueSpecification
      (DirectSpecification
        EvaluatedSpecification
          { evaluatedSpecificationSourceValue = sourceValue
          , evaluatedSpecificationSource = totalSource
          , evaluatedSpecificationTarget = target
          , evaluatedSpecificationMember = member
          })
      (makeFederationMapValue
        (composedStructuralDatraType
          (map interpretedDatraType [sourceValue, target]))
        (valueSourceForm sourceValue)
        NoInsertion
        (interpretedTotalAtlasMapUnderlying totalSource)
        (interpretedAtlasMapFederation target)
        (NonTotalInterpretedMap UnknownInhabitation)
        DefinedInterpretedMapLength
        (SpecificationSemantics sourceCanonical (interpretedSemantics target))))

originalSpecificationSourceSemantics :: InterpretedValue -> ValueSemantics
originalSpecificationSourceSemantics value =
  case interpretedSemantics value of
    SpecificationSemantics source _ -> source
    AssignmentSemantics names _ givenValueSemantics ->
      DependentArgumentTypeSemantics
        (FixedIdentifierNameIdentity names)
        givenValueSemantics
        True
    semantics -> semantics
