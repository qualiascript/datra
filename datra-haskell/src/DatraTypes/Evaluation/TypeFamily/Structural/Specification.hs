-- | Specification rules owned by structural Datra types.
module Evaluation.TypeFamily.Structural.Specification
  ( specifyStructural
  ) where

import Control.Monad (foldM)
import DatraLanguage.SlotIndex (zipExact)
import DatraTypes.Strings.Internal.Lang
  ( nonEmptyLangIsSubset
  , nonEmptyLangLiteral
  , nonEmptyLangSingleLiteral
  )
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)
import Evaluation.Arguments (argumentAlternatives)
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
  , FunctionFailure (ExpectedFunctionType)
  , InterpretingError (..)
  )
import Evaluation.Federation.Structure (concatenationOperands)
import Evaluation.Identifier
  ( decideDeclarationHeadSubfederation
  , declarationTargetPayloadFor
  , evaluatedDeclarationValue
  , makeAssignedDeclarationValue
  )
import Evaluation.Map (concatenateValues)
import Evaluation.Namespace
  ( specifyDependentDeclarationFamily
  , unionDependentDeclarationFamilies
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
      case exactValueForm target of
        Just (DependentDeclarationValueForm targetDecl) ->
          specifyIntoDeclaration specify decideSubfederation source target targetDecl
        Just (ConcatenatedMapForm _ _)
          | Just result <- specifyPointwiseConcatenation specify source target ->
              result
        _ -> specifyNonDeclarationTarget specify decideSubfederation source target

specifyIntoDeclaration
  :: Specifier
  -> SubfederationDecider
  -> InterpretedValue
  -> InterpretedValue
  -> EvaluatedDependentDeclarationValue
  -> Either InterpretingError InterpretedValue
specifyIntoDeclaration specify decideSubfederation source target targetDecl =
  case valueView source of
    ExactValue (DependentDeclarationValueForm sourceDecl)
      | Just assignedVal <- declarationAssignedValue sourceDecl ->
          -- Widening an already-assigned declaration @a : T1 := v@ / @a? : T1 := v@.
          case decideDeclarationHeadSubfederation sourceDecl targetDecl of
            DecisionRefuted -> Left (AtlasMapFederationOperationRefuted
              AtlasMapFederationSubfederationHasMissingMember)
            DecisionUndecidable -> Left (AtlasMapFederationOperationUndecidable
              (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSubfederation))
            DecisionProved () -> do
              targetBody <- declarationTargetPayloadFor sourceDecl targetDecl
              case decideSubfederation (declarationBodyValue sourceDecl) targetBody of
                DecisionProved () ->
                  case declarationAssignedValue targetDecl of
                    Just _ -> specifyTotalAtlasMap specify source target
                    Nothing -> do
                      specifiedVal <- specify assignedVal targetBody
                      pure (makeAssignedDeclarationValue
                        (evaluatedDeclHead targetDecl)
                        (evaluatedDeclBody targetDecl)
                        assignedVal
                        specifiedVal)
                DecisionRefuted -> Left (AtlasMapFederationOperationRefuted
                  AtlasMapFederationSubfederationHasMissingMember)
                DecisionUndecidable -> Left (AtlasMapFederationOperationUndecidable
                  (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSubfederation))
      | interpretedValueHasTotalMap source ->
          -- Total unassigned declaration @a := v@ into declaration target.
          case declarationAssignedValue targetDecl of
            Just _ -> specifyTotalAtlasMap specify source target
            Nothing ->
              case decideDeclarationHeadSubfederation sourceDecl targetDecl of
                DecisionRefuted -> Left (AtlasMapFederationOperationRefuted
                  AtlasMapFederationSpecificationHasNoMatchingMember)
                DecisionUndecidable -> Left (AtlasMapFederationOperationUndecidable
                  (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSpecification))
                DecisionProved () -> do
                  targetBody <- declarationTargetPayloadFor sourceDecl targetDecl
                  let rawPayload = declarationEffectivePayload sourceDecl
                  specifiedVal <- specify rawPayload targetBody
                  pure (makeAssignedDeclarationValue
                    (evaluatedDeclHead targetDecl)
                    (evaluatedDeclBody targetDecl)
                    rawPayload
                    specifiedVal)
      | otherwise ->
          -- Non-total declaration federation (e.g. @a : (0..2) ~> a : (0..4)@).
          case decideSubfederation source target of
            DecisionProved () -> Right (withSpecificationTargetEvidence target source)
            DecisionRefuted -> Left (AtlasMapFederationOperationRefuted
              AtlasMapFederationSubfederationHasMissingMember)
            DecisionUndecidable -> Left (AtlasMapFederationOperationUndecidable
              (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSubfederation))
    ExactValue _
      | interpretedValueHasTotalMap source
      , Nothing <- declarationAssignedValue targetDecl
      , declarationIsOptional targetDecl || isPrivateTarget -> do
          -- Unnamed total value into an unassigned optional or private declaration
          -- (e.g. @5 ~> (a? : Nat)@ produces @a? : Nat := 5@).
          specifiedVal <- specify source (declarationBodyValue targetDecl)
          pure (makeAssignedDeclarationValue
            (evaluatedDeclHead targetDecl)
            (evaluatedDeclBody targetDecl)
            source
            specifiedVal)
    _ -> specifyNonDeclarationTarget specify decideSubfederation source target
  where
    isPrivateTarget = maybe False namedSlotIsPrivate (ruleValue (evaluatedDeclHead targetDecl))

-- | Pointwise specification into a concatenation of declaration targets
-- (e.g. @(12, b := 23) ~> (a? : Int, b? : Int)@ -> @a? : Int := 12, b? : Int := 23@).
specifyPointwiseConcatenation
  :: Specifier
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (Either InterpretingError InterpretedValue)
specifyPointwiseConcatenation specify source target = do
  let targetMembers = concatenationOperands target
  if all (maybe False (const True) . evaluatedDeclarationValue) targetMembers
    then do
      sourceMembers <- case exactValueForm source of
        Just (ConcatenatedMapForm _ _) -> Just (concatenationOperands source)
        Just (SequentialMapForm members) -> Just members
        _ -> Nothing
      pairs <- zipExact sourceMembers targetMembers
      Just $ do
        specified <- traverse (uncurry specify) pairs
        case specified of
          first : rest -> foldM concatenateValues first rest
          [] -> Right source
    else Nothing

specifyNonDeclarationTarget
  :: Specifier
  -> SubfederationDecider
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyNonDeclarationTarget specify decideSubfederation source target =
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
    ExactValue form -> case form of
      ArgumentativeMapForm _ underlying ->
        specifyFamily specify source (argumentAlternatives underlying) target
      EitherForm _ ->
        specifyFamily specify source (argumentAlternatives source) target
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
    Just (EitherForm _) ->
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
  let family = unionDependentDeclarationFamilies (\l r -> Right l <|> Right r)
        (map interpretedDependentDeclarationFamily specified)
  pure
    (maybe id withDependentDeclarationFamily family
      (makeSpecifiedValue
        (FederationSpecification source target specified)
        (valueSourceForm source)
        emptyInterpretedMap
        (interpretedAtlasMapFederation target)
        (SpecificationSemantics
          (interpretedSemantics source) (interpretedSemantics target))))
  where
    (<|>) :: Either a b -> Either a b -> Either a b
    Right x <|> _ = Right x
    Left _ <|> y = y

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
    DependentDeclarationSemantics _ (IdentifierExpressionSemantics lit) Nothing _ _ _ ->
      Just (nonEmptyLangLiteral lit)
    DependentDeclarationSemantics _ (IdentifierFederationSemantics names) Nothing _ _ _ ->
      Just names
    SpecificationSemantics source target -> do
      sourceNames <- identifierNamesFromSemantics source
      targetNames <- identifierNamesFromSemantics target
      case nonEmptyLangIsSubset sourceNames targetNames of
        DecisionProved () -> Just sourceNames
        _ -> Nothing
    _ -> Nothing

specifyTotalAtlasMap
  :: Specifier
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyTotalAtlasMap specify source target = do
  _ <- maybe
    (Left (ExpectedTotalAtlasMap (interpretedValueKind source)))
    Right
    (interpretedTotalAtlasMap source)
  case selectFederationMember source target of
    DecisionProved member -> do
      let selectedSource = case member of
            EvaluatedArgumentativeMapMember prepared _ -> prepared
            _ -> source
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
    (makeSpecifiedValue
      (DirectSpecification
        EvaluatedSpecification
          { evaluatedSpecificationSourceValue = sourceValue
          , evaluatedSpecificationSource = totalSource
          , evaluatedSpecificationTarget = target
          , evaluatedSpecificationMember = member
          })
      (valueSourceForm sourceValue)
      (interpretedTotalAtlasMapUnderlying totalSource)
      (interpretedAtlasMapFederation target)
      (SpecificationSemantics sourceCanonical (interpretedSemantics target)))

originalSpecificationSourceSemantics :: InterpretedValue -> ValueSemantics
originalSpecificationSourceSemantics value =
  case interpretedSemantics value of
    SpecificationSemantics source _ -> source
    semantics -> semantics
