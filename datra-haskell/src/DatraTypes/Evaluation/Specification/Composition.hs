-- | Specification for composite Atlas-map federations.
--
-- Every component is selected through 'selectFederationMember', so leaf
-- federation rules are lifted uniformly through sequences, concatenations,
-- and expansions.
module Evaluation.Specification.Composition
  ( selectFederationMember
  , decideStringNameOverlap
  , evaluatedStringNameImage
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..)
  )
import Control.Monad (foldM)
import BooleanType (DatraBoolean (..))
import Evaluation.Coalization (valueIsCoalition)
import Evaluation.Error (InterpretingError (..))
import Evaluation.Federation.Structure
  ( concatenationOperands
  , expansionOperands
  , sequenceOperands
  )
import Evaluation.Map (concatenateValues, makeAtlasMap)
import Evaluation.Identifier
  ( evaluatedIdentifierType
  , identifierNameFederationFor
  , privateSimpleIdentifier
  )
import Evaluation.Numerical
  ( complementedIntegerTypeIncludesInfinity )
import Evaluation.Specification.ArgumentativeMap qualified as ArgumentativeMap
import Evaluation.Specification.Decision
import Evaluation.Specification.Federation
  ( selectAtomicFederationMember
  )
import DatraTypes.Strings.Internal.Lang
  ( StringFederation (..)
  , langEmpty
  , langMember
  , stringFederationMember
  , stringFederationOverlap
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledTemplateEvidence (..)
  , compiledTemplateEvidence
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import DatraTypes.Strings.Value
  ( stringFederationOf
  , stringLanguageOf
  , valueProducesStrings
  , valueString
  )
import Evaluation.TypeFamily.Primitive qualified as Primitive
import Evaluation.Value

-- | Name images use the same concrete membership evidence as specification.
decideStringNameOverlap
  :: InterpretedValue -> InterpretedValue -> Decision (Maybe NonEmptyDatraString)
decideStringNameOverlap left right =
  mapDecision (\(witness, _, _) -> witness)
    (stringFederationOverlap
      (evaluatedStringNameImage left)
      (evaluatedStringNameImage right))

evaluatedStringNameImage :: InterpretedValue -> StringFederation EvaluatedAtlasMapFederationMember
evaluatedStringNameImage value =
  case stringFederationOf selectFederationMember value of
    Just federation -> federation
    Nothing -> StringFederation langEmpty (const DecisionRefuted)

-- | Select a total source map from any target federation. Atomic targets are
-- delegated to the leaf rule table; this module only supplies structural
-- recursion for federation constructors.
selectFederationMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectFederationMember source target
  | SkipForm sourcePayload <- interpretedForm source
  , SkipForm targetPayload <- interpretedForm target =
      selectFederationMember sourcePayload targetPayload
  | SkipForm _ <- interpretedForm source = DecisionRefuted
  | SkipForm _ <- interpretedForm target = DecisionRefuted
  | Just plan <- interpretedStringTemplate target
  , Just evidence <- compiledTemplateEvidence plan =
      case valueString source of
        Just key -> mapDecision EvaluatedStringTemplateMember
          (stringFederationMember (compiledTemplateImage evidence) key)
        Nothing -> DecisionRefuted
  | CoalizationForm sourceOperand <- interpretedForm source
  , CoalizationForm targetOperand <- interpretedForm target =
      selectFederationMember sourceOperand targetOperand
  | CoalizationForm targetOperand <- interpretedForm target =
      selectCoalizationMember source targetOperand
  | ArgumentativeMapForm members underlying <- interpretedForm target =
      ArgumentativeMap.selectArgumentativeMapMember
        selectFederationMember source members underlying
  | ArgumentativeMapForm _ underlying <- interpretedForm source =
      selectFederationMember underlying target
  | Just decision <- selectPrivateIdentifierMember source target = decision
  | AssignmentForm assignment <- interpretedForm source =
      selectFederationMember
        (evaluatedSpecificationSourceValue assignment)
        target
  | not (interpretedValueHasTotalMap source) = DecisionRefuted
  | Just dependent <- dependentSumView target =
      case evaluatedDependentSumSpecify dependent source of
        Right selected ->
          DecisionProved (EvaluatedDependentSumMember selected)
        Left (AtlasMapFederationOperationUndecidable _) ->
          DecisionUndecidable
        Left _ -> DecisionRefuted
  | PrimitiveTypeForm AnyPrimitive <- interpretedForm target =
      DecisionProved
        (EvaluatedCanonicalTypeMember (interpretedSemanticResult source))
  | PrimitiveTypeForm OrdinalPrimitive <- interpretedForm target =
      case Primitive.decidePrimitiveSubfederation source OrdinalPrimitive of
        DecisionProved () -> DecisionProved
          (EvaluatedCanonicalTypeMember (interpretedSemanticResult source))
        DecisionRefuted -> DecisionRefuted
        DecisionUndecidable -> DecisionUndecidable
  | otherwise =
      case selectIdentifierMember source target of
        Just decision -> decision
        Nothing ->
          case interpretedForm target of
            EitherForm alternatives ->
              selectEitherMember source alternatives
            _ ->
              case stringLanguageOf target of
                Just targetLang ->
                  case valueString source of
                    Just key ->
                      mapDecision
                        (const (EvaluatedSingletonAtlasMapMember (interpretedSemanticResult source)))
                        (langMember targetLang key)
                    Nothing -> DecisionRefuted
                Nothing ->
                  case selectAtomicFederationMember source target of
                    Just decision -> decision
                    Nothing ->
                      case interpretedAtlasMapFederation target of
                        SequentialAtlasMapFederation _ ->
                          selectSequentialMember source target
                        ConcatenatedAtlasMapFederation _ _ ->
                          selectConcatenatedMember source target
                        ExpansionAtlasMapFederation _ _ ->
                          selectExpansionMember source target
                        CoalizedAtlasMapFederation _ -> DecisionUndecidable
                        SingletonAtlasMapFederation _ -> DecisionUndecidable
                        PrimitiveAtlasMapFederation _ -> DecisionUndecidable

selectEitherMember
  :: InterpretedValue
  -> EvaluatedEither
  -> Decision EvaluatedAtlasMapFederationMember
selectEitherMember source alternatives =
  decideAny
    [ mapDecision
        (EvaluatedEitherMember DatraFalse)
        (selectFederationMember source (evaluatedEitherLeft alternatives))
    , mapDecision
        (EvaluatedEitherMember DatraTrue)
        (selectFederationMember source (evaluatedEitherRight alternatives))
    ]

selectIdentifierMember
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectIdentifierMember source target =
  case interpretedForm target of
    SpecificationForm specification ->
      selectIdentifierMember
        source
        (evaluatedSpecificationTarget specification)
    AssignmentForm specification ->
      selectIdentifierMember
        source
        (evaluatedSpecificationTarget specification)
    _ -> selectDirectIdentifierMember source target

-- A private regular-map name may be omitted, but a supplied name remains
-- structural and must match. Argumentative maps handle relabeling before reaching
-- this rule.
selectPrivateIdentifierMember
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectPrivateIdentifierMember source target =
  case (evaluatedIdentifierType source, evaluatedIdentifierType target) of
    (Just sourceIdentifier, Just targetIdentifier)
      | privateSimpleIdentifier sourceIdentifier
          || privateSimpleIdentifier targetIdentifier ->
              Just (selectMatchingIdentifierMember
                sourceIdentifier targetIdentifier)
    (Nothing, Just targetIdentifier)
      | privateSimpleIdentifier targetIdentifier ->
          Just (mapDecision
            (EvaluatedDependentArgumentTypeMember Nothing)
            (selectFederationMember source
              (evaluatedIdentifierUnderlying targetIdentifier)))
    (Just sourceIdentifier, Nothing)
      | privateSimpleIdentifier sourceIdentifier ->
          Just (selectFederationMember
            (evaluatedIdentifierUnderlying sourceIdentifier) target)
    _ -> Nothing

selectDirectIdentifierMember
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectDirectIdentifierMember source target =
  case (evaluatedIdentifierType source, evaluatedIdentifierType target) of
    (Just sourceIdentifier, Just targetIdentifier) ->
      Just (selectMatchingIdentifierMember sourceIdentifier targetIdentifier)
    _ -> Nothing

selectMatchingIdentifierMember
  :: EvaluatedDependentArgumentType
  -> EvaluatedDependentArgumentType
  -> Decision EvaluatedAtlasMapFederationMember
selectMatchingIdentifierMember sourceIdentifier targetIdentifier =
  case selectFederationMember sourceUnderlying targetUnderlying of
    DecisionProved underlyingMember ->
      case (evaluatedIdentifierNameRule sourceIdentifier, evaluatedIdentifierNameRule targetIdentifier) of
        (LiteralIdentifierName sourceName, LiteralIdentifierName targetName)
          | sourceName == targetName -> DecisionProved
              (EvaluatedDependentArgumentTypeMember Nothing underlyingMember)
          | otherwise -> DecisionRefuted
        _ ->
          case identifierNameFederationFor targetIdentifier sourceUnderlying of
            Right targetName ->
              mapDecision (\nameMember -> EvaluatedDependentArgumentTypeMember
                (Just nameMember) underlyingMember)
                (selectFederationMember (evaluatedIdentifierName sourceIdentifier) targetName)
            _ -> DecisionUndecidable
    DecisionRefuted -> DecisionRefuted
    DecisionUndecidable -> DecisionUndecidable
  where
    sourceUnderlying = evaluatedIdentifierUnderlying sourceIdentifier
    targetUnderlying = evaluatedIdentifierUnderlying targetIdentifier

selectSequentialMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectSequentialMember source target =
  case (sourceComponents, sequenceOperands target) of
    (Just sourceMembers, Just targetMembers) ->
      mapDecision
        EvaluatedSequentialAtlasMapMember
        (selectSequenceMembers sourceMembers targetMembers)
    _ -> DecisionRefuted
  where
    -- Canonical strings may present concrete components by concatenation.
    -- Match the retained operand boundaries against the target sequence;
    -- do not flatten a nested ordered map into its enclosing components.
    sourceComponents =
      case sequenceOperands source of
        Just members -> Just members
        Nothing ->
          case interpretedForm source of
            ConcatenatedMapForm _ _ -> Just (concatenationOperands source)
            _ -> Just [source]

-- A coalized target is one federation position even when its carrier was
-- constructed from several pages. Complemented integer families are the one
-- source-defined carrier whose concrete values do not retain that page shape;
-- recognize them once at the coalization boundary instead of teaching every
-- sequence/argument consumer how to split negative integers.
selectCoalizationMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectCoalizationMember source operand =
  case complementedIntegerTypeIncludesInfinity
      (interpretedSemantics operand) of
    Just includesInfinity ->
      case coalizedIntegerSource source of
        Just PositiveInfinity
          | not includesInfinity -> DecisionRefuted
        Just NegativeInfinity
          | not includesInfinity -> DecisionRefuted
        Just _ -> DecisionProved
          (EvaluatedSingletonAtlasMapMember
            (interpretedSemanticResult source))
        Nothing -> selectOrdinaryCoalition
    Nothing -> selectOrdinaryCoalition
  where
    selectOrdinaryCoalition
      | sourceRetainsCarrierBoundary =
          selectFederationMember source operand
      | otherwise = DecisionRefuted
    sourceRetainsCarrierBoundary =
      valueIsCoalition source
        || valueProducesStrings source
        -- Coalization keeps a semicolon sequence as one positional value, but
        -- a comma concatenation still denotes the union of its carriers. This
        -- is how @from 0 to Infinity@ admits both its finite range and limit.
        || case interpretedForm operand of
          ConcatenatedMapForm _ _ -> True
          _ -> False
        || case interpretedForm source of
          SequentialMapForm -> True
          ExpansionMapForm _ _ -> True
          ConcatenatedMapForm _ _ -> True
          MapForm -> True
          _ -> False

coalizedIntegerSource :: InterpretedValue -> Maybe IntegerLimit
coalizedIntegerSource source =
  case interpretedInteger source of
    Just integer -> Just (FiniteInteger integer)
    Nothing ->
      case interpretedSemanticResult source of
        CanonicalIntegerLimit limit -> Just limit
        _ -> Nothing

selectSequenceMembers
  :: [InterpretedValue]
  -> [InterpretedValue]
  -> Decision [EvaluatedAtlasMapFederationMember]
selectSequenceMembers [] [] = DecisionProved []
selectSequenceMembers _ [] = DecisionRefuted
selectSequenceMembers sources (target : remainingTargets) =
  decideAny (consumeSource <> consumeUnit)
  where
    consumeSource = case sources of
      [] -> []
      source : remainingSources ->
        [ prependDecision
            (selectFederationMember source target)
            (selectSequenceMembers remainingSources remainingTargets)
        ]
    consumeUnit =
      [ prependDecision
          (selectFederationMember (makeAtlasMap 0 []) target)
          (selectSequenceMembers sources remainingTargets)
      ]

selectExpansionMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectExpansionMember source target =
  case (expansionOperands source, expansionOperands target) of
    (Just (sourceLeft, sourceRight), Just (targetLeft, targetRight)) ->
      combineExpansionDecisions
        (selectFederationMember sourceLeft targetLeft)
        (selectFederationMember sourceRight targetRight)
    _ -> DecisionRefuted

selectConcatenatedMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectConcatenatedMember source target =
  decideAny (memberDecisions <> [partitionDecision])
  where
    targetMembers = concatenationOperands target
    memberDecisions =
      [ mapDecision
          (EvaluatedConcatenatedAtlasMapMember . (: []))
          (selectFederationMember source member)
      | member <- targetMembers
      ]
    partitionDecision =
      mapDecision
        EvaluatedConcatenatedAtlasMapMember
        (selectConcatenationPartitions
          (concatenationOperands source)
          targetMembers)

selectConcatenationPartitions
  :: [InterpretedValue]
  -> [InterpretedValue]
  -> Decision [EvaluatedAtlasMapFederationMember]
selectConcatenationPartitions [] [] = DecisionProved []
selectConcatenationPartitions _ [] = DecisionRefuted
selectConcatenationPartitions sourceMembers (target : remainingTargets) =
  decideAny (consumeSource <> consumeUnit)
  where
    consumeSource =
      [ case concatenateGroup prefix of
          Nothing -> DecisionRefuted
          Just sourceGroup ->
            prependDecision
              (selectFederationMember sourceGroup target)
              (selectConcatenationPartitions suffix remainingTargets)
      | prefixLength <- [1 .. maximumPrefixLength]
      , let (prefix, suffix) = splitAt prefixLength sourceMembers
      ]
    consumeUnit =
      [ prependDecision
          (selectFederationMember (makeAtlasMap 0 []) target)
          (selectConcatenationPartitions sourceMembers remainingTargets)
      ]
    maximumPrefixLength = length sourceMembers

concatenateGroup :: [InterpretedValue] -> Maybe InterpretedValue
concatenateGroup [] = Nothing
concatenateGroup (first : rest) =
  either (const Nothing) Just (foldM concatenateValues first rest)

combineExpansionDecisions
  :: Decision EvaluatedAtlasMapFederationMember
  -> Decision EvaluatedAtlasMapFederationMember
  -> Decision EvaluatedAtlasMapFederationMember
combineExpansionDecisions
    (DecisionProved left)
    (DecisionProved right) =
      DecisionProved (EvaluatedExpansionAtlasMapMember left right)
combineExpansionDecisions DecisionRefuted _ = DecisionRefuted
combineExpansionDecisions _ DecisionRefuted = DecisionRefuted
combineExpansionDecisions _ _ = DecisionUndecidable
