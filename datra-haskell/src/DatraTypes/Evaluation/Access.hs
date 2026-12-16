-- | Checked access through an evaluated insertion capability.
module Evaluation.Access
  ( namedAccessValue
  , accessValues
  ) where

import DatraOrdinal
  ( finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omegaPower
  , ordinalLT
  )
import Data.Bifunctor qualified as Bifunctor
import Control.Monad (foldM)
import Evaluation.Error
  ( InterpretingError (..)
  , NameOverlap (..)
  , NamedAccessFailure (..)
  )
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Access.Composition
  ( FederationAccess (..)
  , accessMapFor
  , decideFederationAccess
  )
import Evaluation.Access.Federation (requireInsertion)
import Evaluation.Coalization
  ( coalizeMapMemberAt
  , coalizeValue
  , valueIsCoalition
  )
import Evaluation.Access.Specification
  ( accessSpecification
  , specificationTargetPresentation
  )
import Evaluation.Access.Identifier (accessDependentArgumentType)
import Evaluation.Identifier (simpleIdentifierName)
import Evaluation.Map
  ( concatenateValues
  , makeAtlasExpansion
  , makeAtlasMap
  )
import DatraTypes.Strings.Value (accessStringValue, emptyStringValue)
import Evaluation.Construction (makeExplicit, makeFormulation)
import Evaluation.Numerical (requireIntegerLimit)
import Evaluation.Access.RangeSelection
  ( AccessSource (..)
  , DescribedRange (..)
  , accessSelection
  , accessSource
  , clippableSelectionRange
  , clipDescribedRangeToOrderType
  , describedRangeSemantics
  , evaluatedDescribedRange
  , pureOmegaPowerLevel
  , rangeAccessDescriptions
  )
import Evaluation.Range qualified as RangeEvaluation
import Evaluation.Value
import Evaluation.Arguments
  ( argumentAlternatives
  , makeArgumentativeMap
  , makeDistinctUnion
  )
import Evaluation.Specification (specifyValues)
import MapOperators.AccessOperator
  ( validateAccessSelection )
import Numeric.Natural (Natural)
import SuperEllipsisInsertion
  ( someSuperEllipsisInsertionOrderType
  , someSuperEllipsisInsertionPositionAt
  , someSuperEllipsisInsertionRank
  )
import SuperEllipsisRange qualified as Range

accessValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessValues mapValue insertionValue =
  case requireIntegerLimit insertionValue of
    Right PositiveInfinity ->
      accessValues mapValue (makeExplicit ComputedOrigin (omegaPower 1))
    _ -> accessUncoerced mapValue insertionValue

accessUncoerced
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessUncoerced mapValue insertionValue =
  if isWholeSourceSelector insertionValue
    then Right mapValue
    else case interpretedForm insertionValue of
      SequentialMapForm ->
        accessMappedMembers makeAtlasMap mapValue insertionValue
      MapForm ->
        accessMappedMembers makeAtlasMap mapValue insertionValue
      ExpansionMapForm left right -> do
        selectedLeft <- accessValues mapValue left
        selectedRight <- accessValues mapValue right
        pure
          (makeAtlasExpansion
            (interpretedMapPageCardinality (interpretedMap insertionValue))
            [selectedLeft, selectedRight])
      ConcatenatedMapForm left right -> do
        selectedLeft <- accessValues mapValue left
        selectedRight <- accessValues mapValue right
        concatenateValues selectedLeft selectedRight
      RangeConcatenationForm ranges _ ->
        accessRangeConcatenation mapValue insertionValue ranges
      ArgumentativeMapForm members _ ->
        traverse (accessValues mapValue) members >>= makeArgumentativeMap
      _ -> accessSingleValue mapValue insertionValue

isWholeSourceSelector :: InterpretedValue -> Bool
isWholeSourceSelector value =
  case clippableSelectionRange value of
    Just valueRange ->
      let description = rangeDescription valueRange
      in Range.describedRangeStart description == finiteOrdinal 0
          && Range.describedRangeTarget description == Range.PlusSign
    Nothing -> False

accessRangeConcatenation
  :: InterpretedValue
  -> InterpretedValue
  -> [EvaluatedRange]
  -> Either InterpretingError InterpretedValue
accessRangeConcatenation mapValue insertionValue ranges = do
  -- Reject overlap and other invalid concatenations before source-dependent
  -- clipping can erase the counterexample.
  _ <- requireInsertion insertionValue
  selected <-
    traverse
      (accessValues mapValue . RangeEvaluation.interpretedRangeValue)
      ranges
  case selected of
    first : remaining -> foldM concatenateValues first remaining
    [] -> Right (makeAtlasMap 0 [])

-- A map of selectors preserves the map's own structure. In particular,
-- @source[first; rest]@ is a two-page map whose second page may itself be a
-- map; it is not the flattened insertion denoted by @source[first, rest]@.
accessMappedMembers
  :: (Natural -> [InterpretedValue] -> InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessMappedMembers build mapValue selectors = do
  finite <- finiteMapValuesChecked selectors
  case finite of
    Nothing -> accessSingleValue mapValue selectors
    Just members -> do
      let cardinality = interpretedMapPageCardinality (interpretedMap selectors)
      selected <- traverse (accessValues mapValue) members
      pure
        (build cardinality
          (zipWith (preserveSelectorBoundary cardinality) members selected))

preserveSelectorBoundary
  :: Natural
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
preserveSelectorBoundary outerCardinality selector selected =
  case clippableSelectionRange selector of
    Just _ -> coalizeValue selected
    Nothing -> coalizeMapMemberAt outerCardinality selected

accessSingleValue
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessSingleValue mapValue insertionValue =
  case interpretedForm mapValue of
    DependentSumForm dependent
      | Just access <- evaluatedDependentSumAccess dependent ->
          access insertionValue
    EitherForm alternatives ->
      let members =
            [ evaluatedEitherLeft alternatives
            , evaluatedEitherRight alternatives
            ]
          attempts =
            [ accessValues member insertionValue
            | member <- members
            , not (isEmptyMap member && not (isEmptyMap insertionValue))
            ]
      in case [value | Right value <- attempts] of
        [] -> case attempts of
          Left failure : _ -> Left failure
          _ -> accessFederationValues mapValue insertionValue
        values -> makeDistinctUnion values
    ArgumentativeMapForm _ underlying ->
      traverse (`accessValues` insertionValue) (argumentAlternatives underlying)
        >>= makeDistinctUnion
    FederationSpecificationForm _ _ branches -> do
      selected <- traverse (`accessValues` insertionValue) branches
      source <- makeDistinctUnion (map specificationSource selected)
      target <- makeDistinctUnion (map specificationTarget selected)
      specifyValues source target
    SpecificationForm specification ->
      accessSpecification accessValues specification insertionValue
    AssignmentForm specification ->
      accessSpecification accessValues specification insertionValue
    DependentArgumentTypeForm identifier ->
      accessDependentArgumentType mapValue identifier insertionValue
    _ -> accessFederationValues mapValue insertionValue

specificationSource :: InterpretedValue -> InterpretedValue
specificationSource value =
  case interpretedForm value of
    SpecificationForm specification -> evaluatedSpecificationSourceValue specification
    AssignmentForm specification -> evaluatedSpecificationSourceValue specification
    _ -> value

specificationTarget :: InterpretedValue -> InterpretedValue
specificationTarget value =
  case interpretedForm value of
    SpecificationForm specification -> evaluatedSpecificationTarget specification
    AssignmentForm specification -> evaluatedSpecificationTarget specification
    _ -> value

accessFederationValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessFederationValues mapValue insertionValue =
  case decideFederationAccess mapValue insertionValue of
    Left rejection -> Left rejection
    Right (NaturalRangeFederationAccess sourceRange selectionRange) ->
      accessNaturalRanges mapValue sourceRange selectionRange
    Right (NaturalRangeSelectionAccess naturalRange) ->
      accessNaturalRange mapValue naturalRange
    Right (ClippedRangeFederationAccess selectionRange) -> do
      selected <- accessClippedRange mapValue selectionRange
      naturalRangeAccessResult selected
    Right (ClippedRangeSelectionAccess selectionRange) ->
      accessClippedRange mapValue selectionRange
    Right EmptyFederationAccess -> emptySliceResult mapValue
    Right (SingletonFederationAccess insertion) ->
      case interpretedForm mapValue of
        NonEmptyStringForm text -> accessStringValue text insertion
        _ -> accessSingleton mapValue insertionValue insertion

emptySliceResult :: InterpretedValue -> Either InterpretingError InterpretedValue
emptySliceResult mapValue = case interpretedForm mapValue of
  NonEmptyStringForm _ -> Right emptyStringValue
  _ | isEmptyMap mapValue
    , interpretedValuePresentation mapValue == interpretedValuePresentation emptyStringValue ->
      Right emptyStringValue
  _ -> finishAccess mapValue emptyInterpretedMap

accessSingleton
  :: InterpretedValue
  -> InterpretedValue
  -> SomeSuperEllipsisInsertion
  -> Either InterpretingError InterpretedValue
accessSingleton mapValue insertionValue insertion = do
  selected <- accessMap (accessMapFor mapValue) insertion
  let source = accessSource mapValue
  case accessSelection insertionValue of
    Just selectionRanges
      | not (valueIsCoalition mapValue)
          && (sourceIsRangeLike source
          || naturalAtOrdinal
              (someSuperEllipsisInsertionOrderType insertion) == Nothing) ->
        finishStaticAccess mapValue selected source selectionRanges
    _ -> finishAccess mapValue selected

accessNaturalRanges
  :: InterpretedValue
  -> EvaluatedNaturalRange
  -> EvaluatedNaturalRange
  -> Either InterpretingError InterpretedValue
accessNaturalRanges mapValue _ selectionRange = do
  selected <- accessNaturalRange mapValue selectionRange
  naturalRangeAccessResult selected

naturalRangeAccessResult
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
naturalRangeAccessResult selected =
  case interpretedSemantics selected of
    MapSemantics 0 _ -> Right selected
    ExplicitSemantics _ value ->
      case naturalAtOrdinal value of
        Just natural -> RangeEvaluation.naturalRangeValue natural natural
        Nothing -> Right selected
    RangeSemantics description ->
      case naturalAtOrdinal (Range.describedRangeStart description) of
        Nothing -> Right selected
        Just start ->
          case Range.describedRangeTarget description of
            Range.PlusSign ->
              RangeEvaluation.naturalRangeUpwardsValue start
            Range.MinusSign ->
              RangeEvaluation.naturalRangeValue start 0
            Range.GivenTarget boundary ->
              case naturalAtOrdinal boundary of
                Nothing -> Right selected
                Just targetBoundary
                  | ordinalLT
                      (Range.describedRangeStart description)
                      boundary ->
                      RangeEvaluation.naturalRangeValue
                        start (targetBoundary - 1)
                  | otherwise ->
                      RangeEvaluation.naturalRangeValue
                        start (targetBoundary + 1)
    _ -> Right selected

accessNaturalRange
  :: InterpretedValue
  -> EvaluatedNaturalRange
  -> Either InterpretingError InterpretedValue
accessNaturalRange mapValue (EvaluatedNaturalRange valueRange) =
  accessClippedRange
    mapValue
    (naturalRangeAsEvaluatedRange (EvaluatedNaturalRange valueRange))

accessClippedRange
  :: InterpretedValue
  -> EvaluatedRange
  -> Either InterpretingError InterpretedValue
accessClippedRange mapValue selectionRange =
  case clipDescribedRangeToOrderType
      (interpretedMapFinalOrderType (accessMapFor mapValue))
      (evaluatedDescribedRange selectionRange) of
    Nothing -> emptySliceResult mapValue
    Just clipped -> do
      clippedRange <-
        RangeEvaluation.makeEvaluatedRangeAtWithPolicy
          (describedRangeAccessPolicy clipped)
          (describedRangeLevel clipped)
          (Range.describedRangeStart
            (describedRangeDescription clipped))
          (Range.describedRangeTarget
            (describedRangeDescription clipped))
      accessWithRange mapValue clippedRange

accessWithRange
  :: InterpretedValue
  -> EvaluatedRange
  -> Either InterpretingError InterpretedValue
accessWithRange mapValue selectionRange =
  case interpretedForm mapValue of
    NonEmptyStringForm text ->
      accessStringValue text (rangeInsertion selectionRange)
    _ -> do
      selected <-
        accessMap
          (accessMapFor mapValue)
          (rangeInsertion selectionRange)
      let source = accessSource mapValue
      if not (valueIsCoalition mapValue)
          && (sourceIsRangeLike source
            || naturalAtOrdinal
                (interpretedMapFinalOrderType selected) == Nothing)
        then
          finishStaticAccess
            mapValue
            selected
            source
            [evaluatedDescribedRange selectionRange]
        else finishAccess mapValue selected

finishStaticAccess
  :: InterpretedValue
  -> InterpretedMap
  -> AccessSource
  -> [DescribedRange]
  -> Either InterpretingError InterpretedValue
finishStaticAccess mapValue selected source selectionRanges =
  case sourceFormulationLevel source
      >> pureOmegaPowerLevel (interpretedMapFinalOrderType selected) of
    Just level ->
      Right
        (formulationAccessResult
          (hasTotalAtlasMap mapValue) selected level)
    Nothing -> do
      result <-
        rangeAccessResult
          (hasTotalAtlasMap mapValue)
          selected
          (rangeAccessDescriptions
            (sourceDescribedRanges source)
            selectionRanges)
      maybe (finishAccess mapValue selected) Right result

formulationAccessResult
  :: Bool
  -> InterpretedMap
  -> Natural
  -> InterpretedValue
formulationAccessResult sourceIsTotal selected level =
  makeSingletonInterpretedValue
    (interpretedDatraType template)
    (interpretedForm template)
    (interpretedInsertionCapability template)
    resultMap
    (if sourceIsTotal then TotalInterpretedMap else NonTotalInterpretedMap)
    semantics
  where
    template = makeFormulation level
    semantics = FormulationSemantics level
    resultMap = selected { interpretedMapComponents = [semantics] }

finishAccess
  :: InterpretedValue
  -> InterpretedMap
  -> Either InterpretingError InterpretedValue
finishAccess mapValue selected = do
  materialized <- case naturalAtOrdinal
      (interpretedMapFinalOrderType selected) of
    Just cardinality -> selectedValueList cardinality
    Nothing -> Right Nothing
  let semantics =
        MapSemantics
          (interpretedMapPageCardinality selected)
          (interpretedMapComponents selected)
      ordinaryResult =
        case materialized of
          Just values ->
            makeAtlasMap
              (interpretedMapPageCardinality selected)
              values
          Nothing -> fallbackResult
      fallbackResult =
        makeSingletonInterpretedValue
          structuralDatraType
          MapForm
          NoInsertion
          selected
          (if hasTotalAtlasMap mapValue
            then TotalInterpretedMap
            else NonTotalInterpretedMap)
          semantics
  pure ordinaryResult
  where
    selectedValueList cardinality =
      fmap sequence . traverse
        (interpretedMapValueAtChecked selected . finiteOrdinal)
        $ naturalsBelow cardinality

rangeAccessResult
  :: Bool
  -> InterpretedMap
  -> [DescribedRange]
  -> Either InterpretingError (Maybe InterpretedValue)
rangeAccessResult _ _ [] = Right Nothing
rangeAccessResult sourceIsTotal selected describedRanges = do
  ranges <- traverse makeRange describedRanges
  let insertionCapability =
        RangeEvaluation.concatenateRangeCapability ranges
      semanticComponents = map describedRangeSemantics describedRanges
      (rangeForm, resultCapability, semantics) =
        case insertionCapability of
          RejectedInsertion _ ->
            ( MapForm
            , NoInsertion
            , MapSemantics
                (interpretedMapPageCardinality selected)
                semanticComponents
            )
          _ ->
            ( case ranges of
                [valueRange] -> RangeForm valueRange
                _ -> RangeConcatenationForm ranges Nothing
            , insertionCapability
            , case semanticComponents of
                [component] -> component
                _ -> RangeConcatenationSemantics descriptions
            )
  pure . Just $
    makeSingletonInterpretedValue
      structuralDatraType
      rangeForm
      resultCapability
      (selected { interpretedMapComponents = [semantics] })
      (if sourceIsTotal then TotalInterpretedMap else NonTotalInterpretedMap)
      semantics
  where
    descriptions = map describedRangeDescription describedRanges
    makeRange described =
      RangeEvaluation.makeEvaluatedRangeAtWithPolicy
        (describedRangeAccessPolicy described)
        (describedRangeLevel described)
        (Range.describedRangeStart (describedRangeDescription described))
        (Range.describedRangeTarget (describedRangeDescription described))

hasTotalAtlasMap :: InterpretedValue -> Bool
hasTotalAtlasMap = interpretedValueHasTotalMap

accessMap
  :: InterpretedMap
  -> SomeSuperEllipsisInsertion
  -> Either InterpretingError InterpretedMap
accessMap sourceMap insertion
  | insertionOrderType == finiteOrdinal 0 = Right emptyInterpretedMap
  | otherwise = do
      Bifunctor.first AccessRejected
        (validateAccessSelection
          rankOrderType
          insertionOrderType
          sourceOrderType
          (someSuperEllipsisInsertionPositionAt insertion))
      let selectedValues =
            OrdinalOrderedValues insertionOrderType $ \position -> do
              selectedPosition <-
                someSuperEllipsisInsertionPositionAt insertion position
              ordinalOrderedValueAt sourceValues selectedPosition
          selectedValueAt position =
            case someSuperEllipsisInsertionPositionAt insertion position of
              Nothing -> Right Nothing
              Just selectedPosition ->
                interpretedMapValueAtChecked sourceMap selectedPosition
          components = selectedComponents selectedValues insertionOrderType
      Right (InterpretedMap 2 selectedValues selectedValueAt components)
  where
    sourceValues = interpretedMapFinalValues sourceMap
    sourceOrderType = ordinalOrderedValuesOrderType sourceValues
    insertionOrderType = someSuperEllipsisInsertionOrderType insertion
    rankOrderType = omegaPower (someSuperEllipsisInsertionRank insertion)

    selectedComponents selectedValues orderType =
      case naturalAtOrdinal orderType of
        -- Infinite selections are reconstructed symbolically by accessValues.
        Nothing -> []
        Just cardinality ->
          concatMap
            (maybe []
              (interpretedMapComponents . interpretedMap)
              . ordinalOrderedValueAt selectedValues
              . finiteOrdinal)
            (naturalsBelow cardinality)

-- | Select a named page without discarding its identifier or specification.
-- Inspect argumentative-map slots directly: permutation expansion is unnecessary
-- when selection is by name, and optional names retain their named branch.
namedAccessValue :: InterpretedValue -> String -> Either InterpretingError InterpretedValue
namedAccessValue source name = candidates source >>= requiredCandidate >>= id
  where
    requiredCandidate [] = Left (NamedAccessFailed (NamedFieldNotFound name))
    requiredCandidate [selected] = Right selected
    requiredCandidate _ = Left conflict
    conflict = OverlappingNames (NameOverlap (Just name) Nothing)

    candidates value
      | SpecificationForm specification <- interpretedForm value =
          specificationCandidates specification
      | Just named <- interpretedNamedMapView value =
          namedCandidates named
      | Just target <- interpretedSpecificationTargetEvidence value
      , ArgumentativeMapForm members _ <- interpretedForm target =
          argumentEvidenceCandidates value members
      | Just actual <- simpleIdentifierName value =
          Right [Right value | actual == name]
      | matchesName (interpretedSemanticResult value) = Right [Right value]
      | otherwise = case interpretedForm value of
          DependentArgumentTypeForm _ -> Right []
          AssignmentForm _ -> Right []
          ArgumentativeMapForm members _ -> concat <$> traverse candidates members
          EitherForm alternatives -> do
            values <- concat <$> traverse candidates
              [evaluatedEitherLeft alternatives, evaluatedEitherRight alternatives]
            pure [sequence values >>= makeDistinctUnion | not (null values)]
          FederationSpecificationForm _ _ branches -> do
            values <- traverse (\branch -> candidates branch >>= requiredCandidate) branches
            pure [sequence values >>= makeDistinctUnion]
          ConcatenatedMapForm left right -> (<>) <$> candidates left <*> candidates right
          SequentialMapForm -> pages value
          MapForm -> pages value
          _ -> Right []

    namedCandidates view =
      maybe [] ((: []) . fmap namedMemberValue) <$> selectNamedMapMember view name

    specificationCandidates specification = do
      projected <- positionalSpecificationCandidates specification
      case projected of
        [] -> do
          let original = evaluatedSpecificationSourceValue specification
              target = evaluatedSpecificationTarget specification
          originalField <- candidates original >>= requiredCandidate
          targetFields <- candidates target
          case targetFields of
            [] -> pure [originalField]
            [targetField] -> pure [do
              given <- originalField
              expected <- targetField
              specifyValues given expected]
            _ -> Left conflict
        _ -> Right projected
    positionalSpecificationCandidates specification =
      case naturalAtOrdinal (interpretedMapFinalOrderType targetMap) of
        Nothing -> Right []
        Just count -> concat <$> traverse project (naturalsBelow count)
      where
        target = specificationTargetPresentation
          (evaluatedSpecificationTarget specification)
          (evaluatedSpecificationMember specification)
        targetMap = interpretedMap target
        project index = do
          targetField <- interpretedMapValueAtChecked targetMap (finiteOrdinal index)
            >>= maybe (Left (NamedAccessFailed NamedFieldMapNotInspectable)) Right
          matches <- candidates targetField
          pure
            [ accessSpecification accessValues specification
                (makeExplicit ComputedOrigin (finiteOrdinal index))
            | not (null matches)
            ]
    argumentEvidenceCandidates value targetMembers =
      concat <$> traverse project (zip [0 ..] targetMembers)
      where
        sourceMap = interpretedMap value
        project (index, targetField) = do
          matches <- candidates targetField
          if null matches
            then Right []
            else case interpretedMapValueAtChecked sourceMap (finiteOrdinal index) of
              Right Nothing -> Right []
              Right (Just sourceField) -> Right [Right sourceField]
              Left failure -> Right [Left failure]
    pages value = case naturalAtOrdinal (interpretedMapFinalOrderType (interpretedMap value)) of
      Just count -> concat <$> traverse (\index -> do
        field <- interpretedMapValueAtChecked (interpretedMap value) (finiteOrdinal index)
          >>= maybe (Left (NamedAccessFailed NamedFieldMapNotInspectable)) Right
        candidates field) (naturalsBelow count)
      Nothing -> Left (NamedAccessFailed NamedAccessRequiresFiniteMap)
    matchesName canonical = case canonical of
      CanonicalSimpleIdentifierType actual _ -> actual == name
      CanonicalAssignment actual _ _ -> actual == name
      CanonicalSpecification original _ -> matchesName original
      _ -> False
