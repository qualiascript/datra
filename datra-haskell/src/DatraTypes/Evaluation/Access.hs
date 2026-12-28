-- | Checked access through an evaluated insertion capability.
module Evaluation.Access
  ( accessValues
  ) where

import DatraOrdinal
  ( finiteOrdinal
  , isZeroOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omegaPower
  , ordinalLT
  )
import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (SingletonAtlasMapFederation) )
import Control.Monad (foldM)
import Data.Bifunctor qualified as Bifunctor
import Evaluation.Inhabitation (FederationInhabitation (UnknownInhabitation))
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Error
  ( InterpretingError (..)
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
  )
import Evaluation.Access.Identifier (accessDependentArgumentType)
import Evaluation.Map
  ( concatenateValues
  , emptyAtlasMap
  , makeAtlasExpansion
  , makeAtlasMap
  )
import DatraTypes.Strings.Value (accessStringValue)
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
    else case exactValueForm insertionValue of
      Just (SequentialMapForm _) ->
        accessMappedMembers makeAtlasMap mapValue insertionValue
      Just (MapForm _) ->
        accessMappedMembers makeAtlasMap mapValue insertionValue
      Just (ExpansionMapForm left right) -> do
        selectedLeft <- accessValues mapValue left
        selectedRight <- accessValues mapValue right
        pure
          (makeAtlasExpansion
            (interpretedMapPageCount (interpretedMap insertionValue))
            [selectedLeft, selectedRight])
      Just (ConcatenatedMapForm left right) -> do
        selectedLeft <- accessValues mapValue left
        selectedRight <- accessValues mapValue right
        concatenateValues selectedLeft selectedRight
      Just (RangeConcatenationForm ranges _) ->
        accessRangeConcatenation mapValue insertionValue ranges
      Just (ArgumentativeMapForm members _) ->
        traverse (accessValues mapValue) members >>= makeArgumentativeMap
      _ -> accessSingleValue mapValue insertionValue

isWholeSourceSelector :: InterpretedValue -> Bool
isWholeSourceSelector value =
  case clippableSelectionRange value of
    Just valueRange ->
      let description = rangeDescription valueRange
      in isZeroOrdinal (Range.describedRangeStart description)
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
    [] -> Right emptyAtlasMap

-- A map of selectors preserves the map's own structure. In particular,
-- @source[first; rest]@ is a two-page map whose second page may itself be a
-- map; it is not the flattened insertion denoted by @source[first, rest]@.
accessMappedMembers
  :: (AtlasPageCount -> [InterpretedValue] -> InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessMappedMembers build mapValue selectors = do
  finite <- finiteMapValuesChecked selectors
  case finite of
    Nothing -> accessSingleValue mapValue selectors
    Just members -> do
      let pageCount = interpretedMapPageCount (interpretedMap selectors)
      selected <- traverse (accessValues mapValue) members
      pure
        (build pageCount
          (zipWith (preserveSelectorBoundary pageCount) members selected))

preserveSelectorBoundary
  :: AtlasPageCount
  -> InterpretedValue
  -> InterpretedValue
  -> InterpretedValue
preserveSelectorBoundary outerPages selector selected =
  case clippableSelectionRange selector of
    Just _ -> coalizeValue selected
    Nothing -> coalizeMapMemberAt outerPages selected

accessSingleValue
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessSingleValue mapValue insertionValue =
  case valueView mapValue of
    SpecifiedValue (FederationSpecification _ _ branches) _ -> do
      selected <- traverse (`accessValues` insertionValue) branches
      source <- makeDistinctUnion (map specificationSource selected)
      target <- makeDistinctUnion (map specificationTarget selected)
      specifyValues source target
    SpecifiedValue (DirectSpecification specification) _ ->
      accessSpecification accessValues specification insertionValue
    SpecifiedValue (AssignmentSpecification specification) _ ->
      accessSpecification accessValues specification insertionValue
    ExactValue form -> case form of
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
      DependentArgumentTypeForm identifier ->
        accessDependentArgumentType mapValue identifier insertionValue
      _ -> accessFederationValues mapValue insertionValue

specificationSource :: InterpretedValue -> InterpretedValue
specificationSource value =
  case interpretedSpecification value of
    Just (DirectSpecification specification) -> evaluatedSpecificationSourceValue specification
    Just (AssignmentSpecification specification) -> evaluatedSpecificationSourceValue specification
    _ -> value

specificationTarget :: InterpretedValue -> InterpretedValue
specificationTarget value =
  case interpretedSpecification value of
    Just (DirectSpecification specification) -> evaluatedSpecificationTarget specification
    Just (AssignmentSpecification specification) -> evaluatedSpecificationTarget specification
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
    Right EmptyFederationAccess -> finishAccess mapValue emptyInterpretedMap
    Right (SingletonFederationAccess insertion) ->
      case exactValueForm mapValue of
        Just (NonEmptyStringForm text) -> accessStringValue text insertion
        _ -> accessSingleton mapValue insertionValue insertion

accessSingleton
  :: InterpretedValue
  -> InterpretedValue
  -> SomeSuperEllipsisInsertion
  -> Either InterpretingError InterpretedValue
accessSingleton mapValue insertionValue insertion = do
  selected <- accessMap (accessMapFor mapValue) insertion
  finishSelectedAccess mapValue selected (accessSelection insertionValue)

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
    MapSemantics pages _ | isEmptyPages pages -> Right selected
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
    Nothing -> finishAccess mapValue emptyInterpretedMap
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
  case exactValueForm mapValue of
    Just (NonEmptyStringForm text) ->
      accessStringValue text (rangeInsertion selectionRange)
    _ -> do
      selected <-
        accessMap
          (accessMapFor mapValue)
          (rangeInsertion selectionRange)
      finishSelectedAccess mapValue selected (Just [evaluatedDescribedRange selectionRange])

finishSelectedAccess
  :: InterpretedValue
  -> InterpretedMap
  -> Maybe [DescribedRange]
  -> Either InterpretingError InterpretedValue
finishSelectedAccess mapValue selected selectionRanges =
  let source = accessSource mapValue
  in case selectionRanges of
      Just ranges
        | not (valueIsCoalition mapValue)
            && (sourceIsRangeLike source
              || naturalAtOrdinal (interpretedMapFinalOrderType selected) == Nothing) ->
          finishStaticAccess mapValue selected source ranges
      _ -> finishAccess mapValue selected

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
  -> FormulationLevel
  -> InterpretedValue
formulationAccessResult sourceIsTotal selected level =
  withOrderedAtlasMapView
    (makeFederationMapValue
      (interpretedDatraType template)
      (valueSourceForm template)
      (interpretedInsertionCapability template)
      resultMap
      (SingletonAtlasMapFederation resultMap)
      (if sourceIsTotal
        then TotalInterpretedMap
        else NonTotalInterpretedMap UnknownInhabitation)
      DefinedInterpretedMapLength
      semantics)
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
          (interpretedMapPageCount selected)
          (interpretedMapComponents selected)
      ordinaryResult =
        case materialized of
          Just values ->
            makeAtlasMap
              (interpretedMapPageCount selected)
              values
          Nothing -> fallbackResult
      fallbackResult =
        withOrderedAtlasMapView
          (makeFederationMapValue
            structuralDatraType
            (MapForm (lazyOrderContract (interpretedMapFinalOrderType selected)))
            NoInsertion
            selected
            (SingletonAtlasMapFederation selected)
            (if hasTotalAtlasMap mapValue
              then TotalInterpretedMap
              else NonTotalInterpretedMap UnknownInhabitation)
            DefinedInterpretedMapLength
            semantics)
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
                (maybe DecisionRefuted (const (DecisionProved ()))
                  (naturalAtOrdinal (interpretedMapFinalOrderType selected)))
            , NoInsertion
            , MapSemantics
                (interpretedMapPageCount selected)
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
    withOrderedAtlasMapView
      (makeFederationMapValue
        structuralDatraType
        rangeForm
        resultCapability
        resultMap
        (SingletonAtlasMapFederation resultMap)
        (if sourceIsTotal
          then TotalInterpretedMap
          else NonTotalInterpretedMap UnknownInhabitation)
        DefinedInterpretedMapLength
        semantics)
  where
    resultMap = selected { interpretedMapComponents = [semantics] }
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
  | isZeroOrdinal insertionOrderType = Right emptyInterpretedMap
  | otherwise = do
      Bifunctor.first AccessRejected
        (validateAccessSelection
          rankOrderType
          insertionOrderType
          sourceOrderType
          (someSuperEllipsisInsertionPositionAt insertion))
      let selectedValues =
            OrdinalSequence insertionOrderType $ \position -> do
              selectedPosition <-
                someSuperEllipsisInsertionPositionAt insertion position
              ordinalSequenceValueAt sourceValues selectedPosition
          selectedValueAt position =
            case someSuperEllipsisInsertionPositionAt insertion position of
              Nothing -> Right Nothing
              Just selectedPosition ->
                interpretedMapValueAtChecked sourceMap selectedPosition
          components = selectedComponents selectedValues insertionOrderType
      Right (InterpretedMap flatAtlasPages selectedValues selectedValueAt components)
  where
    sourceValues = interpretedMapFinalValues sourceMap
    sourceOrderType = ordinalSequenceOrderType sourceValues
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
              . ordinalSequenceValueAt selectedValues
              . finiteOrdinal)
            (naturalsBelow cardinality)
