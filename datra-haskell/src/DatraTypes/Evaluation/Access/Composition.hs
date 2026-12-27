-- | Access decisions for constructed Atlas-map federations.
module Evaluation.Access.Composition
  ( FederationAccess (..)
  , accessMapFor
  , decideFederationAccess
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..)
  )
import Data.Either (isRight)
import Data.List (sortOn)
import DatraOrdinal
  ( Ordinal
  , addOrdinals
  , finiteOrdinal
  , isZeroOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omegaPower
  , ordinalLT
  , subtractOrdinal
  )
import Evaluation.Access.Federation
import Evaluation.Access.RangeSelection
  ( DescribedRange (describedRangeDescription)
  , accessSelection
  , clippableSelectionRange
  )
import Evaluation.Error
import Evaluation.Value
import MapOperators.AccessOperator (validateAccessSelection)
import SuperEllipsisInsertion
  ( someSuperEllipsisInsertionOrderType
  , someSuperEllipsisInsertionPositionAt
  , someSuperEllipsisInsertionRank
  )
import SuperEllipsisRange.Description qualified as RangeDescription

decideFederationAccess
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError FederationAccess
decideFederationAccess mapValue insertionValue =
  case decideAtomicFederationAccess mapValue insertionValue of
    Just decision -> decision
    Nothing -> decideCompositeFederationAccess mapValue insertionValue

decideCompositeFederationAccess
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError FederationAccess
decideCompositeFederationAccess mapValue insertionValue = do
  insertion <- requireInsertion insertionValue
  if isZeroOrdinal (someSuperEllipsisInsertionOrderType insertion)
    then Right EmptyFederationAccess
    else
      case interpretedAtlasMapFederation mapValue of
        SequentialAtlasMapFederation _ ->
          decideDirectFederationAccess insertionValue
        ConcatenatedAtlasMapFederation _ _ ->
          decideFlattenedFederationAccess mapValue insertionValue insertion
        ExpansionAtlasMapFederation _ _ ->
          decideFlattenedFederationAccess mapValue insertionValue insertion
        SingletonAtlasMapFederation _ ->
          decideDirectFederationAccess insertionValue
        CoalizedAtlasMapFederation _ ->
          decideDirectFederationAccess insertionValue
        PrimitiveAtlasMapFederation _ ->
          undecidableAccess

decideFlattenedFederationAccess
  :: InterpretedValue
  -> InterpretedValue
  -> SomeSuperEllipsisInsertion
  -> Either InterpretingError FederationAccess
decideFlattenedFederationAccess mapValue insertionValue insertion
  | Just selectionRange <- clippableSelectionRange insertionValue
  , Just _ <- accessLayoutFixedOrderType layout =
      Right (ClippedRangeSelectionAccess selectionRange)
  | federationHasKnownEmptyMap
      (interpretedAtlasMapFederation mapValue) =
      case clippableSelectionRange insertionValue of
        Just _ -> undecidableAccess
        Nothing -> emptyMapAccessCounterexample
  | selectionCoveredByRegions
      (accessLayoutAccessibleRegions layout)
      insertionValue
      insertion =
      case naturalRangeFederation insertionValue of
        Just selectionRange ->
          Right (NaturalRangeSelectionAccess selectionRange)
        Nothing -> Right (SingletonFederationAccess insertion)
  | otherwise = undecidableAccess
  where
    layout = accessLayout mapValue

-- | Compose atomic layouts through retained evaluation structure. This is the
-- single lifting point for flattened access: extending 'atomicAccessLayout'
-- automatically extends concatenations and expansions built from that leaf.
accessLayout :: InterpretedValue -> AccessLayout
accessLayout value =
  case atomicAccessLayout value of
    Just layout -> layout
    Nothing ->
      case exactValueForm value of
        Just (SequentialMapForm _) -> fixedLayout (interpretedMap value)
        Just (ConcatenatedMapForm left right) -> combinedLayout left right
        Just (RangeConcatenationForm _ (Just (left, right))) ->
          combinedLayout left right
        Just (ExpansionMapForm left right) -> combinedLayout left right
        _ ->
          AccessLayout
            { accessLayoutRepresentativeMap = interpretedMap value
            , accessLayoutFixedOrderType = Nothing
            , accessLayoutAccessibleRegions = []
            }
  where
    fixedLayout valueMap =
      let orderType = interpretedMapFinalOrderType valueMap
      in AccessLayout valueMap (Just orderType) (fullRegion orderType)

    combinedLayout left right =
      let leftLayout = concatenationOperandLayout left
          rightLayout = concatenationOperandLayout right
          representativeMap =
            appendAccessMaps
              (accessLayoutRepresentativeMap leftLayout)
              (accessLayoutRepresentativeMap rightLayout)
          fixedOrderType =
            addOrdinals
              <$> accessLayoutFixedOrderType leftLayout
              <*> accessLayoutFixedOrderType rightLayout
          accessibleRegions =
            case accessLayoutFixedOrderType leftLayout of
              Just leftOrderType ->
                accessLayoutAccessibleRegions leftLayout
                  <> map
                    (translateRegion leftOrderType)
                    (accessLayoutAccessibleRegions rightLayout)
              Nothing ->
                accessLayoutAccessibleRegions leftLayout
      in AccessLayout representativeMap fixedOrderType accessibleRegions

    -- Comma concatenation flattens each operand's map. A valued range is a
    -- one-slot coalition when it appears in a semicolon sequence, but its
    -- actual values occupy their full ordinal extent when concatenated.
    concatenationOperandLayout operand =
      case exactValueForm operand of
        Just (ConcatenatedMapForm first second) -> combinedLayout first second
        Just (RangeConcatenationForm _ (Just (first, second))) ->
          combinedLayout first second
        Just (ExpansionMapForm first second) -> combinedLayout first second
        Just (NaturalRangeForm _) ->
          maybe
            (fixedLayout (interpretedMap operand))
            id
            (atomicAccessLayout operand)
        _ -> fixedLayout (interpretedMap operand)

    fullRegion orderType
      | isZeroOrdinal orderType = []
      | otherwise =
          [AccessibleOrdinalRegion (finiteOrdinal 0) orderType]

    translateRegion offset region =
      AccessibleOrdinalRegion
        (addOrdinals offset (accessibleRegionLowerBound region))
        (addOrdinals offset (accessibleRegionUpperBound region))

accessMapFor :: InterpretedValue -> InterpretedMap
accessMapFor = accessLayoutRepresentativeMap . accessLayout

appendAccessMaps :: InterpretedMap -> InterpretedMap -> InterpretedMap
appendAccessMaps left right =
  InterpretedMap
    (if isZeroOrdinal finalOrderType
      then emptyAtlasPages
      else max flatAtlasPages
        (max (interpretedMapPageCount left) (interpretedMapPageCount right)))
    finalValues
    checkedValueAt
    (interpretedMapComponents left <> interpretedMapComponents right)
  where
    leftOrderType = interpretedMapFinalOrderType left
    checkedValueAt position
      | ordinalLT position leftOrderType =
          interpretedMapCheckedValueAt left position
      | otherwise = case subtractOrdinal leftOrderType position of
          Just rightPosition ->
            interpretedMapCheckedValueAt right rightPosition
          Nothing -> Right Nothing
    finalValues =
      interpretedMapFinalValues left <> interpretedMapFinalValues right
    finalOrderType = ordinalSequenceOrderType finalValues

selectionCoveredByRegions
  :: [AccessibleOrdinalRegion]
  -> InterpretedValue
  -> SomeSuperEllipsisInsertion
  -> Bool
selectionCoveredByRegions regions selectionValue insertion =
  case accessSelection selectionValue of
    Just describedRanges ->
      all describedRangeIsCovered describedRanges
    Nothing -> insertionCoveredByRegions regions insertion
  where
    describedRangeIsCovered described =
      case RangeDescription.rangeDescriptionImageBounds
          (describedRangeDescription described) of
        Nothing -> True
        Just bounds -> intervalIsCovered regions bounds

insertionCoveredByRegions
  :: [AccessibleOrdinalRegion]
  -> SomeSuperEllipsisInsertion
  -> Bool
insertionCoveredByRegions regions insertion =
  case naturalAtOrdinal (someSuperEllipsisInsertionOrderType insertion) of
    Just cardinality -> all selectedPositionIsAccessible (positions cardinality)
    Nothing ->
      isRight
        (validateAccessSelection
          (omegaPower (someSuperEllipsisInsertionRank insertion))
          (someSuperEllipsisInsertionOrderType insertion)
          (accessiblePrefixOrderType regions)
          (someSuperEllipsisInsertionPositionAt insertion))
  where
    selectedPositionIsAccessible position =
      case someSuperEllipsisInsertionPositionAt
          insertion
          (finiteOrdinal position) of
        Nothing -> True
        Just selected -> any (regionContains selected) regions

    regionContains position region =
      not (ordinalLT position (accessibleRegionLowerBound region))
        && ordinalLT position (accessibleRegionUpperBound region)

    positions = naturalsBelow

intervalIsCovered
  :: [AccessibleOrdinalRegion]
  -> (Ordinal, Ordinal)
  -> Bool
intervalIsCovered regions (lower, upper) =
  go lower (sortOn accessibleRegionLowerBound regions)
  where
    go coveredUntil _
      | not (ordinalLT coveredUntil upper) = True
    go _ [] = False
    go coveredUntil (region : remaining)
      | not (ordinalLT
          coveredUntil
          (accessibleRegionUpperBound region)) =
          go coveredUntil remaining
      | ordinalLT coveredUntil (accessibleRegionLowerBound region) = False
      | otherwise =
          go
            (max coveredUntil (accessibleRegionUpperBound region))
            remaining

accessiblePrefixOrderType :: [AccessibleOrdinalRegion] -> Ordinal
accessiblePrefixOrderType =
  go (finiteOrdinal 0) . sortOn accessibleRegionLowerBound
  where
    go prefix [] = prefix
    go prefix (region : remaining)
      | ordinalLT prefix (accessibleRegionLowerBound region) = prefix
      | otherwise =
          go (max prefix (accessibleRegionUpperBound region)) remaining

-- NaturalRange contains the empty map. A flattened construction whose every
-- operand can be empty also contains an empty map, refuting nonempty access.
federationHasKnownEmptyMap :: InterpretedAtlasMapFederation -> Bool
federationHasKnownEmptyMap federation =
  case federation of
    PrimitiveAtlasMapFederation (NaturalRangeAtlasMapFederation _) -> True
    ConcatenatedAtlasMapFederation left right ->
      federationHasKnownEmptyMap left && federationHasKnownEmptyMap right
    ExpansionAtlasMapFederation left right ->
      federationHasKnownEmptyMap left && federationHasKnownEmptyMap right
    _ -> False

undecidableAccess :: Either InterpretingError result
undecidableAccess =
  Left
    (AtlasMapFederationOperationUndecidable
      (NoAtlasMapFederationDecisionProcedure AtlasMapFederationAccess))
