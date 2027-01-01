-- | Semantic range views and symbolic range slicing for map access.
module Evaluation.Access.RangeSelection
  ( DescribedRange (..)
  , AccessSource (..)
  , accessSource
  , accessSelection
  , describedRangeSemantics
  , evaluatedDescribedRange
  , clippableSelectionRange
  , clipDescribedRangeToOrderType
  , pureOmegaPowerLevel
  , rangeAccessDescriptions
  ) where

import Data.Maybe (fromMaybe)
import DatraOrdinal
  ( Ordinal
  , addOrdinals
  , finiteOrdinal
  , isZeroOrdinal
  , naturalAtOrdinal
  , ordinalCoefficients
  , omegaPower
  , ordinalLT
  , splitFiniteTail
  , subtractOrdinal
  )
import Evaluation.Value
import NaturalRange qualified
import NaturalRange.Interval qualified as NaturalInterval
import Numeric.Natural (Natural)
import NumericalOperators.NumericalOperand (someSuperEllipsisLevel)
import SuperEllipsisRange qualified as Range
import SuperEllipsisRange.Description qualified as RangeDescription

data DescribedRange = DescribedRange
  { describedRangeLevel :: FormulationLevel
  , describedRangeAccessPolicy :: RangeAccessPolicy
  , describedRangeDescription :: Range.SuperEllipsisRangeDescription
  }

data AccessSource = AccessSource
  { sourceDescribedRanges :: [DescribedRange]
  , sourceIsRangeLike :: Bool
  , sourceFormulationLevel :: Maybe FormulationLevel
  }

accessSource :: InterpretedValue -> AccessSource
accessSource value = case valueView value of
      SpecifiedValue _ _ -> ordinarySource []
      ExactValue form -> case form of
        NeverForm -> ordinarySource []
        PrimitiveTypeForm _ -> ordinarySource []
        FunctionForm _ -> ordinarySource []
        DeclarationBranchForm _ _ -> ordinarySource []
        InhabitantForm _ _ -> ordinarySource []
        ExpressionBlockForm _ -> ordinarySource []
        ExpressionBlockTypeForm -> ordinarySource []
        DeclarationExpressionForm _ -> ordinarySource []
        DeclarationExpressionTypeForm -> ordinarySource []
        SyntaxExpressionForm _ -> ordinarySource []
        RangeForm valueRange ->
          rangeSource [evaluatedDescribedRange valueRange]
        NaturalRangeForm valueRange ->
          rangeSource
            [evaluatedDescribedRange
              (naturalRangeAsEvaluatedRange valueRange)]
        ValuedNaturalRangeForm valueRange ->
          rangeSource
            [evaluatedDescribedRange
              (valuedNaturalRangeAsEvaluatedRange valueRange)]
        IntegerForm _ -> ordinarySource []
        IntegerLimitForm _ -> semanticAccessSource (interpretedSemantics value)
        IntegerRangeForm _ -> rangeSource []
        ValuedIntegerRangeForm _ -> rangeSource []
        BooleanForm _ -> ordinarySource []
        NothingForm -> ordinarySource []
        JustForm _ -> ordinarySource []
        EitherForm _ -> ordinarySource []
        SkipForm _ -> ordinarySource []
        ArgumentativeMapForm _ _ -> ordinarySource []
        RangeConcatenationForm ranges _ ->
          rangeSource (map evaluatedDescribedRange ranges)
        FormulationForm formulation ->
          let level = formulationLevelFromNatural (someSuperEllipsisLevel formulation)
          in AccessSource
              { sourceDescribedRanges = [formulationDescribedRange level]
              , sourceIsRangeLike = True
              , sourceFormulationLevel = Just level
              }
        SequentialMapForm _ ->
          let combined =
                combineAccessSources
                  (map semanticAccessSource
                    (interpretedMapComponents (interpretedMap value)))
          in combined
              { sourceIsRangeLike = False
              , sourceFormulationLevel = Nothing
              }
        ExpansionMapForm _ _ ->
          combineAccessSources
            (map semanticAccessSource
              (interpretedMapComponents (interpretedMap value)))
        ConcatenatedMapForm _ _ ->
          combineAccessSources
            (map semanticAccessSource
              (interpretedMapComponents (interpretedMap value)))
        MapForm _ ->
          combineAccessSources
            (map semanticAccessSource
              (interpretedMapComponents (interpretedMap value)))
        NonEmptyStringForm _ -> ordinarySource []
        StringFederationForm _ -> ordinarySource []
        StringTemplateForm _ -> ordinarySource []
        IdentifierExpressionForm _ -> ordinarySource []
        IdentifierFederationForm _ -> ordinarySource []
        DependentDeclarationValueForm _ -> ordinarySource []
        DependentSumForm _ -> ordinarySource []
        CoalizationForm _ ->
          let combined = semanticAccessSource (interpretedSemantics value)
          in combined
              { sourceIsRangeLike = False
              , sourceFormulationLevel = Nothing
              }
        ExplicitForm explicitValue ->
          let (level, ordinalValue) = explicitOrdinal explicitValue
          in ordinarySource [singletonDescribedRange level ordinalValue]
  where
    ordinarySource ranges = AccessSource ranges False Nothing
    rangeSource ranges = AccessSource ranges True Nothing

accessSelection :: InterpretedValue -> Maybe [DescribedRange]
accessSelection value =
  case exactValueForm value of
    Just (FormulationForm formulation) ->
      Just [formulationDescribedRange (formulationLevelFromNatural (someSuperEllipsisLevel formulation))]
    _ -> map evaluatedDescribedRange <$> valueRanges value

clippableSelectionRange :: InterpretedValue -> Maybe EvaluatedRange
clippableSelectionRange value = do
  [valueRange] <- valueRanges value
  case evaluatedRangeAccessPolicy valueRange of
    ExactRangeInsertion -> Nothing
    _ -> Just valueRange

describedRangeSemantics :: DescribedRange -> ValueSemantics
describedRangeSemantics described
  | RangeDescription.rangeDescriptionOrderType description == finiteOrdinal 1 =
      ExplicitSemantics
        (describedRangeLevel described)
        (Range.describedRangeStart description)
  | otherwise = RangeSemantics description
  where
    description = describedRangeDescription described

semanticAccessSource :: ValueSemantics -> AccessSource
semanticAccessSource semantics =
  case semantics of
    NeverSemantics -> ordinarySource []
    NothingSemantics -> ordinarySource []
    JustSemantics _ -> ordinarySource []
    BooleanSemantics _ -> ordinarySource []
    PrimitiveTypeSemantics _ -> ordinarySource []
    FunctionSemantics {} -> ordinarySource []
    FunctionBodySemantics {} -> ordinarySource []
    ExpressionBlockSemantics {} -> ordinarySource []
    UnresolvedExpressionBlockSemantics -> ordinarySource []
    ExpressionBlockTypeSemantics -> ordinarySource []
    DeclarationExpressionSemantics {} -> ordinarySource []
    DeclarationExpressionTypeSemantics -> ordinarySource []
    SyntaxExpressionSemantics {} -> ordinarySource []
    NativeDependentDeclarationBranchSemantics {} -> ordinarySource []
    ExplicitSemantics level value ->
      ordinarySource [singletonDescribedRange level value]
    IntegerSemantics _ -> ordinarySource []
    IntegerLimitSemantics limit | integerLimitIsPositiveInfinity limit ->
      AccessSource
        { sourceDescribedRanges = [formulationDescribedRange naturalFormulationLevel]
        , sourceIsRangeLike = True
        , sourceFormulationLevel = Just naturalFormulationLevel
        }
    IntegerLimitSemantics _ -> ordinarySource []
    FormulationSemantics level ->
      AccessSource
        { sourceDescribedRanges = [formulationDescribedRange level]
        , sourceIsRangeLike = True
        , sourceFormulationLevel = Just level
        }
    RangeSemantics description ->
      rangeSource [describedRangeFromDescription description]
    NaturalRangeSemantics start target ->
      rangeSource [naturalDescribedRange start target]
    ValuedNaturalRangeSemantics start target ->
      rangeSource
        [naturalDescribedRangeWithPolicy
          ExactRangeInsertion start target]
    NaturalTypeSemantics ->
      rangeSource [naturalDescribedRange 0 NaturalRange.UpwardsTarget]
    IntegerRangeSemantics _ _ -> rangeSource []
    ValuedIntegerRangeSemantics _ _ -> rangeSource []
    IntegerTypeSemantics -> rangeSource []
    EitherSemantics _ _ -> ordinarySource []
    SkipSemantics _ -> ordinarySource []
    ArgumentativeMapSemantics _ _ -> ordinarySource []
    RangeConcatenationSemantics descriptions ->
      rangeSource (map describedRangeFromDescription descriptions)
    ConcatenationSemantics members ->
      combineAccessSources (map semanticAccessSource members)
    NonEmptyStringSemantics _ -> ordinarySource []
    StringFederationSemantics _ -> ordinarySource []
    StringTemplateSemantics _ -> ordinarySource []
    IdentifierExpressionSemantics _ -> ordinarySource []
    IdentifierFederationSemantics _ -> ordinarySource []
    MapSemantics _ components ->
      combineAccessSources (map semanticAccessSource components)
    SpecificationSemantics _ _ -> ordinarySource []
    DependentDeclarationSemantics {} -> ordinarySource []
    ListSemantics _ -> ordinarySource []
    StreamSemantics _ -> ordinarySource []
    CoalizationSemantics operand -> semanticAccessSource operand
    InhabitantSemantics _ -> ordinarySource []
  where
    ordinarySource ranges = AccessSource ranges False Nothing
    rangeSource ranges = AccessSource ranges True Nothing

combineAccessSources :: [AccessSource] -> AccessSource
combineAccessSources sources =
  AccessSource
    { sourceDescribedRanges = concatMap sourceDescribedRanges sources
    , sourceIsRangeLike = all sourceIsRangeLike sources
    , sourceFormulationLevel =
        case sources of
          [source] -> sourceFormulationLevel source
          _ -> Nothing
    }

evaluatedDescribedRange :: EvaluatedRange -> DescribedRange
evaluatedDescribedRange valueRange =
  DescribedRange
    (evaluatedRangeLevel valueRange)
    (evaluatedRangeAccessPolicy valueRange)
    (rangeDescription valueRange)

describedRangeFromDescription
  :: Range.SuperEllipsisRangeDescription
  -> DescribedRange
describedRangeFromDescription description =
  DescribedRange
    (fromMaybe naturalFormulationLevel
      (pureOmegaPowerLevel (Range.describedRangeRankLimit description)))
    ClippableConcreteRange
    description

formulationDescribedRange :: FormulationLevel -> DescribedRange
formulationDescribedRange level =
  DescribedRange
    level
    ExactRangeInsertion
    (Range.SuperEllipsisRangeDescription
      rankLimit
      (finiteOrdinal 0)
      (Range.GivenTarget rankLimit))
  where
    rankLimit = omegaPower (formulationLevelNumber level)

singletonDescribedRange :: FormulationLevel -> Ordinal -> DescribedRange
singletonDescribedRange level value =
  DescribedRange
    level
    ExactRangeInsertion
    (Range.SuperEllipsisRangeDescription
      (omegaPower (formulationLevelNumber level))
      value
      (Range.GivenTarget (RangeDescription.successorOrdinal value)))

naturalDescribedRange
  :: Natural
  -> NaturalRange.NaturalRangeTarget
  -> DescribedRange
naturalDescribedRange start target =
  naturalDescribedRangeWithPolicy ClippableRangeFederation start target

naturalDescribedRangeWithPolicy
  :: RangeAccessPolicy
  -> Natural
  -> NaturalRange.NaturalRangeTarget
  -> DescribedRange
naturalDescribedRangeWithPolicy policy start target =
  DescribedRange
    naturalFormulationLevel
    policy
    (Range.SuperEllipsisRangeDescription
      (omegaPower 1)
      (finiteOrdinal start)
      (NaturalInterval.naturalRangeTargetAsSuperEllipsisRangeTarget start target))

pureOmegaPowerLevel :: Ordinal -> Maybe FormulationLevel
pureOmegaPowerLevel value =
  case ordinalCoefficients value of
    1 : remaining
      | not (null remaining) && all (== 0) remaining ->
          Just (formulationLevelFromNatural (fromIntegral (length remaining)))
    _ -> Nothing

data OrdinalRangeSegment = OrdinalRangeSegment
  { segmentLevel :: FormulationLevel
  , segmentAccessPolicy :: RangeAccessPolicy
  , segmentStart :: Ordinal
  , segmentLowerBound :: Ordinal
  , segmentUpperBound :: Ordinal
  , segmentOrderType :: Ordinal
  , segmentRankLimit :: Ordinal
  , segmentIsOpen :: Bool
  , segmentDirection :: RangeDescription.RangeDirection
  }

data LocatedOrdinalRangeSegment = LocatedOrdinalRangeSegment
  { locatedSegmentOffset :: Ordinal
  , locatedSegment :: OrdinalRangeSegment
  }

-- | Compose range descriptions symbolically. Every range segment is affine
-- with step one or minus one, so no element-by-element expansion is needed.
rangeAccessDescriptions
  :: [DescribedRange]
  -> [DescribedRange]
  -> [DescribedRange]
rangeAccessDescriptions sourceRanges selectionRanges =
  mergeAdjacentDescriptions
    (concatMap (sliceOrdinalSegment locatedSources) selectionSegments)
  where
    locatedSources = locateSourceSegments (map ordinalSegment sourceRanges)
    selectionSegments = map ordinalSegment selectionRanges

-- | Restrict a range selector to positions that exist in a source order
-- type.  This is the single arithmetic path shared by concrete @..@ and
-- range-federation selectors; access policy is retained on the result.
clipDescribedRangeToOrderType
  :: Ordinal
  -> DescribedRange
  -> Maybe DescribedRange
clipDescribedRangeToOrderType sourceOrderType described = do
  let segment = ordinalSegment described
  (lower, upper) <-
    intersectBounds
      (segmentLowerBound segment, segmentUpperBound segment)
      (finiteOrdinal 0, sourceOrderType)
  pure
    (DescribedRange
      (describedRangeLevel described)
      (describedRangeAccessPolicy described)
      (descriptionForClippedPositions segment lower upper))

descriptionForClippedPositions
  :: OrdinalRangeSegment
  -> Ordinal
  -> Ordinal
  -> Range.SuperEllipsisRangeDescription
descriptionForClippedPositions segment lower upper =
  Range.SuperEllipsisRangeDescription
    (segmentRankLimit segment)
    firstPosition
    target
  where
    ascending =
      segmentDirection segment == RangeDescription.AscendingRange
    firstPosition
      | ascending = lower
      | otherwise = RangeDescription.ordinalPredecessor upper
    target
      | ascending
      , segmentIsOpen segment
      , upper == segmentRankLimit segment = Range.PlusSign
      | ascending = Range.GivenTarget upper
      | finiteTail == 0 = Range.MinusSign
      | otherwise =
          Range.GivenTarget
            (addOrdinals finiteBase (finiteOrdinal (finiteTail - 1)))
    (finiteBase, finiteTail) = splitFiniteTail lower

ordinalSegment :: DescribedRange -> OrdinalRangeSegment
ordinalSegment describedRange =
  OrdinalRangeSegment
    { segmentLevel = describedRangeLevel describedRange
    , segmentAccessPolicy = describedRangeAccessPolicy describedRange
    , segmentStart = Range.describedRangeStart description
    , segmentLowerBound = lowerBound
    , segmentUpperBound = upperBound
    , segmentOrderType = RangeDescription.rangeDescriptionOrderType description
    , segmentRankLimit = Range.describedRangeRankLimit description
    , segmentIsOpen = Range.describedRangeTarget description == Range.PlusSign
    , segmentDirection = direction
    }
  where
    description = describedRangeDescription describedRange
    start = Range.describedRangeStart description
    (lowerBound, upperBound) =
      fromMaybe (start, start)
        (RangeDescription.rangeDescriptionImageBounds description)
    direction =
      fromMaybe RangeDescription.AscendingRange
        (RangeDescription.rangeDescriptionDirection description)

locateSourceSegments
  :: [OrdinalRangeSegment]
  -> [LocatedOrdinalRangeSegment]
locateSourceSegments = go (finiteOrdinal 0)
  where
    go _ [] = []
    go offset (segment : rest) =
      let orderType = segmentOrderType segment
      in if isZeroOrdinal orderType
          then go offset rest
          else LocatedOrdinalRangeSegment offset segment
            : go (addOrdinals offset orderType) rest

sliceOrdinalSegment
  :: [LocatedOrdinalRangeSegment]
  -> OrdinalRangeSegment
  -> [DescribedRange]
sliceOrdinalSegment sources selection
  | isZeroOrdinal (segmentOrderType selection) = []
  | otherwise = foldMap slice orderedSources
  where
    selectionIsAscending =
      segmentDirection selection == RangeDescription.AscendingRange
    orderedSources
      | selectionIsAscending = sources
      | otherwise = reverse sources
    selectionBounds =
      (segmentLowerBound selection, segmentUpperBound selection)

    slice source =
      case intersectBounds selectionBounds (sourcePositionBounds source) of
        Nothing -> []
        Just (lower, upper) ->
          [descriptionForSlice source selectionIsAscending lower upper]

sourcePositionBounds
  :: LocatedOrdinalRangeSegment
  -> (Ordinal, Ordinal)
sourcePositionBounds source =
  ( locatedSegmentOffset source
  , addOrdinals
      (locatedSegmentOffset source)
      (segmentOrderType (locatedSegment source))
  )

intersectBounds
  :: (Ordinal, Ordinal)
  -> (Ordinal, Ordinal)
  -> Maybe (Ordinal, Ordinal)
intersectBounds (leftLower, leftUpper) (rightLower, rightUpper)
  | not (ordinalLT lower upper) = Nothing
  | otherwise = Just (lower, upper)
  where
    lower = max leftLower rightLower
    upper = min leftUpper rightUpper

descriptionForSlice
  :: LocatedOrdinalRangeSegment
  -> Bool
  -> Ordinal
  -> Ordinal
  -> DescribedRange
descriptionForSlice source selectionAscending lower upper =
  DescribedRange
    (segmentLevel segment)
    (segmentAccessPolicy segment)
    (Range.SuperEllipsisRangeDescription
      (segmentRankLimit segment)
      firstValue
      target)
  where
    segment = locatedSegment source
    firstPosition
      | selectionAscending = lower
      | otherwise = RangeDescription.ordinalPredecessor upper
    firstValue = sourceValueAt source firstPosition
    target
      | outputAscending && selectionAscending =
          let boundary = sourceValueAt source upper
          in if segmentIsOpen segment
                && boundary == segmentRankLimit segment
              then Range.PlusSign
              else Range.GivenTarget boundary
      | outputAscending =
          Range.GivenTarget (RangeDescription.successorOrdinal finalValue)
      | finiteTail == 0 = Range.MinusSign
      | otherwise =
          Range.GivenTarget
            (addOrdinals finiteBase (finiteOrdinal (finiteTail - 1)))
    outputAscending =
      selectionAscending
        == (segmentDirection segment == RangeDescription.AscendingRange)
    finalPosition
      | selectionAscending = RangeDescription.ordinalPredecessor upper
      | otherwise = lower
    finalValue = sourceValueAt source finalPosition
    (finiteBase, finiteTail) = splitFiniteTail finalValue

sourceValueAt :: LocatedOrdinalRangeSegment -> Ordinal -> Ordinal
sourceValueAt source position =
  case segmentDirection segment of
    RangeDescription.AscendingRange ->
      addOrdinals (segmentStart segment) relativePosition
    RangeDescription.DescendingRange ->
      case naturalAtOrdinal relativePosition of
        Just finiteOffset ->
          RangeDescription.subtractFiniteOrdinal
            (segmentStart segment) finiteOffset
        Nothing -> segmentStart segment
  where
    segment = locatedSegment source
    relativePosition =
      fromMaybe (finiteOrdinal 0)
        (subtractOrdinal (locatedSegmentOffset source) position)

mergeAdjacentDescriptions :: [DescribedRange] -> [DescribedRange]
mergeAdjacentDescriptions = foldl appendDescription []
  where
    appendDescription [] description = [description]
    appendDescription descriptions description =
      case reverse descriptions of
        [] -> [description]
        previous : reversedPrefix ->
          case Range.analyzeSuperEllipsisRangeDescriptions
            (describedRangeDescription previous)
            (describedRangeDescription description) of
              Range.RangeConcatCanonical merged
                | describedRangeAccessPolicy previous
                    == describedRangeAccessPolicy description ->
                let level
                      | Range.describedRangeRankLimit merged
                          == Range.describedRangeRankLimit
                            (describedRangeDescription previous) =
                          describedRangeLevel previous
                      | otherwise = describedRangeLevel description
                in reverse reversedPrefix
                    <> [DescribedRange
                          level
                          (describedRangeAccessPolicy previous)
                          merged]
              _ -> descriptions <> [description]
