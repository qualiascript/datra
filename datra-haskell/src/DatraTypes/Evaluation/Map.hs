-- | Atlas-map assembly and map/range concatenation.
module Evaluation.Map
  ( emptyAtlasMap
  , makeFlatAtlasMap
  , makeFlatAtlasMapPreservingSingleton
  , makeAtlasMap
  , makeAtlasMapPreservingSingleton
  , hasConcreteSource
  , isEmptyMap
  , makeAtlasExpansion
  , concatenateValues
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..)
  , atlasMapFederationExpressionIsSingleton
  )
import Data.Maybe (isJust)
import DatraOrdinal (Ordinal, isZeroOrdinal, ordinalLT, subtractOrdinal)
import DatraTypes.Strings.Value (tryConcatStringValues)
import Evaluation.Error (InterpretingError)
import Evaluation.Federation
  ( decideFederationConcatenation
  , requireFederationDecision
  )
import Evaluation.Inhabitation
  ( FederationInhabitation (UniqueInhabitant, UnknownInhabitation)
  , productInhabitation
  , productInhabitationMaybe
  )
import Evaluation.Namespace
  ( appendDependentDeclarationFamilies
  , emptyDependentDeclarationFamily
  )
import Evaluation.Range
  ( canonicalizeRanges
  , concatenateRangeCapability
  , interpretedRangeValue
  )
import Evaluation.Value

emptyAtlasMap :: InterpretedValue
emptyAtlasMap = makeAtlasMap emptyAtlasPages []

makeFlatAtlasMap :: [InterpretedValue] -> InterpretedValue
makeFlatAtlasMap [] = emptyAtlasMap
makeFlatAtlasMap values = makeAtlasMap flatAtlasPages values

makeFlatAtlasMapPreservingSingleton :: [InterpretedValue] -> InterpretedValue
makeFlatAtlasMapPreservingSingleton [] = emptyAtlasMap
makeFlatAtlasMapPreservingSingleton values =
  makeAtlasMapPreservingSingleton flatAtlasPages values

makeAtlasMap :: AtlasPageCount -> [InterpretedValue] -> InterpretedValue
makeAtlasMap _ [value] = value
makeAtlasMap pageCount values =
  makeAtlasMapPreservingSingleton pageCount values

-- | Construct an Atlas map while retaining a singleton outer boundary.
-- Function-body argument aggregates require this because @_it[0]@ selects the
-- first written parameter even when it is the only parameter.
makeAtlasMapPreservingSingleton
  :: AtlasPageCount
  -> [InterpretedValue]
  -> InterpretedValue
makeAtlasMapPreservingSingleton pageCount values =
  makeProductMap
    SequentialProduct
    True
    pageCount
    values
    SequentialAtlasMapFederation

makeAtlasExpansion
  :: AtlasPageCount
  -> [InterpretedValue]
  -> InterpretedValue
makeAtlasExpansion pageCount values =
  makeProductMap
    ExpansionProduct
    False
    pageCount
    values
    expansionFederation
  where
    expansionFederation [left, right] =
      ExpansionAtlasMapFederation left right
    expansionFederation members = SequentialAtlasMapFederation members

data ProductForm
  = SequentialProduct
  | ExpansionProduct

makeProductMap
  :: ProductForm
  -> Bool
  -> AtlasPageCount
  -> [InterpretedValue]
  -> ([InterpretedAtlasMapFederation]
      -> InterpretedAtlasMapFederation)
  -> InterpretedValue
makeProductMap productForm preserveSingleton pageCount values productFederation = value
  where
    -- Both sequence and expansion preserve every operand structurally.
    finalValues = ordinalSequenceFromList values
    components =
      map interpretedSemantics values
    semantics = MapSemantics pageCount components
    valueMap = InterpretedMap pageCount finalValues
      (Right . ordinalSequenceValueAt finalValues)
      components
    allConcrete = all hasConcreteSource values
    memberFederations = map interpretedAtlasMapFederation values
    federation
      | preserveSingleton
      , [_] <- memberFederations
      , allConcrete = SingletonAtlasMapFederation valueMap
      | [memberFederation] <- memberFederations
      , not preserveSingleton = memberFederation
      | allConcrete
      , all atlasMapFederationExpressionIsSingleton memberFederations =
          SingletonAtlasMapFederation valueMap
      | otherwise = productFederation memberFederations
    family
      | null values = Just emptyDependentDeclarationFamily
      | otherwise = appendDependentDeclarationFamilies (map interpretedDependentDeclarationFamily values)
    isTotal =
      allConcrete
        && atlasMapFederationExpressionIsSingleton federation
    assembleMember =
      if preserveSingleton
        then makeAtlasMapPreservingSingleton pageCount
        else makeAtlasMap pageCount
    productInhab =
      fmap assembleMember
        (foldr (productInhabitation (:)) (UniqueInhabitant [])
          (map interpretedValueInhabitation values))
    productValueForm = case productForm of
      SequentialProduct -> SequentialMapForm values
      ExpansionProduct ->
        case values of
          [left, right] -> ExpansionMapForm left right
          _ -> MapForm (foldMap decideClosedPublicResultContract values)
    inhabitation = case productForm of
      SequentialProduct -> productInhab
      ExpansionProduct -> UnknownInhabitation
    value =
      maybe id withDependentDeclarationFamily family $
        if isTotal
          then makeTotalAtlasMapValue productValueForm NoInsertion valueMap semantics
          else makeFederationMapValue
            productValueForm
            NoInsertion
            valueMap
            federation
            inhabitation
            DefinedInterpretedMapLength
            MapOrderedView
            semantics

concatenateValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
concatenateValues sourceLeft sourceRight = do
  leftView <- interpretedCoalizedMapViewChecked sourceLeft
  rightView <- interpretedCoalizedMapViewChecked sourceRight
  let hasCoalizedOperand = isJust leftView || isJust rightView
      retainCoalizedView result
        | hasCoalizedOperand = withSelfCoalizedEnumeration result
        | otherwise = result
      left = maybe sourceLeft coalizedMapOrdinalValue leftView
      right = maybe sourceRight coalizedMapOrdinalValue rightView
  retainCoalizedView <$> concatenateProjectedValues left right

concatenateProjectedValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
concatenateProjectedValues left right
  | isEmptyMap left
  , not (hasDependentArgumentFamily right) = Right right
  | isEmptyMap right
  , not (hasDependentArgumentFamily left) = Right left
  | Just concatenated <- tryConcatStringValues left right =
      Right concatenated
concatenateProjectedValues left right = do
  requireFederationDecision
    (decideFederationConcatenation
      (interpretedAtlasMapFederation left)
      (interpretedAtlasMapFederation right))
  normalizedRanges <-
    traverse canonicalizeRanges (concatenatedRanges left right)
  let insertionCapability =
        maybe
          (concatenateInsertionCapabilities left right)
          concatenateRangeCapability
          normalizedRanges
      (form, finalValues, components, semantics) =
        case normalizedRanges of
          Just ranges ->
            ( canonicalRangeForm left right ranges
            , mconcat
                (map
                  (interpretedMapFinalValues
                    . interpretedMap
                    . interpretedRangeValue)
                  ranges)
            , [rangeSemantics ranges]
            , rangeSemantics ranges
            )
          Nothing ->
            ( ConcatenatedMapForm left right
            , interpretedMapFinalValues (interpretedMap left)
                <> interpretedMapFinalValues (interpretedMap right)
            , interpretedMapComponents (interpretedMap left)
                <> interpretedMapComponents (interpretedMap right)
            , MapSemantics
                flatAtlasPages
                ( interpretedMapComponents (interpretedMap left)
                    <> interpretedMapComponents (interpretedMap right)
                )
            )
      pageCount
        | isZeroOrdinal (ordinalSequenceOrderType finalValues) = emptyAtlasPages
        | otherwise = max flatAtlasPages
            (max (interpretedMapPageCount (interpretedMap left))
                 (interpretedMapPageCount (interpretedMap right)))
      resultSemantics =
        case semantics of
          MapSemantics _ mapComponents ->
            MapSemantics pageCount mapComponents
          _ -> semantics
      checkedSourceMaps = case normalizedRanges of
        Just ranges -> map
          (interpretedMap . interpretedRangeValue)
          ranges
        Nothing -> map interpretedMap [left, right]
      flattenOperands =
        case normalizedRanges of
          Just _ -> True
          Nothing ->
            not (isEmptyMap left || isEmptyMap right)
              && canFlattenConcatenationOperand left
              && canFlattenConcatenationOperand right
      preservedSemantics =
        ConcatenationSemantics
          (concatenationMembers (interpretedSemantics left)
            <> concatenationMembers (interpretedSemantics right))
      finalSemantics
        | flattenOperands = resultSemantics
        | otherwise = preservedSemantics
      resultMap = InterpretedMap pageCount finalValues
        (checkedMapValueAt checkedSourceMaps)
        (if flattenOperands then components else [preservedSemantics])
      federation
        | operandsAreTotal
        , atlasMapFederationExpressionIsSingleton (interpretedAtlasMapFederation left)
        , atlasMapFederationExpressionIsSingleton (interpretedAtlasMapFederation right) =
            SingletonAtlasMapFederation resultMap
        | otherwise =
            ConcatenatedAtlasMapFederation
              (interpretedAtlasMapFederation left)
              (interpretedAtlasMapFederation right)
      lengthCapability =
        case (interpretedLengthable left, interpretedLengthable right) of
          (Just _, Just _) -> DefinedInterpretedMapLength
          _ -> IndeterminateInterpretedMapLength
      resultIsTotal =
        operandsAreTotal && atlasMapFederationExpressionIsSingleton federation
      concatenatedInhab =
        productInhabitationMaybe
          (\l r -> either (const Nothing) Just (concatenateValues l r))
          (interpretedValueInhabitation left)
          (interpretedValueInhabitation right)
      resultInhabitation
        | maybe False (const True) normalizedRanges = UnknownInhabitation
        | otherwise = concatenatedInhab
      result
        | resultIsTotal =
            makeTotalMapValue
              form
              insertionCapability
              resultMap
              lengthCapability
              MapOrderedView
              finalSemantics
        | otherwise =
            makeFederationMapValue
              form
              insertionCapability
              resultMap
              federation
              resultInhabitation
              lengthCapability
              MapOrderedView
              finalSemantics
      concatenatedFamily =
        appendDependentDeclarationFamilies
          [ interpretedDependentDeclarationFamily left
          , interpretedDependentDeclarationFamily right
          ]
  pure (maybe result (`withDependentDeclarationFamily` result) concatenatedFamily)
  where
    operandsAreTotal =
      hasConcreteSource left && hasConcreteSource right

-- | Append checked ordinal callbacks with the same ordinal arithmetic used by
-- 'appendOrdinalSequence'. Keeping this separate from the unchecked
-- structural view lets concatenation stay lazy without erasing a producer's
-- failure.
checkedMapValueAt
  :: [InterpretedMap]
  -> Ordinal
  -> Either InterpretingError (Maybe InterpretedValue)
checkedMapValueAt [] _ = Right Nothing
checkedMapValueAt (valueMap : remaining) position
  | position `ordinalLT` orderType =
      interpretedMapValueAtChecked valueMap position
  | otherwise = case subtractOrdinal orderType position of
      Just relative -> checkedMapValueAt remaining relative
      Nothing -> Right Nothing
  where
    orderType = interpretedMapFinalOrderType valueMap

concatenateInsertionCapabilities
  :: InterpretedValue
  -> InterpretedValue
  -> InsertionCapability
concatenateInsertionCapabilities left right =
  case
      ( interpretedInsertionCapability left
      , interpretedInsertionCapability right
      ) of
    (ValidInsertion leftInsertion, ValidInsertion rightInsertion) ->
      ValidInsertion
        (appendSomeSuperEllipsisInsertion leftInsertion rightInsertion)
    (RejectedInsertion rejection, _) -> RejectedInsertion rejection
    (_, RejectedInsertion rejection) -> RejectedInsertion rejection
    _ -> NoInsertion

-- A specification retains the certified total map that originally selected
-- its target. When it is embedded in a concatenation, that concrete source is
-- still available as data even though the standalone specification itself is
-- intentionally non-total.
hasConcreteSource :: InterpretedValue -> Bool
hasConcreteSource value
  | interpretedValueHasTotalMap value = True
  | Just (DependentDeclarationValueForm decl) <- exactValueForm value
  , Just _ <- declarationAssignedValue decl = True
  | otherwise = False

-- | Opt-in flattening into 'MapSemantics': only plain total maps/atoms (and
-- coalized maps whose 'interpretedMapComponents' carry their single semantic
-- operand) flatten; federations, tagged wrappers, and dependent declarations stay
-- in 'ConcatenationSemantics'.
canFlattenConcatenationOperand :: InterpretedValue -> Bool
canFlattenConcatenationOperand value = case valueView value of
  SpecifiedValue _ _ -> False
  ExactValue form -> case form of
    CoalizationForm _ -> True
    DependentDeclarationValueForm _ -> False
    EitherForm _ -> False
    StringFederationForm _ -> False
    StringTemplateForm _ -> False
    DependentSumForm _ -> False
    NeverForm -> False
    ExpressionBlockForm _ -> False
    DeclarationExpressionForm _ -> False
    SyntaxExpressionForm _ -> False
    FunctionForm _ -> False
    SkipForm _ -> False
    _ -> interpretedValueHasTotalMap value

concatenationMembers :: ValueSemantics -> [ValueSemantics]
concatenationMembers (ConcatenationSemantics members) = members
concatenationMembers value = [value]

canonicalRangeForm
  :: InterpretedValue
  -> InterpretedValue
  -> [EvaluatedRange]
  -> ValueForm
canonicalRangeForm left right [valueRange]
  | atlasMapFederationExpressionIsSingleton
      (interpretedAtlasMapFederation left)
      && atlasMapFederationExpressionIsSingleton
        (interpretedAtlasMapFederation right) =
      RangeForm valueRange
canonicalRangeForm left right ranges =
  RangeConcatenationForm ranges (Just (left, right))

rangeSemantics :: [EvaluatedRange] -> ValueSemantics
rangeSemantics [valueRange] = RangeSemantics (rangeDescription valueRange)
rangeSemantics ranges =
  RangeConcatenationSemantics (map rangeDescription ranges)

concatenatedRanges
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe [EvaluatedRange]
concatenatedRanges left right = do
  leftRanges <- valueRanges left
  rightRanges <- valueRanges right
  pure (leftRanges <> rightRanges)
