-- | Canonical ordinal-indexed value families.
--
-- Any semantic ordered Atlas map is an atomic family. A sequential map whose
-- members are such families is their lexicographic product: its first member
-- is the outermost coordinate and its last member varies fastest.
module Evaluation.OrdinalIndexedFamily
  ( OrdinalIndexedFamily (..)
  , OrdinalIndexedProductFamily (..)
  , ordinalIndexedProductFamily
  , ordinalIndexedProductOfFamilies
  , ordinalIndexedSumFamily
  , ordinalIndexedValueFamily
  , stringLangOrdinalFamily
  , nonEmptyLangOrdinalFamily
  ) where

import DatraLanguage.SlotIndex (listSlotAt, matchingSlotIndices, slotOffset)
import DatraOrdinal
  ( Ordinal
  , addOrdinals
  , finiteOrdinal
  , multiplyOrdinals
  , naturalAtOrdinal
  , naturalsBelow
  , omega
  , ordinal
  , ordinalCoefficients
  , ordinalLT
  , subtractOrdinal
  )
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalNatural
  , encodeNatural
  , langNaturalLiteral
  )
import DatraTypes.Strings.Internal.Lang
  ( StringLang
  , langFiniteEnumeration
  , nonEmptyLangFiniteKeys
  , nonEmptyLangLiteral
  )
import DatraTypes.Strings.Value
  ( emptyMapValue
  , maybeStringValue
  , nonEmptyStringValue
  , valueNonEmptyString
  )
import Evaluation.Construction (makeIdentifierExpression)
import Evaluation.Error (InterpretingError)
import Evaluation.Federation.Structure (finiteMapValuesChecked, sequenceOperands)
import Evaluation.Coalization (coalizeValue)
import Evaluation.Identifier
  ( decideIdentifierNameSubfederation
  , evaluatedIdentifierSingleLiteral
  , evaluatedIdentifierType
  , identifierTypeValue
  , identifierValueAtUnderlying
  )
import Evaluation.Map (makeAtlasMap)
import Evaluation.Numerical (requireFiniteInteger)
import Evaluation.Ordinal (requireRangeUpperBoundary)
import Evaluation.Specification.Decision (Decision (DecisionProved))
import Evaluation.Value
import IntegerRange.Interval (integerOffset)
import Numeric.Natural (Natural)
import SuperEllipsisInsertion (someSuperEllipsisInsertionPositionsOf)
import ValuedIntegerRange qualified

data OrdinalIndexedFamily = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType :: Ordinal
  , ordinalIndexedFamilyValueAt :: Ordinal -> Either InterpretingError (Maybe InterpretedValue)
  , ordinalIndexedFamilyPositionsOf :: Maybe (InterpretedValue -> Either InterpretingError [Ordinal])
  }

data OrdinalIndexedProductFamily = OrdinalIndexedProductFamily
  { ordinalIndexedProductOrderType :: Ordinal
  , ordinalIndexedProductValuesAt
      :: Ordinal -> Either InterpretingError (Maybe [InterpretedValue])
  , ordinalIndexedProductPositionsOf
      :: Maybe ([InterpretedValue] -> Either InterpretingError [Ordinal])
  }

-- | Recognize values with a canonical ordinal order. Limit endpoints such as
-- @from 0 to Infinity@ still do not enter this fragment: they are coalized
-- composites and therefore do not expose an ordered Atlas-map view.
ordinalIndexedValueFamily
  :: InterpretedValue
  -> Maybe OrdinalIndexedFamily
ordinalIndexedValueFamily value =
  case evaluatedIdentifierType value of
    Just identifier -> dependentArgumentOrdinalFamily value identifier
    Nothing -> case interpretedForm value of
      StringFederationForm lang -> stringLangOrdinalFamily lang
      IdentifierFederationForm lang -> nonEmptyLangOrdinalFamily lang
      CoalizationForm operand -> do
        family <- ordinalIndexedValueFamily operand
        pure family
          { ordinalIndexedFamilyValueAt =
              fmap (fmap coalizeValue) . ordinalIndexedFamilyValueAt family
          , ordinalIndexedFamilyPositionsOf =
              (\positions selected -> case interpretedForm selected of
                CoalizationForm source -> positions source
                _ -> Right []) <$> ordinalIndexedFamilyPositionsOf family
          }
      SequentialMapForm -> do
        members <- sequenceOperands value
        productFamily <$> traverse ordinalIndexedValueFamily members
      EitherForm alternatives -> do
        left <- ordinalIndexedValueFamily (evaluatedEitherLeft alternatives)
        right <- ordinalIndexedValueFamily (evaluatedEitherRight alternatives)
        pure (ordinalIndexedSumFamily left right)
      _ -> atomicFamily value

dependentArgumentOrdinalFamily
  :: InterpretedValue
  -> EvaluatedDependentArgumentType
  -> Maybe OrdinalIndexedFamily
dependentArgumentOrdinalFamily familyValue identifier = do
  underlyingFamily <- ordinalIndexedValueFamily (evaluatedIdentifierUnderlying identifier)
  case evaluatedIdentifierNameRule identifier of
    FixedIdentifierNames nameLang -> do
      nameFamily <- nonEmptyLangOrdinalFamily nameLang
      let productOrd = ordinalIndexedProductOfFamilies [nameFamily, underlyingFamily]
      pure OrdinalIndexedFamily
        { ordinalIndexedFamilyOrderType = ordinalIndexedProductOrderType productOrd
        , ordinalIndexedFamilyValueAt = \position -> do
            pair <- ordinalIndexedProductValuesAt productOrd position
            pure $ case pair of
              Just [nameVal, underlyingVal]
                | IdentifierExpressionForm lit <- interpretedForm nameVal ->
                    Just (identifierTypeValue (nonEmptyLangLiteral lit) underlyingVal)
              _ -> Nothing
        , ordinalIndexedFamilyPositionsOf =
            (\positions selected ->
              case evaluatedIdentifierType selected of
                Just selectedId
                  | Just lit <- evaluatedIdentifierSingleLiteral selectedId ->
                      positions [makeIdentifierExpression lit, evaluatedIdentifierUnderlying selectedId]
                _ -> Right [])
              <$> ordinalIndexedProductPositionsOf productOrd
        }
    SourceIdentifierNames {} ->
      pure underlyingFamily
        { ordinalIndexedFamilyValueAt =
            fmap (>>= identifierValueAtUnderlying familyValue)
              . ordinalIndexedFamilyValueAt underlyingFamily
        , ordinalIndexedFamilyPositionsOf =
            (\positions selected ->
              case evaluatedIdentifierType selected of
                Just selectedId
                  | decideIdentifierNameSubfederation selectedId identifier == DecisionProved () ->
                      positions (evaluatedIdentifierUnderlying selectedId)
                _ -> Right [])
              <$> ordinalIndexedFamilyPositionsOf underlyingFamily
        }

finiteValueListOrdinalFamily :: [InterpretedValue] -> OrdinalIndexedFamily
finiteValueListOrdinalFamily values = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType = finiteOrdinal (fromIntegral (length values))
  , ordinalIndexedFamilyValueAt = \position ->
      Right (naturalAtOrdinal position >>= (`listSlotAt` values))
  , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
      Right (map (finiteOrdinal . slotOffset) (matchingSlotIndices (`valuesProveEqual` witness) values))
  }

stringLangOrdinalFamily :: StringLang -> Maybe OrdinalIndexedFamily
stringLangOrdinalFamily lang
  | lang == langNaturalLiteral = Just naturalLiteralOrdinalFamily
  | otherwise = case langFiniteEnumeration lang of
      Just (0, _) -> ordinalIndexedValueFamily emptyMapValue
      Just (_, keys) -> Just (finiteValueListOrdinalFamily (map maybeStringValue keys))
      Nothing -> Nothing

naturalLiteralOrdinalFamily :: OrdinalIndexedFamily
naturalLiteralOrdinalFamily = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType = omega
  , ordinalIndexedFamilyValueAt = \position ->
      Right (nonEmptyStringValue . encodeNatural <$> naturalAtOrdinal position)
  , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
      Right $ case valueNonEmptyString witness >>= decodeCanonicalNatural of
        Just n -> [finiteOrdinal n]
        Nothing -> []
  }

nonEmptyLangOrdinalFamily :: NonEmptyStringLang -> Maybe OrdinalIndexedFamily
nonEmptyLangOrdinalFamily =
  fmap (finiteValueListOrdinalFamily . map makeIdentifierExpression)
    . nonEmptyLangFiniteKeys

-- | Form the lexicographic product without first erasing its components into
-- an Atlas map. This matters for infinite coordinates: the map's flattened
-- order cannot be inspected as a finite list, while the component values can
-- each expose their own ordinal-indexed capability directly.
ordinalIndexedProductFamily
  :: [InterpretedValue]
  -> Maybe OrdinalIndexedProductFamily
ordinalIndexedProductFamily = fmap ordinalIndexedProductOfFamilies . traverse ordinalIndexedValueFamily

ordinalIndexedProductOfFamilies :: [OrdinalIndexedFamily] -> OrdinalIndexedProductFamily
ordinalIndexedProductOfFamilies members =
  let components = componentFamily members
  in OrdinalIndexedProductFamily
    { ordinalIndexedProductOrderType = componentFamilyOrderType components
    , ordinalIndexedProductValuesAt = componentFamilyValueAt components
    , ordinalIndexedProductPositionsOf = componentFamilyPositionsOf components
    }

atomicFamily :: InterpretedValue -> Maybe OrdinalIndexedFamily
atomicFamily value = do
  values <- orderedAtlasMapView value
  let orderType = ordinalOrderedValuesOrderType values
  pure OrdinalIndexedFamily
    { ordinalIndexedFamilyOrderType = orderType
    , ordinalIndexedFamilyValueAt = sequence . ordinalOrderedValueAt values
    , ordinalIndexedFamilyPositionsOf = case naturalAtOrdinal orderType of
        Just size -> Just (finitePositions values size)
        Nothing -> fmap (Right .) (transfinitePositions value)
    }

finitePositions
  :: OrdinalOrderedValues (Either InterpretingError InterpretedValue)
  -> Natural
  -> InterpretedValue
  -> Either InterpretingError [Ordinal]
finitePositions values size witness = concat <$> traverse findPosition (naturalsBelow size)
  where
    findPosition index = do
      let position = finiteOrdinal index
      member <- sequence (ordinalOrderedValueAt values position)
      pure [position | maybe False (`valuesProveEqual` witness) member]

transfinitePositions :: InterpretedValue -> Maybe (InterpretedValue -> [Ordinal])
transfinitePositions family = case interpretedForm family of
  ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
    Just $ \member -> case requireFiniteInteger member of
      Right number
        | ValuedIntegerRange.valuedIntegerRangeContains range number
        , let start = ValuedIntegerRange.valuedIntegerRangeStart range
        , let direction = ValuedIntegerRange.valuedIntegerRangeDirection range
        -> [finiteOrdinal (integerOffset direction start number)]
      _ -> []
  _ -> case interpretedInsertionCapability family of
    ValidInsertion insertion -> Just $ \member -> case requireRangeUpperBoundary member of
      Right (_, position) -> someSuperEllipsisInsertionPositionsOf insertion position
      Left _ -> []
    _ -> Nothing

productFamily :: [OrdinalIndexedFamily] -> OrdinalIndexedFamily
productFamily members = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType = componentFamilyOrderType components
  , ordinalIndexedFamilyValueAt = \position ->
      fmap makeProductWitness <$> componentFamilyValueAt components position
  , ordinalIndexedFamilyPositionsOf =
      (\positions member -> finiteMapValuesChecked member >>= maybe (Right []) positions)
        <$> componentFamilyPositionsOf components
  }
  where
    components = componentFamily members
    makeProductWitness [] = makeAtlasMap 0 []
    makeProductWitness values = makeAtlasMap 2 values

ordinalIndexedSumFamily
  :: OrdinalIndexedFamily
  -> OrdinalIndexedFamily
  -> OrdinalIndexedFamily
ordinalIndexedSumFamily left right = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType =
      addOrdinals leftOrder rightOrder
  , ordinalIndexedFamilyValueAt = \position ->
      if ordinalLT position leftOrder
        then ordinalIndexedFamilyValueAt left position
        else maybe (Right Nothing) (ordinalIndexedFamilyValueAt right)
          (subtractOrdinal leftOrder position)
  , ordinalIndexedFamilyPositionsOf = do
      leftPositions <- ordinalIndexedFamilyPositionsOf left
      rightPositions <- ordinalIndexedFamilyPositionsOf right
      pure $ \member -> (<>) <$> leftPositions member
        <*> (map (addOrdinals leftOrder) <$> rightPositions member)
  }
  where
    leftOrder = ordinalIndexedFamilyOrderType left
    rightOrder = ordinalIndexedFamilyOrderType right

data ComponentFamily = ComponentFamily
  { componentFamilyOrderType :: Ordinal
  , componentFamilyValueAt :: Ordinal -> Either InterpretingError (Maybe [InterpretedValue])
  , componentFamilyPositionsOf :: Maybe ([InterpretedValue] -> Either InterpretingError [Ordinal])
  }

-- The lexicographic product A x B has B as its contiguous block, hence order
-- type |B| * |A|. Primitive coordinates have finite or omega order, so finite
-- products remain monomials below omega^omega.
componentFamily :: [OrdinalIndexedFamily] -> ComponentFamily
componentFamily [] = ComponentFamily
  { componentFamilyOrderType = finiteOrdinal 1
  , componentFamilyValueAt = \position ->
      Right (if position == finiteOrdinal 0 then Just [] else Nothing)
  , componentFamilyPositionsOf = Just $ \values ->
      Right [finiteOrdinal 0 | null values]
  }
componentFamily (outer : remaining) = ComponentFamily
  { componentFamilyOrderType =
      multiplyOrdinals tailOrder outerOrder
  , componentFamilyValueAt = \position ->
      case splitOrdinalBlock tailOrder position of
        Nothing -> Right Nothing
        Just (outerPosition, tailPosition) -> do
          outerValue <- ordinalIndexedFamilyValueAt outer outerPosition
          case outerValue of
            Nothing -> Right Nothing
            Just value -> fmap (value :) <$> componentFamilyValueAt tailFamily tailPosition
  , componentFamilyPositionsOf = do
      outerPositions <- ordinalIndexedFamilyPositionsOf outer
      tailPositions <- componentFamilyPositionsOf tailFamily
      pure $ \values -> case values of
        first : rest -> do
          heads <- outerPositions first
          if null heads then Right [] else do
            tails <- tailPositions rest
            pure [addOrdinals (multiplyOrdinals tailOrder headPosition) tailPosition
              | headPosition <- heads, tailPosition <- tails]
        [] -> Right []
  }
  where
    tailFamily = componentFamily remaining
    tailOrder = componentFamilyOrderType tailFamily
    outerOrder = ordinalIndexedFamilyOrderType outer

-- For a block c*omega^k, quotient and remainder are obtained from the
-- degree-k coefficient. The quotient is finite because every primitive
-- coordinate is indexed below omega.
splitOrdinalBlock
  :: Ordinal
  -> Ordinal
  -> Maybe (Ordinal, Ordinal)
splitOrdinalBlock block position = do
  (coefficient, width) <- monomial block
  let positionCoefficients = ordinalCoefficients position
  if length positionCoefficients > width
    then Nothing
    else
      let padded =
            replicate (width - length positionCoefficients) 0
              <> positionCoefficients
          leading = case padded of
            value : _ -> value
            [] -> 0
          trailing = case padded of
            _ : values -> values
            [] -> []
      in Just
          ( finiteOrdinal (leading `div` coefficient)
          , ordinal ((leading `mod` coefficient) : trailing)
          )

monomial :: Ordinal -> Maybe (Natural, Int)
monomial value =
  case ordinalCoefficients value of
    coefficient : remaining
      | coefficient > 0
      , all (== 0) remaining ->
          Just (coefficient, 1 + length remaining)
    _ -> Nothing
