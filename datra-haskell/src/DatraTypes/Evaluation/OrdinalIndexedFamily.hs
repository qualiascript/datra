-- | Canonical ordinal-indexed value families.
--
-- Any semantic ordered Atlas map is an atomic family. A sequential map whose
-- members are such families is their lexicographic product: its first member
-- is the outermost coordinate and its last member varies fastest.
module Evaluation.OrdinalIndexedFamily
  ( OrdinalFamily (..)
  , OrdinalIndexedFamily
  , OrdinalIndexedProductFamily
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
  , isZeroOrdinal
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
  ( maybeStringValue
  , nonEmptyStringValue
  , valueNonEmptyString
  )
import Evaluation.Construction (makeIdentifierExpression)
import Evaluation.Error (InterpretingError)
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Coalization (coalizeValue)
import Evaluation.Identifier
  ( decideDeclarationHeadSubfederation
  , declarationSingleLiteral
  , declarationValueAtUnderlying
  , evaluatedDeclarationValue
  , identifierTypeValue
  )
import Evaluation.Map (emptyAtlasMap, makeFlatAtlasMap)
import Evaluation.Numerical (requireFiniteInteger)
import Evaluation.Ordinal (requireRangeUpperBoundary)
import Evaluation.Specification.Decision (decisionProved)
import Evaluation.Value
import IntegerRange.Interval (integerOffset)
import Numeric.Natural (Natural)
import SuperEllipsisInsertion (someSuperEllipsisInsertionPositionsOf)
import ValuedIntegerRange qualified

data OrdinalFamily value = OrdinalFamily
  { ordinalFamilyOrderType :: Ordinal
  , ordinalFamilyValueAt :: Ordinal -> Either InterpretingError (Maybe value)
  , ordinalFamilyPositionsOf :: Maybe (value -> Either InterpretingError [Ordinal])
  }

type OrdinalIndexedFamily = OrdinalFamily InterpretedValue
type OrdinalIndexedProductFamily = OrdinalFamily [InterpretedValue]

-- | Recognize values with a canonical ordinal order. Limit endpoints such as
-- @from 0 to Infinity@ still do not enter this fragment: they are coalized
-- composites and therefore do not expose an ordered Atlas-map view.
ordinalIndexedValueFamily
  :: InterpretedValue
  -> Maybe OrdinalIndexedFamily
ordinalIndexedValueFamily value =
  case evaluatedDeclarationValue value of
    Just decl -> dependentDeclarationOrdinalFamily value decl
    Nothing -> case exactValueForm value of
      Just (StringFederationForm lang) -> stringLangOrdinalFamily lang
      Just (IdentifierFederationForm lang) -> nonEmptyLangOrdinalFamily lang
      Just (CoalizationForm operand) -> do
        family <- ordinalIndexedValueFamily operand
        pure family
          { ordinalFamilyValueAt =
              fmap (fmap coalizeValue) . ordinalFamilyValueAt family
          , ordinalFamilyPositionsOf =
              (\positions selected -> case exactValueForm selected of
                Just (CoalizationForm source) -> positions source
                _ -> Right []) <$> ordinalFamilyPositionsOf family
          }
      Just (SequentialMapForm members) ->
        productFamily <$> traverse ordinalIndexedValueFamily members
      Just (EitherForm alternatives) -> do
        left <- ordinalIndexedValueFamily (evaluatedEitherLeft alternatives)
        right <- ordinalIndexedValueFamily (evaluatedEitherRight alternatives)
        pure (ordinalIndexedSumFamily left right)
      _ -> atomicFamily value

dependentDeclarationOrdinalFamily
  :: InterpretedValue
  -> EvaluatedDependentDeclarationValue
  -> Maybe OrdinalIndexedFamily
dependentDeclarationOrdinalFamily familyValue decl = do
  underlyingFamily <- ordinalIndexedValueFamily (declarationEffectivePayload decl)
  let namedFamily = case evaluatedDeclHead decl of
        StaticDeclarationHead binding -> do
          nameFamily <- nonEmptyLangOrdinalFamily (binderNameLanguage (namedSlotBinder binding))
          let productOrd = ordinalIndexedProductOfFamilies [nameFamily, underlyingFamily]
          pure OrdinalFamily
            { ordinalFamilyOrderType = ordinalFamilyOrderType productOrd
            , ordinalFamilyValueAt = \position -> do
                pair <- ordinalFamilyValueAt productOrd position
                pure $ case pair of
                  Just [nameVal, underlyingVal]
                    | Just (IdentifierExpressionForm lit) <- exactValueForm nameVal ->
                        Just (identifierTypeValue (nonEmptyLangLiteral lit) underlyingVal)
                  _ -> Nothing
            , ordinalFamilyPositionsOf =
                (\positions selected ->
                  case evaluatedDeclarationValue selected of
                    Just selectedDecl
                      | Just lit <- declarationSingleLiteral selectedDecl ->
                          positions [makeIdentifierExpression lit, declarationEffectivePayload selectedDecl]
                    _ -> Right [])
                  <$> ordinalFamilyPositionsOf productOrd
            }
        DynamicDeclarationHead {} ->
          pure underlyingFamily
            { ordinalFamilyValueAt =
                fmap (>>= declarationValueAtUnderlying familyValue)
                  . ordinalFamilyValueAt underlyingFamily
            , ordinalFamilyPositionsOf =
                (\positions selected ->
                  case evaluatedDeclarationValue selected of
                    Just selectedDecl
                      | decisionProved (decideDeclarationHeadSubfederation selectedDecl decl) ->
                          positions (declarationEffectivePayload selectedDecl)
                    _ -> Right [])
                  <$> ordinalFamilyPositionsOf underlyingFamily
            }
  case declarationHeadRequirement decl of
    RequiredSlotName -> namedFamily
    OptionalSlotName -> do
      named <- namedFamily
      pure (ordinalIndexedSumFamily named underlyingFamily)

finiteValueListOrdinalFamily :: [InterpretedValue] -> OrdinalIndexedFamily
finiteValueListOrdinalFamily values = OrdinalFamily
  { ordinalFamilyOrderType = finiteOrdinal (fromIntegral (length values))
  , ordinalFamilyValueAt = \position ->
      Right (naturalAtOrdinal position >>= (`listSlotAt` values))
  , ordinalFamilyPositionsOf = Just $ \witness ->
      Right (map (finiteOrdinal . slotOffset) (matchingSlotIndices (`valuesProveEqual` witness) values))
  }

stringLangOrdinalFamily :: StringLang -> Maybe OrdinalIndexedFamily
stringLangOrdinalFamily lang = case langFiniteEnumeration lang of
  Just (_, keys) -> Just (finiteValueListOrdinalFamily (map maybeStringValue keys))
  Nothing
    | lang == langNaturalLiteral -> Just naturalLiteralOrdinalFamily
    | otherwise -> Nothing

naturalLiteralOrdinalFamily :: OrdinalIndexedFamily
naturalLiteralOrdinalFamily = OrdinalFamily
  { ordinalFamilyOrderType = omega
  , ordinalFamilyValueAt = \position ->
      Right (nonEmptyStringValue . encodeNatural <$> naturalAtOrdinal position)
  , ordinalFamilyPositionsOf = Just $ \witness ->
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

-- The lexicographic product A x B has B as its contiguous block, hence order
-- type |B| * |A|. Primitive coordinates have finite or omega order, so finite
-- products remain monomials below omega^omega.
ordinalIndexedProductOfFamilies :: [OrdinalIndexedFamily] -> OrdinalIndexedProductFamily
ordinalIndexedProductOfFamilies [] = OrdinalFamily
  { ordinalFamilyOrderType = finiteOrdinal 1
  , ordinalFamilyValueAt = \position ->
      Right (if isZeroOrdinal position then Just [] else Nothing)
  , ordinalFamilyPositionsOf = Just $ \values ->
      Right [finiteOrdinal 0 | null values]
  }
ordinalIndexedProductOfFamilies (outer : remaining) = OrdinalFamily
  { ordinalFamilyOrderType =
      multiplyOrdinals tailOrder outerOrder
  , ordinalFamilyValueAt = \position ->
      case splitOrdinalBlock tailOrder position of
        Nothing -> Right Nothing
        Just (outerPosition, tailPosition) -> do
          outerValue <- ordinalFamilyValueAt outer outerPosition
          case outerValue of
            Nothing -> Right Nothing
            Just value -> fmap (value :) <$> ordinalFamilyValueAt tailFamily tailPosition
  , ordinalFamilyPositionsOf = do
      outerPositions <- ordinalFamilyPositionsOf outer
      tailPositions <- ordinalFamilyPositionsOf tailFamily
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
    tailFamily = ordinalIndexedProductOfFamilies remaining
    tailOrder = ordinalFamilyOrderType tailFamily
    outerOrder = ordinalFamilyOrderType outer

atomicFamily :: InterpretedValue -> Maybe OrdinalIndexedFamily
atomicFamily value = do
  values <- orderedAtlasMapView value
  let orderType = ordinalSequenceOrderType values
  pure OrdinalFamily
    { ordinalFamilyOrderType = orderType
    , ordinalFamilyValueAt = sequence . ordinalSequenceValueAt values
    , ordinalFamilyPositionsOf = case naturalAtOrdinal orderType of
        Just size -> Just (finitePositions values size)
        Nothing -> fmap (Right .) (transfinitePositions value)
    }

finitePositions
  :: OrdinalSequence (Either InterpretingError InterpretedValue)
  -> Natural
  -> InterpretedValue
  -> Either InterpretingError [Ordinal]
finitePositions values size witness = concat <$> traverse findPosition (naturalsBelow size)
  where
    findPosition index = do
      let position = finiteOrdinal index
      member <- sequence (ordinalSequenceValueAt values position)
      pure [position | maybe False (`valuesProveEqual` witness) member]

transfinitePositions :: InterpretedValue -> Maybe (InterpretedValue -> [Ordinal])
transfinitePositions family = case exactValueForm family of
  Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range)) ->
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
productFamily members = OrdinalFamily
  { ordinalFamilyOrderType = ordinalFamilyOrderType components
  , ordinalFamilyValueAt = \position ->
      fmap makeProductWitness <$> ordinalFamilyValueAt components position
  , ordinalFamilyPositionsOf =
      (\positions member -> finiteMapValuesChecked member >>= maybe (Right []) positions)
        <$> ordinalFamilyPositionsOf components
  }
  where
    components = ordinalIndexedProductOfFamilies members
    makeProductWitness [] = emptyAtlasMap
    makeProductWitness values = makeFlatAtlasMap values

ordinalIndexedSumFamily
  :: OrdinalFamily value
  -> OrdinalFamily value
  -> OrdinalFamily value
ordinalIndexedSumFamily left right = OrdinalFamily
  { ordinalFamilyOrderType =
      addOrdinals leftOrder rightOrder
  , ordinalFamilyValueAt = \position ->
      if ordinalLT position leftOrder
        then ordinalFamilyValueAt left position
        else maybe (Right Nothing) (ordinalFamilyValueAt right)
          (subtractOrdinal leftOrder position)
  , ordinalFamilyPositionsOf = do
      leftPositions <- ordinalFamilyPositionsOf left
      rightPositions <- ordinalFamilyPositionsOf right
      pure $ \member -> (<>) <$> leftPositions member
        <*> (map (addOrdinals leftOrder) <$> rightPositions member)
  }
  where
    leftOrder = ordinalFamilyOrderType left
    rightOrder = ordinalFamilyOrderType right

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
