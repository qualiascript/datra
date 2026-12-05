-- | Forward projection and inverse evidence for evaluated string templates.
module Evaluation.TemplateNames
  ( canonicalTemplateText
  , prepareTemplateNameEvidence
  , prepareTemplateNameImage
  , prepareTemplateNames
  , templateOrdinalFamily
  ) where

import Control.Monad (foldM)
import Data.List (isSuffixOf, sortOn, stripPrefix)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict qualified as Map
import DatraLanguage.AST.Operator (SourceCharacterOperator (MinusCharacterOperator), sourceOperatorCharacter)
import DatraLanguage.Identifier
  ( canonicalIntegerValue
  , isAsciiCharacter
  , isAsciiDigit
  , splitDecimalIntegerPrefix
  )
import DatraOrdinal (Ordinal, finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import Evaluation.Construction (makeAsciiString, makeInteger)
import Evaluation.Error (InterpretingError (..), NameOverlap (..))
import Evaluation.Numerical (hasDecimalNameImage, requireFiniteInteger)
import Evaluation.OrdinalIndexedFamily
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Specification.Decision (Decision (..), StringImage (..), mapDecision, prependDecision)
import Evaluation.Specification.String (finiteStringFederationMembers, valueProducesStrings)
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value
import Numeric.Natural (Natural)

templateOrdinalFamily
  :: EvaluatedStringTemplate
  -> Either (Natural, InterpretedValue) OrdinalIndexedProductFamily
templateOrdinalFamily template =
  ordinalIndexedProductOfFamilies <$> traverse requireFamily captures
  where
    captures = [(index, schema, bound)
      | EvaluatedStringTemplateCapture index schema bound <-
          NonEmpty.toList (evaluatedStringTemplateSegments template)]
    requireFamily (index, schema, bound) = maybe (Left (index, schema)) Right (captureOrdinalFamily bound)

makeAsciiStringChecked :: String -> Maybe InterpretedValue
makeAsciiStringChecked input
  | all isAsciiCharacter input = Just (makeAsciiString input)
  | otherwise = Nothing

canonicalTemplateText
  :: EvaluatedStringTemplate
  -> [InterpretedValue]
  -> Either InterpretingError String
canonicalTemplateText template values =
  concat <$> traverse (projectSegment values)
    (evaluatedStringTemplateSegments template)
  where
    projectSegment _ (EvaluatedStringTemplateLiteral literal) = Right literal
    projectSegment selectedValues
        (EvaluatedStringTemplateCapture index _ bound) = do
      selected <- maybe
        (Left AmbiguousStringTemplate)
        Right
        (naturalListAt index selectedValues)
      if hasDecimalNameImage bound
        then show <$> requireFiniteInteger selected
        else captureNameText selected

captureNameText :: InterpretedValue -> Either InterpretingError String
captureNameText value = case interpretedSemanticResult value of
  CanonicalAsciiString literal -> Right literal
  _ -> canonicalValueText value

-- | Name membership is available independently of ordinal enumeration.
prepareTemplateNameImage
  :: EvaluatedStringTemplate
  -> Either InterpretingError (StringImage [InterpretedValue])
prepareTemplateNameImage template =
  preparedTemplateNameImage <$> prepareTemplateNameEvidence template

prepareTemplateNameEvidence
  :: EvaluatedStringTemplate -> Either InterpretingError PreparedTemplateNames
prepareTemplateNameEvidence template = prepareTemplateNames template family
  where
    family = either (const Nothing) Just (templateOrdinalFamily template)

-- | Build the same name evidence for declaration admission and lookup. A
-- finite proof records positions as it enumerates the image; a structural
-- proof uses the source's positional inverse when available.
prepareTemplateNames
  :: EvaluatedStringTemplate
  -> Maybe OrdinalIndexedProductFamily
  -> Either InterpretingError PreparedTemplateNames
prepareTemplateNames template source
  | Just names <- evaluatedTemplateNames template = Right names
  | Just family <- source
  , Just size <- naturalAtOrdinal (ordinalIndexedProductOrderType family) = do
      image <- finiteTemplateImage template family size
      let selectName key = case selectStringImageMember image key of
            DecisionProved (_, values) -> DecisionProved values
            DecisionRefuted -> DecisionRefuted
            DecisionUndecidable -> DecisionUndecidable
      pure PreparedTemplateNames
        { preparedTemplateNameImage = image {selectStringImageMember = selectName}
        , preparedTemplateNamePositions = Just (Right . selectStringImageMember image)
        }
  | otherwise = do
      image <- prepareStructuralTemplateNameImage template
      pure PreparedTemplateNames
        { preparedTemplateNameImage = image
        , preparedTemplateNamePositions = do
            family <- source
            positions <- ordinalIndexedProductPositionsOf family
            pure (recoverPosition family (selectStringImageMember image) positions)
        }
  where
    recoverPosition family decode positions key = case decode key of
      DecisionRefuted -> Right DecisionRefuted
      DecisionUndecidable -> Right DecisionUndecidable
      DecisionProved witness -> positions witness >>= findWitness witness
      where
        findWitness _ [] = Right DecisionRefuted
        findWitness witness (position : remaining) = do
          selected <- ordinalIndexedProductValuesAt family position
          case selected of
            Just values | sameCaptureTuple values witness -> Right (DecisionProved (position, values))
            _ -> findWitness witness remaining

finiteTemplateImage
  :: EvaluatedStringTemplate
  -> OrdinalIndexedProductFamily
  -> Natural
  -> Either InterpretingError (StringImage (Ordinal, [InterpretedValue]))
finiteTemplateImage template family size = do
  inverse <- foldM insertWitness Map.empty (naturalsBelow size)
  let sourceOrder = map fst (sortOn (fst . snd) (Map.toList inverse))
  pure (templateStringImage template (Just sourceOrder)
    (maybe DecisionRefuted DecisionProved . (`Map.lookup` inverse)))
  where
    insertWitness inverse index = do
      let position = finiteOrdinal index
      values <- maybe (Left InjectiveValueConstructionNotImplemented) Right
        =<< ordinalIndexedProductValuesAt family position
      name <- canonicalTemplateText template values
      case Map.lookup name inverse of
        Nothing -> Right (Map.insert name (position, values) inverse)
        Just (_, previous)
          | sameCaptureTuple previous values -> Right inverse
          | otherwise -> Left (OverlappingNames (NameOverlap (Just name) Nothing))

sameCaptureTuple :: [InterpretedValue] -> [InterpretedValue] -> Bool
sameCaptureTuple left right =
  length left == length right && and (zipWith valuesProveEqual left right)

templateStringImage
  :: EvaluatedStringTemplate
  -> Maybe [String]
  -> (String -> Decision witness)
  -> StringImage witness
templateStringImage template keys =
  StringImage keys (affix segments) (affix (NonEmpty.reverse segments))
  where
    segments = evaluatedStringTemplateSegments template
    affix (EvaluatedStringTemplateLiteral literal :| _) = literal
    affix _ = []

data CaptureNameCodec
  = FixedCaptureName String InterpretedValue
  | DecimalCaptureName (String -> Maybe InterpretedValue)
  | StringCaptureName

-- | Try both orientations. The first proved direction fixes every cut; an
-- unrestricted string can be the final field in that direction. Decimals
-- consumed from the end require a boundary outside both digits and the sign.
prepareStructuralTemplateNameImage
  :: EvaluatedStringTemplate
  -> Either InterpretingError (StringImage [InterpretedValue])
prepareStructuralTemplateNameImage template
  | indices /= take (length indices) [0 ..] = Left InjectiveValueConstructionNotImplemented
  | otherwise = templateStringImage template Nothing <$> inverse
  where
    segments = NonEmpty.toList (evaluatedStringTemplateSegments template)
    indices = [index | EvaluatedStringTemplateCapture index _ _ <- segments]
    inverse = case prepare FromStart segments of
      Left InjectiveValueConstructionNotImplemented -> do
        decode <- prepare FromEnd (reverse segments)
        pure (mapDecision reverse . decode . reverse)
      result -> result

    prepare _ [] = Right (\input -> if null input then DecisionProved [] else DecisionRefuted)
    prepare direction (EvaluatedStringTemplateLiteral literal : rest) = do
      remaining <- prepare direction rest
      pure (maybe DecisionRefuted remaining . stripPrefix (orient direction literal))
    prepare direction (EvaluatedStringTemplateCapture _ _ bound : rest) = do
      decode <- prepareCapture direction bound rest
      remaining <- prepare direction rest
      pure $ \input -> case decode input of
        Nothing -> DecisionRefuted
        Just (value, suffix) -> prependDecision (admit bound value) (remaining suffix)

    prepareCapture direction bound rest = do
      codec <- captureNameCodec bound
      case codec of
        FixedCaptureName spelling value ->
          Right (fmap (value,) . stripPrefix (orient direction spelling))
        DecimalCaptureName decode ->
          prepareSplit direction True rest decode
        StringCaptureName ->
          prepareSplit direction False rest makeAsciiStringChecked

    prepareSplit direction decimal rest decode = do
      split <- splitCapture direction decimal rest
      pure $ \input -> do
        (captured, suffix) <- split input
        value <- decode (orient direction captured)
        pure (value, suffix)

    splitCapture _ _ [] = Right (\input -> Just (input, []))
    splitCapture direction _ [EvaluatedStringTemplateLiteral literal] =
      let suffix = orient direction literal
      in Right $ \input ->
        if suffix `isSuffixOf` input
          then Just (splitAt (length input - length suffix) input)
          else Nothing
    splitCapture direction True (EvaluatedStringTemplateLiteral literal : _)
      | first : _ <- orient direction literal
      , decimalBoundary direction first = Right (Just . splitDecimal direction)
    splitCapture _ _ _ = Left InjectiveValueConstructionNotImplemented

    admit bound value = case decideValueSubfederation value bound of
      DecisionProved () -> DecisionProved value
      DecisionRefuted -> DecisionRefuted
      DecisionUndecidable -> DecisionUndecidable

data Direction = FromStart | FromEnd

orient :: Direction -> [value] -> [value]
orient FromStart = id
orient FromEnd = reverse

decimalBoundary :: Direction -> Char -> Bool
decimalBoundary FromStart = not . isAsciiDigit
decimalBoundary FromEnd = \character -> not (isAsciiDigit character) && character /= minusSign

splitDecimal :: Direction -> String -> (String, String)
splitDecimal FromStart = splitDecimalIntegerPrefix
splitDecimal FromEnd = \input -> case span isAsciiDigit input of
  (digits, sign : rest) | sign == minusSign -> (digits <> [sign], rest)
  parts -> parts

minusSign :: Char
minusSign = sourceOperatorCharacter MinusCharacterOperator

captureNameCodec :: InterpretedValue -> Either InterpretingError CaptureNameCodec
captureNameCodec bound
  | interpretedValueHasTotalMap bound =
      (`FixedCaptureName` bound) <$> captureNameText bound
  | valueProducesStrings bound || hasClosedStringImage =
      Right StringCaptureName
  | hasDecimalNameImage bound =
      Right (DecimalCaptureName (fmap makeInteger . canonicalIntegerValue))
  | otherwise = Left InjectiveValueConstructionNotImplemented
  where
    hasClosedStringImage = case finiteStringFederationMembers bound of
      Just _ -> True
      Nothing -> False

naturalListAt :: Natural -> [value] -> Maybe value
naturalListAt 0 (value : _) = Just value
naturalListAt index (_ : remaining) = naturalListAt (index - 1) remaining
naturalListAt _ [] = Nothing

-- | Capture coordinates enumerate complete federation members. A string's
-- Atlas rows are characters, and the absent value has no Atlas rows.
captureOrdinalFamily :: InterpretedValue -> Maybe OrdinalIndexedFamily
captureOrdinalFamily bound
  | NothingForm <- interpretedForm bound = Just singleton
  | AsciiStringForm _ <- interpretedForm bound = Just singleton
  | CanonicalBoolean _ <- interpretedSemanticResult bound = Just singleton
  | Just keys <- finiteStringFederationMembers bound = Just OrdinalIndexedFamily
      { ordinalIndexedFamilyOrderType = finiteOrdinal (fromIntegral (length keys))
      , ordinalIndexedFamilyValueAt = Right . valueAt keys
      , ordinalIndexedFamilyPositionsOf = Just (Right . positionsOf keys)
      }
  | valueProducesStrings bound = Nothing
  | EitherForm alternatives <- interpretedForm bound = ordinalIndexedSumFamily
      <$> captureOrdinalFamily (evaluatedEitherLeft alternatives)
      <*> captureOrdinalFamily (evaluatedEitherRight alternatives)
  | otherwise = ordinalIndexedValueFamily bound
  where
    zero = finiteOrdinal 0
    singleton = OrdinalIndexedFamily
      { ordinalIndexedFamilyOrderType = finiteOrdinal 1
      , ordinalIndexedFamilyValueAt = \position -> Right (if position == zero then Just bound else Nothing)
      , ordinalIndexedFamilyPositionsOf = Just (\witness -> Right [zero | valuesProveEqual witness bound])
      }
    valueAt keys position = do
      index <- naturalAtOrdinal position
      key <- naturalListAt index keys
      makeAsciiStringChecked key
    positionsOf keys witness = case interpretedSemanticResult witness of
      CanonicalAsciiString key ->
        [finiteOrdinal index | (index, member) <- zip [0 ..] keys, key == member]
      _ -> []
