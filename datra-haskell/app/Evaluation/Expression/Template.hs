-- | Canonical projection and inversion for evaluated string templates.
-- Template structure and typed capture admission live here; expression
-- orchestration consumes the resulting values without rebuilding them.
module Evaluation.Expression.Template
  ( compileCaptureOrdinalFamily
  , templateCaptures
  , canonicalTemplateText
  , PreparedTemplateNameInverse
  , prepareTemplateNameInverse
  , prepareTemplateNameImage
  , templateNameSourceOrder
  , recoverTemplateName
  , requireNameWitness
  , canonicalDeclarationDescriptorText
  ) where

import Control.Monad (foldM)
import Data.List (isSuffixOf, stripPrefix)
import Data.Map.Strict qualified as Map
import Data.Maybe (listToMaybe)
import DatraLanguage.Identifier
  ( canonicalIntegerValue
  , isAsciiDigit
  , splitDecimalIntegerPrefix
  )
import DatraOrdinal (Ordinal, finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import DatraTypes
import DatraTypes.LookupCapture
import Numeric.Natural (Natural)

templateCaptures :: EvaluatedStringTemplate -> [LookupCapture]
templateCaptures template =
  [ LookupCapture index schema bound
  | EvaluatedStringTemplateCapture index schema bound <-
      evaluatedStringTemplateSegments template
  ]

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

data PreparedTemplateNameInverse = PreparedTemplateNameInverse
  { templateNameSourceOrder :: Ordinal
  , recoverTemplateName :: String -> Decision (Ordinal, [InterpretedValue])
  }

data PreparedTemplateNames = PreparedTemplateNames
  { preparedTemplateNameImage :: StringImage [InterpretedValue]
  , preparedTemplateNamePositions
      :: Maybe (String -> Decision (Ordinal, [InterpretedValue]))
  }

-- | Lookup additionally requires positions in the template's source order.
prepareTemplateNameInverse
  :: EvaluatedStringTemplate
  -> Either InterpretingError PreparedTemplateNameInverse
prepareTemplateNameInverse template = do
  family <- compileCaptureOrdinalFamily (templateCaptures template)
  names <- prepareTemplateNames template (Just family)
  recover <- maybe (Left InjectiveValueConstructionNotImplemented) Right
    (preparedTemplateNamePositions names)
  pure (PreparedTemplateNameInverse (ordinalIndexedProductOrderType family) recover)

-- | Name membership is available independently of ordinal enumeration.
prepareTemplateNameImage
  :: EvaluatedStringTemplate
  -> Either InterpretingError (StringImage [InterpretedValue])
prepareTemplateNameImage template =
  preparedTemplateNameImage <$> prepareTemplateNames template family
  where
    family = ordinalIndexedProductFamily (map captureBound (templateCaptures template))

-- | Build the same name evidence for declaration admission and lookup. A
-- finite proof records positions as it enumerates the image; a structural
-- proof uses the source's positional inverse when available.
prepareTemplateNames
  :: EvaluatedStringTemplate
  -> Maybe OrdinalIndexedProductFamily
  -> Either InterpretingError PreparedTemplateNames
prepareTemplateNames template source =
  case source of
    Just family
      | Just size <- naturalAtOrdinal (ordinalIndexedProductOrderType family) -> do
          image <- finiteTemplateImage template family size
          let selectName key = case selectStringImageMember image key of
                DecisionProved (_, values) -> DecisionProved values
                DecisionRefuted -> DecisionRefuted
                DecisionUndecidable -> DecisionUndecidable
          pure PreparedTemplateNames
            { preparedTemplateNameImage = image {selectStringImageMember = selectName}
            , preparedTemplateNamePositions = Just (selectStringImageMember image)
            }
    _ -> do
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
      DecisionRefuted -> DecisionRefuted
      DecisionUndecidable -> DecisionUndecidable
      DecisionProved witness ->
        maybe DecisionRefuted DecisionProved (listToMaybe
          [ (position, values)
          | position <- positions witness
          , Just values <- [ordinalIndexedProductValuesAt family position]
          , sameCaptureTuple values witness
          ])

finiteTemplateImage
  :: EvaluatedStringTemplate
  -> OrdinalIndexedProductFamily
  -> Natural
  -> Either InterpretingError (StringImage (Ordinal, [InterpretedValue]))
finiteTemplateImage template family size = do
  inverse <- foldM insertWitness Map.empty (naturalsBelow size)
  pure (templateStringImage template (Just (Map.keys inverse))
    (maybe DecisionRefuted DecisionProved . (`Map.lookup` inverse)))
  where
    insertWitness inverse index = do
      let position = finiteOrdinal index
      values <- maybe (Left InjectiveValueConstructionNotImplemented) Right
        (ordinalIndexedProductValuesAt family position)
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
  StringImage keys (affix segments) (affix (reverse segments))
  where
    segments = evaluatedStringTemplateSegments template
    affix (EvaluatedStringTemplateLiteral literal : _) = literal
    affix _ = []

data CaptureNameCodec
  = FixedCaptureName String InterpretedValue
  | DecimalCaptureName (String -> Maybe InterpretedValue)
  | StringCaptureName

-- | Retain a single structural cut for each capture. A fixed value accepts
-- its exact prefix, a following non-digit can delimit a decimal, and the
-- final literal is anchored at the end. An open string can use that last
-- cut because its conversion is the identity.
prepareStructuralTemplateNameImage
  :: EvaluatedStringTemplate
  -> Either InterpretingError (StringImage [InterpretedValue])
prepareStructuralTemplateNameImage template =
  templateStringImage template Nothing <$> prepare 0
    (evaluatedStringTemplateSegments template)
  where
    prepare _ [] = Right (\input -> if null input then DecisionProved [] else DecisionRefuted)
    prepare index (EvaluatedStringTemplateLiteral literal : rest) = do
      remaining <- prepare index rest
      pure (maybe DecisionRefuted remaining . stripPrefix literal)
    prepare index (EvaluatedStringTemplateCapture captureIndex _ bound : rest)
      | captureIndex == index = do
          decode <- prepareCapture bound rest
          remaining <- prepare (index + 1) rest
          pure $ \input -> case decode input of
            Nothing -> DecisionRefuted
            Just (value, suffix) -> prepend (admit bound value) (remaining suffix)
      | otherwise = Left InjectiveValueConstructionNotImplemented

    prepareCapture bound rest = do
      codec <- captureNameCodec bound
      case codec of
        FixedCaptureName spelling value ->
          Right (fmap (value,) . stripPrefix spelling)
        DecimalCaptureName decode ->
          prepareSplit True rest decode
        StringCaptureName ->
          prepareSplit False rest (either (const Nothing) Just . asciiStringValue)

    prepareSplit decimal rest decode = do
      split <- splitCapture decimal rest
      pure $ \input -> do
        (captured, suffix) <- split input
        value <- decode captured
        pure (value, suffix)

    splitCapture _ [] = Right (\input -> Just (input, []))
    splitCapture _ [EvaluatedStringTemplateLiteral literal] =
      Right $ \input ->
        if literal `isSuffixOf` input
          then Just (splitAt (length input - length literal) input)
          else Nothing
    splitCapture True (EvaluatedStringTemplateLiteral (first : _) : _)
      | not (isAsciiDigit first) =
          Right (Just . splitDecimalIntegerPrefix)
    splitCapture _ _ = Left InjectiveValueConstructionNotImplemented

    admit bound value = case decideValueSubfederation value bound of
      DecisionProved () -> DecisionProved value
      DecisionRefuted -> DecisionRefuted
      DecisionUndecidable -> DecisionUndecidable

    prepend (DecisionProved value) (DecisionProved rest) = DecisionProved (value : rest)
    prepend DecisionRefuted _ = DecisionRefuted
    prepend _ DecisionRefuted = DecisionRefuted
    prepend _ _ = DecisionUndecidable

captureNameCodec :: InterpretedValue -> Either InterpretingError CaptureNameCodec
captureNameCodec bound
  | interpretedValueHasTotalMap bound =
      (`FixedCaptureName` bound) <$> captureNameText bound
  | stringConversionIsIdentity bound || hasClosedStringImage =
      Right StringCaptureName
  | hasDecimalNameImage bound =
      Right (DecimalCaptureName (fmap integerValue . canonicalIntegerValue))
  | otherwise = Left InjectiveValueConstructionNotImplemented
  where
    hasClosedStringImage = case finiteStringFederationMembers bound of
      Just _ -> True
      Nothing -> False

requireNameWitness :: Decision witness -> Either InterpretingError (Maybe witness)
requireNameWitness decision = case decision of
  DecisionProved witness -> Right (Just witness)
  DecisionRefuted -> Right Nothing
  DecisionUndecidable -> Left InjectiveValueConstructionNotImplemented

canonicalDeclarationDescriptorText
  :: EvaluatedStringTemplate
  -> Either InterpretingError String
canonicalDeclarationDescriptorText template =
  concat <$> traverse projectSegment
    (evaluatedStringTemplateSegments template)
  where
    projectSegment (EvaluatedStringTemplateLiteral literal) = Right literal
    projectSegment (EvaluatedStringTemplateCapture _ schema _) =
      canonicalValueText schema

naturalListAt :: Natural -> [value] -> Maybe value
naturalListAt 0 (value : _) = Just value
naturalListAt index (_ : remaining) = naturalListAt (index - 1) remaining
naturalListAt _ [] = Nothing

compileCaptureOrdinalFamily
  :: [LookupCapture]
  -> Either InterpretingError OrdinalIndexedProductFamily
compileCaptureOrdinalFamily captures = case ordinalIndexedProductFamily bounds of
  Just family -> Right family
  Nothing -> case
      [capture | capture <- captures
        , Nothing <- [ordinalIndexedValueFamily (captureBound capture)]] of
    capture : _ -> report (captureIndex capture) (captureSchema capture)
    [] -> report 0 (makeAtlasMap 2 bounds)
  where
    bounds = map captureBound captures
    report index schema = Left (case canonicalValueText schema of
      Left failure -> failure
      Right rendered -> LookupCaptureHasNoGenericMapView index rendered)
