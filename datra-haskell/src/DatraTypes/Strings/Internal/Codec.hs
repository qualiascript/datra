-- | Unified bidirectional string interpolation codec and compiled-template
-- admission engine.
--
-- Purely semantic interpolation: primitive values encode via 'Decimal' or
-- 'Evaluation.Presentation.canonicalPrimitiveText' and never leak user
-- 'DeclarationPresentation' aliases. Contains zero hardcoded Datra surface
-- names (@"Infinity"@, @"-Infinity"@, @"true"@, @"false"@, @"nothing"@).
module DatraTypes.Strings.Internal.Codec
  ( StringCodec (..)
  , codecForDomain
  , constantStringValue
  , encodeInterpolatedValue
  , canonicalTemplateText
  , canonicalTemplateDatraString
  , templateOrdinalFamily
  , prepareTemplateEvidence
  , prepareTemplateImage
  , provedStringTemplateValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (PrimitiveAtlasMapFederation)
  )
import Control.Monad (foldM)
import Data.List (nubBy)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict qualified as Map
import DatraLanguage.AST (SimpleIdentifierString (..))
import DatraOrdinal
  ( Ordinal
  , finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omega
  )
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalInteger
  , decodeCanonicalNatural
  , encodeInteger
  , encodeNatural
  , langNaturalLiteral
  , regIntegerAll
  , regIntegerDownTo
  , regIntegerFrom
  , regIntegerRange
  , regNaturalFrom
  , regNaturalLiteral
  , regNaturalRange
  )
import DatraTypes.Strings.Internal.Lang
import DatraTypes.Strings.Internal.Template
import DatraTypes.Strings.Internal.Text
import DatraTypes.Strings.Value
  ( datraStringValue
  , stringLanguageOf
  , valueDatraString
  )
import Evaluation.Construction (makeInteger, makeNatural)
import Evaluation.Error
  ( InterpretingError
      ( AmbiguousStringTemplate
      , InvalidAsciiStringCharacter
      , OverlappingNames
      )
  , NameOverlap (..)
  )
import Evaluation.Numerical
  ( IntegerLimit (..)
  , complementedIntegerTypeIncludesInfinity
  , integerLimitNameImage
  , integerLimitProjection
  , makeIntegerLimit
  )
import Evaluation.OrdinalIndexedFamily
import Evaluation.Presentation (canonicalPrimitiveText, canonicalValueText)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import IntegerRange.Interval (IntegerRangeTarget (..))
import NaturalRange (NaturalRangeTarget (..))
import Numeric.Natural (Natural)
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

-- | Bidirectional semantic string codec for an interpolation capture domain.
data StringCodec = StringCodec
  { codecLanguage :: StringLang
  , codecDecode :: DatraString -> Decision InterpretedValue
  , codecOrdinal :: Maybe OrdinalIndexedFamily
  , codecInjective :: Either InterpretingError ()
  }

-- | Project a total value into its semantic interpolated 'DatraString'.
-- Non-total values return @Right Nothing@ so template compilation retains them
-- as capture holes.
constantStringValue :: InterpretedValue -> Either InterpretingError (Maybe DatraString)
constantStringValue value
  | Just text <- valueDatraString value = Right (Just text)
  | IdentifierExpressionForm (SimpleIdentifierString name) <- interpretedForm value =
      Just <$> validateChars name
  | Just (FiniteInteger n) <- integerLimitProjection value =
      Right (Just (NonEmptyDatraStringValue (encodeInteger n)))
  | BooleanForm _ <- interpretedForm value = primitiveText value
  | NothingForm <- interpretedForm value = primitiveText value
  | Just limit <- integerLimitProjection value =
      primitiveText (makeIntegerLimit limit)
  | interpretedTypeIsTotal value =
      Just <$> (canonicalValueText value >>= validateChars)
  | otherwise = Right Nothing
  where
    validateChars chars = case fromCharString chars of
      Left invalid -> Left (InvalidAsciiStringCharacter invalid)
      Right text -> Right text
    primitiveText target = case canonicalPrimitiveText target of
      Just rendered -> Just <$> validateChars rendered
      Nothing -> Just <$> (canonicalValueText target >>= validateChars)

-- | Encode a concrete value for semantic string interpolation.
encodeInterpolatedValue :: InterpretedValue -> Either InterpretingError DatraString
encodeInterpolatedValue value = do
  encoded <- constantStringValue value
  maybe (Left AmbiguousStringTemplate) Right encoded

-- | Derive the exact bidirectional 'StringCodec' for a capture domain.
codecForDomain :: InterpretedValue -> Maybe StringCodec
codecForDomain bound = case interpretedForm bound of
  NeverForm ->
    Just StringCodec
      { codecLanguage = langEmpty
      , codecDecode = const DecisionRefuted
      , codecOrdinal = Just emptyOrdinalFamily
      , codecInjective = Right ()
      }
  EitherForm alternatives ->
    unionCodec
      <$> codecForDomain (evaluatedEitherLeft alternatives)
      <*> codecForDomain (evaluatedEitherRight alternatives)
  IdentifierExpressionForm (SimpleIdentifierString name) ->
    case fromCharString name of
      Right text -> Just (singletonCodec text bound)
      Left _ -> Nothing
  ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
    let start = ValuedNaturalRange.valuedNaturalRangeStart range
        (reg, inBounds) = case ValuedNaturalRange.valuedNaturalRangeTarget range of
          FiniteNaturalTarget end ->
            let lo = min start end
                hi = max start end
            in (regNaturalRange lo hi, \n -> lo <= n && n <= hi)
          UpwardsTarget ->
            (regNaturalFrom start, (>= start))
    in Just StringCodec
        { codecLanguage = RegularStringLang reg
        , codecDecode = \candidate -> case decodeCanonicalNatural candidate of
            Just n | inBounds n -> DecisionProved (makeNatural n)
            _ -> DecisionRefuted
        , codecOrdinal = ordinalIndexedValueFamily bound
        , codecInjective = Right ()
        }
  ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
    let start = ValuedIntegerRange.valuedIntegerRangeStart range
        (reg, inBounds) = case ValuedIntegerRange.valuedIntegerRangeTarget range of
          FiniteIntegerTarget end ->
            let lo = min start end
                hi = max start end
            in (regIntegerRange lo hi, \n -> lo <= n && n <= hi)
          UpwardsIntegerTarget ->
            (regIntegerFrom start, (>= start))
          DownwardsIntegerTarget ->
            (regIntegerDownTo start, (<= start))
          AllIntegersTarget ->
            (regIntegerAll, const True)
    in Just StringCodec
        { codecLanguage = RegularStringLang reg
        , codecDecode = \candidate -> case decodeCanonicalInteger candidate of
            Just n | inBounds n -> DecisionProved (makeInteger n)
            _ -> DecisionRefuted
        , codecOrdinal = ordinalIndexedValueFamily bound
        , codecInjective = Right ()
        }
  BooleanForm _ ->
    primitiveSingletonCodec bound
  NothingForm ->
    primitiveSingletonCodec bound
  _
    | Just lang <- stringLanguageOf bound ->
        Just (stringLangCodec lang)
    | Just (posInf, negInf) <- integerLimitNameImage bound ->
        Just (integerLimitDomainCodec bound posInf negInf)
    | Just (FiniteInteger n) <- integerLimitProjection bound ->
        Just (singletonCodec (NonEmptyDatraStringValue (encodeInteger n)) bound)
    | Just limit <- integerLimitProjection bound ->
        primitiveSingletonCodec (makeIntegerLimit limit)
    | interpretedTypeIsTotal bound ->
        case canonicalValueText bound of
          Right rendered -> case fromCharString rendered of
            Right text -> Just (singletonCodec text bound)
            Left _ -> Nothing
          Left _ -> Nothing
    | otherwise -> Nothing

unionCodec :: StringCodec -> StringCodec -> StringCodec
unionCodec left right = StringCodec
  { codecLanguage = langUnion [codecLanguage left, codecLanguage right]
  , codecDecode = \candidate -> case (codecDecode left candidate, codecDecode right candidate) of
      (DecisionRefuted, other) -> other
      (other, DecisionRefuted) -> other
      (DecisionProved leftValue, DecisionProved rightValue)
        | valuesProveEqual leftValue rightValue -> DecisionProved leftValue
        | otherwise -> DecisionUndecidable
      _ -> DecisionUndecidable
  , codecOrdinal = ordinalIndexedSumFamily <$> codecOrdinal left <*> codecOrdinal right
  , codecInjective = do
      codecInjective left
      codecInjective right
      case langOverlapWitness (codecLanguage left) (codecLanguage right) of
        DecisionRefuted -> Right ()
        DecisionProved witness ->
          Left (OverlappingNames (NameOverlap (Just (datraStringToChars witness)) Nothing))
        DecisionUndecidable -> Left AmbiguousStringTemplate
  }

stringLangCodec :: StringLang -> StringCodec
stringLangCodec lang = StringCodec
  { codecLanguage = lang
  , codecDecode = \candidate -> case langMember lang candidate of
      DecisionProved () -> DecisionProved (datraStringValue candidate)
      DecisionRefuted -> DecisionRefuted
      DecisionUndecidable -> DecisionUndecidable
  , codecOrdinal = stringLangOrdinal lang
  , codecInjective = Right ()
  }

stringLangOrdinal :: StringLang -> Maybe OrdinalIndexedFamily
stringLangOrdinal lang
  | lang == langNaturalLiteral = Just naturalLiteralOrdinalFamily
  | otherwise = case langCardinality lang of
      LangFinite keys -> Just OrdinalIndexedFamily
        { ordinalIndexedFamilyOrderType = finiteOrdinal (fromIntegral (length keys))
        , ordinalIndexedFamilyValueAt = \position ->
            Right (datraStringValue <$> (naturalAtOrdinal position >>= (`naturalListAt` keys)))
        , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
            Right $ case valueDatraString witness of
              Just key ->
                [finiteOrdinal index | (index, member) <- zip [0 ..] keys, key == member]
              Nothing -> []
        }
      _ -> Nothing

naturalLiteralOrdinalFamily :: OrdinalIndexedFamily
naturalLiteralOrdinalFamily = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType = omega
  , ordinalIndexedFamilyValueAt = \position ->
      Right (datraStringValue . NonEmptyDatraStringValue . encodeNatural <$> naturalAtOrdinal position)
  , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
      Right $ case valueDatraString witness >>= decodeCanonicalNatural of
        Just n -> [finiteOrdinal n]
        Nothing -> []
  }

integerLimitDomainCodec :: InterpretedValue -> Bool -> Bool -> StringCodec
integerLimitDomainCodec bound posInf negInf = StringCodec
  { codecLanguage = langUnion
      ( [RegularStringLang finiteReg]
          <> [langDatraString text | Just text <- [posInfText]]
          <> [langDatraString text | Just text <- [negInfText]]
      )
  , codecDecode = \candidate ->
      if Just candidate == posInfText
        then DecisionProved (makeIntegerLimit PositiveInfinity)
      else if Just candidate == negInfText
        then DecisionProved (makeIntegerLimit NegativeInfinity)
      else case decodeCanonicalInteger candidate of
        Just n | inFiniteBounds n -> DecisionProved (makeInteger n)
        _ -> DecisionRefuted
  , codecOrdinal = ordinalIndexedValueFamily bound
  , codecInjective = Right ()
  }
  where
    posInfText
      | posInf = primitiveDatraString (makeIntegerLimit PositiveInfinity)
      | otherwise = Nothing
    negInfText
      | negInf = primitiveDatraString (makeIntegerLimit NegativeInfinity)
      | otherwise = Nothing
    (finiteReg, inFiniteBounds) = case interpretedIntegerRangeDescription bound of
      Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
        case endpoint of
          IntegerRangeBounded (FiniteInteger hi) ->
            let lo' = min origin hi
                hi' = max origin hi
            in (regIntegerRange lo' hi', \n -> lo' <= n && n <= hi')
          IntegerRangeBounded PositiveInfinity ->
            (regIntegerFrom origin, (>= origin))
          IntegerRangeDirectional RangeUpwards ->
            (regIntegerFrom origin, (>= origin))
          IntegerRangeBounded NegativeInfinity ->
            (regIntegerDownTo origin, (<= origin))
          IntegerRangeDirectional RangeDownwards ->
            (regIntegerDownTo origin, (<= origin))
      _
        | Just _ <- complementedIntegerTypeIncludesInfinity (interpretedSemantics bound) ->
            (regIntegerAll, const True)
        | otherwise ->
            (regNaturalLiteral, (>= 0))

primitiveDatraString :: InterpretedValue -> Maybe DatraString
primitiveDatraString value = do
  rendered <- canonicalPrimitiveText value
  either (const Nothing) Just (fromCharString rendered)

primitiveSingletonCodec :: InterpretedValue -> Maybe StringCodec
primitiveSingletonCodec value = do
  text <- primitiveDatraString value
  Just (singletonCodec text value)

singletonCodec :: DatraString -> InterpretedValue -> StringCodec
singletonCodec text value = StringCodec
  { codecLanguage = langDatraString text
  , codecDecode = \candidate ->
      if candidate == text then DecisionProved value else DecisionRefuted
  , codecOrdinal = Just (singletonOrdinalFamily value)
  , codecInjective = Right ()
  }

emptyOrdinalFamily :: OrdinalIndexedFamily
emptyOrdinalFamily = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType = finiteOrdinal 0
  , ordinalIndexedFamilyValueAt = const (Right Nothing)
  , ordinalIndexedFamilyPositionsOf = Just (const (Right []))
  }

singletonOrdinalFamily :: InterpretedValue -> OrdinalIndexedFamily
singletonOrdinalFamily member = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType = finiteOrdinal 1
  , ordinalIndexedFamilyValueAt = \position ->
      Right (if position == zero then Just member else Nothing)
  , ordinalIndexedFamilyPositionsOf =
      Just (\witness -> Right [zero | valuesProveEqual witness member])
  }
  where
    zero = finiteOrdinal 0

-- | Forward projection of a compiled template at concrete capture values.
canonicalTemplateDatraString
  :: CompiledStringTemplate InterpretedValue
  -> [InterpretedValue]
  -> Either InterpretingError DatraString
canonicalTemplateDatraString template values =
  concatDatraStrings <$> traverse projectSegment (NonEmpty.toList (compiledTemplateSegments template))
  where
    projectSegment (CompiledTemplateLiteral literal) = Right literal
    projectSegment (CompiledTemplateCapture index _ _) = do
      selected <- maybe (Left AmbiguousStringTemplate) Right (naturalListAt index values)
      encodeInterpolatedValue selected

canonicalTemplateText
  :: CompiledStringTemplate InterpretedValue
  -> [InterpretedValue]
  -> Either InterpretingError String
canonicalTemplateText template values =
  datraStringToChars <$> canonicalTemplateDatraString template values

-- | Ordinal-indexed product family over the template's capture domains.
templateOrdinalFamily
  :: CompiledStringTemplate InterpretedValue
  -> Either (Natural, InterpretedValue) OrdinalIndexedProductFamily
templateOrdinalFamily template =
  ordinalIndexedProductOfFamilies <$> traverse requireFamily (compiledTemplateCaptures template)
  where
    requireFamily (index, schema, bound) =
      maybe (Left (index, schema)) Right (codecForDomain bound >>= codecOrdinal)

-- | Name-membership federation for a compiled template.
prepareTemplateImage
  :: CompiledStringTemplate InterpretedValue
  -> Either InterpretingError (StringFederation [InterpretedValue])
prepareTemplateImage template =
  compiledTemplateImage <$> prepareTemplateEvidence template family
  where
    family = either (const Nothing) Just (templateOrdinalFamily template)

-- | Prove template injectivity via exact 'StringLang' unambiguous concatenation
-- and construct the unified runtime matcher & position inverter.
prepareTemplateEvidence
  :: CompiledStringTemplate InterpretedValue
  -> Maybe OrdinalIndexedProductFamily
  -> Either InterpretingError (CompiledTemplateEvidence InterpretedValue)
prepareTemplateEvidence template source
  | Just evidence <- compiledTemplateEvidence template = Right evidence
  | indices /= take (length indices) [0 ..] = Left AmbiguousStringTemplate
  | otherwise = do
      codecs <- traverse requireCodec segments
      let segLangs = map segmentLang codecs
          wholeLang = langConcat segLangs
      verifyInjectivity codecs segLangs
      let decode = matchCompiledTemplate codecs
          image = StringFederation
            { stringFederationLang = wholeLang
            , stringFederationSelect = decode
            }
          positions = do
            family <- source
            positionsOf <- ordinalIndexedProductPositionsOf family
            pure (recoverPosition family decode positionsOf)
      pure CompiledTemplateEvidence
        { compiledTemplateImage = image
        , compiledTemplatePositions = positions
        }
  where
    segments = NonEmpty.toList (compiledTemplateSegments template)
    indices = [index | CompiledTemplateCapture index _ _ <- segments]

    requireCodec (CompiledTemplateLiteral literal) = Right (Left literal)
    requireCodec (CompiledTemplateCapture _ _ bound) = case codecForDomain bound of
      Nothing -> Left AmbiguousStringTemplate
      Just codec -> do
        codecInjective codec
        Right (Right codec)

    segmentLang (Left literal) = langDatraString literal
    segmentLang (Right codec) = codecLanguage codec

    verifyInjectivity _ segLangs =
      case langUnambiguousConcat segLangs of
        DecisionProved () -> Right ()
        _ -> case finiteSource of
          Just (family, size) -> verifyFiniteTemplateKeys template family size
          Nothing -> Left AmbiguousStringTemplate

    finiteSource = do
      family <- source
      size <- naturalAtOrdinal (ordinalIndexedProductOrderType family)
      pure (family, size)

    recoverPosition family decode positionsOf key = case decode key of
      DecisionRefuted -> Right DecisionRefuted
      DecisionUndecidable -> Right DecisionUndecidable
      DecisionProved witness -> positionsOf witness >>= findWitness witness
      where
        findWitness _ [] = Right DecisionRefuted
        findWitness witness (position : remaining) = do
          selected <- ordinalIndexedProductValuesAt family position
          case selected of
            Just values | sameCaptureTuple values witness -> Right (DecisionProved (position, values))
            _ -> findWitness witness remaining

verifyFiniteTemplateKeys
  :: CompiledStringTemplate InterpretedValue
  -> OrdinalIndexedProductFamily
  -> Natural
  -> Either InterpretingError ()
verifyFiniteTemplateKeys template family size = do
  _ <- foldM insertWitness Map.empty (naturalsBelow size)
  Right ()
  where
    insertWitness inverse index = do
      let position = finiteOrdinal index
      values <- maybe (Left AmbiguousStringTemplate) Right
        =<< ordinalIndexedProductValuesAt family position
      name <- canonicalTemplateDatraString template values
      case Map.lookup name inverse of
        Nothing -> Right (Map.insert name (position, values) inverse)
        Just (_, previous)
          | sameCaptureTuple previous values -> Right inverse
          | otherwise ->
              Left (OverlappingNames (NameOverlap (Just (datraStringToChars name)) Nothing))

matchCompiledTemplate
  :: [Either DatraString StringCodec]
  -> DatraString
  -> Decision [InterpretedValue]
matchCompiledTemplate segments input =
  let splits = templateExactSplitBytes segments input
      evaluateSplit pairs = foldr combine (DecisionProved []) (map decodePair pairs)
      decodePair (codec, slice) = codecDecode codec slice
      combine DecisionRefuted _ = DecisionRefuted
      combine _ DecisionRefuted = DecisionRefuted
      combine DecisionUndecidable _ = DecisionUndecidable
      combine _ DecisionUndecidable = DecisionUndecidable
      combine (DecisionProved v) (DecisionProved vs) = DecisionProved (v : vs)
      step (undecidable, acc) split = case evaluateSplit split of
        DecisionRefuted -> (undecidable, acc)
        DecisionUndecidable -> (True, acc)
        DecisionProved tuple -> (undecidable, tuple : acc)
      (hadUndecidable, rawMatches) = foldl step (False, []) splits
      distinct = nubBy sameCaptureTuple (reverse rawMatches)
  in case distinct of
      [single]
        | not hadUndecidable -> DecisionProved single
        | otherwise -> DecisionUndecidable
      []
        | not hadUndecidable -> DecisionRefuted
        | otherwise -> DecisionUndecidable
      _ -> DecisionUndecidable

-- | Admit a compiled string template with captures into a first-class
-- 'StringTemplateForm' runtime value.
provedStringTemplateValue
  :: CompiledStringTemplate InterpretedValue
  -> Either InterpretingError InterpretedValue
provedStringTemplateValue template = do
  evidence <- prepareTemplateEvidence template source
  let plan = withCompiledTemplateEvidence evidence template
      lang = stringFederationLang (compiledTemplateImage evidence)
      carrier = fmap forwardMap source
      result = makeInterpretedValue
        structuralDatraType
        (StringTemplateForm plan)
        NoInsertion
        (maybe emptyInterpretedMap interpretedMap carrier)
        (PrimitiveAtlasMapFederation (StringFederationAtlasMapFederation lang))
        NonTotalInterpretedMap
        IndeterminateInterpretedMapLength
        (StringTemplateSemantics (map segmentSemantics (NonEmpty.toList (compiledTemplateSegments plan))))
  pure (maybe result (`withOrderedAtlasMapValues` result)
    (carrier >>= orderedAtlasMapView))
  where
    source = either (const Nothing) Just (templateOrdinalFamily template)
    forwardMap family = makeCheckedLazyMapValue
      (ordinalIndexedProductOrderType family) $ \position -> do
        selected <- ordinalIndexedProductValuesAt family position
        traverse (fmap datraStringValue . canonicalTemplateDatraString template) selected
    segmentSemantics (CompiledTemplateLiteral text) = Left text
    segmentSemantics (CompiledTemplateCapture _ _ bound) = Right (interpretedSemantics bound)

sameCaptureTuple :: [InterpretedValue] -> [InterpretedValue] -> Bool
sameCaptureTuple left right =
  length left == length right && and (zipWith valuesProveEqual left right)

naturalListAt :: Natural -> [value] -> Maybe value
naturalListAt 0 (value : _) = Just value
naturalListAt index (_ : remaining) = naturalListAt (index - 1) remaining
naturalListAt _ [] = Nothing
