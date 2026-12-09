-- | Forward projection and inverse evidence for evaluated string templates.
module Evaluation.TemplateNames
  ( canonicalTemplateText
  , prepareTemplateNameEvidence
  , prepareTemplateNameImage
  , prepareTemplateNames
  , templateOrdinalFamily
  ) where

import Control.Monad (foldM)
import Data.List (nubBy, sortOn, stripPrefix)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict qualified as Map
import DatraLanguage.AST.Operator (SourceCharacterOperator (MinusCharacterOperator), sourceOperatorCharacter)
import DatraLanguage.Identifier
  ( canonicalIntegerValue
  , canonicalNaturalValue
  , isAsciiCharacter
  , isAsciiDigit
  , isIdentifierValue
  )
import DatraLanguage.IdentifierExpression (SimpleIdentifierString (..))
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow, omega)
import Evaluation.Construction (makeAsciiString, makeIdentifierExpression, makeInteger)
import Evaluation.Error (InterpretingError (..), NameOverlap (..))
import Evaluation.Identifier
  ( finiteIdentifierFederationMembers
  , valueProducesIdentifiers
  )
import Evaluation.Numerical
  ( integerLimitNameImage
  , makeIntegerLimit
  , requireIntegerLimit
  )
import Evaluation.OrdinalIndexedFamily
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Specification.Composition (decideStringNameOverlap, selectFederationMember)
import Evaluation.Specification.Decision (Decision (..), StringImage (..))
import Evaluation.Specification.String
  ( StringFederationOverlap (..)
  , finiteStringFederationMembers
  , isNaturalLiteralType
  , valueProducesStrings
  )
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value
import Numeric.Natural (Natural)
import StringInterpolation.Exact (matchExactSegments)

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
      case integerLimitNameImage bound of
        Just _ -> renderIntegerLimit <$> requireIntegerLimit selected
        Nothing -> captureNameText selected

    renderIntegerLimit (FiniteInteger number) = show number
    renderIntegerLimit PositiveInfinity = "Infinity"
    renderIntegerLimit NegativeInfinity = "-Infinity"

captureNameText :: InterpretedValue -> Either InterpretingError String
captureNameText value = case interpretedSemanticResult value of
  CanonicalAsciiString literal -> Right literal
  CanonicalIdentifierExpression name -> Right name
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

-- | Build one unified name inverse for both finite and transfinite templates.
-- Runtime matching always flows through 'matchExactSegments' and the
-- federation capture decoder; finite enumeration stays strictly inside proof
-- construction (collision detection fallback and finite overlap keys).
prepareTemplateNames
  :: EvaluatedStringTemplate
  -> Maybe OrdinalIndexedProductFamily
  -> Either InterpretingError PreparedTemplateNames
prepareTemplateNames template source
  | Just names <- evaluatedTemplateNames template = Right names
  | otherwise = do
      finiteKeys <- proveTemplateInjectivity template source
      let decode = matchTemplateName template
          image = templateStringImage template finiteKeys decode
          positions = do
            family <- source
            positionsOf <- ordinalIndexedProductPositionsOf family
            pure (recoverPosition family decode positionsOf)
      pure PreparedTemplateNames
        { preparedTemplateNameImage = image
        , preparedTemplateNamePositions = positions
        }
  where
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

data MatchAttempt a = MatchAttempt !Bool a

instance Functor MatchAttempt where
  fmap f (MatchAttempt undecidable value) = MatchAttempt undecidable (f value)

instance Applicative MatchAttempt where
  pure = MatchAttempt False
  MatchAttempt u1 f <*> MatchAttempt u2 x = MatchAttempt (u1 || u2) (f x)

instance Monad MatchAttempt where
  MatchAttempt u1 x >>= f =
    let MatchAttempt u2 y = f x
    in MatchAttempt (u1 || u2) y

-- | Unified runtime matcher for both finite and transfinite templates.
matchTemplateName
  :: EvaluatedStringTemplate
  -> String
  -> Decision [InterpretedValue]
matchTemplateName template input =
  case nubBy sameCaptureTuple matches of
    [single]
      | not undecidable -> DecisionProved single
      | otherwise -> DecisionUndecidable
    []
      | not undecidable -> DecisionRefuted
      | otherwise -> DecisionUndecidable
    _ -> DecisionUndecidable
  where
    segments = NonEmpty.toList (evaluatedStringTemplateSegments template)
    MatchAttempt undecidable matches =
      matchExactSegments segmentView decode segments input
    segmentView (EvaluatedStringTemplateLiteral literal) = Right literal
    segmentView (EvaluatedStringTemplateCapture _ _ bound) = Left bound
    decode bound text = case decodeTemplateCapture bound text of
      DecisionProved values -> MatchAttempt False values
      DecisionRefuted -> MatchAttempt False []
      DecisionUndecidable -> MatchAttempt True []

-- | Decode one captured substring against its capture federation using the
-- existing specification and subfederation predicates.
decodeTemplateCapture
  :: InterpretedValue
  -> String
  -> Decision [InterpretedValue]
decodeTemplateCapture bound text = case interpretedForm bound of
  NeverForm -> DecisionRefuted
  EitherForm alternatives ->
    combineCaptureDecisions
      (decodeTemplateCapture (evaluatedEitherLeft alternatives) text)
      (decodeTemplateCapture (evaluatedEitherRight alternatives) text)
  _
    | Just (posInf, negInf) <- integerLimitNameImage bound ->
        let parsed
              | posInf && text == "Infinity" = Just (makeIntegerLimit PositiveInfinity)
              | negInf && text == "-Infinity" = Just (makeIntegerLimit NegativeInfinity)
              | otherwise = makeInteger <$> canonicalIntegerValue text
        in case parsed of
          Nothing -> DecisionRefuted
          Just candidate ->
            case decideValueSubfederation candidate bound of
              DecisionProved () -> DecisionProved [candidate]
              DecisionRefuted -> DecisionRefuted
              DecisionUndecidable -> DecisionUndecidable
    | valueProducesStrings bound ->
        case makeAsciiStringChecked text of
          Nothing -> DecisionRefuted
          Just candidate ->
            case selectFederationMember candidate bound of
              DecisionProved _ -> DecisionProved [candidate]
              DecisionRefuted -> DecisionRefuted
              DecisionUndecidable -> DecisionUndecidable
    | valueProducesIdentifiers bound ->
        if isIdentifierValue text
          then
            let candidate = makeIdentifierExpression (SimpleIdentifierString text)
            in case decideValueSubfederation candidate bound of
              DecisionProved () -> DecisionProved [candidate]
              DecisionRefuted -> DecisionRefuted
              DecisionUndecidable -> DecisionUndecidable
          else DecisionRefuted
    | interpretedValueHasTotalMap bound ->
        case captureNameText bound of
          Right expected
            | text == expected -> DecisionProved [bound]
            | otherwise -> DecisionRefuted
          Left _ -> DecisionUndecidable
    | Just family <- captureOrdinalFamily bound
    , Just size <- naturalAtOrdinal (ordinalIndexedFamilyOrderType family) ->
        decodeFiniteCaptureFamily family size text
    | otherwise -> DecisionUndecidable

decodeFiniteCaptureFamily
  :: OrdinalIndexedFamily
  -> Natural
  -> String
  -> Decision [InterpretedValue]
decodeFiniteCaptureFamily family size text = go [] (naturalsBelow size)
  where
    go acc [] = case nubBy valuesProveEqual (reverse acc) of
      [] -> DecisionRefuted
      matches -> DecisionProved matches
    go acc (index : remaining) =
      case ordinalIndexedFamilyValueAt family (finiteOrdinal index) of
        Left _ -> DecisionUndecidable
        Right Nothing -> go acc remaining
        Right (Just member) -> case captureNameText member of
          Right rendered
            | rendered == text -> go (member : acc) remaining
            | otherwise -> go acc remaining
          Left _ -> DecisionUndecidable

combineCaptureDecisions
  :: Decision [InterpretedValue]
  -> Decision [InterpretedValue]
  -> Decision [InterpretedValue]
combineCaptureDecisions left right = case (left, right) of
  (DecisionRefuted, other) -> other
  (other, DecisionRefuted) -> other
  (DecisionProved leftValues, DecisionProved rightValues) ->
    DecisionProved (nubBy valuesProveEqual (leftValues <> rightValues))
  _ -> DecisionUndecidable

-- | Prove static injectivity for admission. Structural cut-uniqueness proves
-- open and finite templates uniformly; finite enumeration is only consulted as
-- a proof fallback and to expose finite overlap keys to 'decideStringImageOverlap'.
proveTemplateInjectivity
  :: EvaluatedStringTemplate
  -> Maybe OrdinalIndexedProductFamily
  -> Either InterpretingError (Maybe [String])
proveTemplateInjectivity template source
  | indices /= take (length indices) [0 ..] = Left AmbiguousStringTemplate
  | otherwise = case proveStructuralInjectivity segments of
      Right () ->
        case finiteSource of
          Just (family, size) -> Just <$> verifyFiniteTemplateKeys template family size
          Nothing -> Right Nothing
      Left structuralError ->
        case finiteSource of
          Just (family, size) -> Just <$> verifyFiniteTemplateKeys template family size
          Nothing -> Left structuralError
  where
    segments = NonEmpty.toList (evaluatedStringTemplateSegments template)
    indices = [index | EvaluatedStringTemplateCapture index _ _ <- segments]
    finiteSource = do
      family <- source
      size <- naturalAtOrdinal (ordinalIndexedProductOrderType family)
      pure (family, size)

verifyFiniteTemplateKeys
  :: EvaluatedStringTemplate
  -> OrdinalIndexedProductFamily
  -> Natural
  -> Either InterpretingError [String]
verifyFiniteTemplateKeys template family size = do
  inverse <- foldM insertWitness Map.empty (naturalsBelow size)
  pure (map fst (sortOn (fst . snd) (Map.toList inverse)))
  where
    insertWitness inverse index = do
      let position = finiteOrdinal index
      values <- maybe (Left AmbiguousStringTemplate) Right
        =<< ordinalIndexedProductValuesAt family position
      name <- canonicalTemplateText template values
      case Map.lookup name inverse of
        Nothing -> Right (Map.insert name (position, values) inverse)
        Just (_, previous)
          | sameCaptureTuple previous values -> Right inverse
          | otherwise -> Left (OverlappingNames (NameOverlap (Just name) Nothing))

data AtomicSpellingShape
  = LiteralSpelling String
  | DecimalSpelling
  | NaturalLiteralSpelling
  | ArbitraryAsciiSpelling

data SegmentShape
  = LiteralSegmentShape String
  | CaptureSegmentShape [AtomicSpellingShape]

proveStructuralInjectivity
  :: [EvaluatedStringTemplateSegment]
  -> Either InterpretingError ()
proveStructuralInjectivity segments = do
  shaped <- traverse segmentShape segments
  if hasUniqueCuts FromStart shaped || hasUniqueCuts FromEnd (reverseShapes shaped)
    then Right ()
    else Left AmbiguousStringTemplate
  where
    segmentShape (EvaluatedStringTemplateLiteral literal) =
      Right (LiteralSegmentShape literal)
    segmentShape (EvaluatedStringTemplateCapture _ _ bound) =
      CaptureSegmentShape <$> captureSpellingShapes bound

    reverseShapes = map reverseShape . reverse
    reverseShape (LiteralSegmentShape literal) = LiteralSegmentShape (reverse literal)
    reverseShape (CaptureSegmentShape shapes) = CaptureSegmentShape (map reverseAtomic shapes)
    reverseAtomic (LiteralSpelling literal) = LiteralSpelling (reverse literal)
    reverseAtomic other = other

hasUniqueCuts :: Direction -> [SegmentShape] -> Bool
hasUniqueCuts _ [] = True
hasUniqueCuts direction (LiteralSegmentShape _ : rest) =
  hasUniqueCuts direction rest
hasUniqueCuts direction (CaptureSegmentShape shapes : rest) =
  cutIsUnique direction shapes rest && hasUniqueCuts direction rest

cutIsUnique :: Direction -> [AtomicSpellingShape] -> [SegmentShape] -> Bool
cutIsUnique _ _ [] = True
cutIsUnique _ _ [LiteralSegmentShape _] = True
cutIsUnique direction shapes rest
  | Just literals <- literalSpellings shapes
  , isPrefixFree literals = True
  | LiteralSegmentShape (sep : _) : _ <- rest =
      all (atomicForbidsChar direction sep) shapes
  | otherwise = False
  where
    literalSpellings = traverse extractLiteral
    extractLiteral (LiteralSpelling literal) = Just literal
    extractLiteral _ = Nothing

atomicForbidsChar :: Direction -> Char -> AtomicSpellingShape -> Bool
atomicForbidsChar _ sep (LiteralSpelling literal) = sep `notElem` literal
atomicForbidsChar direction sep DecimalSpelling = decimalBoundary direction sep
atomicForbidsChar _ sep NaturalLiteralSpelling = not (isAsciiDigit sep)
atomicForbidsChar _ _ ArbitraryAsciiSpelling = False

isPrefixFree :: [String] -> Bool
isPrefixFree spellings =
  all (\(index, left) ->
    all (\(other, right) ->
      index == other || not (isProperPrefix left right))
      indexed)
    indexed
  where
    indexed = zip [(0 :: Int) ..] spellings
    isProperPrefix prefix full =
      prefix /= full && case stripPrefix prefix full of
        Just _ -> True
        Nothing -> False

-- | Characterize each capture bound's spelling shapes while ensuring no two
-- distinct members within the capture share a canonical spelling.
captureSpellingShapes
  :: InterpretedValue
  -> Either InterpretingError [AtomicSpellingShape]
captureSpellingShapes bound = case interpretedForm bound of
  NeverForm -> Right []
  EitherForm alternatives -> do
    let left = evaluatedEitherLeft alternatives
        right = evaluatedEitherRight alternatives
    leftShapes <- captureSpellingShapes left
    rightShapes <- captureSpellingShapes right
    verifySpellingDisjoint left leftShapes right rightShapes
    pure (leftShapes <> rightShapes)
  _
    | Just (posInf, negInf) <- integerLimitNameImage bound ->
        Right (DecimalSpelling
          : [LiteralSpelling "Infinity" | posInf]
          <> [LiteralSpelling "-Infinity" | negInf])
    | isNaturalLiteralType bound -> Right [NaturalLiteralSpelling]
    | Just keys <- finiteStringFederationMembers bound ->
        Right (map LiteralSpelling keys)
    | Just members <- finiteIdentifierFederationMembers bound ->
        Right (map (LiteralSpelling . simpleIdentifierStringText) members)
    | valueProducesStrings bound -> Right [ArbitraryAsciiSpelling]
    | interpretedValueHasTotalMap bound -> do
        text <- captureNameText bound
        Right [LiteralSpelling text]
    | otherwise -> Left AmbiguousStringTemplate

verifySpellingDisjoint
  :: InterpretedValue
  -> [AtomicSpellingShape]
  -> InterpretedValue
  -> [AtomicSpellingShape]
  -> Either InterpretingError ()
verifySpellingDisjoint left leftShapes right rightShapes =
  mapM_ (\l -> mapM_ (verifyPair l) rightShapes) leftShapes
  where
    verifyPair (LiteralSpelling s1) (LiteralSpelling s2)
      | s1 == s2 = Left (OverlappingNames (NameOverlap (Just s1) Nothing))
      | otherwise = Right ()
    verifyPair (LiteralSpelling s) DecimalSpelling =
      checkLiteralAgainstDecimal s right
    verifyPair DecimalSpelling (LiteralSpelling s) =
      checkLiteralAgainstDecimal s left
    verifyPair (LiteralSpelling s) NaturalLiteralSpelling =
      checkLiteralAgainstString s right
    verifyPair NaturalLiteralSpelling (LiteralSpelling s) =
      checkLiteralAgainstString s left
    verifyPair (LiteralSpelling s) ArbitraryAsciiSpelling =
      checkLiteralAgainstString s right
    verifyPair ArbitraryAsciiSpelling (LiteralSpelling s) =
      checkLiteralAgainstString s left
    verifyPair DecimalSpelling DecimalSpelling
      -- Either already guarantees distinct integer ranges in valid unions;
      -- any remaining overlap is caught by membership/subfederation or rejected.
      | otherwise = Right ()
    verifyPair NaturalLiteralSpelling NaturalLiteralSpelling =
      checkStringOverlap
    verifyPair NaturalLiteralSpelling ArbitraryAsciiSpelling =
      checkStringOverlap
    verifyPair ArbitraryAsciiSpelling NaturalLiteralSpelling =
      checkStringOverlap
    verifyPair ArbitraryAsciiSpelling ArbitraryAsciiSpelling =
      checkStringOverlap
    verifyPair DecimalSpelling ArbitraryAsciiSpelling = Left AmbiguousStringTemplate
    verifyPair ArbitraryAsciiSpelling DecimalSpelling = Left AmbiguousStringTemplate
    verifyPair DecimalSpelling NaturalLiteralSpelling = Left AmbiguousStringTemplate
    verifyPair NaturalLiteralSpelling DecimalSpelling = Left AmbiguousStringTemplate

    checkStringOverlap =
      case decideStringNameOverlap left right of
        DecisionRefuted -> Right ()
        DecisionProved overlap ->
          Left (OverlappingNames (NameOverlap (Just (overlappingString overlap)) Nothing))
        DecisionUndecidable -> Left AmbiguousStringTemplate

    checkLiteralAgainstDecimal s target = case canonicalIntegerValue s of
      Nothing -> Right ()
      Just number -> case decideValueSubfederation (makeInteger number) target of
        DecisionRefuted -> Right ()
        DecisionProved () -> Left (OverlappingNames (NameOverlap (Just s) Nothing))
        DecisionUndecidable -> Left AmbiguousStringTemplate

    checkLiteralAgainstString s target = case makeAsciiStringChecked s of
      Nothing -> Right ()
      Just candidate -> case selectFederationMember candidate target of
        DecisionRefuted -> Right ()
        DecisionProved _ -> Left (OverlappingNames (NameOverlap (Just s) Nothing))
        DecisionUndecidable -> Left AmbiguousStringTemplate

data Direction = FromStart | FromEnd

decimalBoundary :: Direction -> Char -> Bool
decimalBoundary FromStart = not . isAsciiDigit
decimalBoundary FromEnd = \character -> not (isAsciiDigit character) && character /= minusSign

minusSign :: Char
minusSign = sourceOperatorCharacter MinusCharacterOperator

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
    requiredLiterals allowedAlphabet
  where
    segments = evaluatedStringTemplateSegments template
    segmentList = NonEmpty.toList segments
    affix (EvaluatedStringTemplateLiteral literal :| _) = literal
    affix _ = []
    requiredLiterals =
      [ literal
      | EvaluatedStringTemplateLiteral literal <- segmentList
      , not (null literal)
      ]
    allowedAlphabet = combineAll (map segmentAllowed segmentList)
    segmentAllowed (EvaluatedStringTemplateLiteral literal) = Just (`elem` literal)
    segmentAllowed (EvaluatedStringTemplateCapture _ _ bound) = captureAllowed bound
    captureAllowed bound
      | isNaturalLiteralType bound = Just isAsciiDigit
      | Just (posInf, negInf) <- integerLimitNameImage bound =
          Just (\c -> isAsciiDigit c || c == minusSign
            || ((posInf || negInf) && c `elem` ("Infinity" :: String)))
      | Just members <- finiteStringFederationMembers bound = Just (`elem` concat members)
      | Just members <- finiteIdentifierFederationMembers bound =
          Just (`elem` concatMap simpleIdentifierStringText members)
      | EitherForm alternatives <- interpretedForm bound =
          combinePair
            (captureAllowed (evaluatedEitherLeft alternatives))
            (captureAllowed (evaluatedEitherRight alternatives))
      | otherwise = Nothing
    combineAll [] = Just (const False)
    combineAll [single] = single
    combineAll (first : rest) = combinePair first (combineAll rest)
    combinePair (Just left) (Just right) = Just (\c -> left c || right c)
    combinePair _ _ = Nothing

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
  | IdentifierExpressionForm _ <- interpretedForm bound = Just singleton
  | CanonicalBoolean _ <- interpretedSemanticResult bound = Just singleton
  | isNaturalLiteralType bound = Just naturalLiteralFamily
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
    naturalLiteralFamily = OrdinalIndexedFamily
      { ordinalIndexedFamilyOrderType = omega
      , ordinalIndexedFamilyValueAt = \position ->
          Right (makeAsciiString . show <$> naturalAtOrdinal position)
      , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
          Right $ case interpretedSemanticResult witness of
            CanonicalAsciiString text
              | Just n <- canonicalNaturalValue text -> [finiteOrdinal n]
            _ -> []
      }
    valueAt keys position = do
      index <- naturalAtOrdinal position
      key <- naturalListAt index keys
      makeAsciiStringChecked key
    positionsOf keys witness = case interpretedSemanticResult witness of
      CanonicalAsciiString key ->
        [finiteOrdinal index | (index, member) <- zip [0 ..] keys, key == member]
      _ -> []
