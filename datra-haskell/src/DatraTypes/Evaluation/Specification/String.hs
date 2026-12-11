-- | Finite membership decisions for total strings against string federations.
module Evaluation.Specification.String
  ( federationProducesStrings
  , valueProducesStrings
  , valueProvedNonString
  , isNaturalLiteralType
  , acceptsAllAsciiStrings
  , selectStringFederationMember
  , finiteStringFederationMembers
  , stringFederationImage
  , stringFederationRepresentative
  , stringFederationDistinctMembers
  , StringFederationOverlap (..)
  , StringImage (..)
  , eraseStringImage
  , singletonStringImage
  , emptyStringImage
  , allAsciiStringsImage
  , unknownStringImage
  , unionStringImage
  , concatStringImage
  , decideStringImageOverlap
  , decideStringFederationOverlap
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..)
  )
import Data.Char (ord)
import Data.List (genericReplicate, isPrefixOf, isSuffixOf)
import Data.Maybe (isJust, listToMaybe)
import DatraLanguage.Identifier (canonicalNaturalValue, isAsciiDigit)
import Evaluation.Construction (makeAsciiString)
import Evaluation.Specification.Decision (Decision (..), StringImage (..), decideAny, mapDecision)
import Evaluation.Value

isNaturalLiteralType :: InterpretedValue -> Bool
isNaturalLiteralType value =
  case evaluatedDependentSumStructure <$> dependentSumView value of
    Just NaturalLiteralDependentSum -> True
    _ -> False

-- | Whether a value is proved unable to evaluate to an ASCII string or
-- string template. Never uses @not . valueProducesStrings@: open/polymorphic
-- forms such as 'AnyPrimitive' return 'False'.
valueProvedNonString :: InterpretedValue -> Bool
valueProvedNonString value = case interpretedForm value of
  NeverForm -> True
  PrimitiveTypeForm AnyPrimitive -> False
  PrimitiveTypeForm _ -> True
  FunctionForm _ -> True
  ExpressionBlockForm _ -> True
  ExpressionBlockTypeForm -> True
  DeclarationExpressionForm _ -> True
  DeclarationExpressionTypeForm -> True
  ExplicitForm _ -> True
  IntegerForm _ -> True
  IntegerLimitForm _ -> True
  BooleanForm _ -> True
  NothingForm -> True
  FormulationForm _ -> True
  RangeForm _ -> True
  NaturalRangeForm _ -> True
  ValuedNaturalRangeForm _ -> True
  IntegerRangeForm _ -> True
  ValuedIntegerRangeForm _ -> True
  EitherForm alternatives ->
    valueProvedNonString (evaluatedEitherLeft alternatives)
      && valueProvedNonString (evaluatedEitherRight alternatives)
  ArgumentativeMapForm _ underlying -> valueProvedNonString underlying
  SkipForm _ -> True
  FederationSpecificationForm _ target _ -> valueProvedNonString target
  RangeConcatenationForm _ _ -> True
  AsciiStringForm _ -> False
  IdentifierExpressionForm _ -> True
  ToStringForm -> True
  TemplateForm _ -> False
  SpecificationForm specification ->
    valueProvedNonString (evaluatedSpecificationTarget specification)
  AssignmentForm specification ->
    valueProvedNonString (evaluatedSpecificationTarget specification)
  DependentArgumentTypeForm _ -> True
  DependentSumForm _ -> False
  CoalizationForm _ -> False
  SequentialMapForm -> True
  ExpansionMapForm _ _ -> True
  ConcatenatedMapForm _ _ -> False
  MapForm -> False

-- | Whether a value denotes only strings.  Most cases are visible directly
-- in the federation expression.  A source-defined string type additionally
-- has the structural shape @>< (List Char)@; the retained dependent-sum
-- provenance lets that declaration work through aliases without consulting
-- any identifier spelling.
valueProducesStrings :: InterpretedValue -> Bool
valueProducesStrings value =
  federationProducesStrings (interpretedAtlasMapFederation value)
    || isNaturalLiteralType value
    || case interpretedForm value of
      CoalizationForm operand -> coalizedCharacterList operand
      SpecificationForm specification ->
        valueProducesStrings (evaluatedSpecificationTarget specification)
      AssignmentForm specification ->
        valueProducesStrings (evaluatedSpecificationTarget specification)
      TemplateForm underlying -> valueProducesStrings underlying
      EitherForm alternatives ->
        valueProducesStrings (evaluatedEitherLeft alternatives)
          && valueProducesStrings (evaluatedEitherRight alternatives)
      ConcatenatedMapForm left right ->
        valueProducesStrings left && valueProducesStrings right
      _ -> False
  where
    coalizedCharacterList operand =
      maybe False (isCharacterType . snd)
        (finiteDependentSumView operand)

acceptsAllAsciiStrings :: InterpretedValue -> Bool
acceptsAllAsciiStrings target = case interpretedForm target of
  CoalizationForm operand
    | Just (0, elementType) <- finiteDependentSumView operand -> isCharacterType elementType
  _ -> False

-- | Whether every member described by a federation is an ASCII string.
federationProducesStrings :: InterpretedAtlasMapFederation -> Bool
federationProducesStrings federation =
  case federation of
    SingletonAtlasMapFederation valueMap ->
      case interpretedMapComponents valueMap of
        [AsciiStringSemantics _] -> True
        _ -> False
    PrimitiveAtlasMapFederation StringTemplateAtlasMapFederation -> True
    PrimitiveAtlasMapFederation _ -> False
    CoalizedAtlasMapFederation operand ->
      federationProducesStrings operand
    ConcatenatedAtlasMapFederation left right ->
      federationProducesStrings left && federationProducesStrings right
    SequentialAtlasMapFederation _ -> False
    ExpansionAtlasMapFederation _ _ -> False

-- | Enumerate a closed string image from its federation constructors.
-- Absence of a finite proof never implies that the image is empty.
finiteStringFederationMembers :: InterpretedValue -> Maybe [String]
finiteStringFederationMembers value
  | Just image <- retainedTemplateImage value = finiteStringImageKeys image
finiteStringFederationMembers value = case interpretedForm value of
  NeverForm -> Just []
  EitherForm alternatives -> (<>)
    <$> finiteStringFederationMembers (evaluatedEitherLeft alternatives)
    <*> finiteStringFederationMembers (evaluatedEitherRight alternatives)
  ConcatenatedMapForm left right -> do
    prefixes <- finiteStringFederationMembers left
    suffixes <- finiteStringFederationMembers right
    pure [prefix <> suffix | prefix <- prefixes, suffix <- suffixes]
  TemplateForm underlying -> finiteStringFederationMembers underlying
  _ -> pure <$> literalString value

eraseStringImage :: StringImage witness -> StringImage ()
eraseStringImage image =
  image { selectStringImageMember = mapDecision (const ()) . selectStringImageMember image }

singletonStringImage :: String -> StringImage ()
singletonStringImage key = StringImage
  { finiteStringImageKeys = Just [key]
  , stringImagePrefix = key
  , stringImageSuffix = key
  , stringImageRequiredLiterals = [key | not (null key)]
  , stringImageAllowedCharacter = Just (`elem` key)
  , selectStringImageMember = \candidate ->
      if candidate == key then DecisionProved () else DecisionRefuted
  }

emptyStringImage :: StringImage ()
emptyStringImage = StringImage
  { finiteStringImageKeys = Just []
  , stringImagePrefix = ""
  , stringImageSuffix = ""
  , stringImageRequiredLiterals = []
  , stringImageAllowedCharacter = Just (const False)
  , selectStringImageMember = const DecisionRefuted
  }

allAsciiStringsImage :: StringImage ()
allAsciiStringsImage = StringImage
  { finiteStringImageKeys = Nothing
  , stringImagePrefix = ""
  , stringImageSuffix = ""
  , stringImageRequiredLiterals = []
  , stringImageAllowedCharacter = Nothing
  , selectStringImageMember = \candidate ->
      if all ((< 256) . ord) candidate then DecisionProved () else DecisionRefuted
  }

unknownStringImage :: StringImage ()
unknownStringImage = StringImage
  { finiteStringImageKeys = Nothing
  , stringImagePrefix = ""
  , stringImageSuffix = ""
  , stringImageRequiredLiterals = []
  , stringImageAllowedCharacter = Nothing
  , selectStringImageMember = const DecisionUndecidable
  }

unionStringImage :: StringImage () -> StringImage () -> StringImage ()
unionStringImage left right
  | Just [] <- finiteStringImageKeys left = right
  | Just [] <- finiteStringImageKeys right = left
  | otherwise = StringImage
      { finiteStringImageKeys =
          (\lKeys rKeys -> distinctStrings (lKeys <> rKeys))
            <$> finiteStringImageKeys left
            <*> finiteStringImageKeys right
      , stringImagePrefix = sharedPrefix (stringImagePrefix left) (stringImagePrefix right)
      , stringImageSuffix =
          reverse
            (sharedPrefix
              (reverse (stringImageSuffix left))
              (reverse (stringImageSuffix right)))
      , stringImageRequiredLiterals = []
      , stringImageAllowedCharacter =
          combineAllowed (stringImageAllowedCharacter left) (stringImageAllowedCharacter right)
      , selectStringImageMember = \candidate ->
          decideAny
            [ selectStringImageMember left candidate
            , selectStringImageMember right candidate
            ]
      }

concatStringImage :: StringImage () -> StringImage () -> StringImage ()
concatStringImage left right
  | Just [] <- finiteStringImageKeys left = emptyStringImage
  | Just [] <- finiteStringImageKeys right = emptyStringImage
  | otherwise = StringImage
      { finiteStringImageKeys = do
          lKeys <- finiteStringImageKeys left
          rKeys <- finiteStringImageKeys right
          pure (distinctStrings [l <> r | l <- lKeys, r <- rKeys])
      , stringImagePrefix = case finiteStringImageKeys left of
          Just [literal] -> literal <> stringImagePrefix right
          _ -> stringImagePrefix left
      , stringImageSuffix = case finiteStringImageKeys right of
          Just [literal] -> stringImageSuffix left <> literal
          _ -> stringImageSuffix right
      , stringImageRequiredLiterals =
          stringImageRequiredLiterals left <> stringImageRequiredLiterals right
      , stringImageAllowedCharacter =
          combineAllowed (stringImageAllowedCharacter left) (stringImageAllowedCharacter right)
      , selectStringImageMember = \candidate ->
          decideAny
            [ decideBoth
                (selectStringImageMember left prefix)
                (selectStringImageMember right suffix)
            | (prefix, suffix) <- characterSplits candidate
            ]
      }
  where
    decideBoth (DecisionProved ()) (DecisionProved ()) = DecisionProved ()
    decideBoth DecisionRefuted _ = DecisionRefuted
    decideBoth _ DecisionRefuted = DecisionRefuted
    decideBoth _ _ = DecisionUndecidable

data StringFederationOverlap = StringFederationOverlap
  { overlappingString :: String
  , leftStringMember :: EvaluatedAtlasMapFederationMember
  , rightStringMember :: EvaluatedAtlasMapFederationMember
  }

-- | Decide whether the intersection has a member. Exhausting a proved finite
-- side establishes disjointness. Open images can also be separated by
-- incompatible required prefixes, suffixes, or character alphabets.
decideStringImageOverlap
  :: StringImage left
  -> StringImage right
  -> Decision (String, left, right)
decideStringImageOverlap left right
  | incompatible isPrefixOf (stringImagePrefix left) (stringImagePrefix right)
      || incompatible isSuffixOf (stringImageSuffix left) (stringImageSuffix right)
      || alphabetForbidsLiterals left right
      || alphabetForbidsLiterals right left =
          DecisionRefuted
  | Just keys <- finiteStringImageKeys left = decideAny (map proveShared keys)
  | Just keys <- finiteStringImageKeys right = decideAny (map proveShared keys)
  | otherwise = DecisionUndecidable
  where
    incompatible extends leftAffix rightAffix =
      not (extends leftAffix rightAffix || extends rightAffix leftAffix)
    alphabetForbidsLiterals constrained other =
      case stringImageAllowedCharacter constrained of
        Nothing -> False
        Just allowed ->
          any (any (not . allowed))
            (stringImagePrefix other : stringImageSuffix other : stringImageRequiredLiterals other)
    proveShared key =
      case (selectStringImageMember left key, selectStringImageMember right key) of
        (DecisionProved leftMember, DecisionProved rightMember) ->
          DecisionProved (key, leftMember, rightMember)
        (DecisionRefuted, _) -> DecisionRefuted
        (_, DecisionRefuted) -> DecisionRefuted
        _ -> DecisionUndecidable

decideStringFederationOverlap
  :: SelectMember
  -> InterpretedValue
  -> InterpretedValue
  -> Decision StringFederationOverlap
decideStringFederationOverlap selectMember left right =
  mapDecision (\(key, leftMember, rightMember) ->
    StringFederationOverlap key leftMember rightMember)
    (decideStringImageOverlap
      (stringFederationImage selectMember left)
      (stringFederationImage selectMember right))

stringFederationImage
  :: SelectMember -> InterpretedValue -> StringImage EvaluatedAtlasMapFederationMember
stringFederationImage _ target
  | Just image <- retainedTemplateImage target = image
      { selectStringImageMember = mapDecision EvaluatedStringTemplateMember . selectStringImageMember image }
stringFederationImage selectMember target = StringImage
  (finiteStringFederationMembers target)
  (requiredPrefix target)
  (requiredSuffix target)
  (requiredLiterals target)
  (allowedCharacter target)
  (\key -> selectMember (makeAsciiString key) target)

retainedTemplateImage :: InterpretedValue -> Maybe (StringImage [InterpretedValue])
retainedTemplateImage value = preparedTemplateNameImage <$>
  (interpretedStringTemplate value >>= evaluatedTemplateNames)

-- | Produce a member only for string shapes whose membership is determined
-- by the string selection procedure. No enumeration of open families is
-- required.
stringFederationRepresentative :: InterpretedValue -> Maybe String
stringFederationRepresentative value =
  stringFederationDistinctMembers value >>= listToMaybe

-- | Produce up to two provably distinct members of a string federation without
-- enumerating open families or inventing unverified strings.
stringFederationDistinctMembers :: InterpretedValue -> Maybe [String]
stringFederationDistinctMembers value = case finiteStringFederationMembers value of
  Just members -> Just (take 2 (distinctStrings members))
  Nothing
    | isNaturalLiteralType value -> Just ["0", "1"]
    | otherwise -> case interpretedForm value of
        ConcatenatedMapForm left right -> do
          leftMembers <- stringFederationDistinctMembers left
          rightMembers <- stringFederationDistinctMembers right
          pure (take 2 (distinctStrings [l <> r | l <- leftMembers, r <- rightMembers]))
        TemplateForm underlying -> stringFederationDistinctMembers underlying
        EitherForm alternatives -> do
          leftMembers <- stringFederationDistinctMembers (evaluatedEitherLeft alternatives)
          rightMembers <- stringFederationDistinctMembers (evaluatedEitherRight alternatives)
          pure (take 2 (distinctStrings (leftMembers <> rightMembers)))
        CoalizationForm operand
          | Just (minimumLength, elementType) <- finiteDependentSumView operand
          , isCharacterType elementType ->
              Just
                [ genericReplicate minimumLength 'a'
                , genericReplicate (minimumLength + 1) 'a'
                ]
        _ -> Nothing

distinctStrings :: [String] -> [String]
distinctStrings [] = []
distinctStrings (first : rest) = first : distinctStrings (filter (/= first) rest)

combineAllowed :: Maybe (Char -> Bool) -> Maybe (Char -> Bool) -> Maybe (Char -> Bool)
combineAllowed (Just left) (Just right) = Just (\c -> left c || right c)
combineAllowed _ _ = Nothing

requiredPrefix :: InterpretedValue -> String
requiredPrefix value = case interpretedForm value of
  ConcatenatedMapForm left right -> case literalString left of
    Just literal -> literal <> requiredPrefix right
    Nothing -> requiredPrefix left
  TemplateForm underlying -> requiredPrefix underlying
  EitherForm alternatives ->
    sharedPrefix
      (requiredPrefix (evaluatedEitherLeft alternatives))
      (requiredPrefix (evaluatedEitherRight alternatives))
  _ -> maybe [] id (literalString value)

requiredSuffix :: InterpretedValue -> String
requiredSuffix value = case interpretedForm value of
  ConcatenatedMapForm left right -> case literalString right of
    Just literal -> requiredSuffix left <> literal
    Nothing -> requiredSuffix right
  TemplateForm underlying -> requiredSuffix underlying
  EitherForm alternatives ->
    reverse (sharedPrefix
      (reverse (requiredSuffix (evaluatedEitherLeft alternatives)))
      (reverse (requiredSuffix (evaluatedEitherRight alternatives))))
  _ -> maybe [] id (literalString value)

sharedPrefix :: String -> String -> String
sharedPrefix left right = map fst (takeWhile (uncurry (==)) (zip left right))

requiredLiterals :: InterpretedValue -> [String]
requiredLiterals value = case interpretedForm value of
  ConcatenatedMapForm left right -> requiredLiterals left <> requiredLiterals right
  TemplateForm underlying -> requiredLiterals underlying
  EitherForm _ -> []
  _ -> [literal | Just literal <- [literalString value], not (null literal)]

allowedCharacter :: InterpretedValue -> Maybe (Char -> Bool)
allowedCharacter value
  | isNaturalLiteralType value = Just isAsciiDigit
  | Just literal <- literalString value = Just (`elem` literal)
  | otherwise = case interpretedForm value of
      ConcatenatedMapForm left right ->
        combineAllowed (allowedCharacter left) (allowedCharacter right)
      TemplateForm underlying -> allowedCharacter underlying
      EitherForm alternatives ->
        combineAllowed
          (allowedCharacter (evaluatedEitherLeft alternatives))
          (allowedCharacter (evaluatedEitherRight alternatives))
      _ -> Nothing

literalString :: InterpretedValue -> Maybe String
literalString value = case interpretedSemanticResult value of
  CanonicalAsciiString literal -> Just literal
  _ -> Nothing

-- | Select a concrete string by traversing the retained string-federation
-- expression. Concatenations are split only at the finitely many character
-- boundaries of the source string.
selectStringFederationMember
  :: SelectMember
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectStringFederationMember selectMember source target = do
  characters <-
    case interpretedSemanticResult source of
      CanonicalAsciiString value -> Just value
      _ -> Nothing
  if isNaturalLiteralType target
    then Just (if isJust (canonicalNaturalValue characters)
      then DecisionProved
        (EvaluatedSingletonAtlasMapMember
          (interpretedSemanticResult source))
      else DecisionRefuted)
    else case finiteDependentSumView target of
      Just (minimumLength, elementType)
        | isCharacterType elementType ->
            Just (if fromIntegral (length characters) >= minimumLength
              then DecisionProved
                (EvaluatedSingletonAtlasMapMember
                  (interpretedSemanticResult source))
              else DecisionRefuted)
      _ -> case interpretedForm target of
        ConcatenatedMapForm left right
          | valueProducesStrings left && valueProducesStrings right ->
              Just (decideAny
                [ combineConcatenatedDecisions
                    (selectMember (makeAsciiString prefix) left)
                    (selectMember (makeAsciiString suffix) right)
                | (prefix, suffix) <- characterSplits characters
                ])
        _ -> selectCharacters selectMember characters (interpretedAtlasMapFederation target)

isCharacterType :: InterpretedValue -> Bool
isCharacterType elementType =
  case interpretedForm elementType of
    DependentSumForm dependent ->
      case evaluatedDependentSumStructure dependent of
        CharacterDependentSum -> True
        _ -> False
    SpecificationForm specification ->
      isCharacterType (evaluatedSpecificationTarget specification)
    AssignmentForm specification ->
      isCharacterType (evaluatedSpecificationTarget specification)
    _ -> False

selectCharacters
  :: SelectMember
  -> String
  -> InterpretedAtlasMapFederation
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectCharacters selectMember characters federation =
  case federation of
    SingletonAtlasMapFederation valueMap ->
      case interpretedMapComponents valueMap of
        [AsciiStringSemantics expected] ->
          Just
            (if characters == expected
              then
                DecisionProved
                  (EvaluatedSingletonAtlasMapMember
                    (CanonicalAsciiString expected))
              else DecisionRefuted)
        _ -> Nothing
    PrimitiveAtlasMapFederation _ -> Nothing
    CoalizedAtlasMapFederation operand ->
      selectCharacters selectMember characters operand
    ConcatenatedAtlasMapFederation left right -> do
      decisions <-
        traverse
          (uncurry (selectConcatenatedCharacters selectMember left right))
          (characterSplits characters)
      pure (decideAny decisions)
    SequentialAtlasMapFederation _ -> Nothing
    ExpansionAtlasMapFederation _ _ -> Nothing

selectConcatenatedCharacters
  :: SelectMember
  -> InterpretedAtlasMapFederation
  -> InterpretedAtlasMapFederation
  -> String
  -> String
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectConcatenatedCharacters selectMember left right leftText rightText = do
  leftDecision <- selectCharacters selectMember leftText left
  rightDecision <- selectCharacters selectMember rightText right
  pure (combineConcatenatedDecisions leftDecision rightDecision)

combineConcatenatedDecisions
  :: Decision EvaluatedAtlasMapFederationMember
  -> Decision EvaluatedAtlasMapFederationMember
  -> Decision EvaluatedAtlasMapFederationMember
combineConcatenatedDecisions
    (DecisionProved left)
    (DecisionProved right) =
      DecisionProved (EvaluatedConcatenatedAtlasMapMember [left, right])
combineConcatenatedDecisions DecisionRefuted _ = DecisionRefuted
combineConcatenatedDecisions _ DecisionRefuted = DecisionRefuted
combineConcatenatedDecisions _ _ = DecisionUndecidable

type SelectMember =
  InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember

characterSplits :: String -> [(String, String)]
characterSplits characters =
  [splitAt position characters | position <- [0 .. length characters]]
