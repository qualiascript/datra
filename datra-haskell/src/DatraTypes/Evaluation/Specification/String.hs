-- | Finite membership decisions for total strings against string federations.
module Evaluation.Specification.String
  ( federationProducesStrings
  , valueProducesStrings
  , isNaturalLiteralType
  , acceptsAllAsciiStrings
  , selectStringFederationMember
  , finiteStringFederationMembers
  , stringFederationImage
  , stringFederationRepresentative
  , stringFederationDistinctMembers
  , distinctStrings
  , sharedPrefix
  , combineAllowed
  , StringFederationOverlap (..)
  , StringImage (..)
  , decideStringImageOverlap
  , decideStringFederationOverlap
  , checkDistinctPairs
  , requireDisjointImageOverlap
  , requireDisjointNameOverlap
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..)
  )
import Data.Char (chr)
import Data.List (genericReplicate, isPrefixOf, isSuffixOf)
import Data.Maybe (isJust, listToMaybe)
import DatraLanguage.AST (Expression)
import DatraLanguage.Identifier (canonicalNaturalValue, isAsciiDigit)
import Evaluation.Construction (makeAsciiString)
import Evaluation.Error (InterpretingError (OverlappingNames), NameOverlap (..))
import Evaluation.Specification.Decision (Decision (..), StringImage (..), decideAny, mapDecision)
import Evaluation.Value
import Numeric.Natural (Natural)
import StringInterpolation.Exact (listSplits)
import ValuedNaturalRange qualified

isNaturalLiteralType :: InterpretedValue -> Bool
isNaturalLiteralType value =
  case evaluatedDependentSumStructure <$> dependentSumView value of
    Just NaturalLiteralDependentSum -> True
    _ -> False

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
    | isNaturalLiteralType value -> Just [show (0 :: Natural), show (1 :: Natural)]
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
          , Just ch <- characterTypeRepresentative elementType ->
              Just
                [ genericReplicate minimumLength ch
                , genericReplicate (minimumLength + 1) ch
                ]
        _ -> Nothing

characterTypeRepresentative :: InterpretedValue -> Maybe Char
characterTypeRepresentative value = do
  dependent <- dependentSumView value
  case evaluatedDependentSumStructure dependent of
    CharacterDependentSum ->
      case interpretedForm (evaluatedDependentSumStaticTarget dependent) of
        ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
          let start = ValuedNaturalRange.valuedNaturalRangeStart range
          in if start < 256 then Just (chr (fromIntegral start)) else Nothing
        _ -> Nothing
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
                | (prefix, suffix) <- listSplits characters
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
          (listSplits characters)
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

-- | Run a pairwise validation check across all unordered distinct pairs of a
-- list in source order.
checkDistinctPairs :: Monad m => (a -> a -> m ()) -> [a] -> m ()
checkDistinctPairs _ [] = pure ()
checkDistinctPairs check (first : remaining) = do
  mapM_ (check first) remaining
  checkDistinctPairs check remaining

requireDisjointImageOverlap
  :: (Expression, Expression)
  -> Decision (String, left, right)
  -> Either InterpretingError ()
requireDisjointImageOverlap providers =
  requireDisjointNameOverlap providers . mapDecision (\(key, _, _) -> key)

requireDisjointNameOverlap
  :: (Expression, Expression)
  -> Decision String
  -> Either InterpretingError ()
requireDisjointNameOverlap providers decision =
  case decision of
    DecisionRefuted -> Right ()
    DecisionProved key -> conflict (Just key)
    DecisionUndecidable -> conflict Nothing
  where
    conflict witness = Left (OverlappingNames (NameOverlap witness (Just providers)))
