-- | Finite membership decisions for total strings against string federations.
module Evaluation.Specification.String
  ( federationProducesStrings
  , valueProducesStrings
  , selectStringFederationMember
  , finiteStringFederationMembers
  , StringFederationOverlap (..)
  , StringImage (..)
  , decideStringImageOverlap
  , decideStringFederationOverlap
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..)
  )
import Data.List (isPrefixOf, isSuffixOf)
import Evaluation.Construction (makeAsciiString)
import Evaluation.Specification.Decision (Decision (..), decideAny, mapDecision)
import Evaluation.Value

-- | Whether a value denotes only strings.  Most cases are visible directly
-- in the federation expression.  A source-defined string type additionally
-- has the structural shape @>< (List Char)@; the retained dependent-sum
-- provenance lets that declaration work through aliases without consulting
-- any identifier spelling.
valueProducesStrings :: InterpretedValue -> Bool
valueProducesStrings value =
  federationProducesStrings (interpretedAtlasMapFederation value)
    || case interpretedForm value of
      CoalizationForm operand -> coalizedCharacterList operand
      SpecificationForm specification ->
        valueProducesStrings (evaluatedSpecificationTarget specification)
      AssignmentForm specification ->
        valueProducesStrings (evaluatedSpecificationTarget specification)
      TemplateForm underlying -> valueProducesStrings underlying
      ConcatenatedMapForm left right ->
        valueProducesStrings left && valueProducesStrings right
      _ -> False
  where
    coalizedCharacterList operand =
      maybe False (isCharacterType . snd)
        (finiteDependentSumView operand)

-- | Whether every member described by a federation is an ASCII string.
federationProducesStrings :: InterpretedAtlasMapFederation -> Bool
federationProducesStrings federation =
  case federation of
    SingletonAtlasMapFederation valueMap ->
      case interpretedMapComponents valueMap of
        [AsciiStringSemantics _] -> True
        _ -> False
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

-- | An image's decision procedure retains its own membership witness.
data StringImage witness = StringImage
  { finiteStringImageKeys :: Maybe [String]
  , stringImagePrefix :: String
  , stringImageSuffix :: String
  , selectStringImageMember :: String -> Decision witness
  }

-- | Decide whether the intersection has a member. Exhausting a proved finite
-- side establishes disjointness. Open images can also be separated by
-- incompatible required prefixes or suffixes.
decideStringImageOverlap
  :: StringImage left
  -> StringImage right
  -> Decision (String, left, right)
decideStringImageOverlap left right
  | incompatible isPrefixOf (stringImagePrefix left) (stringImagePrefix right)
      || incompatible isSuffixOf (stringImageSuffix left) (stringImageSuffix right) =
          DecisionRefuted
  | Just keys <- finiteStringImageKeys left = decideAny (map proveShared keys)
  | Just keys <- finiteStringImageKeys right = decideAny (map proveShared keys)
  | otherwise = DecisionUndecidable
  where
    incompatible extends leftAffix rightAffix =
      not (extends leftAffix rightAffix || extends rightAffix leftAffix)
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
    (decideStringImageOverlap (image left) (image right))
  where
    image target = StringImage
      (finiteStringFederationMembers target)
      (requiredPrefix target)
      (requiredSuffix target)
      (\key -> selectMember (makeAsciiString key) target)

requiredPrefix :: InterpretedValue -> String
requiredPrefix value = case interpretedForm value of
  ConcatenatedMapForm left right -> case literalString left of
    Just literal -> literal <> requiredPrefix right
    Nothing -> requiredPrefix left
  TemplateForm underlying -> requiredPrefix underlying
  _ -> maybe [] id (literalString value)

requiredSuffix :: InterpretedValue -> String
requiredSuffix value = case interpretedForm value of
  ConcatenatedMapForm left right -> case literalString right of
    Just literal -> requiredSuffix left <> literal
    Nothing -> requiredSuffix right
  TemplateForm underlying -> requiredSuffix underlying
  _ -> maybe [] id (literalString value)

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
  case finiteDependentSumView target of
    Just (minimumLength, elementType)
      | isCharacterType elementType ->
          Just (if fromIntegral (length characters) >= minimumLength
            then DecisionProved
              (EvaluatedSingletonAtlasMapMember
                (interpretedSemanticResult source))
            else DecisionRefuted)
    _ -> selectCharacters
      selectMember characters (interpretedAtlasMapFederation target)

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
