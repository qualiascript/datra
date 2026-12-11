-- | Algebraic static upper bound on canonical strings produced by an
-- expression, declaration template skeleton, or evaluated Datra federation.
module Evaluation.NameDomain
  ( NameDomain (..)
  , emptyNameDomain
  , literalNameDomain
  , unknownNameDomain
  , evaluatedNameDomain
  , evaluatedIdentifierNameDomain
  , unionNameDomain
  , concatNameDomain
  , skeletonNameDomain
  , finiteNameDomainKeys
  , nameDomainPrefix
  , nameDomainSuffix
  , nameDomainRequiredLiterals
  , nameDomainAllowedCharacter
  , selectNameDomainMember
  , nameDomainStringImage
  , decideNameDomainOverlap
  , decideNameDomainImageOverlap
  ) where

import Data.List (isPrefixOf, stripPrefix)
import DatraLanguage.AST (Expression, SimpleIdentifierString (..), StringTemplateInterpolation)
import Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  )
import Evaluation.Specification.Composition (evaluatedStringNameImage)
import Evaluation.Specification.Decision
  ( Decision (..)
  , StringImage (..)
  , decideAny
  , mapDecision
  )
import Evaluation.Specification.String (decideStringImageOverlap)
import Evaluation.Value
  ( EvaluatedEither (..)
  , InterpretedValue
  , CanonicalResult (CanonicalAsciiString)
  , ValueForm (..)
  , evaluatedTemplateNames
  , interpretedForm
  , interpretedSemanticResult
  , interpretedStringTemplate
  )
import StringInterpolation (declarationNameSegment)

-- | Algebraic description of a set of canonical names.
--
-- Summary properties (finite keys, prefix, suffix, required literals, allowed
-- characters, and membership) are derived structurally from this tree rather
-- than stored in mutable or independently constructed summary fields.
data NameDomain
  = EmptyNameDomain
  | LiteralNameDomain String
  | UnknownNameDomain
  | EvaluatedNameDomain InterpretedValue
  | UnionNameDomain NameDomain NameDomain
  | ConcatNameDomain NameDomain NameDomain

emptyNameDomain :: NameDomain
emptyNameDomain = EmptyNameDomain

literalNameDomain :: String -> NameDomain
literalNameDomain = LiteralNameDomain

unknownNameDomain :: NameDomain
unknownNameDomain = UnknownNameDomain

-- | Lift an evaluated Datra value into a 'NameDomain'. Structured string
-- federations delegate to 'evaluatedStringNameImage' and
-- 'decideFederationDisjointness'; retained template images are kept intact.
evaluatedNameDomain :: InterpretedValue -> NameDomain
evaluatedNameDomain value
  | Just plan <- interpretedStringTemplate value
  , Just _ <- evaluatedTemplateNames plan =
      EvaluatedNameDomain value
  | CanonicalAsciiString literal <- interpretedSemanticResult value =
      LiteralNameDomain literal
  | otherwise = case interpretedForm value of
      NeverForm -> EmptyNameDomain
      EitherForm alternatives ->
        unionNameDomain
          (evaluatedNameDomain (evaluatedEitherLeft alternatives))
          (evaluatedNameDomain (evaluatedEitherRight alternatives))
      ConcatenatedMapForm left right ->
        concatNameDomain
          (evaluatedNameDomain left)
          (evaluatedNameDomain right)
      TemplateForm underlying -> evaluatedNameDomain underlying
      _ -> EvaluatedNameDomain value

-- | Lift an evaluated dependent-argument / identifier expression value into a
-- 'NameDomain', unwrapping 'IdentifierExpressionForm' and ignoring 'NothingForm'
-- from optional names.
evaluatedIdentifierNameDomain :: InterpretedValue -> NameDomain
evaluatedIdentifierNameDomain value = case interpretedForm value of
  IdentifierExpressionForm (SimpleIdentifierString name) -> literalNameDomain name
  NothingForm -> emptyNameDomain
  EitherForm alternatives ->
    unionNameDomain
      (evaluatedIdentifierNameDomain (evaluatedEitherLeft alternatives))
      (evaluatedIdentifierNameDomain (evaluatedEitherRight alternatives))
  _ -> evaluatedNameDomain value

unionNameDomain :: NameDomain -> NameDomain -> NameDomain
unionNameDomain EmptyNameDomain right = right
unionNameDomain left EmptyNameDomain = left
unionNameDomain left right = UnionNameDomain left right

concatNameDomain :: NameDomain -> NameDomain -> NameDomain
concatNameDomain EmptyNameDomain _ = EmptyNameDomain
concatNameDomain _ EmptyNameDomain = EmptyNameDomain
concatNameDomain (LiteralNameDomain "") right = right
concatNameDomain left (LiteralNameDomain "") = left
concatNameDomain (LiteralNameDomain left) (LiteralNameDomain right) =
  LiteralNameDomain (left <> right)
concatNameDomain (LiteralNameDomain left) (ConcatNameDomain (LiteralNameDomain middle) right) =
  concatNameDomain (LiteralNameDomain (left <> middle)) right
concatNameDomain left right = ConcatNameDomain left right

-- | Syntactic skeleton of a declaration or template head: literal segments
-- remain exact, while capture holes stay open ('UnknownNameDomain') without
-- forcing any capture schemas.
skeletonNameDomain :: [StringTemplateInterpolation Expression] -> NameDomain
skeletonNameDomain = foldr (concatNameDomain . segment) (LiteralNameDomain "")
  where
    segment part = case declarationNameSegment part of
      Right literal -> LiteralNameDomain literal
      Left _ -> UnknownNameDomain

finiteNameDomainKeys :: NameDomain -> Maybe [String]
finiteNameDomainKeys domain = case domain of
  EmptyNameDomain -> Just []
  LiteralNameDomain literal -> Just [literal]
  UnknownNameDomain -> Nothing
  EvaluatedNameDomain value ->
    finiteStringImageKeys (evaluatedStringNameImage value)
  UnionNameDomain left right ->
    (\lKeys rKeys -> distinctStrings (lKeys <> rKeys))
      <$> finiteNameDomainKeys left
      <*> finiteNameDomainKeys right
  ConcatNameDomain left right -> do
    lKeys <- finiteNameDomainKeys left
    rKeys <- finiteNameDomainKeys right
    pure (distinctStrings [l <> r | l <- lKeys, r <- rKeys])

nameDomainPrefix :: NameDomain -> String
nameDomainPrefix domain = case domain of
  EmptyNameDomain -> ""
  LiteralNameDomain literal -> literal
  UnknownNameDomain -> ""
  EvaluatedNameDomain value ->
    stringImagePrefix (evaluatedStringNameImage value)
  UnionNameDomain left right ->
    sharedPrefix (nameDomainPrefix left) (nameDomainPrefix right)
  ConcatNameDomain (LiteralNameDomain literal) right ->
    literal <> nameDomainPrefix right
  ConcatNameDomain left _ ->
    nameDomainPrefix left

nameDomainSuffix :: NameDomain -> String
nameDomainSuffix domain = case domain of
  EmptyNameDomain -> ""
  LiteralNameDomain literal -> literal
  UnknownNameDomain -> ""
  EvaluatedNameDomain value ->
    stringImageSuffix (evaluatedStringNameImage value)
  UnionNameDomain left right ->
    reverse
      (sharedPrefix
        (reverse (nameDomainSuffix left))
        (reverse (nameDomainSuffix right)))
  ConcatNameDomain left (LiteralNameDomain literal) ->
    nameDomainSuffix left <> literal
  ConcatNameDomain _ right ->
    nameDomainSuffix right

nameDomainRequiredLiterals :: NameDomain -> [String]
nameDomainRequiredLiterals domain = case domain of
  EmptyNameDomain -> []
  LiteralNameDomain literal -> [literal | not (null literal)]
  UnknownNameDomain -> []
  EvaluatedNameDomain value ->
    stringImageRequiredLiterals (evaluatedStringNameImage value)
  UnionNameDomain _ _ -> []
  ConcatNameDomain left right ->
    nameDomainRequiredLiterals left <> nameDomainRequiredLiterals right

nameDomainAllowedCharacter :: NameDomain -> Maybe (Char -> Bool)
nameDomainAllowedCharacter domain = case domain of
  EmptyNameDomain -> Just (const False)
  LiteralNameDomain literal -> Just (`elem` literal)
  UnknownNameDomain -> Nothing
  EvaluatedNameDomain value ->
    stringImageAllowedCharacter (evaluatedStringNameImage value)
  UnionNameDomain left right ->
    combineAllowed (nameDomainAllowedCharacter left) (nameDomainAllowedCharacter right)
  ConcatNameDomain left right ->
    combineAllowed (nameDomainAllowedCharacter left) (nameDomainAllowedCharacter right)

selectNameDomainMember :: NameDomain -> String -> Decision ()
selectNameDomainMember domain candidate = case domain of
  EmptyNameDomain -> DecisionRefuted
  LiteralNameDomain literal ->
    if candidate == literal then DecisionProved () else DecisionRefuted
  UnknownNameDomain -> DecisionUndecidable
  EvaluatedNameDomain value ->
    mapDecision (const ())
      (selectStringImageMember (evaluatedStringNameImage value) candidate)
  UnionNameDomain left right ->
    decideAny
      [ selectNameDomainMember left candidate
      , selectNameDomainMember right candidate
      ]
  ConcatNameDomain (LiteralNameDomain prefix) rest ->
    case stripPrefix prefix candidate of
      Just remainder -> selectNameDomainMember rest remainder
      Nothing -> DecisionRefuted
  ConcatNameDomain rest (LiteralNameDomain suffix) ->
    case stripSuffix suffix candidate of
      Just remainder -> selectNameDomainMember rest remainder
      Nothing -> DecisionRefuted
  ConcatNameDomain left right ->
    decideAny
      [ decideBoth
          (selectNameDomainMember left prefix)
          (selectNameDomainMember right suffix)
      | (prefix, suffix) <- characterSplits candidate
      ]
  where
    decideBoth (DecisionProved ()) (DecisionProved ()) = DecisionProved ()
    decideBoth DecisionRefuted _ = DecisionRefuted
    decideBoth _ DecisionRefuted = DecisionRefuted
    decideBoth _ _ = DecisionUndecidable

-- | Project a 'NameDomain' into a witness-free 'StringImage' for consumers
-- that combine it with witness-bearing template images.
nameDomainStringImage :: NameDomain -> StringImage ()
nameDomainStringImage domain = StringImage
  { finiteStringImageKeys = finiteNameDomainKeys domain
  , stringImagePrefix = nameDomainPrefix domain
  , stringImageSuffix = nameDomainSuffix domain
  , stringImageRequiredLiterals = nameDomainRequiredLiterals domain
  , stringImageAllowedCharacter = nameDomainAllowedCharacter domain
  , selectStringImageMember = selectNameDomainMember domain
  }

-- | Decide whether a 'NameDomain' overlaps a witness-bearing 'StringImage'.
decideNameDomainImageOverlap
  :: NameDomain
  -> StringImage witness
  -> Decision (String, (), witness)
decideNameDomainImageOverlap EmptyNameDomain _ = DecisionRefuted
decideNameDomainImageOverlap domain image =
  decideStringImageOverlap (nameDomainStringImage domain) image

-- | Decide whether two 'NameDomain's can produce a shared canonical name.
-- When both sides are evaluated Datra federations, 'decideFederationDisjointness'
-- is consulted first so non-string federations are refuted by one authority.
decideNameDomainOverlap :: NameDomain -> NameDomain -> Decision String
decideNameDomainOverlap EmptyNameDomain _ = DecisionRefuted
decideNameDomainOverlap _ EmptyNameDomain = DecisionRefuted
decideNameDomainOverlap (EvaluatedNameDomain left) (EvaluatedNameDomain right) =
  case decideFederationDisjointness left right of
    DisjointnessProved -> DecisionRefuted
    DisjointnessOverlap (Just witness)
      | CanonicalAsciiString key <- interpretedSemanticResult witness ->
          DecisionProved key
    _ -> overlapViaImages (EvaluatedNameDomain left) (EvaluatedNameDomain right)
decideNameDomainOverlap (UnionNameDomain leftA leftB) right =
  decideAny
    [ decideNameDomainOverlap leftA right
    , decideNameDomainOverlap leftB right
    ]
decideNameDomainOverlap left (UnionNameDomain rightA rightB) =
  decideAny
    [ decideNameDomainOverlap left rightA
    , decideNameDomainOverlap left rightB
    ]
decideNameDomainOverlap left right = overlapViaImages left right

overlapViaImages :: NameDomain -> NameDomain -> Decision String
overlapViaImages left right =
  mapDecision (\(key, (), ()) -> key)
    (decideStringImageOverlap (nameDomainStringImage left) (nameDomainStringImage right))

distinctStrings :: [String] -> [String]
distinctStrings [] = []
distinctStrings (first : rest) = first : distinctStrings (filter (/= first) rest)

sharedPrefix :: String -> String -> String
sharedPrefix left right = map fst (takeWhile (uncurry (==)) (zip left right))

combineAllowed :: Maybe (Char -> Bool) -> Maybe (Char -> Bool) -> Maybe (Char -> Bool)
combineAllowed (Just left) (Just right) = Just (\c -> left c || right c)
combineAllowed _ _ = Nothing

stripSuffix :: String -> String -> Maybe String
stripSuffix suffix candidate
  | reverse suffix `isPrefixOf` reverse candidate =
      Just (take (length candidate - length suffix) candidate)
  | otherwise = Nothing

characterSplits :: String -> [(String, String)]
characterSplits characters =
  [splitAt position characters | position <- [0 .. length characters]]
