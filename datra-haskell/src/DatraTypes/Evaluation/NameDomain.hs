-- | Algebraic static upper bound on canonical strings produced by an
-- expression, declaration template skeleton, or evaluated Datra federation.
module Evaluation.NameDomain
  ( NameDomain
  , NameDomainContext (..)
  , emptyNameDomain
  , literalNameDomain
  , unknownNameDomain
  , evaluatedNameDomain
  , evaluatedIdentifierNameDomain
  , evaluatedTemplateSegmentNameDomain
  , expressionNameDomainWith
  , unionNameDomain
  , concatNameDomain
  , skeletonNameDomain
  , finiteNameDomainKeys
  , nameDomainPrefix
  , nameDomainSuffix
  , nameDomainRequiredLiterals
  , nameDomainAllowedCharacter
  , nameDomainPrivateName
  , selectNameDomainMember
  , nameDomainStringImage
  , decideNameDomainOverlap
  , decideNameDomainImageOverlap
  , checkDistinctPairs
  , requireDisjointNameOverlap
  , requireDisjointImageOverlap
  ) where

import Control.Applicative ((<|>))
import Data.List (find, stripPrefix)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  )
import DatraLanguage.Identifier (isPrivateIdentifier)
import Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  )
import Evaluation.Error (InterpretingError (OverlappingNames), NameOverlap (..))
import Evaluation.Specification.Composition (evaluatedStringNameImage)
import Evaluation.Specification.Decision
  ( Decision (..)
  , StringImage (..)
  , decideAny
  , mapDecision
  )
import Evaluation.Specification.String
  ( combineAllowed
  , decideStringImageOverlap
  , distinctStrings
  , sharedPrefix
  , valueProducesStrings
  )
import Evaluation.ToString (constantStringText)
import Evaluation.Value
  ( CanonicalResult (CanonicalAsciiString, CanonicalIdentifierExpression)
  , EvaluatedEither (..)
  , InterpretedValue
  , ValueForm (..)
  , evaluatedTemplateNames
  , interpretedForm
  , interpretedSemanticResult
  , interpretedStringTemplate
  )
import StringInterpolation (declarationNameSegment)
import StringInterpolation.Exact (listSplits)

-- | Whether a subexpression is evaluated directly as a string name or
-- interpolated into a 'StringTemplate' (where non-string federations like
-- @Nat@ or @Int@ coerce to their rendered spellings).
data NameDomainContext
  = DirectNameContext
  | TemplateSegmentContext
  deriving (Eq, Show)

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
-- 'NameDomain', unwrapping identifier forms and ignoring 'NothingForm' from
-- optional names.
evaluatedIdentifierNameDomain :: InterpretedValue -> NameDomain
evaluatedIdentifierNameDomain value = case interpretedSemanticResult value of
  CanonicalAsciiString literal -> literalNameDomain literal
  CanonicalIdentifierExpression name -> literalNameDomain name
  _ -> case interpretedForm value of
    IdentifierExpressionForm (SimpleIdentifierString name) -> literalNameDomain name
    NothingForm -> emptyNameDomain
    NeverForm -> emptyNameDomain
    TemplateForm underlying -> evaluatedIdentifierNameDomain underlying
    EitherForm alternatives ->
      unionNameDomain
        (evaluatedIdentifierNameDomain (evaluatedEitherLeft alternatives))
        (evaluatedIdentifierNameDomain (evaluatedEitherRight alternatives))
    ConcatenatedMapForm left right ->
      concatNameDomain
        (evaluatedIdentifierNameDomain left)
        (evaluatedIdentifierNameDomain right)
    _ -> evaluatedNameDomain value

-- | Lift an evaluated expression interpolated inside a 'StringTemplate' into a
-- 'NameDomain'. Constant values use their canonical rendered string; string
-- federations delegate to 'evaluatedNameDomain'; non-string federations
-- (such as @Nat@, @Int@, or @Bool@) stay 'unknownNameDomain' rather than being
-- falsely refuted by string membership.
evaluatedTemplateSegmentNameDomain :: InterpretedValue -> NameDomain
evaluatedTemplateSegmentNameDomain value =
  case constantStringText value of
    Right (Just literal) -> literalNameDomain literal
    _ -> case interpretedForm value of
      NeverForm -> emptyNameDomain
      TemplateForm underlying -> evaluatedTemplateSegmentNameDomain underlying
      EitherForm alternatives ->
        unionNameDomain
          (evaluatedTemplateSegmentNameDomain (evaluatedEitherLeft alternatives))
          (evaluatedTemplateSegmentNameDomain (evaluatedEitherRight alternatives))
      _
        | valueProducesStrings value -> evaluatedNameDomain value
        | otherwise -> unknownNameDomain

-- | Compute a static upper bound on canonical names produced by an expression,
-- delegating identifier resolution to the caller with the active
-- 'NameDomainContext'.
expressionNameDomainWith
  :: Monad m
  => (NameDomainContext -> SimpleIdentifierString -> m NameDomain)
  -> Expression
  -> m NameDomain
expressionNameDomainWith resolveIdentifier = go DirectNameContext
  where
    go ctx expr = case expr of
      SyntaxBoundary inner -> go ctx inner
      AsciiStringLiteral literal -> pure (literalNameDomain literal)
      StringTemplate parts -> do
        partDomains <- traverse
          (\(StringTemplateInterpolation inner) -> go TemplateSegmentContext inner)
          (NonEmpty.toList parts)
        pure (foldr concatNameDomain (literalNameDomain "") partDomains)
      MapConcatenation left right ->
        concatNameDomain <$> go ctx left <*> go ctx right
      EitherType left right ->
        unionNameDomain <$> go ctx left <*> go ctx right
      Conditional _ consequent alternative ->
        unionNameDomain <$> go ctx consequent <*> go ctx alternative
      IdentifierReference name -> resolveIdentifier ctx name
      _ -> pure unknownNameDomain

unionNameDomain :: NameDomain -> NameDomain -> NameDomain
unionNameDomain EmptyNameDomain right = right
unionNameDomain left EmptyNameDomain = left
unionNameDomain left right = UnionNameDomain left right

concatNameDomain :: NameDomain -> NameDomain -> NameDomain
concatNameDomain EmptyNameDomain _ = EmptyNameDomain
concatNameDomain _ EmptyNameDomain = EmptyNameDomain
concatNameDomain (LiteralNameDomain "") right = right
concatNameDomain left (LiteralNameDomain "") = left
concatNameDomain UnknownNameDomain UnknownNameDomain = UnknownNameDomain
concatNameDomain UnknownNameDomain (ConcatNameDomain UnknownNameDomain right) =
  ConcatNameDomain UnknownNameDomain right
concatNameDomain (ConcatNameDomain left UnknownNameDomain) UnknownNameDomain =
  ConcatNameDomain left UnknownNameDomain
concatNameDomain (LiteralNameDomain left) (LiteralNameDomain right) =
  LiteralNameDomain (left <> right)
concatNameDomain (LiteralNameDomain left) (ConcatNameDomain (LiteralNameDomain middle) right) =
  concatNameDomain (LiteralNameDomain (left <> middle)) right
concatNameDomain (ConcatNameDomain left (LiteralNameDomain middle)) (LiteralNameDomain right) =
  concatNameDomain left (LiteralNameDomain (middle <> right))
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
  ConcatNameDomain left right ->
    case (finiteNameDomainKeys left, finiteNameDomainKeys right) of
      (Just [], _) -> Just []
      (_, Just []) -> Just []
      (Just lKeys, Just rKeys) ->
        Just (distinctStrings [l <> r | l <- lKeys, r <- rKeys])
      _ -> Nothing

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

-- | Find a private identifier (@_...@) admitted by any branch of a 'NameDomain'.
-- Inspects 'UnionNameDomain' branches recursively so mixed public/private
-- infinite unions such as @"pub" | ("_priv" ++ String)@ still diagnose the
-- private branch.
nameDomainPrivateName :: NameDomain -> Maybe String
nameDomainPrivateName domain = case domain of
  EmptyNameDomain -> Nothing
  LiteralNameDomain name
    | isPrivateIdentifier name -> Just name
    | otherwise -> Nothing
  UnknownNameDomain -> Nothing
  UnionNameDomain left right ->
    nameDomainPrivateName left <|> nameDomainPrivateName right
  _ -> case finiteNameDomainKeys domain of
    Just keys -> find isPrivateIdentifier keys
    Nothing
      | let prefix = nameDomainPrefix domain
      , isPrivateIdentifier prefix -> Just prefix
      | otherwise -> Nothing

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
      | (prefix, suffix) <- listSplits candidate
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
decideNameDomainImageOverlap (UnionNameDomain left right) image =
  decideAny
    [ decideNameDomainImageOverlap left image
    , decideNameDomainImageOverlap right image
    ]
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

stripSuffix :: String -> String -> Maybe String
stripSuffix suffix candidate =
  reverse <$> stripPrefix (reverse suffix) (reverse candidate)
