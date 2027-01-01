-- | Disjoint federation composition for Datra's surface @|@ operator and
-- shared 3-valued federation disjointness evidence reused by canonical @val@
-- value-image proofs.
module Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  , makeEitherValue
  , makeDistinctUnion
  , argumentAlternatives
  ) where

import AtlasMapFederationExpression (AtlasMapFederationExpression (..))
import Control.Monad (foldM)
import Data.List (nubBy)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.SlotIndex (zipExact)
import DatraOrdinal (Ordinal, isTransfiniteOrdinal, omega)
import DatraTypes.Strings.Internal.Lang
  ( StringLang
  , langIsEmpty
  , langNullable
  , langOverlapWitness
  , nonEmptyLangLiteral
  , nonEmptyLangOverlapWitness
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledTemplateSegment (..)
  , compiledTemplateResultSegments
  )
import DatraTypes.Strings.Value
  ( charTypeValue
  , emptyMapValue
  , emptyStringValue
  , maybeStringValue
  , stringLanguageOf
  , valueProducesStrings
  )
import Evaluation.Inhabitation
  ( FederationInhabitation (..)
  , inhabitationRepresentative
  , unionInhabitation
  )
import Evaluation.Construction (makeIdentifierExpression, makeInteger, makeNatural, makeNothing)
import Evaluation.Error (InterpretingError (EitherAlternativesNotDistinct))
import Evaluation.Federation.Structure (sequenceOperands)
import Evaluation.Identifier
  ( DeclarationWrapper (..)
  , classifyDeclarationWrapper
  , decideDeclarationHeadDisjointness
  , identifierExpressionLang
  , identifierTypeValue
  )
import Evaluation.Map (emptyAtlasMap, makeFlatAtlasMap)
import Evaluation.Numerical (integerLimitNameImage)
import Evaluation.Specification.Composition (selectFederationMember)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Namespace (unionDependentDeclarationFamilies)
import Evaluation.Value
import IntegerRange.Interval
  ( IntegerInterval
  , IntegerRangeTarget (..)
  , integerInterval
  , integerIntervalOverlapWitness
  )
import NaturalRange.Interval (NaturalRangeTarget (..))
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

-- | Three-valued disjointness decision between two Datra federations.
-- 'DisjointnessOverlap' carries a concrete shared value whenever one can be
-- exhibited without enumerating open families.
data DisjointnessDecision
  = DisjointnessProved
  | DisjointnessOverlap (Maybe InterpretedValue)
  | DisjointnessUndecidable

-- | Build the union only when every alternative is provably a distinct Atlas
-- map family. Boolean injection tags record selection after this proof; they
-- do not make overlapping members distinct.
makeEitherValue
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
makeEitherValue left right =
  case filter (not . isNever) (NonEmpty.toList members) of
    [] -> Right neverValue
    first : remaining ->
      let retained = first :| remaining
      in if alternativesArePairwiseDistinct (NonEmpty.toList retained)
          then Right (buildEither retained)
          else Left EitherAlternativesNotDistinct
  where
    isNever value = case exactValueForm value of
      Just NeverForm -> True
      _ -> False
    members = case nubBy identicalLoweredSyntaxFunction
        (NonEmpty.toList (eitherMembers left <> eitherMembers right)) of
      first : remaining -> first :| remaining
      [] -> left :| []

identicalLoweredSyntaxFunction :: InterpretedValue -> InterpretedValue -> Bool
identicalLoweredSyntaxFunction left right =
  case (interpretedFunction left, interpretedFunction right) of
    (Just leftFunction, Just rightFunction) ->
      case (functionSyntax leftFunction, functionSyntax rightFunction) of
        (Just leftSyntax, Just rightSyntax) ->
          functionSyntaxEquivalent leftSyntax rightSyntax
            && valuesProveEqual left right
        _ -> False
    _ -> False

alternativesArePairwiseDistinct :: [InterpretedValue] -> Bool
alternativesArePairwiseDistinct [] = True
alternativesArePairwiseDistinct (member : remaining) =
  all (alternativesAreDistinct member) remaining
    && alternativesArePairwiseDistinct remaining

alternativesAreDistinct :: InterpretedValue -> InterpretedValue -> Bool
alternativesAreDistinct left right =
  case decideFederationDisjointness left right of
    DisjointnessProved -> True
    _ -> False

-- | Six-layer algebraic disjointness decider:
--   1. Bottom ('Never'), top ('Any'), specification/private unwrapping,
--      exact 'StringLang' pair, 'EitherForm' distribution, 'ArgumentativeMapForm'
--   2. Total-member equality & 'selectFederationMember'
--   3. Disjoint semantic universes (separating valued numbers from index ranges)
--   4. Map-length & sequence-arity separation
--   5. Range interval overlap
--   6. 'DisjointnessUndecidable'
decideFederationDisjointness
  :: InterpretedValue
  -> InterpretedValue
  -> DisjointnessDecision
decideFederationDisjointness = decide
  where
    decide l r
      -- Layer 1: Bottom, Top & Normalization
      | isBottom l || isBottom r = DisjointnessProved
      | Just (lBound, _) <- interpretedInhabitant l =
          case decide lBound r of
            DisjointnessProved -> DisjointnessProved
            _ | valuesProveEqual l r -> DisjointnessOverlap Nothing
              | otherwise -> DisjointnessUndecidable
      | Just (rBound, _) <- interpretedInhabitant r =
          case decide l rBound of
            DisjointnessProved -> DisjointnessProved
            _ | valuesProveEqual l r -> DisjointnessOverlap Nothing
              | otherwise -> DisjointnessUndecidable
      | Just spec <- interpretedSpecification l = decide (valueSpecificationTarget spec) r
      | Just spec <- interpretedSpecification r = decide l (valueSpecificationTarget spec)
      | Just (CoalizationForm operand) <- exactValueForm l
      , Nothing <- stringLanguageOf l = decide operand r
      | Just (CoalizationForm operand) <- exactValueForm r
      , Nothing <- stringLanguageOf r = decide l operand
      | Just (EitherForm leftEither) <- exactValueForm l =
          bothDisjoint
            (decide (evaluatedEitherLeft leftEither) r)
            (decide (evaluatedEitherRight leftEither) r)
      | Just (EitherForm rightEither) <- exactValueForm r =
          bothDisjoint
            (decide l (evaluatedEitherLeft rightEither))
            (decide l (evaluatedEitherRight rightEither))
      | Just (PrimitiveTypeForm AnyPrimitive) <- exactValueForm l = overlapWithAny r
      | Just (PrimitiveTypeForm AnyPrimitive) <- exactValueForm r = overlapWithAny l
      | Just NothingForm <- exactValueForm l
      , Just (JustForm _) <- exactValueForm r = DisjointnessProved
      | Just (JustForm _) <- exactValueForm l
      , Just NothingForm <- exactValueForm r = DisjointnessProved
      | Just NothingForm <- exactValueForm l
      , Just NothingForm <- exactValueForm r = DisjointnessOverlap (Just l)
      | Just NothingForm <- exactValueForm l = disjointFromNothing r
      | Just NothingForm <- exactValueForm r = disjointFromNothing l
      | Just (JustForm lInner) <- exactValueForm l
      , Just (JustForm rInner) <- exactValueForm r = decide lInner rInner
      | Just (JustForm _) <- exactValueForm l = DisjointnessProved
      | Just (JustForm _) <- exactValueForm r = DisjointnessProved
      | (PrivateDeclarationValue _ lUnderlying, UnnamedValue _) <-
          (classifyDeclarationWrapper l, classifyDeclarationWrapper r) = decide lUnderlying r
      | (UnnamedValue _, PrivateDeclarationValue _ rUnderlying) <-
          (classifyDeclarationWrapper l, classifyDeclarationWrapper r) = decide l rUnderlying
      | Just leftLang <- stringLanguageOf l
      , Just rightLang <- stringLanguageOf r =
          decideStringLangDisjointness leftLang rightLang
      | Just leftIdLang <- identifierExpressionLang l
      , Just rightIdLang <- identifierExpressionLang r =
          decideIdentifierLangDisjointness leftIdLang rightIdLang
      | Just (ArgumentativeMapForm leftMembers _) <- exactValueForm l
      , Just (ArgumentativeMapForm rightMembers _) <- exactValueForm r =
          decideComponentwiseDisjointness leftMembers rightMembers
      | Just (ArgumentativeMapForm _ _) <- exactValueForm l
      , Just (PrimitiveTypeForm (SyntaxPrimitive _)) <- exactValueForm r = DisjointnessProved
      | Just (PrimitiveTypeForm (SyntaxPrimitive _)) <- exactValueForm l
      , Just (ArgumentativeMapForm _ _) <- exactValueForm r = DisjointnessProved
      | Just (ArgumentativeMapForm _ underlying) <- exactValueForm l = decide underlying r
      | Just (ArgumentativeMapForm _ underlying) <- exactValueForm r = decide l underlying

      -- Layer 2: Total-member equality & membership
      | Just leftFunction <- interpretedFunction l
      , Just rightFunction <- interpretedFunction r
      , Just leftSyntax <- functionSyntax leftFunction
      , Just rightSyntax <- functionSyntax rightFunction =
          case decideSyntaxFunctionAlternatives
              leftFunction leftSyntax rightFunction rightSyntax of
            DecisionProved () -> DisjointnessProved
            DecisionRefuted -> DisjointnessOverlap Nothing
            DecisionUndecidable -> DisjointnessUndecidable
      | interpretedValueHasTotalMap l
      , interpretedValueHasTotalMap r =
          case decideValueEquality l r of
            DecisionProved () -> DisjointnessOverlap (Just l)
            DecisionRefuted -> DisjointnessProved
            DecisionUndecidable -> DisjointnessUndecidable
      | valuesProveEqual l r =
          DisjointnessOverlap (inhabitationRepresentative (interpretedValueInhabitation l))
      | interpretedValueHasTotalMap l = memberDisjointness l r
      | interpretedValueHasTotalMap r = memberDisjointness r l

      -- Layer 3: Disjoint semantic universes
      | Just decision <- decideUniverseDisjointness l r = decision

      -- Layer 4: Map-length & sequence-arity separation
      | Just leftLengths <- memberMapLengthDomain l
      , Just rightLengths <- memberMapLengthDomain r
      , mapLengthDomainsAreDisjoint leftLengths rightLengths = DisjointnessProved
      | Just leftMembers <- sequenceOperands l
      , Just rightMembers <- sequenceOperands r =
          decideComponentwiseDisjointness leftMembers rightMembers
      | Just members <- sequenceOperands l
      , Just decision <- decideSequenceAgainstDependentSum members r = decision
      | Just members <- sequenceOperands r
      , Just decision <- decideSequenceAgainstDependentSum members l = decision

      -- Layer 5: Range interval overlap
      | otherwise = rangeAlternativesDisjointness l r

    isBottom v = case exactValueForm v of
      Just NeverForm -> True
      _ -> maybe False langIsEmpty (stringLanguageOf v)

    disjointFromNothing other =
      case selectFederationMember emptyMapValue other of
        DecisionProved _ -> DisjointnessOverlap (Just emptyMapValue)
        DecisionRefuted -> case selectFederationMember makeNothing other of
          DecisionProved _ -> DisjointnessOverlap (Just makeNothing)
          DecisionRefuted -> DisjointnessProved
          DecisionUndecidable -> DisjointnessUndecidable
        DecisionUndecidable -> DisjointnessUndecidable

    overlapWithAny other = case classifyDeclarationWrapper other of
      PublicRequiredDeclarationValue _ _ -> DisjointnessProved
      _ -> case interpretedValueInhabitation other of
        Uninhabited -> DisjointnessProved
        inhabitation -> DisjointnessOverlap (inhabitationRepresentative inhabitation)

    decideSequenceAgainstDependentSum members other =
      case collectionKind <$> collectionDependentSumView other of
        Just (ListDependentSum elemT)
          | any (isDisjointProved . (`decide` elemT)) members -> Just DisjointnessProved
          | otherwise -> Nothing
        Just (StreamDependentSum _) -> Just DisjointnessProved
        Nothing -> Nothing

    isDisjointProved DisjointnessProved = True
    isDisjointProved _ = False

decideStringLangDisjointness :: StringLang -> StringLang -> DisjointnessDecision
decideStringLangDisjointness leftLang rightLang =
  case langOverlapWitness leftLang rightLang of
    DecisionRefuted -> DisjointnessProved
    DecisionProved overlap ->
      DisjointnessOverlap (Just (maybeStringValue overlap))
    DecisionUndecidable -> DisjointnessUndecidable

decideIdentifierLangDisjointness
  :: NonEmptyStringLang
  -> NonEmptyStringLang
  -> DisjointnessDecision
decideIdentifierLangDisjointness leftIdLang rightIdLang =
  case nonEmptyLangOverlapWitness leftIdLang rightIdLang of
    DecisionRefuted -> DisjointnessProved
    DecisionProved overlap ->
      DisjointnessOverlap (Just (makeIdentifierExpression overlap))
    DecisionUndecidable -> DisjointnessUndecidable

-- | Disjoint semantic universes for non-total federations.
-- Critically distinguishes valued numeric types (never containing @()@) from
-- index-range federations (which always contain the empty subrange @()@ == @""@).
decideUniverseDisjointness
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe DisjointnessDecision
decideUniverseDisjointness l r = case (exactValueForm l, exactValueForm r) of
  (Just (DependentDeclarationValueForm leftDecl), Just (DependentDeclarationValueForm rightDecl)) ->
    Just (declarationAlternativesDisjointness leftDecl rightDecl)
  (Just (DependentDeclarationValueForm leftDecl), _) ->
    Just (declarationAgainstOther leftDecl l r)
  (_, Just (DependentDeclarationValueForm rightDecl)) ->
    Just (declarationAgainstOther rightDecl r l)
  (Just (PrimitiveTypeForm leftPrim), Just (PrimitiveTypeForm rightPrim)) ->
    Just (decidePrimitiveDisjointness leftPrim rightPrim)
  (Just (PrimitiveTypeForm (SyntaxPrimitive _)), _) -> Just DisjointnessProved
  (_, Just (PrimitiveTypeForm (SyntaxPrimitive _))) -> Just DisjointnessProved
  (Just (PrimitiveTypeForm OrdinalPrimitive), Just (ValuedNaturalRangeForm _)) ->
    Just DisjointnessProved
  (Just (ValuedNaturalRangeForm _), Just (PrimitiveTypeForm OrdinalPrimitive)) ->
    Just DisjointnessProved
  (Just (PrimitiveTypeForm leftPrim), _)
    | rangePrimitiveDisjointFromValue leftPrim r -> Just DisjointnessProved
  (_, Just (PrimitiveTypeForm rightPrim))
    | rangePrimitiveDisjointFromValue rightPrim l -> Just DisjointnessProved
  _
    | Just a <- interpretedFunction l, Just b <- interpretedFunction r ->
        Just (decideFederationDisjointness (functionDomain a) (functionDomain b))
    | Just _ <- interpretedFunction l -> Just DisjointnessProved
    | Just _ <- interpretedFunction r -> Just DisjointnessProved
    | Just lang <- stringLanguageOf l -> stringAgainstOther lang r
    | Just lang <- stringLanguageOf r -> stringAgainstOther lang l
    | Just _ <- identifierExpressionLang l -> identifierAgainstOther r
    | Just _ <- identifierExpressionLang r -> identifierAgainstOther l
    | otherwise -> Nothing
  where
    identifierAgainstOther other
      | isValuedNumericFederation other
          || isIndexRangeFederation other
          || valueProducesStrings other = Just DisjointnessProved
      | Just (StreamDependentSum _) <-
          collectionKind <$> collectionDependentSumView other =
          Just DisjointnessProved
      | otherwise = Nothing
    declarationAgainstOther decl named other
      | declarationIsOptional decl =
          decideFederationDisjointness (declarationEffectivePayload decl) other
      | Just (ListDependentSum elemT) <-
          collectionKind <$> collectionDependentSumView other =
          decideFederationDisjointness named elemT
      | otherwise = DisjointnessProved

    stringAgainstOther :: StringLang -> InterpretedValue -> Maybe DisjointnessDecision
    stringAgainstOther lang other
      | isValuedNumericFederation other = Just DisjointnessProved
      | isIndexRangeFederation other =
          Just $
            if langNullable lang
              then DisjointnessOverlap (Just emptyStringValue)
              else DisjointnessProved
      | Just (ListDependentSum elemT) <-
          collectionKind <$> collectionDependentSumView other =
          Just $
            if langNullable lang
              then DisjointnessOverlap (Just emptyStringValue)
              else decideFederationDisjointness charTypeValue elemT
      | Just (StreamDependentSum _) <-
          collectionKind <$> collectionDependentSumView other =
          Just DisjointnessProved
      | Just members <- sequenceOperands other
      , any (\member -> case decideFederationDisjointness member charTypeValue of
          DisjointnessProved -> True
          _ -> False) members =
          Just DisjointnessProved
      | otherwise = Nothing

isValuedNumericFederation :: InterpretedValue -> Bool
isValuedNumericFederation value =
  isJust (integerLimitNameImage value)
    || case exactValueForm value of
      Just (ValuedNaturalRangeForm _) -> True
      Just (ValuedIntegerRangeForm _) -> True
      _ -> False

isIndexRangeFederation :: InterpretedValue -> Bool
isIndexRangeFederation value = case exactValueForm value of
  Just (NaturalRangeForm _) -> True
  Just (IntegerRangeForm _) -> True
  Just (RangeForm _) -> True
  Just (RangeConcatenationForm _ _) -> True
  _ -> False

bothDisjoint
  :: DisjointnessDecision
  -> DisjointnessDecision
  -> DisjointnessDecision
bothDisjoint left right = case (left, right) of
  (DisjointnessProved, DisjointnessProved) -> DisjointnessProved
  (DisjointnessOverlap witness, _) -> DisjointnessOverlap witness
  (_, DisjointnessOverlap witness) -> DisjointnessOverlap witness
  _ -> DisjointnessUndecidable

decideComponentwiseDisjointness
  :: [InterpretedValue]
  -> [InterpretedValue]
  -> DisjointnessDecision
decideComponentwiseDisjointness leftMembers rightMembers =
  case zipExact leftMembers rightMembers of
    Nothing -> DisjointnessProved
    Just pairs ->
      let decisions = map (uncurry decideFederationDisjointness) pairs
      in if any isProved decisions
          then DisjointnessProved
          else case traverse overlapWitness decisions of
            Just witnesses ->
              DisjointnessOverlap
                (makeFlatAtlasMap <$> traverse id witnesses)
            Nothing -> DisjointnessUndecidable
  where
    isProved DisjointnessProved = True
    isProved _ = False
    overlapWitness (DisjointnessOverlap witness) = Just witness
    overlapWitness _ = Nothing

decidePrimitiveDisjointness
  :: PrimitiveType
  -> PrimitiveType
  -> DisjointnessDecision
decidePrimitiveDisjointness left right
  | left == right = DisjointnessOverlap Nothing
  | left == AnyPrimitive || right == AnyPrimitive = DisjointnessOverlap Nothing
  | otherwise = DisjointnessProved

rangePrimitiveDisjointFromValue :: PrimitiveType -> InterpretedValue -> Bool
rangePrimitiveDisjointFromValue (RangePrimitive kind) value
  | Just description <- interpretedIntegerRangeDescription value =
      integerRangeDescriptionKind description /= kind
  | otherwise =
      valueProducesStrings value
        || case kind of
            IntegerRangeKind -> isValuedNumericFederation value
            ValuedIntegerRangeKind -> isIndexRangeFederation value
rangePrimitiveDisjointFromValue _ _ = False

-- Map families with disjoint possible final-page lengths cannot share a
-- member.
data MemberMapLengthDomain
  = ExactMemberMapLength Ordinal
  | FiniteMemberMapLength

memberMapLengthDomain
  :: InterpretedValue
  -> Maybe MemberMapLengthDomain
memberMapLengthDomain value =
  case collectionKind <$> collectionDependentSumView value of
    Just (ListDependentSum _) -> Just FiniteMemberMapLength
    Just (StreamDependentSum _) -> Just (ExactMemberMapLength omega)
    Nothing
      | interpretedValueHasTotalMap value ->
          Just (ExactMemberMapLength
            (interpretedMapFinalOrderType (interpretedMap value)))
      | otherwise -> Nothing

mapLengthDomainsAreDisjoint
  :: MemberMapLengthDomain
  -> MemberMapLengthDomain
  -> Bool
mapLengthDomainsAreDisjoint left right =
  case (left, right) of
    (ExactMemberMapLength leftOrder, ExactMemberMapLength rightOrder) ->
      leftOrder /= rightOrder
    (FiniteMemberMapLength, ExactMemberMapLength rightOrder) ->
      isTransfiniteOrdinal rightOrder
    (ExactMemberMapLength leftOrder, FiniteMemberMapLength) ->
      isTransfiniteOrdinal leftOrder
    (FiniteMemberMapLength, FiniteMemberMapLength) -> False

decideSyntaxFunctionAlternatives
  :: EvaluatedFunction
  -> CompiledTemplateResult InterpretedValue
  -> EvaluatedFunction
  -> CompiledTemplateResult InterpretedValue
  -> Decision ()
decideSyntaxFunctionAlternatives
    leftFunction leftSyntax rightFunction rightSyntax
  | ordinaryRoutesIdentical = DecisionRefuted
  | not syntaxRoutesDistinct =
      if functionSyntaxEquivalent leftSyntax rightSyntax
        then DecisionRefuted
        else DecisionUndecidable
  | ordinaryRoutesNotProvedDistinct = DecisionUndecidable
  | otherwise = DecisionProved ()
  where
    leftSegments = compiledTemplateResultSegments leftSyntax
    rightSegments = compiledTemplateResultSegments rightSyntax
    syntaxRoutesDistinct =
      maybe True (any (uncurry literalsConflict)) (zipExact leftSegments rightSegments)
        || alternativesAreDistinct
          (functionDomain leftFunction)
          (functionDomain rightFunction)
    literalsConflict
        (CompiledTemplateLiteral leftLiteral)
        (CompiledTemplateLiteral rightLiteral) =
      leftLiteral /= rightLiteral
    literalsConflict _ _ = False
    ordinaryRoutesIdentical =
      valuesProveEqual (functionDomain leftFunction) (functionDomain rightFunction)
    ordinaryRoutesNotProvedDistinct = not (alternativesAreDistinct
      (functionDomain leftFunction)
      (functionDomain rightFunction))

declarationAlternativesDisjointness
  :: EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> DisjointnessDecision
declarationAlternativesDisjointness left right =
  case decideDeclarationHeadDisjointness left right of
    DecisionRefuted -> DisjointnessProved
    DecisionProved mWitness ->
      case underlyingDecision of
        DisjointnessProved -> DisjointnessProved
        DisjointnessOverlap mMember ->
          DisjointnessOverlap
            (case (mWitness, mMember) of
              (Just nameWitness, Just member) ->
                Just (identifierTypeValue (nonEmptyLangLiteral nameWitness) member)
              (Nothing, Just member)
                | declarationIsOptional left && declarationIsOptional right ->
                    Just member
              _ -> Nothing)
        DisjointnessUndecidable -> DisjointnessUndecidable
    DecisionUndecidable ->
      case underlyingDecision of
        DisjointnessProved -> DisjointnessProved
        _ -> DisjointnessUndecidable
  where
    underlyingDecision =
      decideFederationDisjointness
        (declarationEffectivePayload left)
        (declarationEffectivePayload right)

memberDisjointness :: InterpretedValue -> InterpretedValue -> DisjointnessDecision
memberDisjointness member federation =
  case selectFederationMember member federation of
    DecisionRefuted -> DisjointnessProved
    DecisionProved _ -> DisjointnessOverlap (Just member)
    DecisionUndecidable -> DisjointnessUndecidable

valuedIntegerIntervalOf :: InterpretedValue -> Maybe IntegerInterval
valuedIntegerIntervalOf value = case exactValueForm value of
  Just (ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range)) ->
    Just (integerInterval
      (toInteger (ValuedNaturalRange.valuedNaturalRangeStart range))
      (case ValuedNaturalRange.valuedNaturalRangeTarget range of
        UpwardsTarget -> UpwardsIntegerTarget
        FiniteNaturalTarget target -> FiniteIntegerTarget (toInteger target)))
  Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range)) ->
    Just (integerInterval
      (ValuedIntegerRange.valuedIntegerRangeStart range)
      (ValuedIntegerRange.valuedIntegerRangeTarget range))
  _ -> Nothing

rangeAlternativesDisjointness
  :: InterpretedValue
  -> InterpretedValue
  -> DisjointnessDecision
rangeAlternativesDisjointness left right
  | Just leftInterval <- valuedIntegerIntervalOf left
  , Just rightInterval <- valuedIntegerIntervalOf right =
      case integerIntervalOverlapWitness leftInterval rightInterval of
        Nothing -> DisjointnessProved
        Just witness -> DisjointnessOverlap (Just (makeInteger witness))
rangeAlternativesDisjointness left right =
  case (exactValueForm left, exactValueForm right) of
    ( Just (NaturalRangeForm (EvaluatedNaturalRange naturalRange))
      , Just (ValuedNaturalRangeForm (EvaluatedValuedNaturalRange valuedRange))
      ) ->
        fromNaturalOverlap
          (ValuedNaturalRange.valuedNaturalRangeOverlapNaturalRange
            valuedRange naturalRange)
    ( Just (ValuedNaturalRangeForm (EvaluatedValuedNaturalRange valuedRange))
      , Just (NaturalRangeForm (EvaluatedNaturalRange naturalRange))
      ) ->
        fromNaturalOverlap
          (ValuedNaturalRange.valuedNaturalRangeOverlapNaturalRange
            valuedRange naturalRange)
    ( Just (IntegerRangeForm (EvaluatedIntegerRange integerRange))
      , Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange valuedRange))
      ) ->
        fromIntegerOverlap
          (ValuedIntegerRange.valuedIntegerRangeOverlapIntegerRange
            valuedRange integerRange)
    ( Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange valuedRange))
      , Just (IntegerRangeForm (EvaluatedIntegerRange integerRange))
      ) ->
        fromIntegerOverlap
          (ValuedIntegerRange.valuedIntegerRangeOverlapIntegerRange
            valuedRange integerRange)
    -- Two ordinary range federations always share their empty Atlas member.
    (Just (NaturalRangeForm _), Just (NaturalRangeForm _)) -> DisjointnessOverlap (Just emptyMapValue)
    (Just (IntegerRangeForm _), Just (IntegerRangeForm _)) -> DisjointnessOverlap (Just emptyMapValue)
    _ -> DisjointnessUndecidable
  where
    fromNaturalOverlap Nothing = DisjointnessProved
    fromNaturalOverlap (Just witness) = DisjointnessOverlap (Just (makeNatural witness))
    fromIntegerOverlap Nothing = DisjointnessProved
    fromIntegerOverlap (Just witness) = DisjointnessOverlap (Just (makeInteger witness))

eitherMembers :: InterpretedValue -> NonEmpty InterpretedValue
eitherMembers value =
  case exactValueForm value of
    Just (EitherForm alternatives) ->
      eitherMembers (evaluatedEitherLeft alternatives)
        <> eitherMembers (evaluatedEitherRight alternatives)
    _ -> value :| []

buildEither :: NonEmpty InterpretedValue -> InterpretedValue
buildEither (member :| []) = member
buildEither (member :| next : remaining) =
  rawEither member (buildEither (next :| remaining))

-- | Union while collapsing provably identical alternatives; distinct
-- alternatives remain subject to 'makeEitherValue' disjointness checks.
makeDistinctUnion
  :: [InterpretedValue] -> Either InterpretingError InterpretedValue
makeDistinctUnion values =
  case nubBy valuesProveEqual (concatMap argumentAlternatives values) of
    [] -> Right emptyAtlasMap
    first : rest -> foldM makeEitherValue first rest

argumentAlternatives :: InterpretedValue -> [InterpretedValue]
argumentAlternatives = NonEmpty.toList . eitherMembers

rawEither :: InterpretedValue -> InterpretedValue -> InterpretedValue
rawEither left right =
  maybe base (`withDependentDeclarationFamily` base) family
  where
    alternatives = EvaluatedEither left right
    family = unionDependentDeclarationFamilies makeDistinctUnion
      [ interpretedDependentDeclarationFamily left
      , interpretedDependentDeclarationFamily right
      ]
    base =
      makeFederationMapValue
        (EitherForm alternatives)
        NoInsertion
        emptyInterpretedMap
        (PrimitiveAtlasMapFederation (EitherAtlasMapFederation alternatives))
        (unionInhabitation decideValueEquality
          (interpretedValueInhabitation left)
          (interpretedValueInhabitation right))
        DefinedInterpretedMapLength
        NoOrderedView
        (EitherSemantics (interpretedSemantics left) (interpretedSemantics right))
