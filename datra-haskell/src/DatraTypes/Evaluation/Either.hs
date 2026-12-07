-- | Disjoint federation composition for Datra's surface @|@ operator and
-- shared 3-valued federation disjointness evidence reused by canonical @val@
-- value-image proofs.
module Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  , makeEitherValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..) )
import Data.List (nubBy)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraOrdinal (Ordinal, finiteOrdinal, naturalAtOrdinal, omega)
import Evaluation.Coalization (valueIsCoalition)
import Evaluation.Construction (makeAsciiString, makeInteger, makeNatural)
import Evaluation.Error
  ( InterpretingError
      ( AtlasMapFederationOperationUndecidable
      , EitherAlternativesNotDistinct
      )
  )
import Evaluation.Federation.Structure (sequenceOperands)
import Evaluation.Identifier (simpleIdentifierTypeValue)
import Evaluation.Map (makeAtlasMap)
import Evaluation.Specification.Composition
  ( decideStringNameOverlap
  , selectFederationMember
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.String
  ( StringFederationOverlap (..)
  , stringFederationRepresentative
  , valueProducesStrings
  )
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
  case filter (not . isNever)
      (NonEmpty.toList members) of
    [] -> Right neverValue
    first : remaining ->
      let retained = first :| remaining
      in if alternativesArePairwiseDistinct (NonEmpty.toList retained)
          then Right (buildEither retained)
          else Left EitherAlternativesNotDistinct
  where
    isNever value = case interpretedForm value of
      NeverForm -> True
      _ -> False
    members = case nubBy identicalLoweredSyntaxFunction
        (NonEmpty.toList (eitherMembers left <> eitherMembers right)) of
      first : remaining -> first :| remaining
      [] -> left :| []

identicalLoweredSyntaxFunction :: InterpretedValue -> InterpretedValue -> Bool
identicalLoweredSyntaxFunction left right =
  case (interpretedFunction left, interpretedFunction right) of
    (Just leftFunction, Just rightFunction) ->
      case ( functionSyntax leftFunction
           , functionSyntax rightFunction
           ) of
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

-- | Decide whether two Datra federations are disjoint. Outer @val@ canonical
-- envelopes are stripped so disjointness reflects operational membership.
decideFederationDisjointness
  :: InterpretedValue
  -> InterpretedValue
  -> DisjointnessDecision
decideFederationDisjointness rawLeft rawRight = decide left right
  where
    left = stripCanonicalValueEnvelope rawLeft
    right = stripCanonicalValueEnvelope rawRight

    decide l r
      | NeverForm <- interpretedForm l = DisjointnessProved
      | NeverForm <- interpretedForm r = DisjointnessProved
      | Just leftLengths <- memberMapLengthDomain l
      , Just rightLengths <- memberMapLengthDomain r
      , mapLengthDomainsAreDisjoint leftLengths rightLengths = DisjointnessProved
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
      , interpretedValueHasTotalMap r
      , AssignmentForm _ <- interpretedForm l =
          decide (unwrapSpecificationTarget l) r
      | interpretedValueHasTotalMap l
      , interpretedValueHasTotalMap r
      , AssignmentForm _ <- interpretedForm r =
          decide l (unwrapSpecificationTarget r)
      | interpretedValueHasTotalMap l
      , interpretedValueHasTotalMap r =
          case decideOperationalValueEquality l r of
            DecisionProved () -> DisjointnessOverlap (Just l)
            DecisionRefuted -> DisjointnessProved
            DecisionUndecidable -> DisjointnessUndecidable
      | valuesProveEqual l r =
          DisjointnessOverlap (federationRepresentative l)
      | Just a <- interpretedFunction l, Just b <- interpretedFunction r =
          decideFederationDisjointness (functionDomain a) (functionDomain b)
      | AssignmentForm leftAssignment <- interpretedForm l =
          decideFederationDisjointness
            (evaluatedSpecificationTarget leftAssignment)
            r
      | AssignmentForm rightAssignment <- interpretedForm r =
          decideFederationDisjointness
            l
            (evaluatedSpecificationTarget rightAssignment)
      | SpecificationForm leftSpecification <- interpretedForm l =
          decideFederationDisjointness
            (evaluatedSpecificationTarget leftSpecification)
            r
      | SpecificationForm rightSpecification <- interpretedForm r =
          decideFederationDisjointness
            l
            (evaluatedSpecificationTarget rightSpecification)
      | DependentArgumentTypeForm leftIdentifier <- interpretedForm l
      , DependentArgumentTypeForm rightIdentifier <- interpretedForm r =
          identifierAlternativesDisjointness leftIdentifier rightIdentifier
      | DependentArgumentTypeForm _ <- interpretedForm l = DisjointnessProved
      | DependentArgumentTypeForm _ <- interpretedForm r = DisjointnessProved
      | Just leftSlots <- structuralSlotOrdinal l
      , Just rightSlots <- structuralSlotOrdinal r
      , leftSlots /= rightSlots = DisjointnessProved
      | ArgumentativeMapForm leftMembers _ <- interpretedForm l
      , ArgumentativeMapForm rightMembers _ <- interpretedForm r =
          decideComponentwiseDisjointness leftMembers rightMembers
      | ArgumentativeMapForm _ _ <- interpretedForm l
      , PrimitiveTypeForm (SyntaxPrimitive _) <- interpretedForm r = DisjointnessProved
      | PrimitiveTypeForm (SyntaxPrimitive _) <- interpretedForm l
      , ArgumentativeMapForm _ _ <- interpretedForm r = DisjointnessProved
      | ArgumentativeMapForm _ underlying <- interpretedForm l =
          decideFederationDisjointness underlying r
      | ArgumentativeMapForm _ underlying <- interpretedForm r =
          decideFederationDisjointness l underlying
      | PrimitiveTypeForm leftPrim <- interpretedForm l
      , PrimitiveTypeForm rightPrim <- interpretedForm r =
          decidePrimitiveDisjointness leftPrim rightPrim
      | PrimitiveTypeForm OrdinalPrimitive <- interpretedForm l
      , ValuedNaturalRangeForm _ <- interpretedForm r = DisjointnessProved
      | ValuedNaturalRangeForm _ <- interpretedForm l
      , PrimitiveTypeForm OrdinalPrimitive <- interpretedForm r = DisjointnessProved
      | PrimitiveTypeForm leftPrim <- interpretedForm l
      , rangePrimitiveDisjointFromValue leftPrim r = DisjointnessProved
      | PrimitiveTypeForm rightPrim <- interpretedForm r
      , rangePrimitiveDisjointFromValue rightPrim l = DisjointnessProved
      | EitherForm leftEither <- interpretedForm l =
          bothDisjoint
            (decideFederationDisjointness (evaluatedEitherLeft leftEither) r)
            (decideFederationDisjointness (evaluatedEitherRight leftEither) r)
      | EitherForm rightEither <- interpretedForm r =
          bothDisjoint
            (decideFederationDisjointness l (evaluatedEitherLeft rightEither))
            (decideFederationDisjointness l (evaluatedEitherRight rightEither))
      | DependentSumForm dependent <- interpretedForm r
      , interpretedValueHasTotalMap l =
          dependentMemberDisjointness dependent l
      | DependentSumForm dependent <- interpretedForm l
      , interpretedValueHasTotalMap r =
          dependentMemberDisjointness dependent r
      | Just _ <- interpretedFunction l = DisjointnessProved
      | Just _ <- interpretedFunction r = DisjointnessProved
      | Just leftMembers <- sequenceOperands l
      , Just rightMembers <- sequenceOperands r =
          decideComponentwiseDisjointness leftMembers rightMembers
      | interpretedValueHasTotalMap r
      , sequenceRequiresMultipleSources l = DisjointnessProved
      | interpretedValueHasTotalMap l
      , sequenceRequiresMultipleSources r = DisjointnessProved
      | interpretedValueHasTotalMap l = memberDisjointness l r
      | interpretedValueHasTotalMap r = memberDisjointness r l
      | valueProducesStrings l
      , isNumericalRange r = DisjointnessProved
      | isNumericalRange l
      , valueProducesStrings r = DisjointnessProved
      | valueProducesStrings l
      , valueProducesStrings r =
          case decideStringNameOverlap l r of
            DecisionRefuted -> DisjointnessProved
            DecisionProved overlap ->
              DisjointnessOverlap (Just (makeAsciiString (overlappingString overlap)))
            DecisionUndecidable -> DisjointnessUndecidable
      | otherwise = rangeAlternativesDisjointness l r

    unwrapSpecificationTarget value = case interpretedForm value of
      AssignmentForm assignment -> evaluatedSpecificationTarget assignment
      SpecificationForm specification -> evaluatedSpecificationTarget specification
      _ -> value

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
decideComponentwiseDisjointness leftMembers rightMembers
  | length leftMembers /= length rightMembers = DisjointnessProved
  | otherwise =
      let decisions = zipWith decideFederationDisjointness leftMembers rightMembers
      in if any isProved decisions
          then DisjointnessProved
          else case traverse overlapWitness decisions of
            Just witnesses ->
              DisjointnessOverlap
                ((\ws -> makeAtlasMap (fromIntegral (length ws)) ws) <$> traverse id witnesses)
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
  | isUnvaluedRangePrim left && isUnvaluedRangePrim right = DisjointnessOverlap Nothing
  | isValuedRangePrim left && isValuedRangePrim right = DisjointnessOverlap Nothing
  | otherwise = DisjointnessProved
  where
    isUnvaluedRangePrim NatRangePrimitive = True
    isUnvaluedRangePrim IntRangePrimitive = True
    isUnvaluedRangePrim _ = False
    isValuedRangePrim NatValRangePrimitive = True
    isValuedRangePrim IntValRangePrimitive = True
    isValuedRangePrim _ = False

rangePrimitiveDisjointFromValue :: PrimitiveType -> InterpretedValue -> Bool
rangePrimitiveDisjointFromValue prim value
  | prim `elem` [NatRangePrimitive, IntRangePrimitive, NatValRangePrimitive, IntValRangePrimitive] =
      valueProducesStrings value
        || case interpretedForm value of
            ValuedNaturalRangeForm _ -> True
            ValuedIntegerRangeForm _ -> True
            _ -> False
  | otherwise = False

federationRepresentative :: InterpretedValue -> Maybe InterpretedValue
federationRepresentative value
  | interpretedValueHasTotalMap value = Just value
  | otherwise = case interpretedForm value of
      NeverForm -> Nothing
      ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
        Just (makeNatural (ValuedNaturalRange.valuedNaturalRangeStart range))
      ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
        Just (makeInteger (ValuedIntegerRange.valuedIntegerRangeStart range))
      EitherForm alternatives ->
        case federationRepresentative (evaluatedEitherLeft alternatives) of
          Just member -> Just member
          Nothing -> federationRepresentative (evaluatedEitherRight alternatives)
      DependentArgumentTypeForm identifier
        | SimpleIdentifierDependency name <- evaluatedIdentifierDependency identifier ->
            simpleIdentifierTypeValue name
              <$> federationRepresentative (evaluatedIdentifierUnderlying identifier)
      ArgumentativeMapForm members _ ->
        (\ws -> makeAtlasMap (fromIntegral (length ws)) ws)
          <$> traverse federationRepresentative members
      _
        | valueProducesStrings value ->
            makeAsciiString <$> stringFederationRepresentative value
        | otherwise -> Nothing

-- Map families with disjoint possible final-page lengths cannot share a
-- member. This is the ordinary structural map-length separation lifted to
-- dependent sums whose validators constrain member length.
data MemberMapLengthDomain
  = ExactMemberMapLength Ordinal
  | FiniteMemberMapLength

memberMapLengthDomain
  :: InterpretedValue
  -> Maybe MemberMapLengthDomain
memberMapLengthDomain value =
  case evaluatedDependentSumStructure <$> dependentSumView value of
    Just (ListDependentSum _) -> Just FiniteMemberMapLength
    Just (StreamDependentSum _) -> Just (ExactMemberMapLength omega)
    _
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
      naturalAtOrdinal rightOrder == Nothing
    (ExactMemberMapLength leftOrder, FiniteMemberMapLength) ->
      naturalAtOrdinal leftOrder == Nothing
    (FiniteMemberMapLength, FiniteMemberMapLength) -> False

-- Declaration order makes structurally different templates deterministic for
-- the declared spelling. Ordinary application is always available, so the
-- domains must independently be disjoint as well.
decideSyntaxFunctionAlternatives
  :: EvaluatedFunction
  -> EvaluatedStringTemplate
  -> EvaluatedFunction
  -> EvaluatedStringTemplate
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
    leftSegments = evaluatedStringTemplateSegments leftSyntax
    rightSegments = evaluatedStringTemplateSegments rightSyntax
    syntaxRoutesDistinct =
      length leftSegments /= length rightSegments
        || or (NonEmpty.zipWith literalsConflict leftSegments rightSegments)
        || alternativesAreDistinct
          (functionDomain leftFunction)
          (functionDomain rightFunction)
    literalsConflict
        (EvaluatedStringTemplateLiteral leftLiteral)
        (EvaluatedStringTemplateLiteral rightLiteral) =
      leftLiteral /= rightLiteral
    literalsConflict _ _ = False
    ordinaryRoutesIdentical =
      valuesProveEqual (functionDomain leftFunction) (functionDomain rightFunction)
    ordinaryRoutesNotProvedDistinct = not (alternativesAreDistinct
      (functionDomain leftFunction)
      (functionDomain rightFunction))

-- Literal unit components are neutral in a sequence. An atomic total value
-- still supplies one structural component, so it cannot overlap a sequence
-- with two or more non-unit components. Use literal structure here rather
-- than asking whether @()@ subtypes a component: the empty map also denotes
-- numerical zero, but that does not erase a Nat slot's map cardinality.
sequenceRequiresMultipleSources :: InterpretedValue -> Bool
sequenceRequiresMultipleSources value =
  case sequenceOperands value of
    Nothing -> False
    Just members -> length (filter (not . isLiteralUnit) members) > 1
  where
    isLiteralUnit member =
      interpretedSemanticResult member == CanonicalMap 0 []

structuralSlotOrdinal :: InterpretedValue -> Maybe Ordinal
structuralSlotOrdinal value
  | valueIsCoalition value = Just (finiteOrdinal 1)
  | otherwise = case interpretedForm value of
      SequentialMapForm -> Just (finiteOrdinal
        (interpretedMapPageCardinality (interpretedMap value)))
      MapForm -> Just (finiteOrdinal
        (interpretedMapPageCardinality (interpretedMap value)))
      ConcatenatedMapForm _ _ -> Just (finiteOrdinal
        (interpretedMapPageCardinality (interpretedMap value)))
      ExpansionMapForm _ _ -> Just (finiteOrdinal
        (interpretedMapPageCardinality (interpretedMap value)))
      ArgumentativeMapForm members _ ->
        Just (finiteOrdinal (fromIntegral (length members)))
      _ -> Just (finiteOrdinal 1)

isNumericalRange :: InterpretedValue -> Bool
isNumericalRange value =
  case interpretedForm value of
    NaturalRangeForm _ -> True
    ValuedNaturalRangeForm _ -> True
    IntegerRangeForm _ -> True
    ValuedIntegerRangeForm _ -> True
    RangeForm _ -> True
    RangeConcatenationForm _ _ -> True
    _ -> False

identifierAlternativesDisjointness
  :: EvaluatedDependentArgumentType
  -> EvaluatedDependentArgumentType
  -> DisjointnessDecision
identifierAlternativesDisjointness left right
  | SimpleIdentifierDependency leftName <- evaluatedIdentifierDependency left
  , SimpleIdentifierDependency rightName <- evaluatedIdentifierDependency right
  , leftName /= rightName = DisjointnessProved
  | SimpleIdentifierDependency name <- evaluatedIdentifierDependency left
  , SimpleIdentifierDependency rightName <- evaluatedIdentifierDependency right
  , name == rightName =
      wrapWitness name
        (decideFederationDisjointness
          (evaluatedIdentifierUnderlying left)
          (evaluatedIdentifierUnderlying right))
  | DecisionRefuted <-
      decideStringNameOverlap
        (evaluatedIdentifierName left)
        (evaluatedIdentifierName right) = DisjointnessProved
  | DisjointnessProved <- underlyingDecision = DisjointnessProved
  | identifierDependenciesCompatible
      (evaluatedIdentifierDependency left)
      (evaluatedIdentifierDependency right) =
      case underlyingDecision of
        DisjointnessOverlap _ -> DisjointnessOverlap Nothing
        other -> other
  | otherwise = DisjointnessUndecidable
  where
    underlyingDecision =
      decideFederationDisjointness
        (evaluatedIdentifierUnderlying left)
        (evaluatedIdentifierUnderlying right)
    wrapWitness name decision = case decision of
      DisjointnessOverlap (Just member) ->
        DisjointnessOverlap (Just (simpleIdentifierTypeValue name member))
      other -> other

memberDisjointness :: InterpretedValue -> InterpretedValue -> DisjointnessDecision
memberDisjointness member federation =
  case selectFederationMember member federation of
    DecisionRefuted -> DisjointnessProved
    DecisionProved _ -> DisjointnessOverlap (Just member)
    DecisionUndecidable -> DisjointnessUndecidable

dependentMemberDisjointness
  :: EvaluatedDependentSum
  -> InterpretedValue
  -> DisjointnessDecision
dependentMemberDisjointness dependent member =
  case evaluatedDependentSumSpecify dependent member of
    Right _ -> DisjointnessOverlap (Just member)
    Left (AtlasMapFederationOperationUndecidable _) -> DisjointnessUndecidable
    Left _ -> DisjointnessProved

valuedIntegerIntervalOf :: InterpretedValue -> Maybe IntegerInterval
valuedIntegerIntervalOf value = case interpretedForm value of
  ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
    Just (integerInterval
      (toInteger (ValuedNaturalRange.valuedNaturalRangeStart range))
      (case ValuedNaturalRange.valuedNaturalRangeTarget range of
        UpwardsTarget -> UpwardsIntegerTarget
        FiniteNaturalTarget target -> FiniteIntegerTarget (toInteger target)))
  ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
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
  case (interpretedForm left, interpretedForm right) of
    ( NaturalRangeForm (EvaluatedNaturalRange naturalRange)
      , ValuedNaturalRangeForm (EvaluatedValuedNaturalRange valuedRange)
      ) ->
        fromNaturalOverlap
          (ValuedNaturalRange.valuedNaturalRangeOverlapNaturalRange
            valuedRange naturalRange)
    ( ValuedNaturalRangeForm (EvaluatedValuedNaturalRange valuedRange)
      , NaturalRangeForm (EvaluatedNaturalRange naturalRange)
      ) ->
        fromNaturalOverlap
          (ValuedNaturalRange.valuedNaturalRangeOverlapNaturalRange
            valuedRange naturalRange)
    ( IntegerRangeForm (EvaluatedIntegerRange integerRange)
      , ValuedIntegerRangeForm (EvaluatedValuedIntegerRange valuedRange)
      ) ->
        fromIntegerOverlap
          (ValuedIntegerRange.valuedIntegerRangeOverlapIntegerRange
            valuedRange integerRange)
    ( ValuedIntegerRangeForm (EvaluatedValuedIntegerRange valuedRange)
      , IntegerRangeForm (EvaluatedIntegerRange integerRange)
      ) ->
        fromIntegerOverlap
          (ValuedIntegerRange.valuedIntegerRangeOverlapIntegerRange
            valuedRange integerRange)
    -- Two ordinary range federations always share their empty Atlas member.
    (NaturalRangeForm _, NaturalRangeForm _) -> DisjointnessOverlap Nothing
    (IntegerRangeForm _, IntegerRangeForm _) -> DisjointnessOverlap Nothing
    _ -> DisjointnessUndecidable
  where
    fromNaturalOverlap Nothing = DisjointnessProved
    fromNaturalOverlap (Just witness) = DisjointnessOverlap (Just (makeNatural witness))
    fromIntegerOverlap Nothing = DisjointnessProved
    fromIntegerOverlap (Just witness) = DisjointnessOverlap (Just (makeInteger witness))

eitherMembers :: InterpretedValue -> NonEmpty InterpretedValue
eitherMembers value =
  case interpretedForm value of
    EitherForm alternatives ->
      eitherMembers (evaluatedEitherLeft alternatives)
        <> eitherMembers (evaluatedEitherRight alternatives)
    _ -> value :| []

buildEither :: NonEmpty InterpretedValue -> InterpretedValue
buildEither (member :| []) = member
buildEither (member :| next : remaining) =
  rawEither member (buildEither (next :| remaining))

rawEither :: InterpretedValue -> InterpretedValue -> InterpretedValue
rawEither left right =
  makeInterpretedValue
    (composedStructuralDatraType
      (map interpretedDatraType [left, right]))
    (EitherForm alternatives)
    NoInsertion
    emptyInterpretedMap
    (PrimitiveAtlasMapFederation
      (EitherAtlasMapFederation alternatives))
    NonTotalInterpretedMap
    DefinedInterpretedMapLength
    (EitherSemantics
      (interpretedSemantics left)
      (interpretedSemantics right))
  where
    alternatives = EvaluatedEither left right
