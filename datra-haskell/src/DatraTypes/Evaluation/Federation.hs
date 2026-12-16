-- | Shared concatenation and range-selection procedures for evaluated
-- Atlas-map federations.
module Evaluation.Federation
  ( decideFederationConcatenation
  , requireFederationDecision
  , selectNaturalRangeMember
  , selectValuedNaturalRangeMember
  , selectIntegerRangeMember
  , selectValuedIntegerRangeMember
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationDecision (..)
  , AtlasMapFederationExpression (..)
  , atlasMapFederationExpressionIsSingleton
  )
import Evaluation.Coalization (federationIsCoalized)
import Evaluation.Error
import Evaluation.Value
import IntegerRange qualified
import NaturalRange qualified
import Numeric.Natural (Natural)
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

decideFederationConcatenation
  :: InterpretedAtlasMapFederation
  -> InterpretedAtlasMapFederation
  -> AtlasMapFederationDecision
       AtlasMapFederationRefutation
       AtlasMapFederationUncertainty
       ()
decideFederationConcatenation left right
  | atlasMapFederationExpressionIsSingleton left =
      AtlasMapFederationProved ()
  | atlasMapFederationExpressionIsSingleton right =
      AtlasMapFederationProved ()
  | federationIsCoalized left && federationIsCoalized right =
      AtlasMapFederationProved ()
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (EitherAtlasMapFederation _)) _ =
  AtlasMapFederationProved ()
decideFederationConcatenation _
    (PrimitiveAtlasMapFederation (EitherAtlasMapFederation _)) =
  AtlasMapFederationProved ()
decideFederationConcatenation left
    (ConcatenatedAtlasMapFederation first second) =
  case decideFederationConcatenation left first of
    AtlasMapFederationProved () -> decideFederationConcatenation left second
    rejection -> rejection
decideFederationConcatenation
    (ConcatenatedAtlasMapFederation first second) right =
  case decideFederationConcatenation first right of
    AtlasMapFederationProved () -> decideFederationConcatenation second right
    rejection -> rejection
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (DependentArgumentTypeAtlasMapFederation left))
    (PrimitiveAtlasMapFederation (DependentArgumentTypeAtlasMapFederation right))
  | SimpleIdentifierDependency leftName <- evaluatedIdentifierDependency left
  , SimpleIdentifierDependency rightName <- evaluatedIdentifierDependency right
  , leftName /= rightName = AtlasMapFederationProved ()
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (NaturalRangeAtlasMapFederation (EvaluatedNaturalRange leftRange)))
    (PrimitiveAtlasMapFederation (NaturalRangeAtlasMapFederation (EvaluatedNaturalRange rightRange))) =
  overlapDecision (NaturalRange.naturalRangeOverlapWitness leftRange rightRange)
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (ValuedNaturalRangeAtlasMapFederation (EvaluatedValuedNaturalRange leftRange)))
    (PrimitiveAtlasMapFederation (ValuedNaturalRangeAtlasMapFederation (EvaluatedValuedNaturalRange rightRange))) =
  overlapDecision (ValuedNaturalRange.valuedNaturalRangesOverlapWitness leftRange rightRange)
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (NaturalRangeAtlasMapFederation (EvaluatedNaturalRange naturalRange)))
    (PrimitiveAtlasMapFederation (ValuedNaturalRangeAtlasMapFederation (EvaluatedValuedNaturalRange valuedRange))) =
  overlapDecision (ValuedNaturalRange.valuedNaturalRangeOverlapNaturalRange valuedRange naturalRange)
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (ValuedNaturalRangeAtlasMapFederation (EvaluatedValuedNaturalRange valuedRange)))
    (PrimitiveAtlasMapFederation (NaturalRangeAtlasMapFederation (EvaluatedNaturalRange naturalRange))) =
  overlapDecision (ValuedNaturalRange.valuedNaturalRangeOverlapNaturalRange valuedRange naturalRange)
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (IntegerRangeAtlasMapFederation (EvaluatedIntegerRange leftRange)))
    (PrimitiveAtlasMapFederation (IntegerRangeAtlasMapFederation (EvaluatedIntegerRange rightRange))) =
  integerOverlapDecision (IntegerRange.integerRangeOverlapWitness leftRange rightRange)
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (ValuedIntegerRangeAtlasMapFederation (EvaluatedValuedIntegerRange leftRange)))
    (PrimitiveAtlasMapFederation (ValuedIntegerRangeAtlasMapFederation (EvaluatedValuedIntegerRange rightRange))) =
  integerOverlapDecision (ValuedIntegerRange.valuedIntegerRangesOverlapWitness leftRange rightRange)
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (IntegerRangeAtlasMapFederation (EvaluatedIntegerRange integerRange)))
    (PrimitiveAtlasMapFederation (ValuedIntegerRangeAtlasMapFederation (EvaluatedValuedIntegerRange valuedRange))) =
  integerOverlapDecision (ValuedIntegerRange.valuedIntegerRangeOverlapIntegerRange valuedRange integerRange)
decideFederationConcatenation
    (PrimitiveAtlasMapFederation (ValuedIntegerRangeAtlasMapFederation (EvaluatedValuedIntegerRange valuedRange)))
    (PrimitiveAtlasMapFederation (IntegerRangeAtlasMapFederation (EvaluatedIntegerRange integerRange))) =
  integerOverlapDecision (ValuedIntegerRange.valuedIntegerRangeOverlapIntegerRange valuedRange integerRange)
decideFederationConcatenation _ _ =
  AtlasMapFederationUndecidable
    (NoAtlasMapFederationDecisionProcedure AtlasMapFederationConcatenation)

requireFederationDecision
  :: AtlasMapFederationDecision
       AtlasMapFederationRefutation
       AtlasMapFederationUncertainty
       ()
  -> Either InterpretingError ()
requireFederationDecision decision =
  case decision of
    AtlasMapFederationRefuted refutation ->
      Left (AtlasMapFederationOperationRefuted refutation)
    AtlasMapFederationUndecidable uncertainty ->
      Left (AtlasMapFederationOperationUndecidable uncertainty)
    AtlasMapFederationProved () -> Right ()

selectNaturalRangeMember
  :: NaturalRange.NaturalRange rangeScope federationScope
  -> NaturalRange.NaturalSubrangeDescription
  -> Maybe NaturalRange.NaturalSubrangeDescription
selectNaturalRangeMember targetRange candidate =
  case candidate of
    NaturalRange.EmptyNaturalSubrange -> Just candidate
    NaturalRange.FiniteNaturalSubrange start final ->
      NaturalRange.naturalSubrangeDescription
        <$> NaturalRange.selectNaturalSubrange targetRange start final
    NaturalRange.UpwardsNaturalSubrange start ->
      NaturalRange.naturalSubrangeDescription
        <$> NaturalRange.selectUpwardsNaturalSubrange targetRange start

selectValuedNaturalRangeMember
  :: ValuedNaturalRange.ValuedNaturalRange rangeScope federationScope
  -> Natural
  -> Maybe Natural
selectValuedNaturalRangeMember targetRange candidate =
  ValuedNaturalRange.valuedNaturalRangeMemberValue
    <$> ValuedNaturalRange.selectValuedNaturalRangeMember targetRange candidate

selectIntegerRangeMember
  :: IntegerRange.IntegerRange rangeScope federationScope
  -> IntegerRange.IntegerSubrangeDescription
  -> Maybe IntegerRange.IntegerSubrangeDescription
selectIntegerRangeMember targetRange candidate =
  case candidate of
    IntegerRange.EmptyIntegerSubrange -> Just candidate
    IntegerRange.FiniteIntegerSubrange start final ->
      IntegerRange.integerSubrangeDescription
        <$> IntegerRange.selectIntegerSubrange targetRange start final
    IntegerRange.UpwardsIntegerSubrange start ->
      IntegerRange.integerSubrangeDescription
        <$> IntegerRange.selectUpwardsIntegerSubrange targetRange start
    IntegerRange.DownwardsIntegerSubrange start ->
      IntegerRange.integerSubrangeDescription
        <$> IntegerRange.selectDownwardsIntegerSubrange targetRange start
    IntegerRange.AllIntegersSubrange ->
      IntegerRange.integerSubrangeDescription
        <$> IntegerRange.selectAllIntegersSubrange targetRange

selectValuedIntegerRangeMember
  :: ValuedIntegerRange.ValuedIntegerRange rangeScope federationScope
  -> Integer
  -> Maybe Integer
selectValuedIntegerRangeMember targetRange candidate =
  ValuedIntegerRange.valuedIntegerRangeMemberValue
    <$> ValuedIntegerRange.selectValuedIntegerRangeMember targetRange candidate

overlapDecision
  :: Maybe Natural
  -> AtlasMapFederationDecision
       AtlasMapFederationRefutation
       AtlasMapFederationUncertainty
       ()
overlapDecision Nothing = AtlasMapFederationProved ()
overlapDecision (Just witness) =
  AtlasMapFederationRefuted
    (AtlasMapFederationConcatenationCollision (toInteger witness))

integerOverlapDecision
  :: Maybe Integer
  -> AtlasMapFederationDecision
       AtlasMapFederationRefutation
       AtlasMapFederationUncertainty
       ()
integerOverlapDecision Nothing = AtlasMapFederationProved ()
integerOverlapDecision (Just witness) =
  AtlasMapFederationRefuted
    (AtlasMapFederationConcatenationCollision witness)
