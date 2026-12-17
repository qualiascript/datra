-- | Conservatively decide whether a semantic result contract's complete
-- representation is public.  This is a structural property of the evaluated
-- contract; individual protection policies decide whether to use the proof.
module Evaluation.ResultContract
  ( decideClosedPublicResultContract
  ) where

import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import Evaluation.Specification.Decision
  ( Decision (..)
  , decideAll
  , mapDecision
  )
import Evaluation.Value

decideClosedPublicResultContract
  :: InterpretedValue
  -> Decision ()
decideClosedPublicResultContract = go 256
  where
    go :: Int -> InterpretedValue -> Decision ()
    go fuel value
      | fuel <= 0 = DecisionUndecidable
      | interpretedScopeProtection value /= Nothing = DecisionRefuted
      | Just _ <- dependentDeclarationBranchApplication value =
          DecisionRefuted
      | otherwise =
          case interpretedForm value of
            NeverForm -> eligible
            PrimitiveTypeForm OrdinalPrimitive -> eligible
            PrimitiveTypeForm (RangePrimitive _) -> eligible
            PrimitiveTypeForm _ -> ineligible
            FunctionForm _ -> ineligible
            ExpressionBlockForm _ -> ineligible
            ExpressionBlockTypeForm -> ineligible
            DeclarationExpressionForm _ -> ineligible
            DeclarationExpressionTypeForm -> ineligible
            ExplicitForm _ -> eligible
            IntegerForm _ -> eligible
            IntegerLimitForm _ -> eligible
            BooleanForm _ -> eligible
            NothingForm -> eligible
            FormulationForm _ -> ineligible
            RangeForm _ -> eligible
            NaturalRangeForm _ -> eligible
            ValuedNaturalRangeForm _ -> eligible
            IntegerRangeForm _ -> eligible
            ValuedIntegerRangeForm _ -> eligible
            EitherForm alternatives -> combine
              [ descend (evaluatedEitherLeft alternatives)
              , descend (evaluatedEitherRight alternatives)
              ]
            ArgumentativeMapForm members _ -> combine (map descend members)
            SkipForm _ -> ineligible
            FederationSpecificationForm _ target branches ->
              combine (descend target : map descend branches)
            RangeConcatenationForm _ _ -> eligible
            NonEmptyStringForm _ -> eligible
            StringFederationForm _ -> eligible
            StringTemplateForm _ -> ineligible
            IdentifierExpressionForm _ -> eligible
            IdentifierFederationForm _ -> eligible
            SpecificationForm specification ->
              descend (evaluatedSpecificationTarget specification)
            AssignmentForm specification ->
              descend (evaluatedSpecificationTarget specification)
            DependentArgumentTypeForm identifier ->
              case evaluatedIdentifierIdentity identifier of
                FixedIdentifierNameIdentity _ ->
                  descend (evaluatedIdentifierUnderlying identifier)
                SourceIdentifierNameIdentity _ ->
                  descend (evaluatedIdentifierUnderlying identifier)
                OpaqueIdentifierNameIdentity -> ineligible
            DependentSumForm dependent ->
              case evaluatedDependentSumStructure dependent of
                ListDependentSum elementType -> descend elementType
                StreamDependentSum _ -> ineligible
                ExistentialDependentSum -> ineligible
            CoalizationForm operand -> descend operand
            SequentialMapForm -> finiteMapMembers value
            ExpansionMapForm left right ->
              combine [descend left, descend right]
            ConcatenatedMapForm left right ->
              combine [descend left, descend right]
            MapForm -> finiteMapMembers value
      where
        descend = go (fuel - 1)
        finiteMapMembers contract =
          case naturalAtOrdinal
              (interpretedMapFinalOrderType (interpretedMap contract)) of
            Nothing -> ineligible
            Just count -> combine
              [ maybe DecisionUndecidable descend
                  (interpretedMapValueAt
                    (interpretedMap contract) (finiteOrdinal position))
              | position <- naturalsBelow count
              ]

    eligible = DecisionProved ()
    ineligible = DecisionRefuted

    combine = mapDecision (const ()) . decideAll
