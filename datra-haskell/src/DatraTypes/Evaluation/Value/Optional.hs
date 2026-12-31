-- | Low-level @Maybe@ (@Nothing@ / @Just@) value constructors, inclusion steps,
-- and projections shared below 'Evaluation.Either' and 'Evaluation.Construction'.
module Evaluation.Value.Optional
  ( isNothingValue
  , isSpecifiedNothing
  , makeJustValue
  , MaybeInclusionStep (..)
  , stepMaybeInclusion
  , justUnderlying
  , maybeUnderlying
  ) where

import BooleanType (DatraBoolean (..))
import Evaluation.Value.Semantics (ValueSemantics (JustSemantics))
import Evaluation.Value.Types

isNothingValue :: InterpretedValue -> Bool
isNothingValue value = case exactValueForm value of
  Just NothingForm -> True
  _ -> False

-- | Whether a value was proved to inhabit the @Nothing@ branch of a @Maybe@
-- federation (directly 'NothingForm', or specified into @Nothing@ / the
-- @Nothing@ branch of @Nothing | Just T@).
isSpecifiedNothing :: InterpretedValue -> Bool
isSpecifiedNothing value = case valueView value of
  ExactValue NothingForm -> True
  SpecifiedValue spec _ ->
    case exactValueForm (valueSpecificationTarget spec) of
      Just NothingForm -> True
      Just (EitherForm alts)
        | DirectSpecification direct <- spec
        , EvaluatedEitherMember DatraFalse _ <- evaluatedSpecificationMember direct
        , Just NothingForm <- exactValueForm (evaluatedEitherLeft alts)
        , Just _ <- justUnderlying (evaluatedEitherRight alts) -> True
      _ -> False
  _ -> False

-- | Construct the @Just@ branch of a @Maybe@ federation (@T? = Nothing | Just T@).
-- Enforces bottom annihilation (@Just Never === Never@) and constructs a clean
-- exact 'JustForm' value (retaining any specification inside @value@ without
-- leaking an outer 'annotationSpecification').
makeJustValue :: InterpretedValue -> InterpretedValue
makeJustValue value = case exactValueForm value of
  Just NeverForm -> neverValue
  _ -> InterpretedValue
    { interpretedStoredForm = JustForm value
    , interpretedCarrier = mapCarrierInhabitation makeJustValue (interpretedCarrier value)
    , interpretedSemantics = JustSemantics (interpretedSemantics value)
    , interpretedStructuralPublicContract = decideClosedPublicResultContract value
    , interpretedAnnotations = emptyValueAnnotations
    }
  where
    mapCarrierInhabitation f carrier = case carrier of
      NonMapCarrier inhabitation -> NonMapCarrier (fmap f inhabitation)
      TotalMapCarrier cap valueMap len enum -> TotalMapCarrier cap valueMap len enum
      FederationMapCarrier cap valueMap fed inhabitation len enum ->
        FederationMapCarrier cap valueMap fed (fmap f inhabitation) len enum

-- | Directional @Maybe@ (@Nothing@ / @Just@) inclusion step for subfederation
-- and membership (@source@ inside @target@), matching the invariants of
-- @nothing := (Nothing? := ())@, @Just := T@, and @Maybe T := nothing | Just T@:
--   * @Nothing@ accepts @Nothing@ and bare @()@ ('isEmptyMap') and refutes
--     every other value (including @Just _@).
--   * @Just l@ inside @Just r@ recurses on @(l, r)@.
--   * @Just _@ is strictly required-tagged: both @Just _@ against a non-@Just@
--     target and a non-@Just@ source against @Just _@ are refuted.
data MaybeInclusionStep
  = MaybeInclusionProved
  | MaybeInclusionRefuted
  | MaybeInclusionRecur !InterpretedValue !InterpretedValue

stepMaybeInclusion
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe MaybeInclusionStep
stepMaybeInclusion source target =
  case (exactValueForm source, exactValueForm target) of
    (Just NothingForm, Just NothingForm) -> Just MaybeInclusionProved
    (Just NothingForm, Just (JustForm _)) -> Just MaybeInclusionRefuted
    (Just (JustForm _), Just NothingForm) -> Just MaybeInclusionRefuted
    (Just (JustForm l), Just (JustForm r)) -> Just (MaybeInclusionRecur l r)
    (_, Just NothingForm)
      | isEmptyMap source -> Just MaybeInclusionProved
      | otherwise -> Just MaybeInclusionRefuted
    (_, Just (JustForm _)) -> Just MaybeInclusionRefuted
    (Just (JustForm _), _) -> Just MaybeInclusionRefuted
    _ -> Nothing

justUnderlying :: InterpretedValue -> Maybe InterpretedValue
justUnderlying value = case valueView value of
  ExactValue (JustForm inner) -> Just inner
  SpecifiedValue spec _ ->
    case justUnderlying (valueSpecificationTarget spec) of
      Just _ -> Just (valueSpecificationSourceValue spec)
      Nothing -> case spec of
        DirectSpecification direct
          | EvaluatedEitherMember DatraTrue _ <- evaluatedSpecificationMember direct
          , Just (EitherForm alts) <- exactValueForm (evaluatedSpecificationTarget direct)
          , Just NothingForm <- exactValueForm (evaluatedEitherLeft alts)
          , Just _ <- justUnderlying (evaluatedEitherRight alts) ->
              Just (evaluatedSpecificationSourceValue direct)
        _ -> Nothing
  _ -> Nothing

maybeUnderlying :: InterpretedValue -> Maybe InterpretedValue
maybeUnderlying value = case exactValueForm value of
  Just (EitherForm alternatives)
    | Just NothingForm <- exactValueForm (evaluatedEitherLeft alternatives) ->
        let present = evaluatedEitherRight alternatives
        in Just (maybe present id (justUnderlying present))
  _ -> Nothing
