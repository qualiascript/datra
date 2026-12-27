-- | Optional federation construction for Datra's postfix @?@ operator.
module Evaluation.Optional
  ( makeNothing
  , makeOptionalPresentValue
  , makeOptionalValue
  , optionalPresentType
  , justUnderlying
  , optionalUnderlying
  , isNothingValue
  ) where

import Evaluation.Either (makeEitherValue)
import Evaluation.Error (InterpretingError)
import Evaluation.Construction (makeNothing)
import Evaluation.Value

-- | Tag a value as the present branch of an optional federation (@T?@).
makeOptionalPresentValue :: InterpretedValue -> InterpretedValue
makeOptionalPresentValue value =
  withInterpretedSemantics
    (OptionalPresentSemantics (interpretedSemantics value))
    value

-- | An optional value is definitionally @Nothing | Just T@.
makeOptionalValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
makeOptionalValue value =
  makeEitherValue makeNothing (makeOptionalPresentValue value)

-- | Recover the tagged present branch of an internal Maybe type.
optionalPresentType :: InterpretedValue -> Maybe InterpretedValue
optionalPresentType value = case exactValueForm value of
  Just (EitherForm alternatives)
    | Just NothingForm <- exactValueForm (evaluatedEitherLeft alternatives)
    , let present = evaluatedEitherRight alternatives
    , Just _ <- justUnderlying present -> Just present
  _ -> Nothing

-- | Forget exactly one @Just@ identifier wrapper. Other assignments retain
-- their names so ordinary named function arguments keep their semantics.
justUnderlying :: InterpretedValue -> Maybe InterpretedValue
justUnderlying value =
  case interpretedSemantics value of
    OptionalPresentSemantics underlying ->
      Just (withInterpretedSemantics underlying value)
    _ -> do
      spec <- interpretedSpecification value
      _ <- justUnderlying (valueSpecificationTarget spec)
      Just (valueSpecificationSourceValue spec)

-- | Recover the value type from either a tagged Maybe or the untagged
-- optional shape produced by potentially out-of-bounds map access.
optionalUnderlying :: InterpretedValue -> Maybe InterpretedValue
optionalUnderlying value = case exactValueForm value of
  Just (EitherForm alternatives)
    | Just NothingForm <- exactValueForm (evaluatedEitherLeft alternatives) ->
        let present = evaluatedEitherRight alternatives
        in Just (maybe present id (justUnderlying present))
  _ -> Nothing

isNothingValue :: InterpretedValue -> Bool
isNothingValue value = case exactValueForm value of
  Just NothingForm -> True
  _ -> False
