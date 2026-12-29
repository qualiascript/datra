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
