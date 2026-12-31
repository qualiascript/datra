-- | @Maybe@ federation construction (@T? = Nothing | Just T@) for Datra's
-- postfix @?@ operator, aligned invariant-wise with @nothing := (Nothing? := ())@,
-- @Just := T@, and @Maybe T := nothing | Just T@.
module Evaluation.Optional
  ( makeNothing
  , makeJustValue
  , makeMaybeValue
  , liftMaybeResult
  , justUnderlying
  , maybeUnderlying
  , isNothingValue
  , isSpecifiedNothing
  ) where

import Evaluation.Construction (makeNothing)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error (InterpretingError)
import Evaluation.Value.Optional
import Evaluation.Value.Types (InterpretedValue)

-- | A @Maybe@ federation is definitionally @Nothing | Just T@
-- (with @Just Never === Never@, so @Never? === Nothing@).
makeMaybeValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
makeMaybeValue value =
  makeEitherValue makeNothing (makeJustValue value)

-- | Lift a @!?@ continuation branch result into @Maybe@ without double-wrapping
-- values that are already @Just@ or @Nothing@.
liftMaybeResult :: InterpretedValue -> InterpretedValue
liftMaybeResult result = case justUnderlying result of
  Just _ -> result
  Nothing
    | isNothingValue result -> makeNothing
    | otherwise -> makeJustValue result
