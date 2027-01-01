-- | Single opaque authority for declaration-occurrence scope protection
-- (@^T@ existential lifetime tracking).
--
-- Internal representation ('ScopeProtection', 'interpretedScopeProtection',
-- 'protectInterpretedValue', 'withoutScopeProtection') never escapes this
-- module: callers can stamp origins, test accessibility, hand off across scope
-- exits, verify predicates without returning unwrapped values, or execute
-- operations with temporary authorization that always re-attaches origins
-- unless discharged by a closed, public result contract.
module Evaluation.Protection
  ( ProtectedOutcome (..)
  , dischargeProtectedResult
  , protectWithOccurrence
  , protectWithOriginsOf
  , valueIsScopeProtected
  , valueAccessibleIn
  , handoffProtectedValue
  , withProtectedContainer
  , withProtected
  , withProtected1
  , withProtected2
  , withCheckedProtected
  , withCheckedProtected1
  , withCheckedProtected2
  , verifyProtected
  ) where

import Data.Foldable (toList)
import Data.Functor.Identity (Identity (..))
import Data.Maybe (isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import Evaluation.Error (InterpretingError)
import Evaluation.Specification (contextuallySpecify)
import Evaluation.Specification.Decision (decisionProved)
import Evaluation.Value

-- | Result of an operation running under temporary scope authorization:
--   * 'KeepProtected': unconditionally retain the union of all operand and
--     result protection origins.
--   * 'DischargeIfClosed': discharge protection only when the accompanying
--     result contract is proved closed and public by
--     'decideClosedPublicResultContract', validating the result against that
--     contract via 'contextuallySpecify'; otherwise retain all origins.
data ProtectedOutcome
  = KeepProtected !InterpretedValue
  | DischargeIfClosed !InterpretedValue !InterpretedValue

-- | Convenience constructor for an operation whose result serves as its own
-- contract candidate.
dischargeProtectedResult :: InterpretedValue -> ProtectedOutcome
dischargeProtectedResult value = DischargeIfClosed value value

-- | Propagate every scope-protection origin carried by @operands@ onto @value@.
protectWithOriginsOf
  :: [InterpretedValue]
  -> InterpretedValue
  -> InterpretedValue
protectWithOriginsOf operands =
  protectInterpretedValue (collectOrigins operands)

-- | Whether a value carries any active scope-protection provenance.
valueIsScopeProtected :: InterpretedValue -> Bool
valueIsScopeProtected = isJust . interpretedScopeProtection

-- | Whether every scope-protection origin carried by @value@ is active in
-- @context@. Never unwraps or alters @value@.
valueAccessibleIn :: ScopeActivation -> InterpretedValue -> Bool
valueAccessibleIn context value =
  case interpretedScopeProtection value of
    Nothing -> True
    Just protection ->
      all ((`activationContains` context) . occurrenceScopeLabel)
        (scopeProtectionOccurrences protection)

-- | Hand a value from an exiting scope activation to its receiving activation.
-- Every originating declaration must remain active in both chains; any
-- escaping origin collapses the value to 'neverValue'.
handoffProtectedValue
  :: ScopeActivation
  -> ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
handoffProtectedValue source receiver value =
  case interpretedScopeProtection value of
    Nothing -> value
    Just protection
      | all isActive (scopeProtectionOccurrences protection) -> value
      | otherwise -> neverValue
  where
    isActive occ =
      let label = occurrenceScopeLabel occ
      in activationContains label source && activationContains label receiver

-- | Authorize a 'Traversable' container of entries carrying values inside any
-- monad, replacing each entry's value in-place with its authorized value while
-- preserving container shape, metadata, and monadic effects. Any inaccessible
-- operand collapses immediately to 'neverValue' without running @operation@;
-- otherwise all operand and result origins are re-attached to the result.
withProtectedContainer
  :: (Traversable t, Monad m)
  => ScopeActivation
  -> (a -> InterpretedValue)
  -> (a -> InterpretedValue -> b)
  -> t a
  -> (t b -> m InterpretedValue)
  -> m InterpretedValue
withProtectedContainer context project update items operation =
  case traverse (\item -> update item <$> authorize context (project item)) items of
    Left inaccessible -> pure inaccessible
    Right authorized ->
      finishUnchecked context (map project (toList items))
        <$> operation authorized

-- | Authorize a 'Traversable' collection of operands in any monad without
-- contract discharge.
withProtected
  :: (Traversable t, Monad m)
  => ScopeActivation
  -> t InterpretedValue
  -> (t InterpretedValue -> m InterpretedValue)
  -> m InterpretedValue
withProtected context = withProtectedContainer context id (\_ v -> v)

-- | Single-operand specialization of 'withProtected'.
withProtected1
  :: Monad m
  => ScopeActivation
  -> InterpretedValue
  -> (InterpretedValue -> m InterpretedValue)
  -> m InterpretedValue
withProtected1 context operand operation =
  withProtected context (Identity operand) (operation . runIdentity)

-- | Two-operand specialization of 'withProtected'.
withProtected2
  :: Monad m
  => ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> InterpretedValue -> m InterpretedValue)
  -> m InterpretedValue
withProtected2 context left right operation =
  case (authorize context left, authorize context right) of
    (Left inaccessible, _) -> pure inaccessible
    (_, Left inaccessible) -> pure inaccessible
    (Right actualLeft, Right actualRight) ->
      finishUnchecked context [left, right]
        <$> operation actualLeft actualRight

-- | Authorize a 'Traversable' collection of operands and run an operation
-- whose 'ProtectedOutcome' may discharge protection through a proved closed,
-- public contract.
withCheckedProtected
  :: Traversable t
  => ScopeActivation
  -> t InterpretedValue
  -> (t InterpretedValue -> Either InterpretingError ProtectedOutcome)
  -> Either InterpretingError InterpretedValue
withCheckedProtected context operands operation =
  case traverse (authorize context) operands of
    Left inaccessible -> Right inaccessible
    Right actuals ->
      operation actuals >>= finishChecked context (toList operands)

-- | Single-operand specialization of 'withCheckedProtected'.
withCheckedProtected1
  :: ScopeActivation
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError ProtectedOutcome)
  -> Either InterpretingError InterpretedValue
withCheckedProtected1 context operand operation =
  withCheckedProtected context (Identity operand) (operation . runIdentity)

-- | Two-operand specialization of 'withCheckedProtected'.
withCheckedProtected2
  :: ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> InterpretedValue -> Either InterpretingError ProtectedOutcome)
  -> Either InterpretingError InterpretedValue
withCheckedProtected2 context left right operation =
  case (authorize context left, authorize context right) of
    (Left inaccessible, _) -> Right inaccessible
    (_, Left inaccessible) -> Right inaccessible
    (Right actualLeft, Right actualRight) ->
      operation actualLeft actualRight
        >>= finishChecked context [left, right]

-- | Authorize a protected value solely to verify a unit-returning check in
-- @context@. Inaccessible values fail with @onInaccessible@; because the
-- callback returns @()@, no authorized 'InterpretedValue' can escape.
verifyProtected
  :: ScopeActivation
  -> InterpretedValue
  -> InterpretingError
  -> (InterpretedValue -> Either InterpretingError ())
  -> Either InterpretingError ()
verifyProtected context value onInaccessible check =
  case authorize context value of
    Left _ -> Left onInaccessible
    Right actual -> check actual

authorize
  :: ScopeActivation
  -> InterpretedValue
  -> Either InterpretedValue InterpretedValue
authorize context value
  | valueAccessibleIn context value =
      Right (if valueIsScopeProtected value then withoutScopeProtection value else value)
  | otherwise = Left neverValue

finishUnchecked
  :: ScopeActivation
  -> [InterpretedValue]
  -> InterpretedValue
  -> InterpretedValue
finishUnchecked context operands result =
  let origins = collectOrigins (result : operands)
  in if Set.null origins
      then result
      else case authorize context result of
        Left inaccessible -> inaccessible
        Right actualResult -> protectInterpretedValue origins actualResult

finishChecked
  :: ScopeActivation
  -> [InterpretedValue]
  -> ProtectedOutcome
  -> Either InterpretingError InterpretedValue
finishChecked context operands outcome =
  let (result, mContract) = case outcome of
        KeepProtected val -> (val, Nothing)
        DischargeIfClosed val contract -> (val, Just contract)
      origins = collectOrigins (result : operands)
  in if Set.null origins
      then Right result
      else case authorize context result of
        Left inaccessible -> Right inaccessible
        Right actualResult -> case mContract of
          Just contract | decisionProved (decideClosedPublicResultContract contract) ->
            contextuallySpecify actualResult contract
          _ -> Right (protectInterpretedValue origins actualResult)

collectOrigins :: [InterpretedValue] -> Set DeclarationOccurrence
collectOrigins =
  Set.unions . map (maybe Set.empty scopeProtectionOccurrences . interpretedScopeProtection)
