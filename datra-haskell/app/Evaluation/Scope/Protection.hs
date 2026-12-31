-- | Declaration-occurrence provenance protection for values referencing
-- scoped existential declarations (@^T@). Derived operations combine origins
-- by set union without overwriting outer occurrences with inner activation
-- labels, and scope exit validates every carried occurrence against both the
-- exiting and receiving 'ScopeActivation' chains.
module Evaluation.Scope.Protection
  ( initialScopeActivation
  , enterScopeActivation
  , currentScopeLabel
  , authorizeProtectedValue
  , runProtectedContainer
  , runProtectedContainerWith
  , runProtectedOperation
  , runProtectedOperationWithContract
  , runProtected1
  , runProtected1WithContract
  , runProtected2
  , runProtected2WithContract
  , protectWithOriginsOf
  , valueIsScopeProtected
  , handoffProtectedValue
  ) where

import Data.Foldable (toList)
import Data.Functor.Identity (Identity (..))
import Data.Maybe (isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraTypes
import DatraTypes.Scope (DeclarationOccurrence)

authorizeProtectedValue
  :: ScopeActivation
  -> InterpretedValue
  -> Either InterpretedValue InterpretedValue
authorizeProtectedValue context value =
  case interpretedScopeProtection value of
    Nothing -> Right value
    Just protection
      | all ((`activationContains` context) . occurrenceScopeLabel)
          (scopeProtectionOccurrences protection) ->
          Right (withoutScopeProtection value)
      | otherwise -> Left neverValue

finishUncheckedProtectedResult
  :: ScopeActivation
  -> [InterpretedValue]
  -> InterpretedValue
  -> InterpretedValue
finishUncheckedProtectedResult context operands result =
  let origins = collectOrigins (result : operands)
  in if Set.null origins
      then result
      else case authorizeProtectedValue context result of
        Left inaccessible -> inaccessible
        Right actualResult -> protectInterpretedValue origins actualResult

finishProtectedResult
  :: ScopeActivation
  -> (InterpretedValue -> Decision ())
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> [InterpretedValue]
  -> (InterpretedValue, Maybe InterpretedValue)
  -> Either InterpretingError InterpretedValue
finishProtectedResult context decide validate operands (result, contract) =
  let origins = collectOrigins (result : operands)
  in if Set.null origins
      then Right result
      else case authorizeProtectedValue context result of
        Left inaccessible -> Right inaccessible
        Right actualResult -> case contract of
          Just checked | decisionProved (decide checked) ->
            validate actualResult checked
          _ -> Right (protectInterpretedValue origins actualResult)

noContractDecision :: InterpretedValue -> Decision ()
noContractDecision = const DecisionRefuted

noContractValidate
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
noContractValidate result _ = Right result

-- | Run an operation with temporarily authorized operands. A checked result
-- contract eliminates protection only when @decide@ proves the contract closed
-- and public; otherwise all operand and result declaration origins are
-- preserved by set union.
runProtectedOperationWithContract
  :: Traversable t
  => ScopeActivation
  -> (InterpretedValue -> Decision ())
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> t InterpretedValue
  -> (t InterpretedValue
      -> Either InterpretingError
          (InterpretedValue, Maybe InterpretedValue))
  -> Either InterpretingError InterpretedValue
runProtectedOperationWithContract context decide validate operands operation =
  case traverse (authorizeProtectedValue context) operands of
    Left inaccessible -> Right inaccessible
    Right actuals ->
      operation actuals >>= finishProtectedResult context decide validate (toList operands)

-- | Authorize a 'Traversable' container of entries carrying values inside any
-- monad, replacing each entry's value in-place with its authorized value while
-- preserving every entry's metadata, container shape, and monadic effects.
runProtectedContainerWith
  :: (Traversable t, Monad m)
  => ScopeActivation
  -> (a -> InterpretedValue)
  -> (a -> InterpretedValue -> b)
  -> t a
  -> (t b -> m InterpretedValue)
  -> m InterpretedValue
runProtectedContainerWith context project update items operation =
  case traverse (\item -> update item <$> authorizeProtectedValue context (project item)) items of
    Left inaccessible -> pure inaccessible
    Right authorized ->
      finishUncheckedProtectedResult context (map project (toList items))
        <$> operation authorized

-- | Authorize a 'Traversable' container of entries carrying values, replacing
-- each entry's value in-place with its authorized value while preserving every
-- entry's metadata and container shape.
runProtectedContainer
  :: Traversable t
  => ScopeActivation
  -> (a -> InterpretedValue)
  -> (a -> InterpretedValue -> b)
  -> t a
  -> (t b -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
runProtectedContainer = runProtectedContainerWith

runProtectedOperation
  :: Traversable t
  => ScopeActivation
  -> t InterpretedValue
  -> (t InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
runProtectedOperation context = runProtectedContainer context id (\_ v -> v)

runProtected1WithContract
  :: ScopeActivation
  -> (InterpretedValue -> Decision ())
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> (InterpretedValue
      -> Either InterpretingError
          (InterpretedValue, Maybe InterpretedValue))
  -> Either InterpretingError InterpretedValue
runProtected1WithContract context decide validate operand operation =
  runProtectedOperationWithContract context decide validate
    (Identity operand) (operation . runIdentity)

runProtected1
  :: ScopeActivation
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
runProtected1 context operand operation =
  runProtected1WithContract context noContractDecision noContractValidate operand
    (fmap (, Nothing) . operation)

runProtected2WithContract
  :: ScopeActivation
  -> (InterpretedValue -> Decision ())
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError
          (InterpretedValue, Maybe InterpretedValue))
  -> Either InterpretingError InterpretedValue
runProtected2WithContract context decide validate left right operation =
  case (authorizeProtectedValue context left, authorizeProtectedValue context right) of
    (Left inaccessible, _) -> Right inaccessible
    (_, Left inaccessible) -> Right inaccessible
    (Right actualLeft, Right actualRight) ->
      operation actualLeft actualRight
        >>= finishProtectedResult context decide validate [left, right]

runProtected2
  :: ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
runProtected2 context left right operation =
  runProtected2WithContract context noContractDecision noContractValidate left right
    (\actualLeft actualRight -> (, Nothing) <$> operation actualLeft actualRight)

protectWithOriginsOf
  :: [InterpretedValue]
  -> InterpretedValue
  -> InterpretedValue
protectWithOriginsOf operands =
  protectInterpretedValue (collectOrigins operands)

valueIsScopeProtected :: InterpretedValue -> Bool
valueIsScopeProtected = isJust . interpretedScopeProtection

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

collectOrigins :: [InterpretedValue] -> Set DeclarationOccurrence
collectOrigins =
  Set.unions . map (maybe Set.empty scopeProtectionOccurrences . interpretedScopeProtection)
