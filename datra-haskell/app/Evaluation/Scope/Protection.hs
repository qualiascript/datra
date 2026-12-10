module Evaluation.Scope.Protection
  ( initialScopeActivation
  , enterScopeActivation
  , currentScopeLabel
  , authorizeProtectedValue
  , runProtectedOperation
  , runProtectedOperationWithContract
  , runProtected1
  , runProtected1WithContract
  , runProtected2
  , runProtected2WithContract
  , protectWithPoliciesOf
  , valueIsScopeProtected
  , ScopeHandoffDecision (..)
  , handoffProtectedValue
  ) where

import Data.Foldable (toList)
import Data.Functor.Identity (Identity (..))
import Data.List (nub, sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty

import DatraTypes
import DatraTypes.Scope.Protection

data Pair a = Pair a a

instance Functor Pair where
  fmap f (Pair x y) = Pair (f x) (f y)

instance Foldable Pair where
  foldMap f (Pair x y) = f x <> f y

instance Traversable Pair where
  traverse f (Pair x y) = Pair <$> f x <*> f y

initialScopeActivation :: ScopeActivation
initialScopeActivation = ScopeActivation
  (DynamicScopeLabel rootEvaluationIdentity)
  Nothing

enterScopeActivation
  :: EvaluationIdentity
  -> ScopeActivation
  -> ScopeActivation
enterScopeActivation identity activation = ScopeActivation
  (DynamicScopeLabel identity)
  (Just activation)

currentScopeLabel
  :: ScopeActivation
  -> DynamicScopeLabel
currentScopeLabel = scopeActivationLabel

authorizeProtectedValue
  :: ScopeActivation
  -> InterpretedValue
  -> Either InterpretedValue InterpretedValue
authorizeProtectedValue context value =
  case interpretedScopeProtection value of
    Nothing -> Right value
    Just protection
      | scopeProtectionLabel protection
          `elem` activationLabels context ->
              Right (withoutScopeProtection value)
      | otherwise -> Left neverValue

runProtectedOperation
  :: Traversable t
  => ScopeActivation
  -> t InterpretedValue
  -> (t InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
runProtectedOperation context operands operation =
  runProtectedOperationWithContract
    context
    (\_ _ -> DecisionRefuted)
    (\result _ -> Right result)
    operands
    (\actuals -> do
      result <- operation actuals
      Right (result, Nothing))

-- | Run an operation with temporarily authorized operands.  A checked result
-- contract is evidence only when every carried policy proves removal safe; the
-- validated result is then returned without a wrapper.  Otherwise all
-- operand and result policies are combined on the current scope label.
runProtectedOperationWithContract
  :: Traversable t
  => ScopeActivation
  -> (ScopeProtectionPolicy -> InterpretedValue -> Decision ())
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> t InterpretedValue
  -> (t InterpretedValue
      -> Either InterpretingError
          (InterpretedValue, Maybe InterpretedValue))
  -> Either InterpretingError InterpretedValue
runProtectedOperationWithContract
    context decide validate operands operation =
  case traverse (authorizeProtectedValue context) operands of
    Left inaccessible -> Right inaccessible
    Right actuals -> do
      (result, contract) <- operation actuals
      let operandList = toList operands
      case normalizedPolicies (result : operandList) of
        [] -> Right result
        policies ->
          case authorizeProtectedValue context result of
            Left inaccessible -> Right inaccessible
            Right actualResult ->
              case contract of
                Just checked
                  | all
                      isProved
                      [decide policy checked | policy <- policies] ->
                        validate actualResult checked
                _ -> Right (protectWithPoliciesOf
                  context (result : operandList) actualResult)
  where
    isProved (DecisionProved ()) = True
    isProved DecisionRefuted = False
    isProved DecisionUndecidable = False

runProtected1
  :: ScopeActivation
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
runProtected1 context operand operation =
  runProtectedOperation context (Identity operand) (operation . runIdentity)

runProtected1WithContract
  :: ScopeActivation
  -> (ScopeProtectionPolicy -> InterpretedValue -> Decision ())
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

runProtected2
  :: ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
runProtected2 context left right operation =
  runProtectedOperation context (Pair left right)
    (\(Pair actualLeft actualRight) -> operation actualLeft actualRight)

runProtected2WithContract
  :: ScopeActivation
  -> (ScopeProtectionPolicy -> InterpretedValue -> Decision ())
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
  runProtectedOperationWithContract context decide validate
    (Pair left right)
    (\(Pair actualLeft actualRight) -> operation actualLeft actualRight)

protectWithPoliciesOf
  :: ScopeActivation
  -> [InterpretedValue]
  -> InterpretedValue
  -> InterpretedValue
protectWithPoliciesOf context operands result =
  case normalizedPolicies operands of
    [] -> result
    first : remaining ->
      protectInterpretedValue
        (currentScopeLabel context)
        (first :| remaining)
        result

valueIsScopeProtected :: InterpretedValue -> Bool
valueIsScopeProtected = maybe False (const True) . interpretedScopeProtection

-- | Hand a value from one lexical-scope activation to another without ever
-- exposing its payload.  Every carried policy must choose the same
-- disposition; preservation additionally requires the old label to remain in
-- the receiver's ancestry.
handoffProtectedValue
  :: ScopeActivation
  -> ScopeActivation
  -> (ScopeProtectionPolicy -> ScopeHandoffDecision)
  -> InterpretedValue
  -> InterpretedValue
handoffProtectedValue source receiver decide value =
  case interpretedScopeProtection value of
    Nothing -> value
    Just protection ->
      case authorizeProtectedValue source value of
        Left _ -> neverValue
        Right actual ->
          case nub (map decide policies) of
            [PreserveScopeProtection]
              | scopeProtectionLabel protection `elem` receiverLabels -> value
              | otherwise -> neverValue
            [TransferScopeProtection]
              | scopeProtectionLabel protection `elem` receiverLabels -> value
              | otherwise -> protectInterpretedValue
                  (currentScopeLabel receiver)
                  (scopeProtectionPolicies protection)
                  actual
            _ -> neverValue
      where
        policies = NonEmpty.toList (scopeProtectionPolicies protection)
        receiverLabels = activationLabels receiver

activationLabels :: ScopeActivation -> [DynamicScopeLabel]
activationLabels activation =
  scopeActivationLabel activation
    : maybe [] activationLabels (scopeActivationParent activation)

normalizedPolicies :: [InterpretedValue] -> [ScopeProtectionPolicy]
normalizedPolicies = sort . nub . concatMap policies
  where
    policies value =
      maybe [] (NonEmpty.toList . scopeProtectionPolicies)
        (interpretedScopeProtection value)
