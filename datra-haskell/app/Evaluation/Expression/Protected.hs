-- | Scope-bound 'EvalM' protection combinators and diagnostic-enriched
-- specification over the single opaque 'Evaluation.Protection' authority.
module Evaluation.Expression.Protected
  ( checkedProtectedUnary
  , checkedProtectedBinary
  , specifyProtectedValues
  , withProtectedScope1
  , withProtectedScope2
  , withProtectedScope
  , withProtectedScopeContainer
  ) where

import DatraTypes
import DatraTypes.Evaluation (EvalM, askScope)
import DatraTypes.Scope (Scope, scopeActivation)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.Presentation (presentValueInScope)

withProtectedScope1
  :: InterpretedValue
  -> (InterpretedValue -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
withProtectedScope1 value action = do
  scope <- askScope
  withProtected1 (scopeActivation scope) value action

withProtectedScope2
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> InterpretedValue -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
withProtectedScope2 left right action = do
  scope <- askScope
  withProtected2 (scopeActivation scope) left right action

withProtectedScope
  :: Traversable t
  => t InterpretedValue
  -> (t InterpretedValue -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
withProtectedScope items action = do
  scope <- askScope
  withProtected (scopeActivation scope) items action

withProtectedScopeContainer
  :: Traversable t
  => (a -> InterpretedValue)
  -> (a -> InterpretedValue -> b)
  -> t a
  -> (t b -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
withProtectedScopeContainer project update items action = do
  scope <- askScope
  withProtectedContainer (scopeActivation scope) project update items action

checkedProtectedUnary
  :: ScopeActivation
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
checkedProtectedUnary protection operation value =
  withCheckedProtected1 protection value (fmap dischargeProtectedResult . operation)

checkedProtectedBinary
  :: ScopeActivation
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
checkedProtectedBinary protection operation left right =
  withCheckedProtected2 protection left right
    (\actualLeft actualRight -> dischargeProtectedResult <$> operation actualLeft actualRight)

specifyProtectedValues
  :: Scope
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyProtectedValues scope source target =
  case operation of
    Left
        (AtlasMapFederationOperationRefuted
          AtlasMapFederationSpecificationHasNoMatchingMember) ->
      case identifierValueMismatch scope identifierGivenValue source target of
        Just (expected, given) -> Left
          (GivenValueOutsideTypeAnnotation
            { expectedTypeAnnotation = expected
            , givenValue = given
            })
        Nothing -> operation
    Left
        (AtlasMapFederationOperationRefuted
          AtlasMapFederationSubfederationHasMissingMember) ->
      case identifierValueMismatch scope identifierIntermediateValue source target of
        Just (expected, given) -> Left
          (IntermediateTypeAnnotationOutsideTarget
            { expectedTargetTypeAnnotation = expected
            , givenIntermediateTypeAnnotation = given
            })
        Nothing -> operation
    result -> result
  where
    operation = withProtected2 (scopeActivation scope) source target specifyValues

identifierValueMismatch
  :: Scope
  -> (InterpretedValue -> Maybe (NonEmptyStringLang, InterpretedValue))
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (PresentationOutcome, PresentationOutcome)
identifierValueMismatch scope givenValueFor source target =
  case (givenValueFor source, evaluatedIdentifierNameAndUnderlying target) of
    (Just (givenNames, givenValue), Just (expectedNames, expectedValue))
      | decisionProved (Strings.nonEmptyLangIsSubset givenNames expectedNames) ->
          Just (presentValueInScope scope expectedValue, presentValueInScope scope givenValue)
    _ -> Nothing
