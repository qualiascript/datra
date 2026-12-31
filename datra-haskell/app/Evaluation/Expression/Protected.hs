-- | Scope-protected semantic operations used by expression evaluation.
module Evaluation.Expression.Protected
  ( checkedProtectedUnary
  , checkedProtectedBinary
  , checkedResult
  , specifyProtectedValues
  , runProtected1M
  , runProtected2M
  , runProtectedOperationM
  , runProtectedContainerM
  ) where

import Data.Functor.Identity (Identity (..))
import DatraTypes
import DatraTypes.Evaluation (EvalM, askScope)
import DatraTypes.Scope (Scope, scopeActivation)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.Presentation (presentValueInScope)
import Evaluation.Scope.Protection
  ( runProtected1WithContract
  , runProtected2
  , runProtected2WithContract
  , runProtectedContainerWith
  )

runProtected1M
  :: InterpretedValue
  -> (InterpretedValue -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
runProtected1M value action =
  runProtectedContainerM id (\_ v -> v) (Identity value) (action . runIdentity)

runProtected2M
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> InterpretedValue -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
runProtected2M left right action =
  runProtectedOperationM [left, right] $ \actuals -> case actuals of
    [actualLeft, actualRight] -> action actualLeft actualRight
    _ -> pure neverValue

runProtectedOperationM
  :: [InterpretedValue]
  -> ([InterpretedValue] -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
runProtectedOperationM = runProtectedContainerM id (\_ v -> v)

runProtectedContainerM
  :: Traversable t
  => (a -> InterpretedValue)
  -> (a -> InterpretedValue -> b)
  -> t a
  -> (t b -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
runProtectedContainerM project update items action = do
  scope <- askScope
  runProtectedContainerWith (scopeActivation scope) project update items action

checkedProtectedUnary
  :: ScopeActivation
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
checkedProtectedUnary protection operation value =
  runProtected1WithContract
    protection
    decideClosedPublicResultContract
    contextuallySpecify
    value
    (checkedResult . operation)

checkedProtectedBinary
  :: ScopeActivation
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
checkedProtectedBinary protection operation left right =
  runProtected2WithContract
    protection
    decideClosedPublicResultContract
    contextuallySpecify
    left
    right
    (\actualLeft actualRight -> checkedResult (operation actualLeft actualRight))

checkedResult
  :: Either InterpretingError InterpretedValue
  -> Either InterpretingError (InterpretedValue, Maybe InterpretedValue)
checkedResult operation = do
  result <- operation
  pure (result, Just result)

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
    operation = runProtected2 (scopeActivation scope) source target specifyValues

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
