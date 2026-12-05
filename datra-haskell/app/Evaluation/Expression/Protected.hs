-- | Scope-protected semantic operations used by expression evaluation.
module Evaluation.Expression.Protected
  ( checkedProtectedUnary
  , checkedProtectedBinary
  , checkedResult
  , contextuallySpecify
  , specifyProtectedValues
  ) where

import Control.Monad (foldM)
import DatraTypes
import Evaluation.Scope.GenericProtection
  ( genericOperationResultDecision )
import Evaluation.Scope.Protection
  ( runProtectedOperation, runProtectedOperationWithContract )

contextuallySpecify
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
contextuallySpecify source target =
  contextuallySpecifyValues source target >>= contextualSpecificationValue

contextualSpecificationValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
contextualSpecificationValue value =
  case interpretedFederationSpecificationBranches value of
    Just branches -> do
      selected <- traverse contextualSpecificationValue branches
      case selected of
        first : rest -> do
          materialized <- foldM eitherValue first rest
          pure
            (case interpretedFederationSpecificationSourceValue value of
              Just source
                | valuesProveEqual source materialized -> source
              _ -> materialized)
        [] -> Right value
    Nothing -> maybe (Right value) contextualSpecificationValue
      (interpretedSpecificationSourceValue value)

checkedProtectedUnary
  :: ScopeActivation
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
checkedProtectedUnary protection operation value =
  runProtectedOperationWithContract
    protection
    genericOperationResultDecision
    contextuallySpecify
    [value] $ \actuals -> case actuals of
      [actual] -> checkedResult (operation actual)
      _ -> Right (neverValue, Nothing)

checkedProtectedBinary
  :: ScopeActivation
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
checkedProtectedBinary protection operation left right =
  runProtectedOperationWithContract
    protection
    genericOperationResultDecision
    contextuallySpecify
    [left, right] $ \actuals -> case actuals of
      [actualLeft, actualRight] ->
        checkedResult (operation actualLeft actualRight)
      _ -> Right (neverValue, Nothing)

checkedResult
  :: Either InterpretingError InterpretedValue
  -> Either InterpretingError (InterpretedValue, Maybe InterpretedValue)
checkedResult operation = do
  result <- operation
  pure (result, Just result)

specifyProtectedValues
  :: ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyProtectedValues protection source target =
  case operation of
    Left
        (AtlasMapFederationOperationRefuted
          AtlasMapFederationSpecificationHasNoMatchingMember) ->
      case identifierValueMismatch identifierGivenValue source target of
        Just (expected, given) -> Left
          (GivenValueOutsideTypeAnnotation
            { expectedTypeAnnotation = expected
            , givenValue = given
            })
        Nothing -> operation
    Left
        (AtlasMapFederationOperationRefuted
          AtlasMapFederationSubfederationHasMissingMember) ->
      case identifierValueMismatch identifierIntermediateValue source target of
        Just (expected, given) -> Left
          (IntermediateTypeAnnotationOutsideTarget
            { expectedTargetTypeAnnotation = expected
            , givenIntermediateTypeAnnotation = given
            })
        Nothing -> operation
    result -> result
  where
    operation = runProtectedOperation protection [source, target] $ \actuals ->
      case actuals of
        [actualSource, actualTarget] -> specifyValues actualSource actualTarget
        _ -> Right neverValue

identifierValueMismatch
  :: (InterpretedValue -> Maybe (String, InterpretedValue))
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (String, String)
identifierValueMismatch givenValueFor source target =
  case (givenValueFor source, identifierExpectedValue target) of
    (Just (givenString, givenValue), Just (expectedString, expectedValue))
      | givenString == expectedString ->
          case (canonicalValueText expectedValue, canonicalValueText givenValue) of
            (Right expected, Right given) -> Just (expected, given)
            _ -> Nothing
    _ -> Nothing

identifierGivenValue
  :: InterpretedValue
  -> Maybe (String, InterpretedValue)
identifierGivenValue value =
  case interpretedAssignmentValues value of
    Just (given, target) -> do
      name <- simpleIdentifierName target
      pure (name, given)
    Nothing -> case interpretedSpecificationValues value of
      Just (source, _) -> identifierGivenValue source
      Nothing -> (,) <$> simpleIdentifierName value
        <*> identifierUnderlyingValue value

identifierExpectedValue
  :: InterpretedValue
  -> Maybe (String, InterpretedValue)
identifierExpectedValue value =
  case interpretedAssignmentValues value of
    Just (_, target) -> identifierExpectedValue target
    Nothing -> case interpretedSpecificationValues value of
      Just (_, target) -> identifierExpectedValue target
      Nothing -> (,) <$> simpleIdentifierName value
        <*> identifierUnderlyingValue value

identifierIntermediateValue
  :: InterpretedValue
  -> Maybe (String, InterpretedValue)
identifierIntermediateValue value =
  case interpretedAssignmentValues value of
    Just (_, target) -> identifierExpectedValue target
    Nothing -> case interpretedSpecificationValues value of
      Just (_, intermediate) -> identifierExpectedValue intermediate
      Nothing -> Nothing
