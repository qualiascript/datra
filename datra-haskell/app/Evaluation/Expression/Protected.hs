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
import DatraTypes.Scope (Scope, scopeActivation)
import Evaluation.Scope.GenericProtection
  ( genericOperationResultDecision )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import Evaluation.Scope.Protection
  ( runProtected1WithContract
  , runProtected2
  , runProtected2WithContract
  )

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
  runProtected1WithContract
    protection
    genericOperationResultDecision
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
    genericOperationResultDecision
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
  -> (InterpretedValue -> Maybe (String, InterpretedValue))
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (String, String)
identifierValueMismatch scope givenValueFor source target =
  case (givenValueFor source, identifierExpectedValue target) of
    (Just (givenString, givenValue), Just (expectedString, expectedValue))
      | givenString == expectedString ->
          case (canonicalValueTextInScope scope expectedValue, canonicalValueTextInScope scope givenValue) of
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
