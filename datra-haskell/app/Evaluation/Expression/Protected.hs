-- | Scope-protected semantic operations used by expression evaluation.
module Evaluation.Expression.Protected
  ( checkedProtectedUnary
  , checkedProtectedBinary
  , checkedResult
  , contextuallySpecify
  , specifyProtectedValues
  , runProtected1M
  , runProtected2M
  , runProtectedOperationM
  ) where

import Control.Monad (foldM)
import DatraTypes
import DatraTypes.Evaluation (EvalM, askScope, captureEval, liftEitherEval)
import DatraTypes.Scope (Scope, scopeActivation)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.GenericProtection
  ( genericOperationResultDecision )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import Evaluation.Scope.Protection
  ( runProtected1
  , runProtected1WithContract
  , runProtected2
  , runProtected2WithContract
  , runProtectedOperation
  )

runProtected1M
  :: InterpretedValue
  -> (InterpretedValue -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
runProtected1M value action = do
  scope <- askScope
  k <- captureEval action
  liftEitherEval (runProtected1 (scopeActivation scope) value k)

runProtected2M
  :: InterpretedValue
  -> InterpretedValue
  -> (InterpretedValue -> InterpretedValue -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
runProtected2M left right action = do
  scope <- askScope
  k <- captureEval (uncurry action)
  liftEitherEval (runProtected2 (scopeActivation scope) left right (\l r -> k (l, r)))

runProtectedOperationM
  :: [InterpretedValue]
  -> ([InterpretedValue] -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
runProtectedOperationM values action = do
  scope <- askScope
  k <- captureEval action
  liftEitherEval (runProtectedOperation (scopeActivation scope) values k)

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
  -> (InterpretedValue -> Maybe (NonEmptyStringLang, InterpretedValue))
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (String, String)
identifierValueMismatch scope givenValueFor source target =
  case (givenValueFor source, evaluatedIdentifierNameAndUnderlying target) of
    (Just (givenNames, givenValue), Just (expectedNames, expectedValue))
      | decisionProved (Strings.nonEmptyLangIsSubset givenNames expectedNames) ->
          case (canonicalValueTextInScope scope expectedValue, canonicalValueTextInScope scope givenValue) of
            (Right expected, Right given) -> Just (expected, given)
            _ -> Nothing
    _ -> Nothing

identifierGivenValue
  :: InterpretedValue
  -> Maybe (NonEmptyStringLang, InterpretedValue)
identifierGivenValue value =
  case declarationSlotView value of
    Just slot ->
      Just
        ( binderNameLanguage (namedSlotBinder (declSlotBinding slot))
        , maybe (declSlotBody slot) id (declSlotAssigned slot)
        )
    Nothing -> case interpretedSpecificationValues value of
      Just (source, _) -> identifierGivenValue source
      Nothing -> evaluatedIdentifierNameAndUnderlying value

identifierIntermediateValue
  :: InterpretedValue
  -> Maybe (NonEmptyStringLang, InterpretedValue)
identifierIntermediateValue value =
  case declarationSlotView value of
    Just slot
      | Just _ <- declSlotAssigned slot ->
          Just (binderNameLanguage (namedSlotBinder (declSlotBinding slot)), declSlotBody slot)
    _ -> case interpretedSpecificationValues value of
      Just (_, intermediate) -> evaluatedIdentifierNameAndUnderlying intermediate
      Nothing -> Nothing
