-- | Scope-protected semantic operations used by expression evaluation.
module Evaluation.Expression.Protected
  ( checkedProtectedUnary
  , checkedProtectedBinary
  , checkedResult
  , contextuallySpecify
  ) where

import Control.Monad (foldM)
import DatraTypes
import Evaluation.Scope.GenericProtection
  ( genericOperationResultDecision )
import Evaluation.Scope.Protection
  ( runProtectedOperationWithContract )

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
                | interpretedSemanticResult source
                    == interpretedSemanticResult materialized -> source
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
