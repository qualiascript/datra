module DatraTypes.Evaluation
  ( Interpreter
  , ScopedInterpreter
  , BlockExecutionResult (..)
  ) where

import DatraLanguage.AST (Expression)
import DatraTypes
  ( EvaluationIdentity, InterpretedValue, InterpretingError, ReductionContext )
import DatraTypes.Resolution (ResolutionStack)
import DatraTypes.Scope (Scope)

type Interpreter = Expression -> Either InterpretingError InterpretedValue

type ScopedInterpreter =
  EvaluationIdentity -> ReductionContext -> Scope -> ResolutionStack -> Interpreter

data BlockExecutionResult = BlockExecutionResult
  { blockExecutionValue :: InterpretedValue
  , blockExecutionCompletedScope :: Scope
  }
