module DatraTypes.Evaluation
  ( Interpreter
  , BlockExecutionResult (..)
  ) where

import DatraLanguage.AST (Expression)
import DatraTypes (InterpretedValue, InterpretingError)
import DatraTypes.Scope (Scope)

type Interpreter = Expression -> Either InterpretingError InterpretedValue

data BlockExecutionResult = BlockExecutionResult
  { blockExecutionValue :: InterpretedValue
  , blockExecutionCompletedScope :: Scope
  }
