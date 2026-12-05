module DatraTypes.Evaluation
  ( Interpreter
  , ScopedInterpreter
  , ResolutionKey (..)
  , ResolutionStack
  , BlockExecutionResult (..)
  ) where

import DatraLanguage.AST (Expression)
import DatraTypes
  ( EvaluationIdentity, InterpretedValue, InterpretingError )
import DatraTypes.Scope (DeclarationOccurrence, Scope)

type Interpreter = Expression -> Either InterpretingError InterpretedValue

type ScopedInterpreter =
  EvaluationIdentity -> Scope -> ResolutionStack -> Interpreter

-- | One active member of a scoped declaration.
data ResolutionKey = ResolutionKey DeclarationOccurrence String
  deriving (Eq)

type ResolutionStack = [ResolutionKey]

data BlockExecutionResult = BlockExecutionResult
  { blockExecutionValue :: InterpretedValue
  , blockExecutionCompletedScope :: Scope
  }
