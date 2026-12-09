module DatraTypes.Evaluation
  ( Interpreter
  , ScopedInterpreter
  , ResolutionStack
  , withDeclarationSeed
  , declarationOccurrenceSeed
  , BlockExecutionResult (..)
  ) where

import Data.List (find)
import DatraLanguage.AST (Expression)
import DatraTypes
  ( EvaluationIdentity, InterpretedValue, InterpretingError )
import DatraTypes.Scope (DeclarationOccurrence, Scope)

type Interpreter = Expression -> Either InterpretingError InterpretedValue

type ScopedInterpreter =
  EvaluationIdentity -> Scope -> ResolutionStack -> Interpreter

-- | Active provisional implementation seed for a declaration whose head capture
-- targets or attached function signature are currently being prepared.
data DeclarationSeed = DeclarationSeed
  { declarationSeedOccurrence :: DeclarationOccurrence
  , declarationSeedValue :: Either InterpretingError InterpretedValue
  }

type ResolutionStack = [DeclarationSeed]

-- | Attach a provisional implementation seed for a declaration occurrence while
-- preparing its head capture targets or attached function signature. Recursive
-- access is the only consumer of this provisional value.
withDeclarationSeed
  :: DeclarationOccurrence
  -> Either InterpretingError InterpretedValue
  -> ResolutionStack
  -> ResolutionStack
withDeclarationSeed owner seed stack
  | any ((== owner) . declarationSeedOccurrence) stack = stack
  | otherwise = DeclarationSeed owner seed : stack

declarationOccurrenceSeed
  :: DeclarationOccurrence
  -> ResolutionStack
  -> Maybe (Either InterpretingError InterpretedValue)
declarationOccurrenceSeed owner =
  fmap declarationSeedValue . find ((== owner) . declarationSeedOccurrence)

data BlockExecutionResult = BlockExecutionResult
  { blockExecutionValue :: InterpretedValue
  , blockExecutionCompletedScope :: Scope
  }
