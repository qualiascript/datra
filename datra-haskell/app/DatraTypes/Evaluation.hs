module DatraTypes.Evaluation
  ( Interpreter
  , ScopedInterpreter
  , ResolutionKey (..)
  , ResolutionStack
  , beginDeclarationResolution
  , withDeclarationSeed
  , declarationSeed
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

data DeclarationResolution = DeclarationResolution
  ResolutionKey
  (Maybe (Either InterpretingError InterpretedValue))

type ResolutionStack = [DeclarationResolution]

beginDeclarationResolution :: ResolutionKey -> ResolutionStack -> ResolutionStack
beginDeclarationResolution requested stack
  | any (\(DeclarationResolution key _) -> key == requested) stack = stack
  | otherwise = DeclarationResolution requested Nothing : stack

-- | The implementation belongs to the attachment currently preparing its
-- signature. Recursive access is the only consumer of this provisional value.
withDeclarationSeed
  :: DeclarationOccurrence
  -> Either InterpretingError InterpretedValue
  -> ResolutionStack
  -> ResolutionStack
withDeclarationSeed _ _ [] = []
withDeclarationSeed owner seed (frame@(DeclarationResolution key@(ResolutionKey occurrence _) _) : rest)
  | owner == occurrence = DeclarationResolution key (Just seed) : rest
  | otherwise = frame : withDeclarationSeed owner seed rest

declarationSeed :: ResolutionKey -> ResolutionStack -> Maybe (Either InterpretingError InterpretedValue)
declarationSeed _ [] = Nothing
declarationSeed requested (DeclarationResolution key seed : rest)
  | requested == key = seed
  | otherwise = declarationSeed requested rest

data BlockExecutionResult = BlockExecutionResult
  { blockExecutionValue :: InterpretedValue
  , blockExecutionCompletedScope :: Scope
  }
