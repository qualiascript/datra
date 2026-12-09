module DatraTypes.Evaluation
  ( Interpreter
  , ScopedInterpreter
  , ResolutionKey (..)
  , ResolutionStack
  , beginDeclarationResolution
  , withDeclarationSeed
  , declarationSeed
  , declarationOccurrenceSeed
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

data DeclarationResolution
  = MemberResolution
      ResolutionKey
      (Maybe (Either InterpretingError InterpretedValue))
  | OccurrenceSeedResolution
      DeclarationOccurrence
      (Either InterpretingError InterpretedValue)

type ResolutionStack = [DeclarationResolution]

beginDeclarationResolution :: ResolutionKey -> ResolutionStack -> ResolutionStack
beginDeclarationResolution requested stack
  | any matches stack = stack
  | otherwise = MemberResolution requested Nothing : stack
  where
    matches (MemberResolution key _) = key == requested
    matches OccurrenceSeedResolution {} = False

-- | Attach a provisional implementation seed for a declaration occurrence while
-- preparing its head capture targets or attached function signature. Recursive
-- access is the only consumer of this provisional value.
withDeclarationSeed
  :: DeclarationOccurrence
  -> Either InterpretingError InterpretedValue
  -> ResolutionStack
  -> ResolutionStack
withDeclarationSeed owner seed stack = case attach stack of
  (True, updated) -> updated
  (False, _) -> OccurrenceSeedResolution owner seed : stack
  where
    attach [] = (False, [])
    attach (frame : rest) = case frame of
      MemberResolution key@(ResolutionKey occurrence _) existing
        | owner == occurrence -> case existing of
            Just _ -> (True, frame : rest)
            Nothing -> (True, MemberResolution key (Just seed) : rest)
      OccurrenceSeedResolution occurrence _
        | owner == occurrence -> (True, frame : rest)
      _ ->
        let (found, rest') = attach rest
        in (found, frame : rest')

declarationSeed :: ResolutionKey -> ResolutionStack -> Maybe (Either InterpretingError InterpretedValue)
declarationSeed _ [] = Nothing
declarationSeed requested@(ResolutionKey owner _) (frame : rest) = case frame of
  MemberResolution key seed
    | requested == key -> seed
  OccurrenceSeedResolution occurrence seed
    | owner == occurrence -> Just seed
  _ -> declarationSeed requested rest

declarationOccurrenceSeed
  :: DeclarationOccurrence
  -> ResolutionStack
  -> Maybe (Either InterpretingError InterpretedValue)
declarationOccurrenceSeed _ [] = Nothing
declarationOccurrenceSeed owner (frame : rest) = case frame of
  MemberResolution (ResolutionKey occurrence _) (Just seed)
    | owner == occurrence -> Just seed
  OccurrenceSeedResolution occurrence seed
    | owner == occurrence -> Just seed
  _ -> declarationOccurrenceSeed owner rest

data BlockExecutionResult = BlockExecutionResult
  { blockExecutionValue :: InterpretedValue
  , blockExecutionCompletedScope :: Scope
  }
