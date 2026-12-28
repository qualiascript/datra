module DatraTypes.Evaluation
  ( Interpreter
  , ScopedInterpreter
  , ResolutionStack
  , withDeclarationSeed
  , declarationOccurrenceSeed
  , SyntaxEvaluator (..)
  , DeclarationCapture (..)
  , declarationCaptureExpression
  ) where

import Data.List (find)
import DatraLanguage.AST (Expression)
import DatraTypes
  ( EvaluationIdentity, InterpretedValue, InterpretingError, PreparedDependentSlot )
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (ScopedDependentDeclarationBranch)
import StringInterpolation (CaptureSlot)

type Interpreter = Expression -> Either InterpretingError InterpretedValue

type ScopedInterpreter =
  EvaluationIdentity -> Scope -> ResolutionStack -> Interpreter

data SyntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression :: Scope -> Interpreter
  -- The owning declaration (whose lexical schema scope and provisional seed
  -- govern capture-target evaluation).
  , observeSyntaxTarget
      :: ScopedDependentDeclaration -> CaptureSlot -> Interpreter
  , invokeSyntaxBranch
      :: EvaluationIdentity
      -> Scope
      -> ScopedDependentDeclarationBranch
      -> Expression
      -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
      -> Either InterpretingError InterpretedValue
  }

-- | Canonical input supplies source slots. Rewriting can also supply a
-- semantic value already observed or normalized in the caller.
data DeclarationCapture
  = SourceCapture Expression
  | ValueCapture Expression InterpretedValue

declarationCaptureExpression :: DeclarationCapture -> Expression
declarationCaptureExpression capture = case capture of
  SourceCapture expression -> expression
  ValueCapture expression _ -> expression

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
