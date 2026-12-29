module DatraTypes.Evaluation
  ( Interpreter
  , ScopedInterpreter
  , ResolutionStack
  , emptyResolutionStack
  , nullResolutionStack
  , withDeclarationSeed
  , withDeclarationHeadResolution
  , declarationOccurrenceSeed
  , isResolvingDeclarationHead
  , SyntaxEvaluator
  , makeSyntaxEvaluator
  , observeSyntaxExpression
  , observeSyntaxTarget
  , invokeSyntaxBranch
  , DeclarationCapture (..)
  , declarationCaptureExpression
  ) where

import Data.Map.Lazy (Map)
import Data.Map.Lazy qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST (Expression)
import DatraTypes
  ( EvaluationIdentity, InterpretedValue, InterpretingError, PreparedDependentSlot )
import DatraTypes.Scope
  ( DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , ScopedDependentDeclarationBranch
  )
import StringInterpolation (CaptureSlot)

type Interpreter = Expression -> Either InterpretingError InterpretedValue

type ScopedInterpreter =
  EvaluationIdentity -> Scope -> ResolutionStack -> Interpreter

-- | Opaque rewrite-time semantic observation and branch-invocation authority.
-- Constructed solely via 'makeSyntaxEvaluator' by 'Evaluation.Syntax'.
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

makeSyntaxEvaluator
  :: (Scope -> Interpreter)
  -> (ScopedDependentDeclaration -> CaptureSlot -> Interpreter)
  -> (EvaluationIdentity
        -> Scope
        -> ScopedDependentDeclarationBranch
        -> Expression
        -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
        -> Either InterpretingError InterpretedValue)
  -> SyntaxEvaluator
makeSyntaxEvaluator = SyntaxEvaluator

-- | Canonical input supplies source slots. Rewriting can also supply a
-- semantic value already observed or normalized in the caller.
data DeclarationCapture
  = SourceCapture Expression
  | ValueCapture Expression InterpretedValue

declarationCaptureExpression :: DeclarationCapture -> Expression
declarationCaptureExpression capture = case capture of
  SourceCapture expression -> expression
  ValueCapture expression _ -> expression

-- | Active provisional implementation seeds and in-progress head resolutions
-- for declarations currently being prepared. Seeds are stored in a lazy map so
-- provisional bodies are only forced on recursive self-reference.
data ResolutionStack = ResolutionStack
  { resolvingSeeds :: !(Map DeclarationOccurrence (Either InterpretingError InterpretedValue))
  , resolvingHeads :: !(Set DeclarationOccurrence)
  }

emptyResolutionStack :: ResolutionStack
emptyResolutionStack = ResolutionStack Map.empty Set.empty

nullResolutionStack :: ResolutionStack -> Bool
nullResolutionStack stack =
  Map.null (resolvingSeeds stack) && Set.null (resolvingHeads stack)

-- | Attach a lazy provisional implementation seed for a declaration occurrence
-- while preparing its attached function signature. Recursive access is the
-- only consumer of this provisional value.
withDeclarationSeed
  :: DeclarationOccurrence
  -> Either InterpretingError InterpretedValue
  -> ResolutionStack
  -> ResolutionStack
withDeclarationSeed owner seed stack = stack
  { resolvingSeeds = Map.insertWith (\_new old -> old) owner seed (resolvingSeeds stack) }

-- | Record both a lazy provisional implementation seed and an active
-- head-resolution frame for a declaration occurrence while evaluating its
-- capture targets, preventing the declaration from probing its own head
-- recursively while resolving peer names in the same frame.
withDeclarationHeadResolution
  :: DeclarationOccurrence
  -> Either InterpretingError InterpretedValue
  -> ResolutionStack
  -> ResolutionStack
withDeclarationHeadResolution owner seed stack =
  let seeded = withDeclarationSeed owner seed stack
  in seeded { resolvingHeads = Set.insert owner (resolvingHeads seeded) }

declarationOccurrenceSeed
  :: DeclarationOccurrence
  -> ResolutionStack
  -> Maybe (Either InterpretingError InterpretedValue)
declarationOccurrenceSeed owner = Map.lookup owner . resolvingSeeds

isResolvingDeclarationHead
  :: DeclarationOccurrence
  -> ResolutionStack
  -> Bool
isResolvingDeclarationHead owner = Set.member owner . resolvingHeads
