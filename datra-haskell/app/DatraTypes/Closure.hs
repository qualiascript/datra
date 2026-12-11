module DatraTypes.Closure
  ( DependencyPath
  , CaptureScoping (..)
  , Dependency (..)
  , ResolvedDependency (..)
  , DependencyLookup (..)
  , SelfClosureTarget (..)
  , Resolver (..)
  , BlockClosureTarget (..)
  , FunctionClosureTarget (..)
  , FunctionBlockClosure (..)
  ) where

import Data.List.NonEmpty (NonEmpty)
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration (ContextualRole)
import DatraTypes
  ( FunctionSource
  , GenericNameFamily
  , InterpretedValue
  , NameDomain
  , SelfRecursion
  )
import DatraTypes.Scope (DeclarationOccurrence, OpenedDeclarationProvider, ScopedDependentDeclaration)
import Evaluation.Declaration.Admission (DeclarationNameAlternatives)
import Numeric.Natural (Natural)

-- | A non-empty qualified lexical path starting at its root identifier.
type DependencyPath = NonEmpty String

data CaptureScoping
  = ExpressionCapture
  | BlockCapture
  deriving (Eq, Show)

data Dependency = Dependency
  { dependencyKey :: DeclarationOccurrence
  , dependencyDeclaration :: DependentDeclaration Expression Expression
  , dependencyResolver :: Resolver
  }

data ResolvedDependency
  = SourceDependency Dependency
  | EvaluatedDependency ScopedDependentDeclaration
  | DefinitionReference

-- | Result of lazily resolving a lexical name, static qualified path tail, or
-- declaration branch without forcing unrelated payloads or aborting on
-- deferred sibling schemas.
data DependencyLookup
  = DependencyResolved ResolvedDependency
  | DependencyAbsent
  | DependencyDeferred

-- | Owning declaration identity and lazy name alternatives for self-recursion
-- analysis across both zero-capture and parameterized heads.
data SelfClosureTarget = SelfClosureTarget
  { selfClosureOccurrence :: DeclarationOccurrence
  , selfClosureAlternatives :: DeclarationNameAlternatives
  , selfClosureInScope :: Bool
  , selfClosureInEnclosingThisFrame :: Bool
  }

data Resolver = Resolver
  { resolveName :: String -> DependencyLookup
  , resolveStaticPath :: DependencyPath -> DependencyLookup
  , resolveBranch :: DeclarationBranchReference Expression -> DependencyLookup
  , resolveOpenedDeclarationProvider :: Natural -> Maybe OpenedDeclarationProvider
  , classifyBranchCaptures
      :: DeclarationBranchReference Expression
      -> [Expression]
      -> [(CaptureScoping, Expression)]
  , isExpressionBlockBranch
      :: DeclarationBranchReference Expression
      -> Bool
  , resolveContextualRole :: String -> Maybe ContextualRole
  , resolveGenericBinder :: GenericArgument Expression -> Maybe GenericNameFamily
  , resolveDependentIdentifierDomain :: Expression -> Maybe NameDomain
  , evaluateStaticValue :: Expression -> Maybe InterpretedValue
  }

data BlockClosureTarget = BlockClosureTarget
  { blockClosureDeclarationsResolver :: Resolver
  , blockClosureResultResolver :: Resolver
  , blockClosureDeclarations :: [DependentDeclaration Expression Expression]
  , blockClosureYielded :: Expression
  }

data FunctionClosureTarget = FunctionClosureTarget
  { functionClosureSignatureResolver :: Resolver
  , functionClosureBlock :: BlockClosureTarget
  , functionClosureSelf :: Maybe SelfClosureTarget
  , functionClosureGenerics :: [(GenericNameFamily, Maybe InterpretedValue)]
  , functionClosureParameters :: [(String, Maybe InterpretedValue)]
  , functionClosureDomain :: Expression
  , functionClosureCodomain :: Expression
  }

-- | Outcome of closing a function block. Undecidable self-recursion is
-- surfaced explicitly so callers report 'UndecidableSelfRecursion'.
data FunctionBlockClosure
  = ClosedFunctionBlock FunctionSource [ScopedDependentDeclaration]
  | UnresolvedFunctionBlock SelfRecursion
  | UndecidableFunctionSelfRecursion (Maybe Expression)
