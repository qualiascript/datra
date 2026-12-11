module DatraTypes.Closure
  ( DependencyPath
  , CaptureScoping (..)
  , Dependency (..)
  , ResolvedDependency (..)
  , PathTailResolution (..)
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
  ( Decision
  , FunctionSource
  , GenericNameFamily
  , InterpretedValue
  , StringImage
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

data Dependency effect = Dependency
  { dependencyKey :: DeclarationOccurrence
  , dependencyDeclaration :: DependentDeclaration Expression Expression
  , dependencyResolver :: Resolver effect
  }

data ResolvedDependency effect
  = SourceDependency (Dependency effect)
  | EvaluatedDependency ScopedDependentDeclaration
  | DefinitionReference

-- | Lazy inspection of a static qualified path tail (@M.f@, @M.N.f@) without
-- forcing unrelated payloads.
data PathTailResolution effect
  = PathTailResolved (ResolvedDependency effect)
  | PathTailRefuted
  | PathTailUnknown

-- | Owning declaration identity and lazy name alternatives for three-valued
-- self-recursion analysis across both zero-capture and parameterized heads.
data SelfClosureTarget = SelfClosureTarget
  { selfClosureOccurrence :: DeclarationOccurrence
  , selfClosureAlternatives :: DeclarationNameAlternatives
  , selfClosureInScope :: Bool
  , selfClosureInEnclosingThisFrame :: Bool
  }

data Resolver effect = Resolver
  { resolveDependency :: DependencyPath -> effect (Maybe (ResolvedDependency effect))
  , resolveStaticPathMember :: DependencyPath -> effect (PathTailResolution effect)
  , resolveBranchDependency
      :: DeclarationBranchReference Expression
      -> effect (Maybe (ResolvedDependency effect))
  , resolveOpenedDeclarationProvider :: Natural -> Maybe OpenedDeclarationProvider
  , classifyBranchCaptures
      :: DeclarationBranchReference Expression
      -> [Expression]
      -> effect [(CaptureScoping, Expression)]
  , isExpressionBlockBranch
      :: DeclarationBranchReference Expression
      -> Bool
  , resolveContextualRole :: String -> Maybe ContextualRole
  , resolveGenericBinder :: GenericArgument Expression -> effect (Maybe GenericNameFamily)
  , resolveDependentIdentifierImage :: Expression -> effect (Maybe (StringImage ()))
  , evaluateStaticValue :: Expression -> effect (Maybe InterpretedValue)
  }

data BlockClosureTarget effect = BlockClosureTarget
  { blockClosureDeclarationsResolver :: Resolver effect
  , blockClosureResultResolver :: Resolver effect
  , blockClosureDeclarations :: [DependentDeclaration Expression Expression]
  , blockClosureYielded :: Expression
  }

data FunctionClosureTarget effect = FunctionClosureTarget
  { functionClosureSignatureResolver :: Resolver effect
  , functionClosureBlock :: BlockClosureTarget effect
  , functionClosureSelf :: Maybe SelfClosureTarget
  , functionClosureGenerics :: [(GenericNameFamily, Maybe InterpretedValue)]
  , functionClosureParameters :: [(String, Maybe InterpretedValue)]
  , functionClosureDomain :: Expression
  , functionClosureCodomain :: Expression
  }

-- | Outcome of closing a function block, always retaining the three-valued
-- self-recursion decision even when the live scope is still required.
data FunctionBlockClosure
  = ClosedFunctionBlock FunctionSource [ScopedDependentDeclaration]
  | UnresolvedFunctionBlock (Decision ())
