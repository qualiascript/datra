module DatraTypes.Closure
  ( DependencyPath
  , CaptureScoping (..)
  , Dependency (..)
  , ResolvedDependency (..)
  , Resolver (..)
  , BlockClosureTarget (..)
  , FunctionClosureTarget (..)
  ) where

import Data.List.NonEmpty (NonEmpty)
import DatraLanguage.AST
import DatraTypes (NonEmptyStringLang)
import DatraTypes.Scope (DeclarationOccurrence, OpenedDeclarationProvider, ScopedDependentDeclaration)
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

data Resolver effect = Resolver
  { resolveDependency :: DependencyPath -> effect (Maybe (ResolvedDependency effect))
  , resolveOpenedDeclarationProvider :: Natural -> Maybe OpenedDeclarationProvider
  , classifyBranchCaptures
      :: DeclarationBranchReference Expression
      -> [Expression]
      -> effect [(CaptureScoping, Expression)]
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
  , functionClosureSelf :: Maybe DeclarationOccurrence
  , functionClosureGenericNames :: [NonEmptyStringLang]
  , functionClosureParameterNames :: [NonEmptyStringLang]
  , functionClosureDomain :: Expression
  , functionClosureCodomain :: Expression
  }
