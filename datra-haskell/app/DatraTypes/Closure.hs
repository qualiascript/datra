module DatraTypes.Closure
  ( DependencyPath (..)
  , DependencyRoot (..)
  , Dependency (..)
  , ResolvedDependency (..)
  , Resolver (..)
  ) where

import DatraLanguage.AST
import DatraTypes.Scope (DeclarationOccurrence, OpenedDeclarationProvider, ScopedDependentDeclaration)
import Numeric.Natural (Natural)

data Dependency effect = Dependency
  { dependencyKey :: DeclarationOccurrence
  , dependencyDeclaration :: DependentDeclaration Expression Expression
  , dependencyResolver :: Resolver effect
  }

data DependencyRoot
  = AmbientRoot
  | ContextualThisRoot
  deriving (Eq, Show)

data DependencyPath = DependencyPath
  { dependencyPathRoot :: DependencyRoot
  , dependencyPathSegments :: [String]
  }
  deriving (Eq, Show)

data ResolvedDependency effect
  = SourceDependency (Dependency effect)
  | EvaluatedDependency ScopedDependentDeclaration
  | DefinitionReference

data Resolver effect = Resolver
  { resolveDependency :: DependencyPath -> effect (Maybe (ResolvedDependency effect))
  , resolveOpenedDeclarationProvider :: Natural -> Maybe OpenedDeclarationProvider
  , resolveBranchBlockSlots :: DeclarationBranchReference Expression -> Int -> effect [Bool]
  }
