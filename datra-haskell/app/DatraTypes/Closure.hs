module DatraTypes.Closure
  ( DependencyPath (..)
  , DependencyRoot (..)
  , Dependency (..)
  , ResolvedDependency (..)
  , Resolver (..)
  ) where

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration (ContextualRole)
import DatraTypes (InterpretedValue)
import DatraTypes.Scope (DeclarationOccurrence, OpenedDeclarationProvider)
import Numeric.Natural (Natural)

data Dependency effect = Dependency
  { dependencyKey :: DeclarationOccurrence
  , dependencyDeclaration :: DependentDeclaration Expression Expression
  , dependencyResolver :: Resolver effect
  }

data DependencyRoot
  = AmbientRoot
  | ContextualRoot ContextualRole
  deriving (Eq, Show)

data DependencyPath = DependencyPath
  { dependencyPathRoot :: DependencyRoot
  , dependencyPathSegments :: [String]
  }
  deriving (Eq, Show)

data ResolvedDependency effect
  = SourceDependency (Dependency effect)
  | EvaluatedDependency DeclarationOccurrence SimpleIdentifierString InterpretedValue Bool
  | DefinitionReference

data Resolver effect = Resolver
  { resolveDependency :: DependencyPath -> effect (Maybe (ResolvedDependency effect))
  , resolveContextualDepth :: ContextualRole -> Natural -> Maybe (Dependency effect)
  , resolveOpenedDeclarationProvider :: Natural -> Maybe OpenedDeclarationProvider
  }
