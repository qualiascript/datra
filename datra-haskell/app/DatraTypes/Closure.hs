module DatraTypes.Closure
  ( DependencyPath (..)
  , DependencyRoot (..)
  , Dependency (..)
  , Resolver (..)
  ) where

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration (ContextualRole)
import DatraTypes (InterpretedValue)
import DatraTypes.Scope (DeclarationOccurrence)
import Numeric.Natural (Natural)

data Dependency = Dependency
  { dependencyKey :: DeclarationOccurrence
  , dependencyDeclaration :: DependentDeclaration Expression Expression
  , dependencyResolver :: Resolver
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

data Resolver = Resolver
  { resolveDependency :: DependencyPath -> Maybe Dependency
  , resolveProviderInput
      :: DependencyPath -> Maybe (DeclarationOccurrence, SimpleIdentifierString, InterpretedValue)
  , resolveContextualDepth :: ContextualRole -> Natural -> Maybe Dependency
  , resolveDefinitionReference :: DependencyPath -> Bool
  }
