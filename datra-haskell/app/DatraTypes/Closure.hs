module DatraTypes.Closure
  ( DependencyKey (..)
  , DependencyPath (..)
  , DependencyRoot (..)
  , Dependency (..)
  , Resolver (..)
  ) where

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration (ContextualRole)
import Numeric.Natural (Natural)

-- | Runtime dependency identity and resolver types.  Dependency discovery and
-- AST rewriting are evaluation operations and live in 'Evaluation.Closure'.
data DependencyKey
  = BindingDependency String Expression
  deriving (Eq, Show)

data Dependency = Dependency
  { dependencyKey :: DependencyKey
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
  , resolveScopeIndex :: Expression -> Maybe String
  , resolveContextualDepth :: ContextualRole -> Natural -> Maybe Dependency
  , resolveDefinitionReference :: DependencyPath -> Bool
  }
