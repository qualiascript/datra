module DatraTypes.Closure
  ( DependencyKey
  , scopedDependencyIdentity
  , DependencyPath (..)
  , DependencyRoot (..)
  , Dependency (..)
  , Resolver (..)
  ) where

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration (ContextualRole)
import DatraTypes (DynamicScopeLabel, ScopeActivation (..))
import Data.IORef (IORef)
import Numeric.Natural (Natural)

-- | Collector-private identity for one declaration in one active lexical
-- chain. The activation supply distinguishes independent evaluations, while
-- its label distinguishes lexical scopes within that evaluation. The retained
-- name and definition distinguish declaration slots in the same scope without
-- turning either one into identity on its own.
data DependencyKey
  = ScopedDependencyIdentity
      (IORef Natural)
      DynamicScopeLabel
      String
      Expression
  deriving (Eq)

scopedDependencyIdentity
  :: ScopeActivation
  -> String
  -> Expression
  -> DependencyKey
scopedDependencyIdentity activation = ScopedDependencyIdentity
  (scopeActivationLabelSupply activation)
  (scopeActivationLabel activation)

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
