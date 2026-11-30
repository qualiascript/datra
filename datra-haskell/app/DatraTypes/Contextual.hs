module DatraTypes.Contextual
  ( ContextualLevel (..)
  , ScopeContextualLevels
  , emptyScopeContextualLevels
  , contextualLevelsFor
  , prependContextualLevel
  , RecursivePrefix (..)
  , RecursiveCollection (..)
  ) where

import DatraLanguage.AST (Expression)
import DatraLanguage.ContextualDeclaration (ContextualRole (..))
import DatraTypes

data ContextualLevel = ContextualLevel
  { contextualLevelIncludesDependencies :: Bool
  , contextualLevelValue
      :: ReductionContext -> Either InterpretingError InterpretedValue
  }

data ScopeContextualLevels = ScopeContextualLevels
  [ContextualLevel]
  [ContextualLevel]

emptyScopeContextualLevels :: ScopeContextualLevels
emptyScopeContextualLevels = ScopeContextualLevels [] []

contextualLevelsFor
  :: ContextualRole
  -> ScopeContextualLevels
  -> [ContextualLevel]
contextualLevelsFor role (ScopeContextualLevels thisLevels itLevels) =
  case role of
    ContextualThis -> thisLevels
    ContextualIt -> itLevels

prependContextualLevel
  :: ContextualRole
  -> ContextualLevel
  -> ScopeContextualLevels
  -> ScopeContextualLevels
prependContextualLevel role level (ScopeContextualLevels thisLevels itLevels) =
  case role of
    ContextualThis -> ScopeContextualLevels (level : thisLevels) itLevels
    ContextualIt -> ScopeContextualLevels thisLevels (level : itLevels)

data RecursivePrefix
  = RecursiveConcatenation Expression
  | RecursiveAtlasSequence [Expression]
  | RecursiveMapSequence [Expression]

data RecursiveCollection
  = RecursiveList Expression
  | RecursiveStream Expression
