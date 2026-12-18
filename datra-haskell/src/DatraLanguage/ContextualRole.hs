-- | Semantic roles for Datra's dynamically introduced contextual
-- declarations. This module owns their source spelling; the AST itself keeps
-- representing them as ordinary declarations, identifiers, and applications.
module DatraLanguage.ContextualRole
  ( ContextualRole (..)
  , ContextualDepthTag
  , ContextualDepth
  , contextualSurfaceName
  , contextualPrivateName
  , contextualRoleNames
  ) where

import DatraLanguage.Identifier (privateIdentifierPrefixCharacter)
import DatraLanguage.SlotIndex (SlotIndex)

data ContextualRole
  = ContextualThis
  | ContextualIt
  deriving (Bounded, Enum, Eq, Ord, Show)

data ContextualDepthTag

type ContextualDepth = SlotIndex ContextualDepthTag

contextualSurfaceName :: ContextualRole -> String
contextualSurfaceName ContextualThis = "this"
contextualSurfaceName ContextualIt = "it"

contextualPrivateName :: ContextualRole -> String
contextualPrivateName role =
  privateIdentifierPrefixCharacter : contextualSurfaceName role

contextualRoleNames :: ContextualRole -> [String]
contextualRoleNames role =
  [contextualSurfaceName role, contextualPrivateName role]
