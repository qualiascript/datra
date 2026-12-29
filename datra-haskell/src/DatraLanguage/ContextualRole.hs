-- | Semantic roles for Datra's dynamically introduced contextual
-- declarations. This module owns their validated nonempty spellings; the AST
-- itself keeps representing them as ordinary declarations, identifiers, and
-- applications.
module DatraLanguage.ContextualRole
  ( ContextualRole (..)
  , ContextualDepthTag
  , ContextualDepth
  , contextualSurfaceNonEmpty
  , contextualPrivateNonEmpty
  , contextualSurfaceName
  , contextualPrivateName
  , contextualRoleNames
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.ConcreteSyntax (privateIdentifierPrefixByte)
import DatraLanguage.SlotIndex (SlotIndex)
import DatraTypes.Strings.Internal.Byte (asciiCharByte)
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromByte
  , fromNonEmptyBytes
  , nonEmptyStringToText
  )

data ContextualRole
  = ContextualThis
  | ContextualIt
  deriving (Bounded, Enum, Eq, Ord, Show)

data ContextualDepthTag

type ContextualDepth = SlotIndex ContextualDepthTag

asciiNonEmpty :: Char -> String -> NonEmptyDatraString
asciiNonEmpty first rest =
  fromNonEmptyBytes (fmap asciiCharByte (first :| rest))

contextualSurfaceNonEmpty :: ContextualRole -> NonEmptyDatraString
contextualSurfaceNonEmpty ContextualThis = asciiNonEmpty 't' "his"
contextualSurfaceNonEmpty ContextualIt = asciiNonEmpty 'i' "t"

contextualPrivateNonEmpty :: ContextualRole -> NonEmptyDatraString
contextualPrivateNonEmpty role =
  fromByte privateIdentifierPrefixByte <> contextualSurfaceNonEmpty role

contextualSurfaceName :: ContextualRole -> String
contextualSurfaceName = nonEmptyStringToText . contextualSurfaceNonEmpty

contextualPrivateName :: ContextualRole -> String
contextualPrivateName = nonEmptyStringToText . contextualPrivateNonEmpty

contextualRoleNames :: ContextualRole -> [String]
contextualRoleNames role =
  [contextualSurfaceName role, contextualPrivateName role]
