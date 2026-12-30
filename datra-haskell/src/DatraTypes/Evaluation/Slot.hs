-- | Slot-binding authority shared by dependent declarations, parameter schemas,
-- and runtime value definitions without depending on 'InterpretedValue'.
module Evaluation.Slot
  ( NamePrivacy (..)
  , BinderName
  , makeBinderName
  , binderNameLanguage
  , binderNamePrivacy
  , SlotNameRequirement (..)
  , NamedSlotBinding (..)
  , namedSlotBinder
  , namedSlotRequirement
  , namedSlotIsOptional
  , namedSlotIsPrivate
  , foldNamedSlotBinding
  , SlotBinding (..)
  , slotBindingNamed
  , slotBindingName
  , slotBindingIsOptional
  , slotBindingIsPrivate
  , ParameterSlotTag
  , ParameterSlotIndex
  ) where

import DatraLanguage.ConcreteSyntax (privateIdentifierPrefixByte)
import DatraLanguage.SlotIndex (SlotIndex)
import DatraTypes.Strings.Internal.Lang
  ( NonEmptyStringLang
  , nonEmptyLangStartsWithByte
  )
import Evaluation.Value.Semantics (SlotNameRequirement (..))

-- | Structural privacy attribute precomputed once when a binder or parameter
-- name family is evaluated. Generic binding and slot-routing logic inspects
-- this attribute instead of strings or underscores.
data NamePrivacy
  = PublicName
  | PrivateName
  deriving (Eq, Show)

-- | Opaque evaluated binder namespace. Deliberately has no 'Eq' instance so
-- generic binding, slot routing, and callers cannot compare binder names with
-- raw equality and must use explicit semantic operations (overlap, subset,
-- reference membership, or slot-index identity).
data BinderName = BinderName
  { binderNameLanguage :: !NonEmptyStringLang
  , binderNamePrivacy :: !NamePrivacy
  }
  deriving (Show)

-- | Construct an opaque 'BinderName', precomputing its structural privacy once
-- via universal underscore-prefix inclusion.
makeBinderName :: NonEmptyStringLang -> BinderName
makeBinderName lang =
  BinderName
    { binderNameLanguage = lang
    , binderNamePrivacy =
        if nonEmptyLangStartsWithByte privateIdentifierPrefixByte lang
          then PrivateName
          else PublicName
    }

-- | Opaque validated named slot binding. Enforces that private names can
-- never be optional at construction time ('makeNamedSlotBinding').
data NamedSlotBinding
  = PrivateNamedSlot !BinderName
  | PublicNamedSlot !BinderName !SlotNameRequirement
  deriving (Show)

namedSlotBinder :: NamedSlotBinding -> BinderName
namedSlotBinder (PrivateNamedSlot binder) = binder
namedSlotBinder (PublicNamedSlot binder _) = binder

namedSlotRequirement :: NamedSlotBinding -> SlotNameRequirement
namedSlotRequirement (PrivateNamedSlot _) = RequiredSlotName
namedSlotRequirement (PublicNamedSlot _ req) = req

namedSlotIsOptional :: NamedSlotBinding -> Bool
namedSlotIsOptional (PublicNamedSlot _ OptionalSlotName) = True
namedSlotIsOptional _ = False

namedSlotIsPrivate :: NamedSlotBinding -> Bool
namedSlotIsPrivate (PrivateNamedSlot _) = True
namedSlotIsPrivate _ = False

foldNamedSlotBinding
  :: (BinderName -> a)
  -> (BinderName -> SlotNameRequirement -> a)
  -> NamedSlotBinding
  -> a
foldNamedSlotBinding onPrivate onPublic binding = case binding of
  PrivateNamedSlot binder -> onPrivate binder
  PublicNamedSlot binder req -> onPublic binder req

-- | Single semantic authority for how a parameter or declaration capture slot
-- binds its name. Illegal combinations (optional unnamed or optional private
-- slots) are unrepresentable by construction.
data SlotBinding
  = UnnamedSlot
  | NamedSlot !NamedSlotBinding
  deriving (Show)

slotBindingNamed :: SlotBinding -> Maybe NamedSlotBinding
slotBindingNamed UnnamedSlot = Nothing
slotBindingNamed (NamedSlot named) = Just named

slotBindingName :: SlotBinding -> Maybe BinderName
slotBindingName = fmap namedSlotBinder . slotBindingNamed

slotBindingIsOptional :: SlotBinding -> Bool
slotBindingIsOptional = maybe False namedSlotIsOptional . slotBindingNamed

slotBindingIsPrivate :: SlotBinding -> Bool
slotBindingIsPrivate = maybe False namedSlotIsPrivate . slotBindingNamed

data ParameterSlotTag

type ParameterSlotIndex = SlotIndex ParameterSlotTag
