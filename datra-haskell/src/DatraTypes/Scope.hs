-- | Opaque public scope facade. Raw 'Scope', 'DeclarationGroup', and
-- 'DependentDeclarationLayer' constructors stay in 'DatraTypes.Scope.Internal'
-- so non-scope modules cannot accidentally mutate scope fields, forge admitted
-- groups, or construct ad hoc import layers.
module DatraTypes.Scope
  ( Scope
  , scopeActivation
  , ContextualTarget (..)
  , ContextualChain
  , DependentDeclarationImplementation (..)
  , DependentDeclarationBinding (..)
  , DeclarationOccurrence (..)
  , ScopedDependentDeclaration (..)
  , OpenedDeclarationProvider (..)
  , DeclarationGroup
  , declarationGroupMembers
  , declarationGroupEntries
  ) where

import Evaluation.Value
  ( Scope
  , scopeActivation
  , ContextualTarget (..)
  , ContextualChain
  , DependentDeclarationImplementation (..)
  , DependentDeclarationBinding (..)
  , DeclarationOccurrence (..)
  , ScopedDependentDeclaration (..)
  , OpenedDeclarationProvider (..)
  , DeclarationGroup
  , declarationGroupMembers
  , declarationGroupEntries
  )
