-- | Opaque public scope facade. Raw 'Scope', 'DeclarationGroup',
-- 'DependentDeclarationLayer', 'DependentDeclarationBinding', and
-- 'ScopedDependentDeclaration' constructors stay in 'DatraTypes.Scope.Internal'
-- so non-scope modules cannot accidentally mutate scope fields, forge admitted
-- groups, or construct ad hoc bindings/layers.
module DatraTypes.Scope
  ( Scope
  , scopeActivation
  , ContextualTarget (..)
  , ContextualEntry (contextualEntryOccurrence, contextualEntryProvider)
  , ContextualChain
  , DeclarationVisibility (..)
  , DeclarationRole (..)
  , ShadowingProtection (..)
  , protectionAnnotation
  , isShadowProtected
  , eraseProtectionAnnotation
  , BlockDeclarationModifiers (..)
  , defaultBlockModifiers
  , blockModifiersToList
  , BlockEntry
  , blockEntryIsBlockWide
  , valueBlockEntry
  , foldBlockEntry
  , DependentDeclarationBinding
  , DeclarationOccurrence
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchEvidence
  , OpenedDeclarationProvider (..)
  , DeclarationGroup
  , declarationGroupMembers
  , declarationGroupEntries
  ) where

import DatraLanguage.DependentDeclaration
  ( BlockDeclarationModifiers (..)
  , BlockEntry
  , DeclarationRole (..)
  , DeclarationVisibility (..)
  , ShadowingProtection (..)
  , blockEntryIsBlockWide
  , blockModifiersToList
  , defaultBlockModifiers
  , eraseProtectionAnnotation
  , foldBlockEntry
  , isShadowProtected
  , protectionAnnotation
  , valueBlockEntry
  )
import DatraTypes.Scope.Internal
  ( ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchValue
  )
import Evaluation.Value
  ( Scope
  , scopeActivation
  , ContextualTarget (..)
  , ContextualEntry (contextualEntryOccurrence, contextualEntryProvider)
  , ContextualChain
  , DependentDeclarationBinding
  , DeclarationOccurrence
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  , OpenedDeclarationProvider (..)
  , DeclarationGroup
  , declarationGroupMembers
  , declarationGroupEntries
  )
