-- | Opaque public scope facade. Raw 'Scope', 'DeclarationGroup',
-- 'DependentDeclarationLayer', 'DependentDeclarationBinding', and
-- 'ScopedDependentDeclaration' constructors stay in 'Evaluation.Scope.Internal'
-- so non-scope modules cannot accidentally mutate scope fields, forge admitted
-- groups, or construct ad hoc bindings/layers.
module DatraTypes.Scope
  ( Scope
  , scopeActivation
  , ContextualTarget (..)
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
  , scopedDeclarationEvidence
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , OpenedDeclarationProvider (..)
  , GroupAdmissionStatus (..)
  , DeclarationGroup
  , declarationGroupIsAdmitted
  , declarationGroupMembers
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
import Evaluation.Value
  ( ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchValue
  , Scope
  , scopeActivation
  , DeclarationEvidencePolicy
  , noDeclarationEvidence
  , makeDeclarationEvidencePolicy
  , ContextualTarget (..)
  , ContextualChain
  , DependentDeclarationBinding
  , DeclarationOccurrence
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  , scopedDeclarationEvidence
  , OpenedDeclarationProvider (..)
  , GroupAdmissionStatus (..)
  , DeclarationGroup
  , declarationGroupIsAdmitted
  , declarationGroupMembers
  )
