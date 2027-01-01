-- | Narrow test fixtures for inspecting activation identities and removing
-- admission evidence without changing the declarations or their occurrences.
module Evaluation.Scope.Fixtures
  ( activationIdentity
  , firstOccurrence
  , withoutAdmission
  , withoutDeclarationEvidence
  ) where

import DatraLanguage.SlotIndex (zeroSlot)
import DatraTypes (ScopeActivation, currentScopeLabel)
import DatraTypes.EvaluationIdentity (EvaluationIdentity)
import DatraTypes.Scope (declarationGroupMembers)
import Evaluation.Scope.Internal
  ( DeclarationGroup
  , DeclarationOccurrence (DeclarationOccurrence)
  , DynamicScopeLabel (DynamicScopeLabel)
  , GroupAdmissionStatus (GroupUnchecked)
  , ScopedDependentDeclaration (scopedDeclarationEvidence)
  , makeDeclarationGroup
  )

activationIdentity :: ScopeActivation -> EvaluationIdentity
activationIdentity activation = case currentScopeLabel activation of
  DynamicScopeLabel identity -> identity

firstOccurrence :: ScopeActivation -> DeclarationOccurrence
firstOccurrence activation = DeclarationOccurrence (currentScopeLabel activation) zeroSlot

withoutDeclarationEvidence :: ScopedDependentDeclaration -> ScopedDependentDeclaration
withoutDeclarationEvidence decl = decl { scopedDeclarationEvidence = Nothing }

withoutAdmission :: DeclarationGroup -> DeclarationGroup
withoutAdmission =
  makeDeclarationGroup GroupUnchecked . map withoutDeclarationEvidence . declarationGroupMembers
