-- | Narrow test fixtures for inspecting activation identities and removing
-- admission evidence without changing the declarations or their occurrences.
module Evaluation.Scope.Fixtures (activationIdentity, firstOccurrence, withoutAdmission) where

import DatraLanguage.SlotIndex (zeroSlot)
import DatraTypes (ScopeActivation)
import DatraTypes.EvaluationIdentity (EvaluationIdentity)
import DatraTypes.Scope (declarationGroupMembers)
import Evaluation.Scope.Internal
  ( DeclarationGroup (UncheckedDeclarations)
  , DeclarationOccurrence (DeclarationOccurrence)
  , DynamicScopeLabel (DynamicScopeLabel)
  )
import Evaluation.Scope.Protection (currentScopeLabel)

activationIdentity :: ScopeActivation -> EvaluationIdentity
activationIdentity activation = case currentScopeLabel activation of
  DynamicScopeLabel identity -> identity

firstOccurrence :: ScopeActivation -> DeclarationOccurrence
firstOccurrence activation = DeclarationOccurrence (currentScopeLabel activation) zeroSlot

withoutAdmission :: DeclarationGroup -> DeclarationGroup
withoutAdmission = UncheckedDeclarations . declarationGroupMembers
