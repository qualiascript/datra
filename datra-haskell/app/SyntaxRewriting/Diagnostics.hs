module SyntaxRewriting.Diagnostics
  ( FallbackRejectionPolicy (..)
  , candidateRejectionAt
  , syntaxRejectionFailure
  , rejectQualifiedSource
  , filterFallbackRejectionsAndBlocked
  ) where

import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics
  ( DatraError (..)
  , SourceSpan
  , atSourceSpan
  , withoutSourceSpan
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReport (..)
  , SyntaxRewriteFailure (..)
  )
import DatraTypes
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import DatraTypes.Scope (Scope)
import DatraLanguage.DependentDeclaration
  ( dependentDeclarationBranchOrdinal )
import DatraLanguage.SlotIndex (slotOffset)
import Evaluation.Scope
  ( scopedDependentDeclarationBranchValue )
import Evaluation.Scope.Presentation (presentValueInScope)
import StringInterpolation (captureSlotOrdinal)
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , RewriteDeclarationEffect (DeclarationPublicationBlocked)
  , SemanticObservation
  , SemanticObservationOf (..)
  , missingDeclarationError
  )

syntaxRejectionFailure :: Scope -> [CandidateRejection] -> SyntaxRewriteFailure
syntaxRejectionFailure scope =
  RejectedSyntaxCandidates . reportCandidateRejections scope

rejectQualifiedSource :: Scope -> Expression -> [CandidateRejection] -> SyntaxRewriteFailure
rejectQualifiedSource _ provider [] =
  ScopedSourceOpenFailed provider (FunctionEvaluationFailed NoApplicableFunctionAlternative)
rejectQualifiedSource scope _ rejections = syntaxRejectionFailure scope rejections

candidateRejectionAt
  :: Maybe SourceSpan
  -> CandidateRejectionDetails
  -> [CandidateRejection]
  -> CandidateRejection
candidateRejectionAt sourceSpan details children = CandidateRejection
  { candidateRejectionDiagnostic = maybe
      (withoutSourceSpan details)
      (`atSourceSpan` details)
      sourceSpan
  , candidateRejectionChildren = children
  }

reportCandidateRejections
  :: Scope
  -> [CandidateRejection]
  -> [DatraError CandidateRejectionReport]
reportCandidateRejections scope = map report . flattenCandidateRejections
  where
    report = fmap summarize . candidateRejectionDiagnostic
    summarize details = CandidateRejectionReport
      { rejectedCandidateBranch = slotOffset
        (dependentDeclarationBranchOrdinal
          (scopedDependentDeclarationBranchValue
            (candidateRejectionDeclarationBranch details)))
      , rejectedCandidateCapture = captureSlotOrdinal (candidateRejectionCapture details)
      , rejectedCandidateSource = candidateRejectionSource details
      , rejectedCandidateExpected = presentValueInScope scope <$> candidateRejectionExpected details
      , rejectedCandidateActual = presentValueInScope scope <$> candidateRejectionActual details
      , rejectedCandidateInputs =
          [ (captureSlotOrdinal slot, presentValueInScope scope value)
          | (slot, value) <- candidateRejectionInputs details
          ]
      , rejectedCandidateReason = candidateRejectionReason details
      , rejectedCandidateCauses = candidateRejectionCauses details
      }

-- | Preserve semantic attempt order while exposing nested causal paths to a
-- diagnostic renderer.  Children immediately follow the parent candidate
-- whose required match exhausted.
flattenCandidateRejections
  :: [CandidateRejection]
  -> [CandidateRejection]
flattenCandidateRejections = concatMap flatten
  where
    flatten rejection = rejection :
      flattenCandidateRejections (candidateRejectionChildren rejection)

-- | Whether rejected syntax candidates fell back to an unresolved phrase/leaf
-- or to a core AST operator/container whose children were rewritten directly.
-- Core forms defer Stage-4 evaluation errors (e.g. 'RedundantConcatenation' or
-- specification failures inside an operand of @<~@) to evaluation instead of
-- attributing them to a greedy outer syntax candidate.
data FallbackRejectionPolicy
  = FallbackPhraseOrLeaf
  | FallbackCoreForm
  deriving (Eq, Show)

filterFallbackRejectionsAndBlocked
  :: FallbackRejectionPolicy
  -> SemanticObservation
  -> [CandidateRejection]
  -> ([CandidateRejection], [RewriteDeclarationEffect])
filterFallbackRejectionsAndBlocked policy fallbackObs rejections =
  (filteredRejs, blocked)
  where
    filteredRejs = case fallbackObs of
      SemanticPublicationBlocked missing ->
        causedBy (missingDeclarationError missing) rejections
      SemanticRefuted failure
        | FallbackPhraseOrLeaf <- policy ->
            causedBy failure rejections
      _ -> []
    blocked =
      [ DeclarationPublicationBlocked pub
      | rejection <- filteredRejs
      , Just pub <- [candidateRejectionBlockedPublication
          (datraErrorReason (candidateRejectionDiagnostic rejection))]
      , SemanticPublicationBlocked missing <- [fallbackObs]
      , blockedPublicationCause pub == missingDeclarationError missing
      ]
    causedBy failure = filter (matches failure)
    matches failure rejection =
      failure `elem` candidateRejectionCauses
        (datraErrorReason (candidateRejectionDiagnostic rejection))
        || any (matches failure) (candidateRejectionChildren rejection)
