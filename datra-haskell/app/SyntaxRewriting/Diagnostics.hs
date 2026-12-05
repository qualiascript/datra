module SyntaxRewriting.Diagnostics
  ( candidateRejectionAt
  , CandidateRejectionReport (..)
  , reportCandidateRejections
  , flattenCandidateRejections
  ) where

import DatraLanguage.Diagnostics
  ( DatraError (..)
  , SourceSpan
  , atSourceSpan
  , withoutSourceSpan
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReport (..) )
import DatraTypes (canonicalValueText)
import DatraLanguage.DependentDeclaration
  ( dependentDeclarationBranchOrdinal )
import Evaluation.Scope
  ( scopedDependentDeclarationBranchValue )
import SyntaxRewriting.Types
  ( CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , candidateTypingInputValues
  )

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
  :: [CandidateRejection]
  -> [DatraError CandidateRejectionReport]
reportCandidateRejections = map report . flattenCandidateRejections
  where
    report = fmap summarize . candidateRejectionDiagnostic
    summarize details = CandidateRejectionReport
      { rejectedCandidateBranch = dependentDeclarationBranchOrdinal
        (scopedDependentDeclarationBranchValue
          (candidateRejectionDeclarationBranch details))
      , rejectedCandidateCapture = candidateRejectionCaptureIndex details
      , rejectedCandidateSource = candidateRejectionSource details
      , rejectedCandidateExpected = canonicalValueText <$> candidateRejectionExpected details
      , rejectedCandidateActual = canonicalValueText <$> candidateRejectionActual details
      , rejectedCandidateInputs =
          [ (index, canonicalValueText value)
          | (index, value) <- candidateTypingInputValues (candidateRejectionContext details)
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
