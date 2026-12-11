module SyntaxRewriting.Diagnostics
  ( candidateRejectionAt
  , reportCandidateRejections
  , syntaxRejectionFailure
  , rejectQualifiedSource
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
  , canonicalValueText
  )
import DatraLanguage.DependentDeclaration
  ( dependentDeclarationBranchOrdinal )
import Evaluation.Scope
  ( scopedDependentDeclarationBranchValue )
import StringInterpolation (CaptureSlot (captureSlotOrdinal))
import SyntaxRewriting.Types
  ( CandidateRejection (..)
  , CandidateRejectionDetails (..)
  )

syntaxRejectionFailure :: [CandidateRejection] -> SyntaxRewriteFailure
syntaxRejectionFailure =
  RejectedSyntaxCandidates . reportCandidateRejections

rejectQualifiedSource :: Expression -> [CandidateRejection] -> SyntaxRewriteFailure
rejectQualifiedSource provider [] =
  ScopedSourceOpenFailed provider (FunctionEvaluationFailed NoApplicableFunctionAlternative)
rejectQualifiedSource _ rejections = syntaxRejectionFailure rejections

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
      , rejectedCandidateCapture = fromIntegral (captureSlotOrdinal (candidateRejectionCapture details))
      , rejectedCandidateSource = candidateRejectionSource details
      , rejectedCandidateExpected = canonicalValueText <$> candidateRejectionExpected details
      , rejectedCandidateActual = canonicalValueText <$> candidateRejectionActual details
      , rejectedCandidateInputs =
          [ (fromIntegral (captureSlotOrdinal slot), canonicalValueText value)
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
