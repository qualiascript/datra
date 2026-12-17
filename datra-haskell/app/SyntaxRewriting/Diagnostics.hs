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
  )
import DatraTypes.Scope (Scope)
import DatraLanguage.DependentDeclaration
  ( dependentDeclarationBranchOrdinal )
import Evaluation.Scope
  ( scopedDependentDeclarationBranchValue )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import StringInterpolation (captureSlotOrdinal)
import SyntaxRewriting.Types
  ( CandidateRejection (..)
  , CandidateRejectionDetails (..)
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
      { rejectedCandidateBranch = dependentDeclarationBranchOrdinal
        (scopedDependentDeclarationBranchValue
          (candidateRejectionDeclarationBranch details))
      , rejectedCandidateCapture = captureSlotOrdinal (candidateRejectionCapture details)
      , rejectedCandidateSource = candidateRejectionSource details
      , rejectedCandidateExpected = canonicalValueTextInScope scope <$> candidateRejectionExpected details
      , rejectedCandidateActual = canonicalValueTextInScope scope <$> candidateRejectionActual details
      , rejectedCandidateInputs =
          [ (captureSlotOrdinal slot, canonicalValueTextInScope scope value)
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
