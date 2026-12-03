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
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReport (..) )
import DatraTypes (InterpretingError)
import Rendering (renderInterpretedValueResult)
import DatraLanguage.DependentDeclaration
  ( dependentDeclarationBranchOrdinal )
import Evaluation.Scope
  ( scopedDependentDeclarationBranchValue )
import SyntaxRewriting.Types
  ( CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , CandidateTypingContext (..)
  )
import Data.Map.Strict qualified as Map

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
  -> Either InterpretingError [DatraError CandidateRejectionReport]
reportCandidateRejections = traverse report . flattenCandidateRejections
  where
    report rejection = traverse summarize
      (candidateRejectionDiagnostic rejection)
    summarize details = do
      expected <- traverse renderInterpretedValueResult
        (candidateRejectionExpected details)
      actual <- traverse renderInterpretedValueResult
        (candidateRejectionActual details)
      inputs <- traverse
        (\(index, value) ->
          (,) index <$> renderInterpretedValueResult value)
        (Map.toAscList
          (candidateTypingInputs (candidateRejectionContext details)))
      pure CandidateRejectionReport
        { rejectedCandidateBranch = dependentDeclarationBranchOrdinal
          (scopedDependentDeclarationBranchValue
            (candidateRejectionDeclarationBranch details))
        , rejectedCandidateCapture = candidateRejectionCaptureIndex details
        , rejectedCandidateSource = renderSourceExpression
          (candidateRejectionSource details)
        , rejectedCandidateExpected = expected
        , rejectedCandidateActual = actual
        , rejectedCandidateInputs = inputs
        , rejectedCandidateReason = candidateRejectionReason details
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
