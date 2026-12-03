module SyntaxRewriting.Capture
  ( prepareCapture
  ) where

import DatraLanguage.AST (Expression)
import DatraTypes
  ( InterpretedValue
  , SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  )
import StringInterpolation
  ( DeclarativeCapture (..)
  )
import SyntaxRewriting.Types (CapturePreparation (..))

-- | Validate and normalize capture categories whose contracts are purely
-- structural. Semantic value captures are typed by the rewrite stack and
-- deliberately have no fallback here.
prepareCapture
  :: DeclarativeCapture
  -> Maybe InterpretedValue
  -> Expression
  -> CapturePreparation
prepareCapture kind expected captured = case kind of
  AnyExpressionCapture -> CapturePrepared captured
  TargetCapture {} -> case expected of
    Nothing -> CaptureRejected
    Just target -> case prepareSyntaxCapture target captured of
      SyntaxCaptureAccepted prepared -> CapturePrepared prepared
      SyntaxCaptureRejected -> CaptureRejected
      NotSyntaxCapture -> CaptureRequiresSemantic
