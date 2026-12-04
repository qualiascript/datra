module SyntaxRewriting.Capture
  ( prepareCapture
  , bindDeclarationCaptureParameters
  ) where

import DatraLanguage.AST
  ( DependentDeclaration (..), Expression
  , literalIdentifierExpression )
import DatraTypes
  ( InterpretedValue
  , SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  )
import StringInterpolation
  ( DeclarativeCapture (..), declarationCaptureNames
  )
import DatraTypes.Scope (DependentDeclarationBinding (..), DependentDeclarationImplementation (..), Scope)
import Evaluation.Scope (extendDependentDeclarations, isDeclarationCaptureParameter)
import SyntaxRewriting.Types (CapturePreparation (..))

-- | Validate and normalize capture categories whose contracts are purely
-- structural. Semantic value captures are typed by the rewrite stack and
-- deliberately have no fallback here.
prepareCapture
  :: Scope
  -> DeclarativeCapture
  -> Maybe InterpretedValue
  -> Expression
  -> CapturePreparation
prepareCapture scope kind expected captured
  | isDeclarationCaptureParameter scope captured = CapturePrepared captured
  | otherwise = case kind of
      AnyExpressionCapture -> CapturePrepared captured
      TargetCapture {} -> case expected of
        Nothing -> CaptureRejected
        Just target -> case prepareSyntaxCapture target captured of
          SyntaxCaptureAccepted prepared -> CapturePrepared prepared
          SyntaxCaptureRejected -> CaptureRejected
          NotSyntaxCapture -> CaptureRequiresSemantic

-- | Establish the implementation's lexical capture names without publishing
-- dummy values or introducing another declaration layer for the containing block.
bindDeclarationCaptureParameters
  :: DependentDeclaration Expression Expression -> Scope -> Scope
bindDeclarationCaptureParameters declaration = extendDependentDeclarations
  [ DependentDeclarationBinding (literalIdentifierExpression name) [] DeclarationCaptureParameter
  | name <- declarationCaptureNames (dependentDeclarationHead declaration)
  ]
