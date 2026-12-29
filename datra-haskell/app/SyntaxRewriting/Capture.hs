module SyntaxRewriting.Capture
  ( prepareCapture
  , bindDeclarationCaptureParameters
  , isDeclarationCaptureParameter
  , forwardsCapturePublications
  ) where

import Data.Maybe (isJust)
import DatraLanguage.AST
  ( DependentDeclaration (..)
  , Expression (..)
  , SimpleIdentifierString (..)
  , nonEmptyStringExpression
  )
import DatraLanguage.AST.Surface (isTerminatedSequence)
import DatraTypes
  ( Decision (DecisionProved)
  , InterpretedValue
  , SyntaxCaptureDecision (..)
  , decideValueSubfederation
  , identifierExpressionLang
  , isDeclarationExpressionTarget
  , isEmptyMap
  , makeIdentifierExpression
  , prepareSyntaxCapture
  )
import DatraTypes.Strings qualified as Strings
import StringInterpolation
  ( DeclarativeCapture (..), declarationCaptureHeads
  )
import StringInterpolation.Matching (CaptureExtent (..))
import DatraTypes.Scope
  ( DependentDeclarationBinding (..), DependentDeclarationImplementation (..), Scope )
import Evaluation.Scope
  ( extendDependentDeclarations, scopedDependentDeclarationImplementation )
import Evaluation.Scope.Lookup (scopeNearestVisibleDeclaration)
import SyntaxRewriting.Types (CapturePreparation (..))

-- | Validate and normalize capture categories whose contracts are purely
-- structural. Semantic value captures are typed by the rewrite stack and
-- deliberately have no fallback here.
prepareCapture
  :: Scope
  -> CaptureExtent
  -> DeclarativeCapture
  -> Maybe InterpretedValue
  -> Expression
  -> CapturePreparation
prepareCapture scope extent kind expected captured
  | isDeclarationCaptureParameter scope captured = case extent of
      WholeCaptureExtent -> CaptureRejected
      _ -> CaptureSyntaxPrepared captured
  | otherwise = case kind of
      AnyExpressionCapture
        | isTerminatedSequence captured -> CaptureNotApplicable
        | otherwise -> CaptureSyntaxPrepared captured
      TargetCapture {} -> case expected of
        Nothing -> CaptureRejected
        Just target
          | isTerminatedSequence captured -> case prepareSyntaxCapture target captured of
              SyntaxCaptureAccepted prepared -> CaptureSyntaxPrepared prepared
              SyntaxCaptureNotApplicable -> CaptureNotApplicable
              SyntaxCaptureRejected -> CaptureRejected
              NotSyntaxCapture -> CaptureNotApplicable
          | WholeCaptureExtent <- extent
          , Strings.valueProducesStrings target
          , not (isEmptyMap target) -> case captured of
              IdentifierReference (SimpleIdentifierString name)
                | Just nonEmptyName <- Strings.nonEmptyFromText name
                , let literal = Strings.nonEmptyStringValue nonEmptyName
                , DecisionProved () <- decideValueSubfederation literal target ->
                    CaptureValuePrepared (nonEmptyStringExpression nonEmptyName) literal
              _ -> CaptureRejected
          | isJust (identifierExpressionLang target) -> case captured of
              IdentifierExpression {} -> CaptureRejected
              IdentifierReference (SimpleIdentifierString name)
                | Just nonEmptyName <- Strings.nonEmptyFromText name ->
                    let identifierValue = makeIdentifierExpression nonEmptyName
                    in case decideValueSubfederation identifierValue target of
                      DecisionProved () ->
                        CaptureValuePrepared
                          (IdentifierExpression (nonEmptyStringExpression nonEmptyName))
                          identifierValue
                      _ -> CaptureRequiresSemantic
                | otherwise -> CaptureRejected
              _ -> CaptureRequiresSemantic
          | otherwise -> case prepareSyntaxCapture target captured of
              SyntaxCaptureAccepted prepared -> CaptureSyntaxPrepared prepared
              SyntaxCaptureNotApplicable -> CaptureNotApplicable
              SyntaxCaptureRejected -> CaptureRejected
              NotSyntaxCapture -> CaptureRequiresSemantic

-- | Establish the implementation's lexical capture names without publishing
-- dummy values or introducing another declaration layer for the containing block.
bindDeclarationCaptureParameters
  :: DependentDeclaration Expression Expression -> Scope -> Scope
bindDeclarationCaptureParameters declaration = extendDependentDeclarations
  [ DependentDeclarationBinding headExpr [] DeclarationCaptureParameter
  | headExpr <- declarationCaptureHeads (dependentDeclarationHead declaration)
  ]

-- | Detect a capture placeholder in the rewrite environment. A nearer
-- visible candidate shadows it for this structural observation.
isDeclarationCaptureParameter :: Scope -> Expression -> Bool
isDeclarationCaptureParameter scope expression = case expression of
  IdentifierReference (SimpleIdentifierString name) ->
    case scopeNearestVisibleDeclaration name scope of
      Just candidate
        | DeclarationCaptureParameter <- scopedDependentDeclarationImplementation candidate -> True
      _ -> False
  _ -> False

forwardsCapturePublications :: Maybe InterpretedValue -> Bool
forwardsCapturePublications = maybe True (not . isDeclarationExpressionTarget)
