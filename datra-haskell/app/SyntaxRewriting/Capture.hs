module SyntaxRewriting.Capture
  ( prepareCapture
  , bindDeclarationCaptureParameters
  , isDeclarationCaptureParameter
  , forwardsCapturePublications
  ) where

import DatraLanguage.AST
  ( DependentDeclaration (..), Expression (..), SimpleIdentifierString (..)
  , literalIdentifierExpression )
import DatraTypes
  ( Decision (DecisionProved)
  , InterpretedValue
  , SyntaxCaptureDecision (..)
  , decideValueSubfederation
  , isDeclarationExpressionTarget
  , makeIdentifierExpression
  , prepareSyntaxCapture
  , valueProducesIdentifiers
  )
import DatraTypes.Strings qualified as Strings
import StringInterpolation
  ( DeclarativeCapture (..), declarationCaptureNames
  )
import StringInterpolation.Matching (CaptureExtent (..))
import DatraTypes.Scope
  ( DependentDeclarationBinding (..), DependentDeclarationImplementation (..)
  , Scope (scopeDependentDeclarationLayers) )
import Evaluation.Scope
  ( dependentDeclarationCandidates, extendDependentDeclarations, scopedDependentDeclarationImplementation )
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
      AnyExpressionCapture -> CaptureSyntaxPrepared captured
      TargetCapture {} -> case expected of
        Nothing -> CaptureRejected
        Just target
          | WholeCaptureExtent <- extent
          , Strings.valueProducesStrings target
          , not (isEmptyMap target) -> case captured of
              IdentifierReference (SimpleIdentifierString name) ->
                case Strings.stringValue name of
                  Right literal
                    | DecisionProved () <- decideValueSubfederation literal target ->
                        CaptureValuePrepared (AsciiStringLiteral name) literal
                  _ -> CaptureRejected
              _ -> CaptureRejected
          | valueProducesIdentifiers target -> case captured of
              IdentifierExpression {} -> CaptureRejected
              IdentifierReference (SimpleIdentifierString name) ->
                case Strings.validateNonEmptyDatraString name of
                  Right text ->
                    let identifierValue = makeIdentifierExpression text
                    in case decideValueSubfederation identifierValue target of
                      DecisionProved () ->
                        CaptureValuePrepared
                          (IdentifierExpression (AsciiStringLiteral name))
                          identifierValue
                      _ -> CaptureRequiresSemantic
                  Left _ -> CaptureRejected
              _ -> CaptureRequiresSemantic
          | otherwise -> case prepareSyntaxCapture target captured of
              SyntaxCaptureAccepted prepared -> CaptureSyntaxPrepared prepared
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

-- | Detect a capture placeholder in the rewrite environment. A nearer
-- candidate shadows it for this structural observation.
isDeclarationCaptureParameter :: Scope -> Expression -> Bool
isDeclarationCaptureParameter scope expression = case expression of
  SyntaxBoundary inner -> isDeclarationCaptureParameter scope inner
  IdentifierReference (SimpleIdentifierString name) ->
    case concatMap (dependentDeclarationCandidates name) (scopeDependentDeclarationLayers scope) of
      candidate : _
        | DeclarationCaptureParameter <- scopedDependentDeclarationImplementation candidate -> True
      _ -> False
  _ -> False

forwardsCapturePublications :: Maybe InterpretedValue -> Bool
forwardsCapturePublications = maybe True (not . isDeclarationExpressionTarget)
