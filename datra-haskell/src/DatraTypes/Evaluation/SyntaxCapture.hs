-- | Structural syntax capture classification for Datra AST categories.
module Evaluation.SyntaxCapture
  ( SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  , captureSyntaxExpression
  , isDeclarationExpressionTarget
  , isBlockCaptureTarget
  ) where

import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( DependentDeclaration (dependentDeclarationModifierApplications)
  , Expression
      ( AtlasMap
      , DeclarationExpression
      , IdentifierExpression
      , IdentifierReference
      , MapConcatenation
      , OptionalType
      )
  )
import DatraLanguage.AST.Surface
  ( isTerminatedSequence
  , openTerminatedSequence
  , unresolvedSequenceItems
  )
import DatraLanguage.DependentDeclaration (dependentDeclarationCandidate)
import Evaluation.Identifier (identifierUnderlyingValue)
import Evaluation.Optional (optionalUnderlying)
import Evaluation.Value
  ( InterpretedValue
  , PrimitiveType (SyntaxPrimitive)
  , SyntaxCategory (..)
  , ValueForm (DeclarationExpressionTypeForm, PrimitiveTypeForm)
  , dependentSumElementType
  , valueFederationForm
  )

data SyntaxCaptureDecision
  = NotSyntaxCapture
  | SyntaxCaptureNotApplicable
  | SyntaxCaptureRejected
  | SyntaxCaptureAccepted Expression
  deriving (Eq, Show)

prepareSyntaxCapture
  :: InterpretedValue
  -> Expression
  -> SyntaxCaptureDecision
prepareSyntaxCapture target captured
  | isTerminatedSequence captured
  , not (isBlockCaptureTarget target) = SyntaxCaptureNotApplicable
  | otherwise = case optionalUnderlying normalized of
      Just present -> case prepareSyntaxCapture present captured of
        SyntaxCaptureRejected | AtlasMap [] <- captured -> SyntaxCaptureAccepted captured
        result -> result
      Nothing -> case syntaxListElement normalized of
        Just element -> decision (captureSyntaxList element captured)
        Nothing -> case valueFederationForm normalized of
          DeclarationExpressionTypeForm
            | dependentDeclarationCandidate captured -> SyntaxCaptureAccepted captured
            | isNonDeclarationMap captured -> SyntaxCaptureRejected
            | otherwise -> NotSyntaxCapture
          _ -> case syntaxCategory normalized of
            Nothing -> NotSyntaxCapture
            Just category -> decision (captureSyntaxCategory category captured)
  where
    normalized = syntaxCategoryTarget target
    decision = maybe SyntaxCaptureRejected SyntaxCaptureAccepted
    isNonDeclarationMap (AtlasMap [entry]) = isNonDeclarationMap entry
    isNonDeclarationMap (AtlasMap _) = True
    isNonDeclarationMap _ = False

isSyntaxCaptureTarget :: InterpretedValue -> Bool
isSyntaxCaptureTarget target =
  let normalized = syntaxCategoryTarget target
  in case optionalUnderlying normalized of
      Just present -> isSyntaxCaptureTarget present
      Nothing -> case valueFederationForm normalized of
        DeclarationExpressionTypeForm -> True
        _ -> isJust (syntaxListElement normalized) || isJust (syntaxCategory normalized)

captureSyntaxExpression
  :: InterpretedValue
  -> Expression
  -> Maybe Expression
captureSyntaxExpression target captured =
  case prepareSyntaxCapture target captured of
    SyntaxCaptureAccepted prepared -> Just prepared
    NotSyntaxCapture -> Nothing
    SyntaxCaptureNotApplicable -> Nothing
    SyntaxCaptureRejected -> Nothing

syntaxCategory :: InterpretedValue -> Maybe SyntaxCategory
syntaxCategory target = case valueFederationForm target of
  PrimitiveTypeForm (SyntaxPrimitive category) -> Just category
  _ -> Nothing

captureSyntaxCategory
  :: SyntaxCategory
  -> Expression
  -> Maybe Expression
captureSyntaxCategory category captured = case category of
  ExpressionAST -> Just captured
  BlockAST -> case captured of
    AtlasMap {} -> Just captured
    _ -> Just $ case openTerminatedSequence captured of
      Just items -> AtlasMap (NonEmpty.toList items)
      Nothing -> case unresolvedSequenceItems captured of
        Just items -> AtlasMap (NonEmpty.toList items)
        Nothing -> AtlasMap [captured]
  DependentArgumentAST -> dependentArgument captured
  IdentifierExpressionAST -> identifierExpression captured
  where
    dependentArgument value = case value of
      IdentifierReference {} -> Just value
      DeclarationExpression declaration
        | null (dependentDeclarationModifierApplications declaration) -> Just value
      OptionalType inner -> OptionalType <$> dependentArgument inner
      _ -> Nothing
    identifierExpression value = case value of
      IdentifierReference {} -> Just value
      IdentifierExpression {} -> Just value
      _ -> Nothing

-- | Test whether a capture target (after stripping outer identifier and
-- optional wrappers) is @Datra.DeclarationExpression@.
isDeclarationExpressionTarget :: InterpretedValue -> Bool
isDeclarationExpressionTarget target =
  case valueFederationForm (unwrapSyntaxCaptureTarget target) of
    DeclarationExpressionTypeForm -> True
    _ -> False

-- | Test whether a capture target (after stripping outer identifier and
-- optional wrappers) is @Datra.Block@.
isBlockCaptureTarget :: InterpretedValue -> Bool
isBlockCaptureTarget target =
  syntaxCategory (unwrapSyntaxCaptureTarget target) == Just BlockAST

unwrapSyntaxCaptureTarget :: InterpretedValue -> InterpretedValue
unwrapSyntaxCaptureTarget target =
  case optionalUnderlying normalized of
    Just inner -> unwrapSyntaxCaptureTarget inner
    Nothing -> normalized
  where
    normalized = syntaxCategoryTarget target

captureSyntaxList
  :: InterpretedValue
  -> Expression
  -> Maybe Expression
captureSyntaxList element captured = case captured of
  AtlasMap members -> AtlasMap <$> traverse captureMember members
  MapConcatenation left right ->
    MapConcatenation
      <$> captureSyntaxList element left
      <*> captureSyntaxList element right
  _ -> captureMember captured
  where
    captureMember = captureSyntaxExpression element

syntaxListElement :: InterpretedValue -> Maybe InterpretedValue
syntaxListElement target = do
  element <- dependentSumElementType (syntaxCategoryTarget target)
  if isSyntaxCaptureTarget element then Just element else Nothing

syntaxCategoryTarget :: InterpretedValue -> InterpretedValue
syntaxCategoryTarget target = case identifierUnderlyingValue target of
  Just unwrapped -> syntaxCategoryTarget unwrapped
  Nothing -> target
