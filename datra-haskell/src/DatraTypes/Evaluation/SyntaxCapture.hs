-- | Structural syntax capture classification for Datra AST categories.
module Evaluation.SyntaxCapture
  ( SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  , captureSyntaxExpression
  , isDeclarationExpressionTarget
  , isBlockCaptureTarget
  ) where

import Data.Maybe (isJust)
import DatraLanguage.AST
  ( Expression
      ( AtlasMap
      , DependentArgument
      , IdentifierExpression
      , IdentifierReference
      , MapConcatenation
      , MapSequence
      , NothingLiteral
      , OptionalType
      , SyntaxBoundary
      )
  )
import DatraLanguage.Application (applicationPhrase)
import DatraLanguage.DependentDeclaration (dependentDeclarationCandidate)
import Evaluation.Identifier (identifierUnderlyingValue)
import Evaluation.Optional (optionalUnderlying)
import Evaluation.Value
  ( DependentSumKind (ListDependentSum)
  , EvaluatedDependentSum (evaluatedDependentSumKind)
  , InterpretedValue
  , PrimitiveType (SyntaxPrimitive)
  , SyntaxCategory (..)
  , ValueForm (DeclarationExpressionTypeForm, PrimitiveTypeForm)
  , dependentSumView
  , interpretedForm
  )

data SyntaxCaptureDecision
  = NotSyntaxCapture
  | SyntaxCaptureRejected
  | SyntaxCaptureAccepted Expression
  deriving (Eq, Show)

prepareSyntaxCapture
  :: InterpretedValue
  -> Expression
  -> SyntaxCaptureDecision
prepareSyntaxCapture target captured =
  case optionalUnderlying normalized of
    Just present -> case captured of
      NothingLiteral
        | isSyntaxCaptureTarget present -> SyntaxCaptureAccepted (AtlasMap [])
        | otherwise -> NotSyntaxCapture
      _ -> case prepareSyntaxCapture present captured of
        SyntaxCaptureRejected | AtlasMap [] <- captured -> SyntaxCaptureAccepted captured
        result -> result
    Nothing -> case syntaxListElement normalized of
      Just element -> decision (captureSyntaxList element captured)
      Nothing -> case interpretedForm normalized of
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
    isNonDeclarationMap (SyntaxBoundary inner) = isNonDeclarationMap inner
    isNonDeclarationMap (AtlasMap [entry]) = isNonDeclarationMap entry
    isNonDeclarationMap (MapSequence [entry]) = isNonDeclarationMap entry
    isNonDeclarationMap (AtlasMap _) = True
    isNonDeclarationMap (MapSequence _) = True
    isNonDeclarationMap _ = False

isSyntaxCaptureTarget :: InterpretedValue -> Bool
isSyntaxCaptureTarget target =
  let normalized = syntaxCategoryTarget target
  in case optionalUnderlying normalized of
      Just present -> isSyntaxCaptureTarget present
      Nothing ->
        isJust (syntaxListElement normalized)
          || interpretedForm normalized == DeclarationExpressionTypeForm
          || isJust (syntaxCategory normalized)

captureSyntaxExpression
  :: InterpretedValue
  -> Expression
  -> Maybe Expression
captureSyntaxExpression target captured =
  case prepareSyntaxCapture target captured of
    SyntaxCaptureAccepted prepared -> Just prepared
    NotSyntaxCapture -> Nothing
    SyntaxCaptureRejected -> Nothing

syntaxCategory :: InterpretedValue -> Maybe SyntaxCategory
syntaxCategory target = case interpretedForm target of
  PrimitiveTypeForm (SyntaxPrimitive category) -> Just category
  _ -> Nothing

captureSyntaxCategory
  :: SyntaxCategory
  -> Expression
  -> Maybe Expression
captureSyntaxCategory category captured = case category of
  ExpressionAST -> Just captured
  BlockAST -> case captured of
    SyntaxBoundary inner -> SyntaxBoundary <$> captureSyntaxCategory BlockAST inner
    AtlasMap {} -> Just captured
    MapSequence {} -> Just captured
    _ -> Just (AtlasMap (applicationPhrase captured))
  DependentArgumentAST -> dependentArgument captured
  IdentifierExpressionAST -> identifierExpression captured
  where
    dependentArgument value = case value of
      SyntaxBoundary inner -> SyntaxBoundary <$> dependentArgument inner
      IdentifierReference {} -> Just value
      DependentArgument {} -> Just value
      OptionalType inner -> OptionalType <$> dependentArgument inner
      _ -> Nothing
    identifierExpression value = case value of
      SyntaxBoundary inner -> SyntaxBoundary <$> identifierExpression inner
      IdentifierReference {} -> Just value
      IdentifierExpression {} -> Just value
      _ -> Nothing

-- | Test whether a capture target (after stripping outer identifier and
-- optional wrappers) is @Datra.DeclarationExpression@.
isDeclarationExpressionTarget :: InterpretedValue -> Bool
isDeclarationExpressionTarget target =
  case interpretedForm (unwrapSyntaxCaptureTarget target) of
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
  SyntaxBoundary inner -> SyntaxBoundary <$> captureSyntaxList element inner
  AtlasMap members -> AtlasMap <$> traverse captureMember members
  MapSequence members -> MapSequence <$> traverse captureMember members
  MapConcatenation left right ->
    MapConcatenation
      <$> captureSyntaxList element left
      <*> captureSyntaxList element right
  _ -> captureMember captured
  where
    captureMember = captureSyntaxExpression element

syntaxListElement :: InterpretedValue -> Maybe InterpretedValue
syntaxListElement target = do
  dependentSum <- dependentSumView (syntaxCategoryTarget target)
  case evaluatedDependentSumKind dependentSum of
    ListDependentSum element
      | isSyntaxCaptureTarget element -> Just element
    _ -> Nothing

syntaxCategoryTarget :: InterpretedValue -> InterpretedValue
syntaxCategoryTarget target = case identifierUnderlyingValue target of
  Just unwrapped -> syntaxCategoryTarget unwrapped
  Nothing -> target
