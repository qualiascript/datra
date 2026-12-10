-- | AST capture supplied by explicitly declared syntax-category types.
module Evaluation.SyntaxCapture
  ( SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  , isDeclarationExpressionTarget
  , isBlockCaptureTarget
  ) where

import Control.Applicative ((<|>))
import DatraLanguage.AST
  ( Expression
      ( AsciiStringLiteral
      , AtlasMap
      , DependentArgument
      , IdentifierReference
      , MapConcatenation
      , MapSequence
      , NothingLiteral
      , OptionalType
      , StringTemplate
      , SyntaxBoundary
      )
  )
import DatraLanguage.Application (applicationPhrase)
import DatraLanguage.DependentDeclaration (dependentDeclarationCandidate)
import DatraOrdinal (finiteOrdinal)
import Evaluation.IdentifierErasure (stripOuterIdentifierType)
import Evaluation.Optional (optionalUnderlying)
import Evaluation.Value
  ( SyntaxCategory (..)
  , PrimitiveType (SyntaxPrimitive)
  , EvaluatedEither (..)
  , InterpretedValue
  , ValueForm (DeclarationExpressionTypeForm, PrimitiveTypeForm, EitherForm)
  , interpretedForm
  , interpretedMap
  , interpretedMapFinalOrderType
  , interpretedMapValueAt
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
      NothingLiteral -> case prepareSyntaxCapture present (AtlasMap []) of
        NotSyntaxCapture -> NotSyntaxCapture
        _ -> SyntaxCaptureAccepted (AtlasMap [])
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
  IdentifierExpressionAST -> case captured of
    IdentifierReference {} -> Just captured
    _ -> Nothing
  where
    dependentArgument value = case value of
      IdentifierReference {} -> Just value
      AsciiStringLiteral {} -> Just value
      StringTemplate {} -> Just value
      DependentArgument {} -> Just value
      OptionalType inner -> OptionalType <$> dependentArgument inner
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
syntaxListElement target = direct target <|> do
  unwrapped <- either (const Nothing) Just (stripOuterIdentifierType target)
  syntaxListElement unwrapped
  where
    direct value = case interpretedForm value of
      EitherForm alternatives
        | emptyBranch left -> listBranch right
        | emptyBranch right -> listBranch left
        | otherwise -> Nothing
        where
          left = evaluatedEitherLeft alternatives
          right = evaluatedEitherRight alternatives
      _ -> Nothing
    listBranch branch
      = interpretedMapValueAt branchMap (finiteOrdinal 0) >>= syntaxElement
      where
        branchMap = interpretedMap branch
    emptyBranch branch =
      interpretedMapFinalOrderType (interpretedMap branch) == finiteOrdinal 0
    syntaxElement value = case interpretedForm value of
      PrimitiveTypeForm (SyntaxPrimitive _) -> Just value
      _ -> syntaxListElement value <|> do
        unwrapped <- either
          (const Nothing) Just (stripOuterIdentifierType value)
        syntaxElement unwrapped

syntaxCategoryTarget :: InterpretedValue -> InterpretedValue
syntaxCategoryTarget target = case stripOuterIdentifierType target of
  Right unwrapped -> syntaxCategoryTarget unwrapped
  Left _ -> target
