-- | AST capture supplied by explicitly declared syntax-category types.
module Evaluation.SyntaxCapture
  ( SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  , captureSyntaxExpression
  , specializeStringExpression
  ) where

import Control.Applicative ((<|>))
import DatraLanguage.AST
  ( Expression
      ( AsciiStringLiteral
      , AtlasMap
      , FunctionBody
      , DependentArgument
      , IdentifierReference
      , MapConcatenation
      , MapSequence
      , OptionalType
      , StringTemplate
      , SyntaxBoundary
      )
  )
import DatraLanguage.Application (applicationPhrase)
import DatraLanguage.DependentDeclaration (dependentDeclarationCandidate)
import StringExpression (StringExpression (..))
import DatraOrdinal (finiteOrdinal)
import Evaluation.IdentifierErasure (stripOuterIdentifierType)
import Evaluation.Value
  ( SyntaxCategory (..)
  , PrimitiveType (SyntaxPrimitive)
  , EvaluatedEither (..)
  , InterpretedValue
  , ValueForm (PrimitiveTypeForm, EitherForm)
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
  case syntaxListElement normalized of
    Just element -> decision (captureSyntaxList element captured)
    Nothing -> case syntaxCategory normalized of
      Nothing -> NotSyntaxCapture
      Just category -> decision (captureSyntaxCategory category captured)
  where
    normalized = syntaxCategoryTarget target
    decision = maybe SyntaxCaptureRejected SyntaxCaptureAccepted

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
  FunctionBodyAST -> case captured of
    FunctionBody {} -> Just captured
    _ -> Nothing
  DeclarationAST
    | dependentDeclarationCandidate captured -> Just captured
    | otherwise -> Nothing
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

-- | Give a typed interpolation the parser capability owned by its evaluated
-- target type. Ordinary types remain value captures; AST category types carry
-- the few structural capabilities required by syntax rewriting.
specializeStringExpression
  :: InterpretedValue
  -> StringExpression value
  -> StringExpression value
specializeStringExpression target hole =
  case (interpretedForm normalized, hole) of
  (PrimitiveTypeForm (SyntaxPrimitive ExpressionAST), FederationString value) ->
    ExpressionString value
  (PrimitiveTypeForm (SyntaxPrimitive BlockAST), FederationString value) ->
    BlockString value
  (PrimitiveTypeForm (SyntaxPrimitive FunctionBodyAST), FederationString value) ->
    FunctionBodyString value
  (PrimitiveTypeForm (SyntaxPrimitive DeclarationAST), FederationString value) ->
    DeclarationString value
  ( PrimitiveTypeForm (SyntaxPrimitive DependentArgumentAST)
    , FederationString value
    ) -> DependentArgumentString value
  ( PrimitiveTypeForm (SyntaxPrimitive IdentifierExpressionAST)
    , FederationString value
    ) -> IdentifierExpressionString value
  (_, FederationString value)
    | Just _ <- syntaxListElement normalized -> ExpressionString value
  _ -> hole
  where
    normalized = syntaxCategoryTarget target
