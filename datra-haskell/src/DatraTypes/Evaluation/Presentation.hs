-- | Canonical text is a capability owned by an evaluated value. This module
-- is the only boundary which projects that capability to source text.
module Evaluation.Presentation
  ( canonicalValueText
  , canonicalPrimitiveText
  , selectValuePresentation
  , primitiveValuePresentation
  , negateValuePresentation
  , renderValuePresentation
  ) where

import BooleanType (DatraBoolean (DatraFalse, DatraTrue))
import Control.Applicative ((<|>))
import DatraLanguage.AST
  ( Expression
      ( BooleanLiteral
      , BooleanType
      , EllipsisNatural
      , IdentifierExpression
      , IdentifierReference
      , Minus
      , NothingLiteral
      , Skip
      )
  , SimpleIdentifierString (..)
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraOrdinal (naturalAtOrdinal)
import DatraTypes.Strings.Value (stringToSourceLiteral)
import Evaluation.Error
  ( InterpretingError (TemporaryCanonicalPresentationUnavailable) )
import Evaluation.Value

-- | Canonical presentation of unary negation applied to a presented value.
negateValuePresentation :: ValuePresentation -> ValuePresentation
negateValuePresentation presentation = case presentation of
  DeclarationPresentation name ->
    ASTPresentation (Minus (IdentifierReference name))
  ASTPresentation (Minus (IdentifierReference name)) ->
    DeclarationPresentation name
  ASTPresentation (Minus inner) -> ASTPresentation inner
  ASTPresentation expression -> ASTPresentation (Minus expression)

selectValuePresentation
  :: InterpretedValue
  -> Either InterpretingError ValuePresentation
selectValuePresentation value =
  case interpretedCanonicalValueWitness value of
    Just witness -> DeclarationPresentation <$> canonicalWitnessName witness
    Nothing ->
      case interpretedValuePresentation value <|> primitiveValuePresentation value of
        Just presentation -> Right presentation
        Nothing -> Left
          (TemporaryCanonicalPresentationUnavailable
            (interpretedValueKind value))

primitiveValuePresentation :: InterpretedValue -> Maybe ValuePresentation
primitiveValuePresentation value =
  case interpretedForm value of
    ExplicitForm explicitValue@(EvaluatedExplicit _ NaturalOrigin _)
      | Just naturalNumber <- naturalAtOrdinal (snd (explicitOrdinal explicitValue)) ->
          Just (ASTPresentation (EllipsisNatural naturalNumber))
    IntegerForm integer | integer < 0 ->
      Just (ASTPresentation (Minus (EllipsisNatural (fromInteger (negate integer)))))
    IntegerLimitForm NegativeInfinity ->
      Just (negateValuePresentation positiveInfinityPresentation)
    NonEmptyStringForm text ->
      Just (ASTPresentation (stringToSourceLiteral text))
    IdentifierExpressionForm text ->
      Just (ASTPresentation (IdentifierExpression (stringToSourceLiteral text)))
    SkipForm _ ->
      Just (ASTPresentation Skip)
    NothingForm ->
      Just (ASTPresentation NothingLiteral)
    BooleanForm flag ->
      Just (ASTPresentation (BooleanLiteral (flag == DatraTrue)))
    EitherForm (EvaluatedEither left right)
      | (BooleanForm DatraFalse, BooleanForm DatraTrue) <- (interpretedForm left, interpretedForm right) ->
          Just (ASTPresentation BooleanType)
      | (BooleanForm DatraTrue, BooleanForm DatraFalse) <- (interpretedForm left, interpretedForm right) ->
          Just (ASTPresentation BooleanType)
    _ | IntegerLimitSemantics PositiveInfinity <- interpretedSemantics value ->
      Just positiveInfinityPresentation
    _ -> Nothing
  where
    positiveInfinityPresentation =
      ASTPresentation (IdentifierReference (SimpleIdentifierString "Infinity"))

renderValuePresentation :: ValuePresentation -> String
renderValuePresentation presentation =
  case presentation of
    DeclarationPresentation (SimpleIdentifierString name) -> name
    ASTPresentation expressionValue -> renderSourceExpression expressionValue

canonicalPrimitiveText :: InterpretedValue -> Maybe String
canonicalPrimitiveText = fmap renderValuePresentation . primitiveValuePresentation

canonicalValueText
  :: InterpretedValue
  -> Either InterpretingError String
canonicalValueText = fmap renderValuePresentation . selectValuePresentation
