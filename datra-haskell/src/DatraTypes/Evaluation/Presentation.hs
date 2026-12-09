-- | Canonical text is a capability owned by an evaluated value. This module
-- is the only boundary which projects that capability to source text.
module Evaluation.Presentation
  ( canonicalValueText
  , selectValuePresentation
  , renderValuePresentation
  ) where

import BooleanType (DatraBoolean (DatraTrue))
import Control.Applicative ((<|>))
import DatraLanguage.AST
  ( Expression
      ( AsciiStringLiteral
      , BooleanLiteral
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
import Evaluation.Error
  ( InterpretingError (TemporaryCanonicalPresentationUnavailable) )
import Evaluation.Value

selectValuePresentation
  :: InterpretedValue
  -> Either InterpretingError ValuePresentation
selectValuePresentation value =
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
      Just (ASTPresentation (Minus (IdentifierReference (SimpleIdentifierString "Infinity"))))
    AsciiStringForm characters ->
      Just (ASTPresentation (AsciiStringLiteral characters))
    IdentifierExpressionForm identifier ->
      Just (ASTPresentation (IdentifierExpression (IdentifierReference identifier)))
    SkipForm _ ->
      Just (ASTPresentation Skip)
    NothingForm ->
      Just (ASTPresentation NothingLiteral)
    BooleanForm flag ->
      Just (ASTPresentation (BooleanLiteral (flag == DatraTrue)))
    _ | IntegerLimitSemantics PositiveInfinity <- interpretedSemantics value ->
      Just (ASTPresentation (IdentifierReference (SimpleIdentifierString "Infinity")))
    _ -> Nothing

renderValuePresentation :: ValuePresentation -> String
renderValuePresentation presentation =
  case presentation of
    DeclarationPresentation (SimpleIdentifierString name) -> name
    ASTPresentation expressionValue -> renderSourceExpression expressionValue

canonicalValueText
  :: InterpretedValue
  -> Either InterpretingError String
canonicalValueText = fmap renderValuePresentation . selectValuePresentation
