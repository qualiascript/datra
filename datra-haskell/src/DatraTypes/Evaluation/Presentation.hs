-- | Sole canonical presentation engine in @datra-haskell@.
--
-- Owns witness precedence, scope-independent atomic literals, and structural
-- unary negation uniformly so no other module can inspect presentation fields
-- or invent ad-hoc negation/fallback rules. Callers with a live lexical 'Scope'
-- plug in scope recovery through 'presentValueWith' (via
-- @Evaluation.Scope.Presentation@).
module Evaluation.Presentation
  ( presentValueWith
  , selectValuePresentation
  , renderValuePresentation
  , canonicalValueText
  ) where

import Control.Applicative ((<|>))
import DatraLanguage.AST
  ( Expression
      ( EllipsisNatural
      , IdentifierExpression
      , IdentifierReference
      , Minus
      , Skip
      )
  , SimpleIdentifierString (..)
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraOrdinal (naturalAtOrdinal)
import DatraTypes.Strings.Value (stringToSourceLiteral)
import Evaluation.Construction (makeIntegerLimit, makeNatural)
import Evaluation.Error
  ( InterpretingError (TemporaryCanonicalPresentationUnavailable) )
import Evaluation.Value

-- | Unified canonical presentation:
--   1. Attached 'DeclarationCanonicalWitness' (lazy source name),
--   2. Attached 'ASTPresentation' or atomic core syntax literal,
--   3. Caller-supplied scope recovery (@DeclarationCanonicalEvidence@),
--   4. Structural decomposition (unary negation over the recursive presentation
--      of its negated value, covering both negative integers and @-Infinity@).
presentValueWith
  :: (InterpretedValue -> Maybe ValuePresentation)
  -> InterpretedValue
  -> Either InterpretingError ValuePresentation
presentValueWith resolveInScope value =
  case interpretedCanonicalValueWitness value of
    Just witness -> DeclarationPresentation <$> canonicalWitnessName witness
    Nothing ->
      case interpretedValuePresentation value
        <|> atomicLiteralPresentation value
        <|> resolveInScope value
        <|> structuralPresentation resolveInScope value of
        Just presentation -> Right presentation
        Nothing -> Left
          (TemporaryCanonicalPresentationUnavailable
            (interpretedValueKind value))

selectValuePresentation
  :: InterpretedValue
  -> Either InterpretingError ValuePresentation
selectValuePresentation = presentValueWith (const Nothing)

-- | Scope-independent atomic syntax literals.
atomicLiteralPresentation :: InterpretedValue -> Maybe ValuePresentation
atomicLiteralPresentation value =
  case interpretedForm value of
    ExplicitForm explicitValue@(EvaluatedExplicit _ NaturalOrigin _)
      | Just naturalNumber <- naturalAtOrdinal (snd (explicitOrdinal explicitValue)) ->
          Just (ASTPresentation (EllipsisNatural naturalNumber))
    NonEmptyStringForm text ->
      Just (ASTPresentation (stringToSourceLiteral text))
    IdentifierExpressionForm text ->
      Just (ASTPresentation (IdentifierExpression (stringToSourceLiteral text)))
    SkipForm _ ->
      Just (ASTPresentation Skip)
    _ -> Nothing

-- | Structural unary negation over the recursively presented positive operand.
structuralPresentation
  :: (InterpretedValue -> Maybe ValuePresentation)
  -> InterpretedValue
  -> Maybe ValuePresentation
structuralPresentation resolveInScope value =
  negateValuePresentation <$> (negatedOperand value >>= present)
  where
    present = either (const Nothing) Just . presentValueWith resolveInScope

negatedOperand :: InterpretedValue -> Maybe InterpretedValue
negatedOperand value = case interpretedForm value of
  IntegerForm integer | integer < 0 ->
    Just (makeNatural (fromInteger (negate integer)))
  IntegerLimitForm NegativeInfinity ->
    Just (makeIntegerLimit PositiveInfinity)
  _ -> Nothing

negateValuePresentation :: ValuePresentation -> ValuePresentation
negateValuePresentation presentation = case presentation of
  DeclarationPresentation name ->
    ASTPresentation (Minus (IdentifierReference name))
  ASTPresentation (Minus (IdentifierReference name)) ->
    DeclarationPresentation name
  ASTPresentation (Minus inner) -> ASTPresentation inner
  ASTPresentation expression -> ASTPresentation (Minus expression)

renderValuePresentation :: ValuePresentation -> String
renderValuePresentation presentation =
  case presentation of
    DeclarationPresentation (SimpleIdentifierString name) -> name
    ASTPresentation expressionValue -> renderSourceExpression expressionValue

canonicalValueText
  :: InterpretedValue
  -> Either InterpretingError String
canonicalValueText = fmap renderValuePresentation . selectValuePresentation
