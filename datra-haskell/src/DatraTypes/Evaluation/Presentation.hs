-- | Sole canonical presentation engine in @datra-haskell@.
--
-- Owns witness precedence, structural intrinsic presentation, and unary
-- negation uniformly. No other module can attach or inspect presentation
-- fields on 'InterpretedValue', and no @std.datra@ names (@true@, @false@,
-- @nothing@, @Bool@, @Infinity@) are hardcoded here. Callers with a live
-- lexical 'Scope' plug in scope recovery and algebraic negation through
-- 'presentValueWith' (via @Evaluation.Scope.Presentation@).
module Evaluation.Presentation
  ( presentValueWith
  , selectValuePresentation
  , renderValuePresentation
  , canonicalValueText
  ) where

import Control.Applicative ((<|>))
import Data.Maybe (isNothing)
import DatraLanguage.AST
  ( Expression
      ( AtlasMap
      , DeclarationExpression
      , EllipsisNatural
      , FunctionTypeExpression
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
import Evaluation.Error
  ( InterpretingError (TemporaryCanonicalPresentationUnavailable) )
import Evaluation.Value

-- | Unified canonical presentation:
--   1. Attached 'DeclarationCanonicalWitness' (lazy source name),
--   2. Structural intrinsic form (core literals, plain empty map @()@,
--      declaration expressions, and pure function types @dom -> cod@),
--   3. Caller-supplied scope recovery (@DeclarationCanonicalEvidence@),
--   4. Caller-supplied algebraic negation (@tryPositiveOperand@), recursively
--      presented without re-entering negation and wrapped in unary @Minus@.
presentValueWith
  :: (InterpretedValue -> Maybe ValuePresentation)
  -> (InterpretedValue -> Maybe InterpretedValue)
  -> InterpretedValue
  -> Either InterpretingError ValuePresentation
presentValueWith resolveInScope tryPositiveOperand value =
  case interpretedCanonicalValueWitness value of
    Just witness -> DeclarationPresentation <$> canonicalWitnessName witness
    Nothing ->
      case intrinsicPresentation value
        <|> resolveInScope value
        <|> negatedPresentation value of
        Just presentation -> Right presentation
        Nothing -> Left
          (TemporaryCanonicalPresentationUnavailable
            (interpretedValueKind value))
  where
    presentSub = either (const Nothing) Just
      . presentValueWith resolveInScope tryPositiveOperand
    negatedPresentation target = do
      positive <- tryPositiveOperand target
      presented <- either (const Nothing) Just
        (presentValueWith resolveInScope (const Nothing) positive)
      pure (negateValuePresentation presented)
    intrinsicPresentation target = case interpretedForm target of
      ExplicitForm explicitValue@(EvaluatedExplicit _ NaturalOrigin _)
        | Just naturalNumber <- naturalAtOrdinal (snd (explicitOrdinal explicitValue)) ->
            Just (ASTPresentation (EllipsisNatural naturalNumber))
      IntegerForm integer | integer < 0 ->
        Just (ASTPresentation (Minus (EllipsisNatural (fromInteger (negate integer)))))
      NonEmptyStringForm text ->
        Just (ASTPresentation (stringToSourceLiteral text))
      IdentifierExpressionForm text ->
        Just (ASTPresentation (IdentifierExpression (stringToSourceLiteral text)))
      SkipForm _ ->
        Just (ASTPresentation Skip)
      DeclarationExpressionForm declaration ->
        Just (ASTPresentation (DeclarationExpression declaration))
      FunctionForm function
        | isNothing (functionSource function) ->
            ASTPresentation <$>
              (FunctionTypeExpression
                <$> (presentationExpression <$> presentSub (functionDomain function))
                <*> (presentationExpression <$> presentSub (functionCodomain function)))
      SequentialMapForm
        | MapSemantics 0 [] <- interpretedSemantics target
        , isNothing (interpretedDependentDeclarationFamily target) ->
            Just (ASTPresentation (AtlasMap []))
      _ -> Nothing

selectValuePresentation
  :: InterpretedValue
  -> Either InterpretingError ValuePresentation
selectValuePresentation = presentValueWith (const Nothing) (const Nothing)

presentationExpression :: ValuePresentation -> Expression
presentationExpression (DeclarationPresentation name) = IdentifierReference name
presentationExpression (ASTPresentation expr) = expr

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
