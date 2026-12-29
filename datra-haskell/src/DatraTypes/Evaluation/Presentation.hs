-- | Sole canonical presentation engine in @datra-haskell@.
-- Owns witness precedence, structural intrinsic presentation, and unary negation.
-- Scope recovery and algebraic negation plug in via 'presentValueWith'.
module Evaluation.Presentation
  ( presentValueWith
  , selectValuePresentation
  , renderValuePresentation
  , canonicalValueText
  ) where

import Control.Applicative ((<|>))
import DatraLanguage.AST
  ( Expression (AtlasMap, DeclarationExpression, IdentifierExpression, IdentifierReference, Minus, Skip)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraOrdinal (naturalAtOrdinal)
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)
import DatraTypes.Strings.Value (stringToSourceLiteral)
import Evaluation.Error (InterpretingError (TemporaryCanonicalPresentationUnavailable))
import Evaluation.Namespace (isEmptyDependentDeclarationFamily)
import Evaluation.Value

-- | Unified canonical presentation: attached canonical witness, structural
-- intrinsic form, caller-supplied scope recovery, then non-reentrant algebraic
-- unary negation wrapped in @Minus@.
presentValueWith
  :: (InterpretedValue -> Maybe ValuePresentation)
  -> (InterpretedValue -> Maybe InterpretedValue)
  -> InterpretedValue
  -> Either InterpretingError ValuePresentation
presentValueWith resolveInScope tryPositiveOperand value =
  case interpretedCanonicalValueWitness value of
    Just witness -> DeclarationPresentation <$> canonicalWitnessName witness
    Nothing ->
      case intrinsicPresentation value <|> resolveInScope value <|> negatedPresentation value of
        Just presentation -> Right presentation
        Nothing -> Left (TemporaryCanonicalPresentationUnavailable (interpretedValueKind value))
  where
    presentSub = either (const Nothing) Just . presentValueWith resolveInScope tryPositiveOperand
    negatedPresentation target = do
      positive <- tryPositiveOperand target
      presented <- either (const Nothing) Just (presentValueWith resolveInScope (const Nothing) positive)
      pure (negateValuePresentation presented)
    intrinsicPresentation target = case exactValueForm target of
      Just (ExplicitForm explicitValue@(EvaluatedExplicit _ NaturalOrigin _))
        | Just n <- naturalAtOrdinal (snd (explicitOrdinal explicitValue)) ->
            Just (IntegerPresentation (toInteger n))
      Just (IntegerForm n) -> Just (IntegerPresentation n)
      Just (NonEmptyStringForm text) -> Just (ASTPresentation (stringToSourceLiteral text))
      Just (IdentifierExpressionForm text) -> Just (ASTPresentation (IdentifierExpression (stringToSourceLiteral text)))
      Just (SkipForm _) -> Just (ASTPresentation Skip)
      Just (DeclarationExpressionForm decl) -> Just (ASTPresentation (DeclarationExpression decl))
      Just (FunctionForm fn) | not (functionIsValue fn) ->
        FunctionTypePresentation
          <$> presentSub (functionDomain fn)
          <*> presentSub (functionCodomain fn)
      Just (SequentialMapForm [])
        | MapSemantics pages [] <- interpretedSemantics target
        , isEmptyPages pages
        , isEmptyDependentDeclarationFamily (interpretedDependentDeclarationFamily target) ->
            Just (ASTPresentation (AtlasMap []))
      _ -> Nothing

selectValuePresentation :: InterpretedValue -> Either InterpretingError ValuePresentation
selectValuePresentation = presentValueWith (const Nothing) (const Nothing)

negateValuePresentation :: ValuePresentation -> ValuePresentation
negateValuePresentation (IntegerPresentation n) = IntegerPresentation (negate n)
negateValuePresentation (NegatedPresentation inner) = inner
negateValuePresentation (ASTPresentation (Minus inner)) = ASTPresentation inner
negateValuePresentation other = NegatedPresentation other

renderValuePresentation :: ValuePresentation -> String
renderValuePresentation (DeclarationPresentation (SimpleIdentifierString name)) =
  nonEmptyStringToText name
renderValuePresentation (IntegerPresentation n) = show n
renderValuePresentation (NegatedPresentation inner) = "-" <> renderNegatedOperand inner
renderValuePresentation (FunctionTypePresentation domain codomain) =
  renderDomainOperand domain <> " -> " <> renderCodomainOperand codomain
renderValuePresentation (ASTPresentation expr) = renderSourceExpression expr

renderNegatedOperand :: ValuePresentation -> String
renderNegatedOperand presentation = case presentation of
  DeclarationPresentation (SimpleIdentifierString name) -> nonEmptyStringToText name
  IntegerPresentation n | n >= 0 -> show n
  ASTPresentation (IdentifierReference (SimpleIdentifierString name)) -> nonEmptyStringToText name
  ASTPresentation (AtlasMap []) -> "()"
  _ -> "(" <> renderValuePresentation presentation <> ")"

renderDomainOperand :: ValuePresentation -> String
renderDomainOperand presentation = case presentation of
  FunctionTypePresentation {} -> "(" <> renderValuePresentation presentation <> ")"
  NegatedPresentation {} -> "(" <> renderValuePresentation presentation <> ")"
  IntegerPresentation n | n < 0 -> "(" <> show n <> ")"
  _ -> renderValuePresentation presentation

renderCodomainOperand :: ValuePresentation -> String
renderCodomainOperand presentation = case presentation of
  NegatedPresentation {} -> "(" <> renderValuePresentation presentation <> ")"
  IntegerPresentation n | n < 0 -> "(" <> show n <> ")"
  _ -> renderValuePresentation presentation

canonicalValueText :: InterpretedValue -> Either InterpretingError String
canonicalValueText = fmap renderValuePresentation . selectValuePresentation
