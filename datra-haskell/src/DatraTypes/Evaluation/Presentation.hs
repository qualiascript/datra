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
  ( Expression (AtlasMap, DeclarationExpression, EllipsisNatural, FunctionTypeExpression
      , IdentifierExpression, IdentifierReference, Minus, Skip)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraOrdinal (naturalAtOrdinal)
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
            Just (ASTPresentation (EllipsisNatural n))
      Just (IntegerForm n) | n < 0 ->
        Just (ASTPresentation (Minus (EllipsisNatural (fromInteger (negate n)))))
      Just (NonEmptyStringForm text) -> Just (ASTPresentation (stringToSourceLiteral text))
      Just (IdentifierExpressionForm text) -> Just (ASTPresentation (IdentifierExpression (stringToSourceLiteral text)))
      Just (SkipForm _) -> Just (ASTPresentation Skip)
      Just (DeclarationExpressionForm decl) -> Just (ASTPresentation (DeclarationExpression decl))
      Just (FunctionForm fn) | not (functionIsValue fn) ->
        ASTPresentation <$>
          (FunctionTypeExpression
            <$> (presentationExpression <$> presentSub (functionDomain fn))
            <*> (presentationExpression <$> presentSub (functionCodomain fn)))
      Just (SequentialMapForm [])
        | MapSemantics pages [] <- interpretedSemantics target
        , isEmptyPages pages
        , isEmptyDependentDeclarationFamily (interpretedDependentDeclarationFamily target) ->
            Just (ASTPresentation (AtlasMap []))
      _ -> Nothing

selectValuePresentation :: InterpretedValue -> Either InterpretingError ValuePresentation
selectValuePresentation = presentValueWith (const Nothing) (const Nothing)

presentationExpression :: ValuePresentation -> Expression
presentationExpression (DeclarationPresentation name) = IdentifierReference name
presentationExpression (ASTPresentation expr) = expr

negateValuePresentation :: ValuePresentation -> ValuePresentation
negateValuePresentation (DeclarationPresentation name) = ASTPresentation (Minus (IdentifierReference name))
negateValuePresentation (ASTPresentation (Minus (IdentifierReference name))) = DeclarationPresentation name
negateValuePresentation (ASTPresentation (Minus inner)) = ASTPresentation inner
negateValuePresentation (ASTPresentation expr) = ASTPresentation (Minus expr)

renderValuePresentation :: ValuePresentation -> String
renderValuePresentation (DeclarationPresentation (SimpleIdentifierString name)) = name
renderValuePresentation (ASTPresentation expr) = renderSourceExpression expr

canonicalValueText :: InterpretedValue -> Either InterpretingError String
canonicalValueText = fmap renderValuePresentation . selectValuePresentation
