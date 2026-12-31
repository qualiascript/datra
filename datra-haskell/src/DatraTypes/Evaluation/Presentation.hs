-- | Sole canonical presentation engine in @datra-haskell@.
-- Owns witness precedence, structural intrinsic presentation, and unary negation.
-- Core queries return 'PresentationOutcome'; only 'requireCanonicalValueText' /
-- 'canonicalValueText' project 'PresentationUnavailable' into
-- 'TemporaryCanonicalPresentationUnavailable' at the outer rendering boundary.
module Evaluation.Presentation
  ( ValuePresentation (..)
  , PresentationOutcome (..)
  , foldPresentationOutcome
  , presentValueWith
  , selectValuePresentation
  , presentationValue
  , renderValuePresentation
  , renderPresentationOutcome
  , requireCanonicalValueText
  , canonicalValueText
  ) where

import Control.Applicative ((<|>))
import Data.Maybe (isNothing)
import DatraLanguage.AST
  ( Expression (AtlasMap, DeclarationExpression, IdentifierExpression, IdentifierReference, Minus, Skip)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraLanguage.SlotIndex (atSlot)
import DatraOrdinal (naturalAtOrdinal)
import DatraTypes.Strings.Internal.Codec (constantStringValue)
import DatraTypes.Strings.Internal.Template (renderCompiledTemplate)
import DatraTypes.Strings.Internal.Text (nonEmptyFromText, nonEmptyStringToText)
import DatraTypes.Strings.Value (stringToSourceLiteral)
import Evaluation.Error
  ( InterpretedValueKind
  , InterpretingError (TemporaryCanonicalPresentationUnavailable)
  , PresentationOutcome (..)
  , ValuePresentation (..)
  )
import Evaluation.Namespace (isEmptyDependentDeclarationFamily)
import Evaluation.SyntaxCapture (isDeclarationExpressionTarget)
import Evaluation.Value

foldPresentationOutcome
  :: (ValuePresentation -> a)
  -> (InterpretedValueKind -> a)
  -> PresentationOutcome
  -> a
foldPresentationOutcome onPresented _ (Presented presentation) = onPresented presentation
foldPresentationOutcome _ onUnavailable (PresentationUnavailable kind) = onUnavailable kind

-- | Unified canonical presentation: attached canonical witness, structural
-- intrinsic form, caller-supplied scope recovery, then non-reentrant algebraic
-- unary negation wrapped in @Minus@.
presentValueWith
  :: (InterpretedValue -> Maybe ValuePresentation)
  -> (InterpretedValue -> Maybe InterpretedValue)
  -> InterpretedValue
  -> PresentationOutcome
presentValueWith resolveInScope tryPositiveOperand value =
  case witnessPresentation value <|> intrinsicPresentation value <|> resolveInScope value <|> negatedPresentation value of
    Just presentation -> Presented presentation
    Nothing -> PresentationUnavailable (interpretedValueKind value)
  where
    witnessPresentation target = do
      witness <- interpretedCanonicalValueWitness target
      let source = canonicalWitnessSource witness
          renderSlot slot schema = do
            selected <- atSlot slot (sourceWitnessValues source)
            if isDeclarationExpressionTarget schema
              then renderValuePresentation <$> presentSub selected
              else foldMap nonEmptyStringToText <$> constantStringValue selected
      rendered <- renderCompiledTemplate renderSlot
        (preparedDeclarationTemplate (sourceWitnessBranch source))
      DeclarationPresentation . SimpleIdentifierString <$> nonEmptyFromText rendered
    presentSub = presentationValue . presentValueWith resolveInScope tryPositiveOperand
    negatedPresentation target = do
      positive <- tryPositiveOperand target
      presented <- presentationValue (presentValueWith resolveInScope (const Nothing) positive)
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
        , isNothing (interpretedDeclarationGroup target)
        , isEmptyDependentDeclarationFamily (interpretedDependentDeclarationFamily target) ->
            Just (ASTPresentation (AtlasMap []))
      _ -> Nothing

selectValuePresentation :: InterpretedValue -> PresentationOutcome
selectValuePresentation = presentValueWith (const Nothing) (const Nothing)

presentationValue :: PresentationOutcome -> Maybe ValuePresentation
presentationValue = foldPresentationOutcome Just (const Nothing)

renderPresentationOutcome :: PresentationOutcome -> Maybe String
renderPresentationOutcome = foldPresentationOutcome (Just . renderValuePresentation) (const Nothing)

requireCanonicalValueText :: PresentationOutcome -> Either InterpretingError String
requireCanonicalValueText =
  foldPresentationOutcome (Right . renderValuePresentation) (Left . TemporaryCanonicalPresentationUnavailable)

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
canonicalValueText = requireCanonicalValueText . selectValuePresentation
