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
import Data.List (intercalate)
import Data.Maybe (isJust, isNothing)
import DatraLanguage.AST
  ( Expression (AtlasMap, DeclarationExpression, IdentifierExpression, IdentifierReference, Minus, Skip)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.AST.Operator
  ( Operator
      ( DependentArgumentTypeOperator
      , FunctionTypeOperator
      , MinusOperator
      , OptionalOperator
      , SequentialOperator
      )
  , operatorPreferredSymbol
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraLanguage.Pretty
  ( renderDeclarationHeadIdentifier
  , renderParenthesized
  , renderSpacedOperator
  )
import DatraLanguage.SlotIndex (atSlot)
import DatraOrdinal (naturalAtOrdinal)
import DatraTypes.Strings.Internal.Codec (constantStringValue)
import DatraTypes.Strings.Internal.Template (renderCompiledTemplate)
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString, nonEmptyFromText, nonEmptyStringToText)
import DatraTypes.Strings.Value (stringToSourceLiteral)
import Evaluation.Error
  ( InterpretedValueKind
  , InterpretingError (TemporaryCanonicalPresentationUnavailable)
  , PresentationOutcome (..)
  , ValuePresentation (..)
  )
import Evaluation.Namespace
  ( finiteDependentDeclarationFamilyMembers
  , isEmptyDependentDeclarationFamily
  )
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
            Just (NaturalPresentation n)
      Just (IntegerForm n) -> presentIntegerLimit (integerLimitFromInteger n)
      Just (NonEmptyStringForm text) -> Just (ASTPresentation (stringToSourceLiteral text))
      Just (IdentifierExpressionForm text) -> Just (ASTPresentation (IdentifierExpression (stringToSourceLiteral text)))
      Just (SkipForm _) -> Just (ASTPresentation Skip)
      Just (DeclarationExpressionForm decl) -> Just (ASTPresentation (DeclarationExpression decl))
      Just (SyntaxExpressionForm captured) -> Just (ASTPresentation (capturedSyntaxExpression captured))
      Just (DependentDeclarationValueForm decl)
        | isNothing (ruleDependence (evaluatedDeclHead decl))
        , isNothing (ruleDependence (evaluatedDeclBody decl))
        , Just (IdentifierExpressionForm nameText) <- exactValueForm (evaluatedDeclNameValue decl) ->
            DeclarationEntryPresentation nameText (declarationIsOptional decl)
              <$> presentSub (declarationEffectivePayload decl)
      Just (FunctionForm fn) | not (functionIsValue fn) ->
        FunctionTypePresentation
          <$> presentSub (functionDomain fn)
          <*> presentSub (functionCodomain fn)
      Just (SequentialMapForm [])
        | MapSemantics pages [] <- interpretedSemantics target
        , isEmptyPages pages ->
            if isJust (interpretedDeclarationGroup target)
              then presentDeclarationGroup target
              else if isEmptyDependentDeclarationFamily (interpretedDependentDeclarationFamily target)
                then Just (ASTPresentation (AtlasMap []))
                else Nothing
      Just (SequentialMapForm items)
        | not (null items) ->
            SequencePresentation <$> traverse presentSub items
      _ -> Nothing
    presentDeclarationGroup target =
      case interpretedDependentDeclarationFamily target of
        Nothing -> Just (ASTPresentation (AtlasMap []))
        Just family -> case finiteDependentDeclarationFamilyMembers family of
          Right (Just []) -> Just (ASTPresentation (AtlasMap []))
          Right (Just [member]) -> presentNamedMember member
          Right (Just members) -> SequencePresentation <$> traverse presentNamedMember members
          _ -> Nothing
    presentNamedMember (NamedMember label val) = case exactValueForm val of
      Just DependentDeclarationValueForm {} -> presentSub val
      _ -> do
        name <- nonEmptyFromText label
        let payload = case witnessPresentation val of
              Just (DeclarationPresentation (SimpleIdentifierString witnessName))
                | witnessName == name -> withoutCanonicalValueWitness val
              _ -> val
        DeclarationEntryPresentation name False <$> presentSub payload

selectValuePresentation :: InterpretedValue -> PresentationOutcome
selectValuePresentation = presentValueWith (const Nothing) (const Nothing)

presentationValue :: PresentationOutcome -> Maybe ValuePresentation
presentationValue = foldPresentationOutcome Just (const Nothing)

renderPresentationOutcome :: PresentationOutcome -> Maybe String
renderPresentationOutcome = foldPresentationOutcome (Just . renderValuePresentation) (const Nothing)

requireCanonicalValueText :: PresentationOutcome -> Either InterpretingError String
requireCanonicalValueText =
  foldPresentationOutcome (Right . renderValuePresentation) (Left . TemporaryCanonicalPresentationUnavailable)

presentIntegerLimit :: IntegerLimit -> Maybe ValuePresentation
presentIntegerLimit limit =
  case integerLimitToFiniteNatural limit of
    Just nat -> Just (NaturalPresentation nat)
    Nothing ->
      NegatedPresentation . NaturalPresentation
        <$> integerLimitToFiniteNatural (integerLimitNegate limit)

negateValuePresentation :: ValuePresentation -> ValuePresentation
negateValuePresentation (NaturalPresentation n)
  | integerLimitIsZero (integerLimitFromNatural n) = NaturalPresentation n
  | otherwise = NegatedPresentation (NaturalPresentation n)
negateValuePresentation (NegatedPresentation inner) = inner
negateValuePresentation (ASTPresentation (Minus inner)) = ASTPresentation inner
negateValuePresentation other = NegatedPresentation other

renderValuePresentation :: ValuePresentation -> String
renderValuePresentation (DeclarationPresentation (SimpleIdentifierString name)) =
  nonEmptyStringToText name
renderValuePresentation (NaturalPresentation n) = show n
renderValuePresentation (NegatedPresentation inner) =
  operatorPreferredSymbol MinusOperator <> renderNegatedOperand inner
renderValuePresentation (FunctionTypePresentation domain codomain) =
  renderDomainOperand domain
    <> renderSpacedOperator FunctionTypeOperator
    <> renderCodomainOperand codomain
renderValuePresentation (DeclarationEntryPresentation name isOptional payload) =
  renderEntryHead name isOptional
    <> renderSpacedOperator DependentArgumentTypeOperator
    <> renderEntryPayload payload
renderValuePresentation (SequencePresentation items) =
  renderParenthesized
    (intercalate (renderSpacedOperator SequentialOperator)
      (map renderValuePresentation items))
renderValuePresentation (ASTPresentation expr) = renderSourceExpression expr

renderEntryHead :: NonEmptyDatraString -> Bool -> String
renderEntryHead name isOptional =
  let base = renderDeclarationHeadIdentifier name
  in if isOptional then base <> operatorPreferredSymbol OptionalOperator else base

renderEntryPayload :: ValuePresentation -> String
renderEntryPayload presentation = case presentation of
  DeclarationEntryPresentation {} -> renderParenthesized (renderValuePresentation presentation)
  _ -> renderValuePresentation presentation

renderNegatedOperand :: ValuePresentation -> String
renderNegatedOperand presentation = case presentation of
  DeclarationPresentation (SimpleIdentifierString name) -> nonEmptyStringToText name
  NaturalPresentation n -> show n
  ASTPresentation (IdentifierReference (SimpleIdentifierString name)) -> nonEmptyStringToText name
  ASTPresentation (AtlasMap []) -> renderSourceExpression (AtlasMap [])
  _ -> renderParenthesized (renderValuePresentation presentation)

renderDomainOperand :: ValuePresentation -> String
renderDomainOperand presentation = case presentation of
  FunctionTypePresentation {} -> renderParenthesized (renderValuePresentation presentation)
  DeclarationEntryPresentation {} -> renderParenthesized (renderValuePresentation presentation)
  NegatedPresentation {} -> renderParenthesized (renderValuePresentation presentation)
  _ -> renderValuePresentation presentation

renderCodomainOperand :: ValuePresentation -> String
renderCodomainOperand presentation = case presentation of
  DeclarationEntryPresentation {} -> renderParenthesized (renderValuePresentation presentation)
  NegatedPresentation {} -> renderParenthesized (renderValuePresentation presentation)
  _ -> renderValuePresentation presentation

canonicalValueText :: InterpretedValue -> Either InterpretingError String
canonicalValueText = requireCanonicalValueText . selectValuePresentation
