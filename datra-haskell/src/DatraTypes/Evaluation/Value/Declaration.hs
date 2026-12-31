-- | Declaration-expression values, prepared dependent declaration branches,
-- native declaration hooks, declaration groups, layers, and family annotations.
module Evaluation.Value.Declaration
  ( makeDeclarationExpressionValue
  , declarationExpressionTypeValue
  , interpretedDeclarationExpression
  , CapturedSyntaxExpression
  , capturedSyntaxOrigin
  , capturedSyntaxExpression
  , makeSyntaxExpressionValue
  , interpretedSyntaxExpression
  , preparedDependentSlotName
  , preparedDependentSlotOptional
  , preparedDeclarationCaptures
  , preparedDeclarationTemplate
  , decideSourceWitnessEquality
  , clearDeclarationDerivedEvidence
  , makeDependentDeclarationBranchValue
  , interpretedNativeDeclarationHook
  , withDeclarationGroup
  , interpretedDeclarationGroup
  , withDependentDeclarationFamily
  , interpretedDependentDeclarationFamily
  , withCanonicalValueWitness
  , withoutCanonicalValueWitness
  , declarationGroupMembers
  , declarationGroupEntries
  , layerDeclarationGroup
  , layerContent
  , layerIsLocal
  , layerContentIsEmpty
  , dependentDeclarationLayerMembers
  ) where

import Control.Applicative ((<|>))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (DependentDeclaration, Expression, normalizeExpression)
import DatraLanguage.SlotIndex (slotOffset, zipExact)
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook)
import DatraTypes.Strings.Internal.Lang (langIsEmpty)
import DatraTypes.Strings.Internal.Template
  ( CompiledTemplateResult (..)
  , CompiledTemplateSegment (..)
  , compiledTemplateResultSegments
  )
import Evaluation.Slot
  ( BinderName
  , binderNameLanguage
  , slotBindingIsOptional
  , slotBindingName
  )
import Evaluation.Specification.Decision (Decision (..), decideAll, mapDecision)
import Evaluation.Value.Semantics (ValueSemantics (..))
import Evaluation.Value.Types

makeDeclarationExpressionValue
  :: DependentDeclaration Expression
  -> InterpretedValue
makeDeclarationExpressionValue declaration =
  makeOpaqueSingletonValue
    (DeclarationExpressionForm declaration)
    (DeclarationExpressionSemantics declaration)

-- | The Datra value denoting the family of all declaration expressions.
declarationExpressionTypeValue :: InterpretedValue
declarationExpressionTypeValue = makeOpenTypeValue
  DeclarationExpressionTypeForm
  DeclarationExpressionTypeSemantics

interpretedDeclarationExpression
  :: InterpretedValue
  -> Maybe (DependentDeclaration Expression)
interpretedDeclarationExpression value = case valueSourceForm value of
  DeclarationExpressionForm declaration -> Just declaration
  DependentDeclarationValueForm decl ->
    interpretedDeclarationExpression (declarationEffectivePayload decl)
  _ -> Nothing

makeSyntaxExpressionValue
  :: Scope
  -> Expression
  -> InterpretedValue
makeSyntaxExpressionValue origin expression =
  makeOpaqueSingletonValue
    (SyntaxExpressionForm (CapturedSyntaxExpression origin expression))
    (SyntaxExpressionSemantics (normalizeExpression expression))

interpretedSyntaxExpression
  :: InterpretedValue
  -> Maybe CapturedSyntaxExpression
interpretedSyntaxExpression value = case valueSourceForm value of
  SyntaxExpressionForm captured -> Just captured
  DependentDeclarationValueForm decl ->
    interpretedSyntaxExpression (declarationEffectivePayload decl)
  _ -> Nothing

preparedDependentSlotName :: PreparedDependentSlot -> Maybe BinderName
preparedDependentSlotName = slotBindingName . preparedDependentSlotBinding

preparedDependentSlotOptional :: PreparedDependentSlot -> Bool
preparedDependentSlotOptional = slotBindingIsOptional . preparedDependentSlotBinding

preparedDeclarationCaptures :: PreparedDependentDeclaration -> [PreparedDependentSlot]
preparedDeclarationCaptures (LiteralDeclarationBranch _) = []
preparedDeclarationCaptures (ParameterizedDeclarationBranch captures _) = NonEmpty.toList captures

preparedDeclarationTemplate
  :: PreparedDependentDeclaration
  -> CompiledTemplateResult InterpretedValue
preparedDeclarationTemplate (LiteralDeclarationBranch literal) =
  StaticTemplateLiteral (Just literal)
preparedDeclarationTemplate (ParameterizedDeclarationBranch _ template) =
  ParameterizedTemplate template

decideSourceWitnessEquality
  :: DeclarationSourceWitness
  -> DeclarationSourceWitness
  -> Decision ()
decideSourceWitnessEquality left right
  | sourceWitnessBranchOrdinal left /= sourceWitnessBranchOrdinal right =
      DecisionRefuted
  | otherwise = case zipExact (sourceWitnessValues left) (sourceWitnessValues right) of
      Nothing -> DecisionRefuted
      Just pairs -> mapDecision (const ()) (decideAll (map (uncurry decideValueEquality) pairs))

clearDeclarationDerivedEvidence :: DeclarationNameEvidence -> DeclarationNameEvidence
clearDeclarationDerivedEvidence evidence = evidence
  { declarationCanonicalEvidence = Nothing
  , declarationMemoizedImplementation = Nothing
  }

-- | Project an evaluated declaration branch into its runtime value.
-- Interpreted implementations remain semantically transparent as their own
-- value; native hooks produce a dedicated 'DeclarationBranchForm'.
makeDependentDeclarationBranchValue
  :: EvaluatedDependentDeclarationBranch
  -> InterpretedValue
makeDependentDeclarationBranchValue branch =
  case evaluatedDependentDeclarationBranchImplementation branch of
    InterpretedDependentDeclarationValue value -> value
    NativeDependentDeclarationHook hook ->
      makeOpenTypeValue
        (DeclarationBranchForm
          (evaluatedDependentDeclarationBranchCaptures branch)
          hook)
        (nativeDependentDeclarationBranchSemantics hook branch)

nativeDependentDeclarationBranchSemantics
  :: NativeDeclarationHook
  -> EvaluatedDependentDeclarationBranch
  -> ValueSemantics
nativeDependentDeclarationBranchSemantics hook branch =
  NativeDependentDeclarationBranchSemantics hook template captures
  where
    template = foldr ((:) . segment) []
      (compiledTemplateResultSegments
        (evaluatedDependentDeclarationBranchTemplate branch))
    segment value = case value of
      CompiledTemplateLiteral literal -> Left literal
      CompiledTemplateCapture slot _ _ -> Right (slotOffset slot)
    captures =
      [ ( binderNameLanguage <$> preparedDependentSlotName capture
        , interpretedSemantics (preparedDependentSlotTarget capture)
        , interpretedSemantics (preparedDependentSlotPositionalDomain capture)
        )
      | capture <- evaluatedDependentDeclarationBranchCaptures branch
      ]

interpretedNativeDeclarationHook
  :: InterpretedValue
  -> Maybe ([PreparedDependentSlot], NativeDeclarationHook)
interpretedNativeDeclarationHook value = case exactValueForm value of
  Just (DeclarationBranchForm slots hook) -> Just (slots, hook)
  _ -> Nothing

-- | Attach lexical syntax-provider authority ('DeclarationGroup') directly to
-- a provider value (@Datra@, block @this@). Strictly separate from
-- 'withDependentDeclarationFamily' so coalized and projected row maps can never
-- inherit lexical provider authority.
withDeclarationGroup
  :: DeclarationGroup
  -> InterpretedValue
  -> InterpretedValue
withDeclarationGroup group =
  modifyAnnotations (\anns -> anns { annotationDeclarationGroup = Just group })

interpretedDeclarationGroup :: InterpretedValue -> Maybe DeclarationGroup
interpretedDeclarationGroup = annotationDeclarationGroup . interpretedAnnotations

withDependentDeclarationFamily
  :: DependentDeclarationFamily
  -> InterpretedValue
  -> InterpretedValue
withDependentDeclarationFamily family =
  modifyAnnotations (\anns -> anns { annotationDeclarationFamily = Just family })

interpretedDependentDeclarationFamily :: InterpretedValue -> Maybe DependentDeclarationFamily
interpretedDependentDeclarationFamily value =
  annotationDeclarationFamily (interpretedAnnotations value)
    <|> (externalCoalizedOrdinalValue value >>= interpretedDependentDeclarationFamily)

-- | Attach the complete canonical-value witness produced by a non-@rule@
-- declaration without forcing presentation formatting or altering semantic
-- equality, specification, or subfederation.
withCanonicalValueWitness
  :: DeclarationCanonicalWitness
  -> InterpretedValue
  -> InterpretedValue
withCanonicalValueWitness witness =
  modifyAnnotations (\anns -> anns { annotationCanonicalWitness = Just witness })

withoutCanonicalValueWitness :: InterpretedValue -> InterpretedValue
withoutCanonicalValueWitness =
  modifyAnnotations (\anns -> anns { annotationCanonicalWitness = Nothing })

declarationGroupMembers :: DeclarationGroup -> [ScopedDependentDeclaration]
declarationGroupMembers group = case group of
  UncheckedDeclarations declarations -> declarations
  AdmittedDeclarations declarations -> map fst declarations

declarationGroupEntries
  :: DeclarationGroup -> [(ScopedDependentDeclaration, Maybe DeclarationNameEvidence)]
declarationGroupEntries group = case group of
  UncheckedDeclarations declarations -> map (, Nothing) declarations
  AdmittedDeclarations declarations -> map (fmap Just) declarations

layerDeclarationGroup :: DependentDeclarationLayer -> Maybe DeclarationGroup
layerDeclarationGroup layer = case layer of
  LocalDeclarationLayer group -> Just group
  OpenedProviderLayer _ group -> Just group
  ImportedLayer _ (DeclarationGroupLayer group) -> Just group
  ImportedLayer _ (ValueNamespaceLayer _) -> Nothing

layerContent :: DependentDeclarationLayer -> DependentDeclarationLayerContent
layerContent layer = case layer of
  LocalDeclarationLayer group -> DeclarationGroupLayer group
  OpenedProviderLayer _ group -> DeclarationGroupLayer group
  ImportedLayer _ content -> content

layerIsLocal :: DependentDeclarationLayer -> Bool
layerIsLocal (LocalDeclarationLayer _) = True
layerIsLocal _ = False

layerContentIsEmpty :: DependentDeclarationLayerContent -> Bool
layerContentIsEmpty (DeclarationGroupLayer group) = null (declarationGroupMembers group)
layerContentIsEmpty (ValueNamespaceLayer ns) = langIsEmpty (namedNamespaceKeyDomain ns)

dependentDeclarationLayerMembers :: DependentDeclarationLayer -> [ScopedDependentDeclaration]
dependentDeclarationLayerMembers = maybe [] declarationGroupMembers . layerDeclarationGroup
