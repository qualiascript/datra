-- | Public semantic boundary between Datra syntax and evaluated values.
--
-- AST traversal belongs to the application interpreter. Type coercion,
-- checked construction, canonicalization, access validation, and their
-- strongly typed failures belong here.
module DatraTypes
  ( SyntaxCategory (..)
  , DatraType
  , PreparedFunctionArgument (..)
  , EvaluatedFunctionInvocation (..)
  , ClosedExpression
  , makeClosedExpression
  , closedExpressionCapturedDeclarations
  , closedExpressionBody
  , FunctionSource
  , makeFunctionSource
  , makeBlockFunctionSource
  , contextualFunctionSource
  , applyFunctionSource
  , specifyFunctionSource
  , functionSourcePresentation
  , functionSourceClosedExpression
  , functionSourceClosedBlock
  , EvaluatedFunction (..)
  , NativeDeclarationHook (..)
  , functionSyntaxEquivalent
  , makeFunctionValue
  , withFunctionSyntax
  , interpretedFunctionBody
  , ExpressionBlock
  , makeExpressionBlock
  , expressionBlockCapturedDeclarations
  , expressionBlockBodyDeclarations
  , expressionBlockYieldedExpression
  , makeExpressionBlockValue
  , makeEvaluatedExpressionBlockValue
  , EvaluatedExpressionBlockClosure (..)
  , EvaluatedExpressionBlockOrigin (..)
  , EvaluatedExpressionBlock (..)
  , makeClosedExpressionBlock
  , evaluatedExpressionBlockSource
  , evaluatedExpressionBlockInputs
  , evaluatedExpressionBlockProviders
  , expressionBlockTypeValue
  , interpretedExpressionBlock
  , makeDeclarationExpressionValue
  , declarationExpressionTypeValue
  , interpretedDeclarationExpression
  , declarationModifierFunctionBody
  , parseNaturalFunctionBody
  , integerRangeFunctionBody
  , positiveInfinityValue
  , WithExpression
  , makeWithExpression
  , withExpressionOperands
  , withExpressionBody
  , attachExistentialDependentSum
  , dependentSumView
  , dependentSumElementType
  , orderedAtlasMapView
  , withOrderedAtlasMapView
  , withOrderedAtlasMapValues
  , CoalizedMapView (..)
  , withCoalizedMapView
  , interpretedCoalizedMapView
  , OrdinalIndexedFamily (..)
  , OrdinalIndexedProductFamily (..)
  , ordinalIndexedValueFamily
  , ordinalIndexedProductFamily
  , ordinalIndexedProductOfFamilies
  , withDependentSumAccess
  , withDependentSumReservationTarget
  , makeLazyMapValue
  , makeCheckedLazyMapValue
  , coalizeValue
  , coalizeMapMemberAt
  , syntaxCategoryTypeValue
  , SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  , isDeclarationExpressionTarget
  , isBlockCaptureTarget
  , functionAlternatives
  , isFunctionFamily
  , anyTypeValue
  , ordinalTypeValue
  , rangeTypeValue
  , valuedRangeTypeValue
  , functionSignature
  , callableFunction
  , interpretedFunction
  , InterpretedValue
  , ValuePresentation (..)
  , canonicalValueText
  , selectValuePresentation
  , renderValuePresentation
  , EvaluationIdentity
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , childEvaluationIdentity
  , DynamicScopeLabel (..)
  , ScopeActivation (..)
  , ScopeProtectionPolicy (..)
  , ScopeProtection (..)
  , Decision (..)
  , decideValueSubfederation
  , neverValue
  , interpretedScopeProtection
  , protectInterpretedValue
  , withoutScopeProtection
  , CanonicalResult (..)
  , InterpretedValueKind (..)
  , InterpretedMap
  , NamedMember (..)
  , PreparedDependentSlot (..)
  , PreparedDependentDeclaration (..)
  , preparedDeclarationCaptures
  , preparedDeclarationTemplate
  , DeclarationSourceWitness (..)
  , decideSourceWitnessEquality
  , ValueImageCollision (..)
  , ValueImageProofDecision (..)
  , RangeAccessPolicy (..)
  , SuperEllipsisRangeKind (..)
  , PrimitiveInsertionKey (..)
  , InsertionIdentity (..)
  , FunctionInverseEvidence (..)
  , FunctionInverseProof (..)
  , ValueImageDescriptor (..)
  , DeclarationValueImage (..)
  , DeclarationCanonicalEvidence (..)
  , DeclarationCanonicalWitness (..)
  , DeclarationNameSelector
  , DeclarationNameEvidence (..)
  , DisjointnessDecision (..)
  , decideFederationDisjointness
  , interpretedCanonicalValueWitness
  , interpretedFunctionInverse
  , withFunctionInverse
  , withCanonicalValueWitness
  , projectDeclarationSourceName
  , presentCanonicalValue
  , makeDeclarationCanonicalEvidence
  , declarationCanonicalInverse
  , requireProvedValueImage
  , singletonValueImage
  , finiteExhaustiveValueImage
  , BranchSlotInverter (..)
  , constantSlotInverter
  , captureSlotInverter
  , contextualItSlotInverter
  , assignmentSlotInverter
  , dependentArgumentSlotInverter
  , specificationSlotInverter
  , coalizationSlotInverter
  , argumentativeProductSlotInverter
  , orderedProductSlotInverter
  , stringTemplateSlotInverter
  , numericalSlotInverter
  , composeInverseSlotInverter
  , finalizeBranchSlotInverter
  , finalizeFunctionSlotInverter
  , finiteExhaustiveFunctionInverse
  , functionInverseAsBranchProof
  , BranchImageCandidate (..)
  , sumValueImages
  , decideDescriptorDisjointness
  , descriptorCodomain
  , superEllipsisRangeInverse
  , EvaluatedDependentDeclarationImplementation (..)
  , GenericNameFamily (..)
  , genericNameMember
  , genericNameIsPrivate
  , EvaluatedDependentDeclaration
  , EvaluatedDependentDeclarationBranch (..)
  , DependentDeclarationBranchApplication (..)
  , DependentDeclarationFamily (..)
  , makeDependentDeclarationBranchValue
  , dependentDeclarationBranchApplication
  , withDependentDeclarationFamily
  , NamedMapOrdinalProjection (..)
  , NamedMapOrdinalAvailability (..)
  , NamedMapProjection (..)
  , NamedMapView (..)
  , namedMapView
  , namedMapOrderType
  , namedMapMemberAt
  , namedMapOrdinalOrderType
  , namedMapOrdinalMemberAt
  , namedProjectionOrdinal
  , requireNamedOrdinalProjection
  , namedMapMemberByName
  , namedMapViewForValue
  , appendNamedMapViews
  , appendNamedMapOrdinals
  , appendNamedMapOrdinalAvailability
  , coalizeNamedMapView
  , coalizePreferredNamedMapView
  , withNamedMapView
  , InterpretingError (..)
  , FunctionFailure (..)
  , ModuleEvaluationFailure (..)
  , NamedAccessFailure (..)
  , NameOverlap (..)
  , DeclarationInjectivityFailure (..)
  , MapLengthFailure (..)
  , OverloadFailure (..)
  , overloadFailureIsAmbiguous
  , AtlasMapFederationOperation (..)
  , AtlasMapFederationRefutation (..)
  , AtlasMapFederationUncertainty (..)
  , naturalValue
  , integerValue
  , booleanValue
  , booleanTypeValue
  , eitherValue
  , optionalValue
  , optionalPresentType
  , justUnderlying
  , optionalUnderlying
  , nothingValue
  , isNothingValue
  , makeIdentifierExpression
  , charTypeValue
  , naturalLiteralTypeValue
  , listTypeValue
  , streamTypeValue
  , valueProducesIdentifiers
  , evaluatedStringNameImage
  , checkDistinctPairs
  , requireDisjointNameOverlap
  , stripOuterIdentifierValue
  , stripOuterIdentifierType
  , requireFiniteInteger
  , requireNaturalExponent
  , hasDecimalNameImage
  , ConstantNumericalOperation (..)
  , IntegerLimit (..)
  , integerLimitProjection
  , requireIntegerLimit
  , makeIntegerLimit
  , formulationValue
  , skipValue
  , addValues
  , subtractValues
  , plusValue
  , minusValue
  , multiplyValues
  , exponentiateValues
  , compareIntegerLimitValues
  , ordinalSumValues
  , ordinalProductValues
  , ordinalMinusValues
  , ordinalExponentValues
  , ordinalLTValues
  , ordinalLTEValues
  , ordinalGTValues
  , ordinalGTEValues
  , subfederationValues
  , requireValueSubfederation
  , equalValues
  , booleanAndValues
  , booleanOrValues
  , booleanNotValue
  , booleanCondition
  , boundedRangeValue
  , openPlusRangeValue
  , openMinusRangeValue
  , naturalRangeValue
  , naturalRangeUpwardsValue
  , valuedNaturalRangeValue
  , valuedNaturalRangeUpwardsValue
  , naturalTypeValue
  , integerRangeValue
  , integerRangeUpwardsValue
  , integerRangeDownwardsValue
  , valuedIntegerRangeValue
  , valuedIntegerRangeUpwardsValue
  , valuedIntegerRangeDownwardsValue
  , IntegerRangeKind (..)
  , integerLimitRangeValue
  , integerLimitRangeIsSubfederationOf
  , integerTypeValue
  , dependentArgumentTemplateTypeValue
  , identifierTemplateTypeValue
  , simpleIdentifierName
  , identifierUnderlyingValue
  , simpleIdentifierTypeValue
  , inferredIdentifierAssignmentValue
  , assignIdentifierValues
  , makeAtlasMap
  , makeAtlasMapPreservingSingleton
  , isEmptyMap
  , packPositionalArguments
  , packPositionalAggregate
  , unpackPositionalArguments
  , unpackPositionalArgumentsChecked
  , makeArgumentativeMap
  , makeArgumentativeMapPreservingSingleton
  , argumentativeMapMembers
  , argumentRows
  , overloadArgumentRows
  , functionArgumentValue
  , argumentPresentations
  , makeAtlasExpansion
  , concatenateValues
  , concatenateValuesWithEquivalenceView
  , mapLengthValue
  , ArgumentSchema
  , argumentSchemaFromValue
  , argumentSlotSchema
  , prepareDependentSlot
  , preparedDependentSlotArgumentSchema
  , preparedDependentSlotsArgumentSchema
  , PreparedDependentSlotApplication (..)
  , prepareDependentSlotApplication
  , prepareDependentSlotWitnesses
  , orderedArgumentSchema
  , unorderedArgumentSchema
  , concatenatedArgumentSchema
  , projectedArgumentSchema
  , argumentSchemaBindings
  , argumentSchemaDomain
  , argumentSchemaBodyDomain
  , argumentSchemaBodyValues
  , argumentSchemaPositionalDomain
  , argumentSchemaVariadicElementType
  , argumentSchemaValuesComplete
  , optionalArgumentSlot
  , argumentValuesComplete
  , suppliedArgumentValue
  , foliageArgumentValuesComplete
  , compileParameters
  , compileParametersWithGenerics
  , compileDependentParameter
  , parameterBindings
  , parameterDomain
  , parameterPositionalDomain
  , prepareArguments
  , matchArguments
  , selectFunctionCandidate
  , GenericArgumentBinder
  , genericArgumentBinderPosition
  , genericArgumentBinderName
  , genericArgumentBinderOptional
  , overloadArgumentSchemaComplete
  , overloadArgumentSchemaCompleteWithGenerics
  , overloadArgumentSchemaCompleteWithTrustedGenerics
  , argumentSchemaHasInferredGenerics
  , argumentSchemaInferredGenericNames
  , argumentSchemaValidationArgument
  , overloadValues
  , safeOverloadValues
  , overloadValuesComplete
  , namedAccessValue
  , accessValues
  , validateFunctionInput
  , specifyValues
  , specifyDependentSumElement
  , contextuallySpecifyValues
  , IdentifierNameDisjointness (..)
  , identifierNameDisjointness
  , identifierNameImage
  , interpretedValueKind
  , interpretedValuePresentation
  , withValuePresentation
  , interpretedStringTemplate
  , interpretedNamedMapView
  , interpretedDependentDeclarationFamily
  , interpretedDatraType
  , interpretedValueHasTotalMap
  , interpretedTypeIsTotal
  , interpretedCanonicalResult
  , interpretedSemanticResult
  , valuesProveEqual
  , decideValueEquality
  , withCanonicalValueName
  , interpretedExplicitOrdinal
  , interpretedSpecificationSourceValue
  , interpretedSpecificationValues
  , interpretedAssignmentValues
  , interpretedFederationSpecificationBranches
  , interpretedFederationSpecificationSourceValue
  , interpretedInteger
  , interpretedFormulationLevel
  , interpretedRangeDescription
  , interpretedMap
  , interpretedMapPageCardinality
  , interpretedMapFinalOrderType
  , interpretedMapValueAt
  , interpretedMapValueAtChecked
  , finiteMapValuesChecked
  , decideClosedPublicResultContract
  ) where

import Evaluation.Error
  ( AtlasMapFederationOperation (..)
  , AtlasMapFederationRefutation (..)
  , AtlasMapFederationUncertainty (..)
  , DeclarationInjectivityFailure (..)
  , FunctionFailure (..)
  , InterpretedValueKind (..)
  , InterpretingError (..)
  , MapLengthFailure (..)
  , ModuleEvaluationFailure (..)
  , NamedAccessFailure (..)
  , NameOverlap (..)
  , OverloadFailure (..)
  , overloadFailureIsAmbiguous
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Access (accessValues, namedAccessValue)
import Evaluation.Construction
  ( makeIdentifierExpression
  , makeFormulation
  , makeSkip
  , makeNatural
  , makeInteger
  )
import Evaluation.Coalization (coalizeMapMemberAt, coalizeValue)
import Evaluation.SyntaxCapture
  ( SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  , isDeclarationExpressionTarget
  , isBlockCaptureTarget
  )
import Evaluation.Boolean
  ( booleanAndValues
  , booleanCondition
  , booleanNotValue
  , booleanOrValues
  , equalValues
  , subfederationValues
  , makeBoolean
  , makeBooleanType
  )
import Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  , makeEitherValue
  )
import Evaluation.ValueImage
  ( projectDeclarationSourceName
  , presentCanonicalValue
  , makeDeclarationCanonicalEvidence
  , declarationCanonicalInverse
  , requireProvedValueImage
  , singletonValueImage
  , finiteExhaustiveValueImage
  , BranchSlotInverter (..)
  , constantSlotInverter
  , captureSlotInverter
  , contextualItSlotInverter
  , assignmentSlotInverter
  , dependentArgumentSlotInverter
  , specificationSlotInverter
  , coalizationSlotInverter
  , argumentativeProductSlotInverter
  , orderedProductSlotInverter
  , stringTemplateSlotInverter
  , numericalSlotInverter
  , composeInverseSlotInverter
  , finalizeBranchSlotInverter
  , finalizeFunctionSlotInverter
  , finiteExhaustiveFunctionInverse
  , functionInverseAsBranchProof
  , BranchImageCandidate (..)
  , sumValueImages
  , decideDescriptorDisjointness
  , descriptorCodomain
  , superEllipsisRangeInverse
  )
import Evaluation.FunctionArguments
  ( compileParameters
  , compileParametersWithGenerics
  , compileDependentParameter
  , matchArguments
  , parameterBindings
  , parameterDomain
  , parameterPositionalDomain
  , prepareArguments
  , selectFunctionCandidate
  )
import Evaluation.Arguments
  ( argumentativeMapMembers
  , argumentPresentations
  , argumentRows
  , functionArgumentValue
  , makeArgumentativeMap
  , makeArgumentativeMapPreservingSingleton
  , overloadArgumentRows
  , packPositionalAggregate
  , packPositionalArguments
  , requireArgumentPage
  , unpackPositionalArguments
  , unpackPositionalArgumentsChecked
  )
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Optional
  ( justUnderlying
  , isNothingValue
  , makeNothing
  , makeOptionalValue
  , optionalPresentType
  , optionalUnderlying
  )
import Evaluation.Specification.Composition (evaluatedStringNameImage)
import Evaluation.Presentation
  ( canonicalValueText
  , selectValuePresentation
  , renderValuePresentation
  )
import Evaluation.IdentifierErasure
  ( stripOuterIdentifierValue
  , stripOuterIdentifierType
  )
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook (..))
import DatraTypes.ClosedExpression
  ( ClosedExpression
  , makeClosedExpression
  , closedExpressionCapturedDeclarations
  , closedExpressionBody
  )
import DatraLanguage.AST (Expression, SimpleIdentifierString (SimpleIdentifierString))
import DatraTypes.FunctionSource
  ( FunctionSource
  , makeFunctionSource
  , makeBlockFunctionSource
  , parseNaturalFunctionSource
  , integerRangeFunctionSource
  , contextualFunctionSource
  , applyFunctionSource
  , specifyFunctionSource
  , functionSourcePresentation
  , functionSourceClosedExpression
  , functionSourceClosedBlock
  )
import Evaluation.TypeFamily.DeclarationExpression (declarationModifierFunctionBody)
import DatraTypes.ExpressionBlock
  ( ExpressionBlock
  , expressionBlockBodyDeclarations
  , expressionBlockCapturedDeclarations
  , expressionBlockYieldedExpression
  , makeExpressionBlock
  )
import DatraTypes.WithExpression
  ( WithExpression
  , makeWithExpression
  , withExpressionOperands
  , withExpressionBody
  )
import BooleanType qualified
import Evaluation.Map
  ( concatenateValues
  , concatenateValuesWithEquivalenceView
  , isEmptyMap
  , makeAtlasExpansion
  , makeAtlasMap
  , makeAtlasMapPreservingSingleton
  )
import Evaluation.Overload
  ( ArgumentSchema
  , GenericArgumentBinder
  , genericArgumentBinderPosition
  , genericArgumentBinderName
  , genericArgumentBinderOptional
  , argumentSchemaFromValue
  , argumentSchemaBindings
  , argumentSchemaDomain
  , argumentSchemaBodyDomain
  , argumentSchemaBodyValues
  , argumentSchemaPositionalDomain
  , argumentSchemaVariadicElementType
  , argumentSchemaValuesComplete
  , optionalArgumentSlot
  , argumentValuesComplete
  , suppliedArgumentValue
  , foliageArgumentValuesComplete
  , argumentSlotSchema
  , prepareDependentSlot
  , preparedDependentSlotArgumentSchema
  , preparedDependentSlotsArgumentSchema
  , PreparedDependentSlotApplication (..)
  , prepareDependentSlotApplication
  , prepareDependentSlotWitnesses
  , concatenatedArgumentSchema
  , projectedArgumentSchema
  , orderedArgumentSchema
  , overloadArgumentSchemaComplete
  , overloadArgumentSchemaCompleteWithGenerics
  , overloadArgumentSchemaCompleteWithTrustedGenerics
  , argumentSchemaHasInferredGenerics
  , argumentSchemaInferredGenericNames
  , argumentSchemaValidationArgument
  , overloadValues
  , safeOverloadValues
  , overloadValuesComplete
  , unorderedArgumentSchema
  )
import Evaluation.Numerical
  ( addValues
  , compareIntegerLimitValues
  , ConstantNumericalOperation (..)
  , hasDecimalNameImage
  , IntegerLimit (..)
  , integerLimitProjection
  , makeIntegerLimit
  , requireIntegerLimit
  , requireFiniteInteger
  , requireNaturalExponent
  , subtractValues
  , plusValue
  , minusValue
  , exponentiateValues
  , multiplyValues
  )
import Evaluation.Ordinal
  ( ordinalSumValues
  , ordinalProductValues
  , ordinalMinusValues
  , ordinalExponentValues
  , ordinalLTValues
  , ordinalLTEValues
  , ordinalGTValues
  , ordinalGTEValues
  )
import Evaluation.Range
  ( boundedRangeValue
  , naturalTypeValue
  , integerRangeValue
  , integerRangeUpwardsValue
  , integerRangeDownwardsValue
  , valuedIntegerRangeValue
  , valuedIntegerRangeUpwardsValue
  , valuedIntegerRangeDownwardsValue
  , integerTypeValue
  , naturalRangeUpwardsValue
  , naturalRangeValue
  , openMinusRangeValue
  , openPlusRangeValue
  , valuedNaturalRangeUpwardsValue
  , valuedNaturalRangeValue
  )
import Evaluation.LimitRange
  ( IntegerRangeKind (..)
  , IntegerRangeEndpoint (..)
  , RangeDirection (..)
  , RangeTarget (..)
  , integerLimitRangeValue
  , integerLimitRangeForTarget
  , recoverIntegerLimitRange
  , integerLimitRangeIsSubfederationOf
  )
import Evaluation.Length (mapLengthValue)
import Evaluation.Identifier
  ( dependentArgumentTemplateTypeValue
  , identifierTemplateTypeValue
  , simpleIdentifierName
  , identifierUnderlyingValue
  , simpleIdentifierTypeValue
  , inferredIdentifierAssignmentValue
  , valueProducesIdentifiers
  )
import Evaluation.OrdinalIndexedFamily
  ( OrdinalIndexedFamily (..)
  , OrdinalIndexedProductFamily (..)
  , ordinalIndexedValueFamily
  , ordinalIndexedProductFamily
  , ordinalIndexedProductOfFamilies
  )
import Evaluation.Specification
  ( assignIdentifierValues
  , contextuallySpecifyValues
  , validateFunctionInput
  , specifyValues
  )
import Evaluation.Specification.Subfederation
  ( decideValueSubfederation
  , IdentifierNameDisjointness (..)
  , identifierNameDisjointness
  , identifierNameImage
  , requireValueSubfederation
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.ResultContract
  ( decideClosedPublicResultContract )
import Evaluation.Value
  ( SyntaxCategory (..)
  , DatraType
  , PreparedFunctionArgument (..)
  , EvaluatedFunction (..)
  , EvaluatedFunctionInvocation (..)
  , DependentSumStructure (..)
  , functionSyntaxEquivalent
  , makeFunctionValue
  , withFunctionSyntax
  , makePrimitiveFunctionBody
  , interpretedFunctionBody
  , makeExpressionBlockValue
  , makeEvaluatedExpressionBlockValue
  , EvaluatedExpressionBlockClosure (..)
  , EvaluatedExpressionBlockOrigin (..)
  , EvaluatedExpressionBlock (..)
  , makeClosedExpressionBlock
  , evaluatedExpressionBlockSource
  , evaluatedExpressionBlockInputs
  , evaluatedExpressionBlockProviders
  , expressionBlockTypeValue
  , interpretedExpressionBlock
  , makeDeclarationExpressionValue
  , declarationExpressionTypeValue
  , interpretedDeclarationExpression
  , ValueForm (..)
  , EvaluatedEither (..)
  , InterpretedValueTotality (..)
  , InterpretedValueLength (..)
  , InsertionCapability (..)
  , InterpretedAtlasMapFederationPrimitive (..)
  , ValueSemantics (..)
  , emptyInterpretedMap
  , interpretedForm
  , makeInterpretedValue
  , structuralDatraType
  , makeListDependentSumValue
  , makeStreamDependentSumValue
  , attachExistentialDependentSum
  , dependentSumView
  , dependentSumElementType
  , orderedAtlasMapView
  , withOrderedAtlasMapView
  , withOrderedAtlasMapValues
  , CoalizedMapView (..)
  , withCoalizedMapView
  , interpretedCoalizedMapView
  , withDependentSumAccess
  , withDependentSumReservationTarget
  , makeLazyMapValue
  , makeCheckedLazyMapValue
  , syntaxCategoryTypeValue
  , functionAlternatives
  , isFunctionFamily
  , anyTypeValue
  , ordinalTypeValue
  , rangePrimitiveTypeValue
  , rangeTypeValue
  , valuedRangeTypeValue
  , functionSignature
  , callableFunction
  , interpretedFunction
  , CanonicalResult (..)
  , InterpretedMap
  , InterpretedValue
  , ValuePresentation (..)
  , NamedMember (..)
  , PreparedDependentSlot (..)
  , PreparedDependentDeclaration (..)
  , preparedDeclarationCaptures
  , preparedDeclarationTemplate
  , DeclarationSourceWitness (..)
  , decideSourceWitnessEquality
  , ValueImageCollision (..)
  , ValueImageProofDecision (..)
  , RangeAccessPolicy (..)
  , SuperEllipsisRangeKind (..)
  , PrimitiveInsertionKey (..)
  , InsertionIdentity (..)
  , FunctionInverseEvidence (..)
  , FunctionInverseProof (..)
  , ValueImageDescriptor (..)
  , DeclarationValueImage (..)
  , DeclarationCanonicalEvidence (..)
  , DeclarationCanonicalWitness (..)
  , DeclarationNameSelector
  , DeclarationNameEvidence (..)
  , EvaluatedDependentDeclarationImplementation (..)
  , GenericNameFamily (..)
  , genericNameMember
  , genericNameIsPrivate
  , EvaluatedDependentDeclaration
  , EvaluatedDependentDeclarationBranch (..)
  , DependentDeclarationBranchApplication (..)
  , DependentDeclarationFamily (..)
  , makeDependentDeclarationBranchValue
  , dependentDeclarationBranchApplication
  , withDependentDeclarationFamily
  , NamedMapOrdinalProjection (..)
  , NamedMapOrdinalAvailability (..)
  , NamedMapProjection (..)
  , NamedMapView (..)
  , namedMapView
  , namedMapOrderType
  , namedMapMemberAt
  , namedMapOrdinalOrderType
  , namedMapOrdinalMemberAt
  , namedProjectionOrdinal
  , requireNamedOrdinalProjection
  , namedMapMemberByName
  , namedMapViewForValue
  , appendNamedMapViews
  , appendNamedMapOrdinals
  , appendNamedMapOrdinalAvailability
  , coalizeNamedMapView
  , coalizePreferredNamedMapView
  , withNamedMapView
  , EvaluationIdentity
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , childEvaluationIdentity
  , DynamicScopeLabel (..)
  , ScopeActivation (..)
  , ScopeProtectionPolicy (..)
  , ScopeProtection (..)
  , neverValue
  , interpretedScopeProtection
  , protectInterpretedValue
  , withoutScopeProtection
  , interpretedCanonicalResult
  , interpretedSemanticResult
  , valuesProveEqual
  , decideValueEquality
  , interpretedValuePresentation
  , interpretedCanonicalValueWitness
  , interpretedFunctionInverse
  , withFunctionInverse
  , withValuePresentation
  , withCanonicalValueName
  , withCanonicalValueWitness
  , interpretedNamedMapView
  , interpretedDependentDeclarationFamily
  , withSpecificationTargetEvidence
  , interpretedDatraType
  , interpretedExplicitOrdinal
  , interpretedSpecificationSourceValue
  , interpretedSpecificationValues
  , interpretedAssignmentValues
  , interpretedFederationSpecificationBranches
  , interpretedFederationSpecificationSourceValue
  , interpretedInteger
  , interpretedFormulationLevel
  , interpretedMap
  , interpretedMapPageCardinality
  , interpretedMapFinalOrderType
  , interpretedMapValueAt
  , interpretedMapValueAtChecked
  , interpretedRangeDescription
  , interpretedValueHasTotalMap
  , interpretedTypeIsTotal
  , interpretedValueKind
  , interpretedStringTemplate
  )
import Numeric.Natural (Natural)
import DatraOrdinal
  ( addOrdinals
  , finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , ordinalLT
  , omega
  )
import MapOperators.OrderedAtlasMap
  ( OrdinalOrderedValues (..)
  , appendOrdinalOrderedValues
  , emptyOrdinalOrderedValues
  , singletonOrdinalOrderedValues
  )

naturalValue :: Natural -> InterpretedValue
naturalValue = makeNatural

integerValue :: Integer -> InterpretedValue
integerValue = makeInteger

booleanValue :: Bool -> InterpretedValue
booleanValue value =
  makeBoolean
    (if value then BooleanType.DatraTrue else BooleanType.DatraFalse)

booleanTypeValue :: Either InterpretingError InterpretedValue
booleanTypeValue = makeBooleanType

eitherValue
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
eitherValue = makeEitherValue

optionalValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
optionalValue = makeOptionalValue

nothingValue :: InterpretedValue
nothingValue = makeNothing

charTypeValue :: InterpretedValue
charTypeValue = Strings.charTypeValue

naturalLiteralTypeValue :: InterpretedValue
naturalLiteralTypeValue = Strings.naturalLiteralTypeValue

parseNaturalFunctionBody :: Either InterpretingError InterpretedValue
parseNaturalFunctionBody = Strings.parseNaturalFunctionBody <$> naturalTypeValue

checkDistinctPairs :: Monad m => (a -> a -> m ()) -> [a] -> m ()
checkDistinctPairs _ [] = pure ()
checkDistinctPairs check (first : rest) = do
  mapM_ (check first) rest
  checkDistinctPairs check rest

requireDisjointNameOverlap
  :: (Expression, Expression)
  -> Decision (Maybe String)
  -> Either InterpretingError ()
requireDisjointNameOverlap providers decision = case decision of
  DecisionRefuted -> Right ()
  DecisionProved name -> Left (OverlappingNames (NameOverlap name (Just providers)))
  DecisionUndecidable -> Left (OverlappingNames (NameOverlap Nothing (Just providers)))

positiveInfinityValue :: InterpretedValue
positiveInfinityValue = makeIntegerLimit PositiveInfinity

integerRangeFunctionBody :: IntegerRangeKind -> InterpretedValue
integerRangeFunctionBody kind =
  withFunctionInverse inverseProof
    (makePrimitiveFunctionBody (integerRangeFunctionSource kind) applyRange)
  where
    applyRange argument = case extractRangeInputs argument of
      Just (origin, second) ->
        integerLimitRangeForTarget kind origin (classifyRangeTarget second)
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    extractRangeInputs value = case unpackPositionalArguments 2 value of
      Just [origin, second] ->
        Just (snd (suppliedArgumentValue origin), snd (suppliedArgumentValue second))
      _ -> Nothing
    classifyRangeTarget value = case interpretedSemanticResult value of
      CanonicalIdentifierExpression "up" -> DirectionalRangeTarget RangeUpwards
      CanonicalIdentifierExpression "down" -> DirectionalRangeTarget RangeDownwards
      _ -> BoundedRangeTarget value
    directionValue RangeUpwards = makeIdentifierExpression (SimpleIdentifierString "up")
    directionValue RangeDownwards = makeIdentifierExpression (SimpleIdentifierString "down")
    endpointValue (IntegerRangeBounded limit) = makeIntegerLimit limit
    endpointValue (IntegerRangeDirectional direction) = directionValue direction
    inverseProof = Right (FunctionInverseProved FunctionInverseEvidence
      { inverseInsertionId = PrimitiveInsertionId (IntegerRangeInsertionKey kind)
      , inverseCodomain = rangePrimitiveTypeValue kind
      , inverseRecoverInput = \probe -> case recoverIntegerLimitRange kind probe of
          Nothing -> Right DecisionRefuted
          Just (origin, endpoint) ->
            Right (DecisionProved (packPositionalArguments
              [ makeInteger origin
              , endpointValue endpoint
              ]))
      , inverseApplyInput = applyRange
      })

-- | A semantic recursive-list fixed point. The language layer supplies the
-- canonical source of the evaluated @fun@ expression; this semantic helper
-- has no knowledge of surface binders or standard-library names.
listTypeValue :: InterpretedValue -> InterpretedValue
listTypeValue elementType = value
  where
    value = withDependentSumAccess project
      (makeListDependentSumValue elementType staticTarget validate)
    staticTarget = makeLazyMapValue omega (const (Just elementType))
    project insertion =
      case interpretedValueKind insertion of
        NaturalValueKind -> Right elementType
        _ -> Right value
    validate source = do
      case interpretedForm source of
        NonEmptyStringForm _ -> validateMembers source
        _ | Just lang <- Strings.stringLanguageOf source
          , not (isEmptyMap source) -> validateStringFederation source lang
        _ -> case interpretedValueKind source of
          MapValueKind -> validateMembers source
          _ -> case interpretedCoalizedMapView source of
            Just view -> validateMembers (coalizedMapOrdinalValue view)
            -- Atlas normalization erases a singleton sequence, so @T; ()@ is
            -- represented by the element itself.  This is the one-element fibre
            -- of the same recursive list, not a separate special case in source.
            Nothing -> () <$ specifyDependentSumElement source elementType
      pure source
    validateStringFederation source lang
      | Strings.langIsSubset lang Strings.langEmptyString == DecisionProved () = pure ()
      | decideValueSubfederation Strings.charTypeValue elementType == DecisionProved () = pure ()
      | decideValueSubfederation source elementType == DecisionProved () = pure ()
      | otherwise =
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    validateMembers source = do
      count <- maybe
        (Left (FunctionEvaluationFailed
          NoApplicableFunctionAlternative))
        Right
        (naturalAtOrdinal
          (interpretedMapFinalOrderType (interpretedMap source)))
      mapM_ (validateAt source) (naturalsBelow count)
    validateAt source position = do
      member <- requireArgumentPage (interpretedMap source) position
      () <$ specifyDependentSumElement member elementType

-- | A semantic nonempty stream fixed point. Unlike a finite recursive list,
-- a stream has exactly the natural positions and validates each element only
-- when that position is demanded. This preserves type checking without
-- attempting to traverse an infinite source during specification.
streamTypeValue :: InterpretedValue -> InterpretedValue
streamTypeValue elementType = value
  where
    value = withDependentSumAccess project
      (makeStreamDependentSumValue elementType staticTarget validate)
    staticTarget = makeLazyMapValue omega (const (Just elementType))
    project insertion =
      case interpretedValueKind insertion of
        NaturalValueKind -> Right elementType
        _ -> Right value
    validate source
      | interpretedValueKind sourceView == MapValueKind
      , interpretedMapFinalOrderType sourceMap == omega =
          Right (withCoalizedMapView checkedView source)
      | otherwise =
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      where
        sourceView
          | interpretedValueKind source == MapValueKind = source
          | otherwise = maybe source coalizedMapOrdinalValue
              (interpretedCoalizedMapView source)
        sourceMap = interpretedMap sourceView
        checkedMap = makeCheckedLazyMapValue omega $ \position -> do
          selected <- interpretedMapValueAtChecked sourceMap position
          traverse
            (\member -> member <$ specifyDependentSumElement member elementType)
            selected
        checkedView = case interpretedNamedMapView sourceView of
          Just named -> withNamedMapView named checkedMap
          Nothing -> checkedMap

-- | Recursive homogeneous collections retain each original value after type
-- checking. Identifier values additionally have an ordinary structural map
-- view containing their canonical name, payload, and transparent metadata;
-- use that existing view for tuple-shaped element schemas without replacing
-- the identifier value returned to Datra.
specifyDependentSumElement
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyDependentSumElement source target =
  if interpretedValueKind source == DependentArgumentTypeValueKind
    then do
      sourceView <- structuralMapView source
      let schema = argumentSchemaFromValue target
      _ <- argumentSchemaValuesComplete schema sourceView
      let evidenced = withSpecificationTargetEvidence target source
      pure (case namedFields schema sourceView of
        Just fields -> withNamedMapView fields evidenced
        Nothing -> evidenced)
    else specifyValues source target
  where
    namedFields schema value = do
      let names = map fst (argumentSchemaBindings schema)
          nameValues = foldl
            appendOrdinalOrderedValues
            emptyOrdinalOrderedValues
            (map singletonOrdinalOrderedValues names)
      if null names
        then Nothing
        else Just (viewFor nameValues (interpretedMap value))

    viewFor names values = NamedMapView (NamedMapProjection
      (Right ordinalProjection) (Right (NamedMapOrdinalAvailable ordinalProjection)) selectMember)
      where
        orderType = ordinalOrderedValuesOrderType names
        ordinalProjection = NamedMapOrdinalProjection orderType memberAt
        memberAt position = case ordinalOrderedValueAt names position of
          Nothing -> Right Nothing
          Just name -> fmap
            (fmap (NamedMember name . simpleIdentifierTypeValue name))
            (interpretedMapValueAtChecked values position)
        selectMember name = seek (finiteOrdinal 0)
          where
            seek position
              | not (position `ordinalLT` orderType) = Right Nothing
              | not (position `ordinalLT` interpretedMapFinalOrderType values) = Right Nothing
              | Just name == ordinalOrderedValueAt names position =
                  Right (Just (memberAt position >>=
                    maybe (Left (NamedAccessFailed (NamedFieldNotFound name))) Right))
              | otherwise = seek (addOrdinals position (finiteOrdinal 1))

    structuralMapView value = do
      count <- maybe
        (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        Right
        (naturalAtOrdinal orderType)
      members <- traverse memberAt (naturalsBelow count)
      pure (makeAtlasMap 2 members)
      where
        sourceMap = interpretedMap value
        orderType = interpretedMapFinalOrderType sourceMap
        memberAt = requireArgumentPage sourceMap

formulationValue :: Natural -> InterpretedValue
formulationValue = makeFormulation

skipValue :: InterpretedValue
skipValue = makeSkip
