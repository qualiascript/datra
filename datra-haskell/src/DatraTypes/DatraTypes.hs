-- | Public semantic boundary between Datra syntax and evaluated values.
--
-- AST traversal belongs to the application interpreter. Type coercion,
-- checked construction, canonicalization, access validation, and their
-- strongly typed failures belong here.
module DatraTypes
  ( SyntaxCategory (..)
  , NamePrivacy (..)
  , BinderName
  , makeBinderName
  , binderNameLanguage
  , binderNamePrivacy
  , binderNameDiagnosticLabel
  , binderNameMatchesReference
  , binderNameAdmitsSupplied
  , binderNamesOverlap
  , binderNameTypeValue
  , requirePublicOptionalBinder
  , SlotNameRequirement (..)
  , NamedSlotBinding
  , makeNamedSlotBinding
  , requiredNamedSlotBinding
  , namedSlotBinder
  , namedSlotRequirement
  , namedSlotIsOptional
  , namedSlotIsPrivate
  , foldNamedSlotBinding
  , SlotBinding (..)
  , slotBindingNamed
  , requiredSlotBinding
  , slotBindingName
  , slotBindingIsOptional
  , slotBindingIsPrivate
  , evaluateIdentifierHead
  , classifyEvaluatedIdentifierHead
  , evaluateStaticIdentifierName
  , GenericBinderTag
  , GenericBinderIndex
  , ParameterSlotTag
  , ParameterSlotIndex
  , MatchedNamedBinding (..)
  , MatchedArgumentBindings (..)
  , PreparedFunctionArgument (..)
  , EvaluatedFunctionInvocation (..)
  , PrimitiveFunctionBodyKind (..)
  , FunctionBodyIdentity
  , makeClosedBlockBody
  , makePrimitiveFunctionBodyIdentity
  , opaqueFunctionBodyIdentity
  , functionBodyClosedBlock
  , functionBodyHasEqualityEvidence
  , FunctionInvoker
  , FunctionKind (..)
  , EvaluatedFunction (..)
  , functionIsValue
  , functionIsSignature
  , functionInvoker
  , functionValidatesResult
  , functionBodyIdentity
  , functionClosedBlock
  , functionHasEqualityEvidence
  , functionSignatureExpression
  , CompiledTemplateResult
  , NonEmptyStringLang
  , NativeDeclarationHook (..)
  , functionSyntaxEquivalent
  , makeFunctionValue
  , withFunctionSyntax
  , interpretedFunctionBody
  , ExpressionBlock
  , makeExpressionBlock
  , expressionBlockCapturedDeclarations
  , expressionBlockBodyDeclarations
  , expressionBlockResultExpression
  , makeExpressionBlockValue
  , makeEvaluatedExpressionBlockValue
  , EvaluatedExpressionBlockClosure
  , makeExpressionBlockClosure
  , blockClosureSource
  , blockClosureInputs
  , blockClosureProviders
  , BlockScopes (..)
  , blockDeclarationsScope
  , blockResultScope
  , EvaluatedExpressionBlockOrigin
  , makeExpressionBlockOrigin
  , blockOriginScopes
  , blockOriginDeclarations
  , blockOriginResult
  , EvaluatedExpressionBlock
  , makeLiveExpressionBlock
  , makeClosedExpressionBlock
  , foldEvaluatedExpressionBlock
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
  , RangeDirectionTokens (..)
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
  , CoalizedMapView (..)
  , withCoalizedMapView
  , interpretedCoalizedMapView
  , OrdinalFamily (..)
  , OrdinalIndexedFamily
  , OrdinalIndexedProductFamily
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
  , presentValueWith
  , selectValuePresentation
  , renderValuePresentation
  , EvaluationIdentity
  , IdentityFork ((:&))
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , forkIdentities
  , slotEvaluationIdentity
  , indexedEvaluationIdentities
  , DynamicScopeLabel (..)
  , ScopeActivation (..)
  , ScopeProtectionPolicy (..)
  , ScopeProtection (..)
  , Decision (..)
  , decisionProved
  , decisionNotRefuted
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
  , preparedDependentSlotName
  , preparedDependentSlotOptional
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
  , clearDeclarationCanonicalEvidence
  , DisjointnessDecision (..)
  , decideFederationDisjointness
  , interpretedCanonicalValueWitness
  , interpretedFunctionInverse
  , withFunctionInverse
  , withCanonicalValueWitness
  , projectDeclarationSourceName
  , projectDeclarationBranchText
  , projectDeclarationBranchDescriptor
  , presentCanonicalValue
  , canonicalRecoverValue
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
  , EvaluatedDependentDeclarationBranch (..)
  , DependentDeclarationBranchApplication (..)
  , LazyMember (demandNamedMember)
  , lazyMember
  , mapLazyMember
  , NamedNamespace
  , OrdinalMemberProjection
  , OrdinalAvailability
  , DeclarationFamilyEnumeration
  , DependentDeclarationFamily
  , makeDependentDeclarationBranchValue
  , dependentDeclarationBranchApplication
  , withDependentDeclarationFamily
  , emptyNamedNamespace
  , singletonNamedNamespace
  , namedNamespaceFromSelector
  , mapNamedNamespace
  , selectNamedNamespaceMember
  , namedNamespaceIsEmpty
  , langFiniteKeysOverlapping
  , namedNamespaceMatchingKeys
  , appendNamedNamespaces
  , unionNamedNamespaces
  , ordinalProjection
  , singletonOrdinalProjection
  , ordinalAvailable
  , ordinalUnavailable
  , requireOrdinalAvailable
  , appendOrdinalAvailability
  , makeDeclarationFamilyEnumeration
  , unavailableDeclarationFamilyEnumeration
  , combineDeclarationFamilyEnumerations
  , emptyDependentDeclarationFamily
  , valueDeclarationFamily
  , declarationGroupFamily
  , indexedDeclarationFamily
  , dependentDeclarationFamilyDeclarations
  , dependentDeclarationFamilyNamespace
  , dependentDeclarationFamilyEnumeration
  , mapDependentDeclarationFamily
  , appendDependentDeclarationFamilies
  , unionDependentDeclarationFamilies
  , coalizeDependentDeclarationFamily
  , InterpretingError (..)
  , FunctionFailure (..)
  , ModuleEvaluationFailure (..)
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
  , makeIdentifierExpressionFromString
  , identifierExpressionLang
  , identifierValueFromStringValue
  , identifierMember
  , identifierIsPrivate
  , requireNonPrivateOptionalName
  , charTypeValue
  , naturalLiteralTypeValue
  , listTypeValue
  , streamTypeValue
  , checkDistinctPairs
  , requireDisjointNameOverlap
  , stripOuterIdentifierValue
  , requireFiniteInteger
  , requireNaturalExponent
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
  , identifierTypeValue
  , DeclarationHeadRule
  , DeclarationBodyRule
  , constantHeadRule
  , dependentHeadRule
  , constantBodyRule
  , dependentBodyRule
  , DeclarationSlotView (..)
  , declarationSlotView
  , makeDependentDeclarationValue
  , makeAssignedDeclarationValue
  , namedSlotTypeValue
  , namedSlotAssignedValue
  , evaluatedIdentifierNameAndUnderlying
  , identifierNameLang
  , identifierUnderlyingValue
  , AtlasPageCountTag
  , AtlasPageCount
  , emptyAtlasPages
  , singleAtlasPage
  , flatAtlasPages
  , nestAtlasPages
  , isEmptyPages
  , isFlatAtlasPages
  , atlasPageCount
  , FormulationLevelTag
  , FormulationLevel
  , dotFormulationLevel
  , naturalFormulationLevel
  , isNaturalFormulationLevel
  , formulationLevelFromNatural
  , formulationLevelNumber
  , emptyAtlasMap
  , makeFlatAtlasMap
  , makeFlatAtlasMapPreservingSingleton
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
  , mapLengthValue
  , ArgumentSchema
  , CompiledOrdinarySlot (..)
  , argumentSchemaFromValue
  , extractSlotFromValue
  , argumentSlotSchema
  , argumentSchemaOrdinarySlots
  , prepareDependentSlot
  , preparedDependentSlotArgumentSchema
  , preparedDependentSlotExpectedType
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
  , argumentValuesComplete
  , suppliedArgumentValue
  , compileParameters
  , compileParametersWithGenerics
  , parameterBindings
  , parameterDomain
  , parameterPositionalDomain
  , prepareArguments
  , matchArguments
  , selectFunctionCandidate
  , GenericArgumentBinder
  , genericArgumentBinderPosition
  , genericArgumentBinderName
  , overloadArgumentSchemaComplete
  , overloadArgumentSchemaCompleteWithTrustedGenerics
  , argumentSchemaHasInferredGenerics
  , argumentSchemaInferredGenericPositions
  , argumentSchemaValidationArgument
  , splitGenericPrefix
  , overloadValues
  , safeOverloadValues
  , overloadValuesComplete
  , accessValues
  , validateFunctionInput
  , specifyValues
  , specifyDependentSumElement
  , contextuallySpecifyValues
  , interpretedValueKind
  , interpretedStringTemplate
  , interpretedDependentDeclarationFamily
  , interpretedValueHasTotalMap
  , uniqueInhabitant
  , requireNonSingletonTypeAnnotation
  , interpretedCanonicalResult
  , interpretedSemanticResult
  , valuesProveEqual
  , decideValueEquality
  , interpretedExplicitOrdinal
  , interpretedSpecificationSourceValue
  , interpretedSpecificationValues
  , interpretedFederationSpecificationBranches
  , interpretedFederationSpecificationSourceValue
  , interpretedInteger
  , interpretedFormulationLevel
  , interpretedRangeDescription
  , interpretedMap
  , interpretedMapPageCount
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
  , NameOverlap (..)
  , checkDistinctPairs
  , requireDisjointNameOverlap
  , OverloadFailure (..)
  , overloadFailureIsAmbiguous
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Access (accessValues)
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
  , projectDeclarationBranchText
  , projectDeclarationBranchDescriptor
  , presentCanonicalValue
  , canonicalRecoverValue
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
import Evaluation.Presentation
  ( canonicalValueText
  , presentValueWith
  , selectValuePresentation
  , renderValuePresentation
  )
import DatraTypes.NativeDeclarationHook (NativeDeclarationHook (..))
import Evaluation.Namespace
import Evaluation.TypeFamily.DeclarationExpression (declarationModifierFunctionBody)
import DatraTypes.ExpressionBlock
  ( ExpressionBlock
  , expressionBlockBodyDeclarations
  , expressionBlockCapturedDeclarations
  , expressionBlockResultExpression
  , makeExpressionBlock
  )
import DatraTypes.FunctionType
  ( GenericBinderTag
  , GenericBinderIndex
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
  , emptyAtlasMap
  , isEmptyMap
  , makeAtlasExpansion
  , makeAtlasMap
  , makeAtlasMapPreservingSingleton
  , makeFlatAtlasMap
  , makeFlatAtlasMapPreservingSingleton
  )
import Evaluation.Overload
  ( ArgumentSchema
  , CompiledOrdinarySlot (..)
  , GenericArgumentBinder
  , genericArgumentBinderPosition
  , genericArgumentBinderName
  , argumentSchemaFromValue
  , extractSlotFromValue
  , argumentSchemaBindings
  , argumentSchemaDomain
  , argumentSchemaBodyDomain
  , argumentSchemaBodyValues
  , argumentSchemaPositionalDomain
  , argumentSchemaVariadicElementType
  , argumentSchemaValuesComplete
  , argumentSchemaOrdinarySlots
  , argumentValuesComplete
  , suppliedArgumentValue
  , argumentSlotSchema
  , prepareDependentSlot
  , preparedDependentSlotArgumentSchema
  , preparedDependentSlotExpectedType
  , preparedDependentSlotsArgumentSchema
  , PreparedDependentSlotApplication (..)
  , prepareDependentSlotApplication
  , prepareDependentSlotWitnesses
  , concatenatedArgumentSchema
  , projectedArgumentSchema
  , orderedArgumentSchema
  , overloadArgumentSchemaComplete
  , overloadArgumentSchemaCompleteWithTrustedGenerics
  , argumentSchemaHasInferredGenerics
  , argumentSchemaInferredGenericPositions
  , argumentSchemaValidationArgument
  , splitGenericPrefix
  , overloadValues
  , safeOverloadValues
  , overloadValuesComplete
  , unorderedArgumentSchema
  )
import Evaluation.Numerical
  ( addValues
  , compareIntegerLimitValues
  , ConstantNumericalOperation (..)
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
  ( makeBinderName
  , binderNameLanguage
  , binderNamePrivacy
  , binderNameDiagnosticLabel
  , binderNameMatchesReference
  , binderNameAdmitsSupplied
  , binderNamesOverlap
  , binderNameTypeValue
  , requirePublicOptionalBinder
  , SlotNameRequirement (..)
  , NamedSlotBinding
  , makeNamedSlotBinding
  , requiredNamedSlotBinding
  , namedSlotBinder
  , namedSlotRequirement
  , namedSlotIsOptional
  , namedSlotIsPrivate
  , foldNamedSlotBinding
  , SlotBinding (..)
  , slotBindingNamed
  , requiredSlotBinding
  , slotBindingName
  , slotBindingIsOptional
  , slotBindingIsPrivate
  , evaluateIdentifierHead
  , classifyEvaluatedIdentifierHead
  , evaluateStaticIdentifierName
  , constantHeadRule
  , dependentHeadRule
  , constantBodyRule
  , dependentBodyRule
  , DeclarationSlotView (..)
  , declarationSlotView
  , makeDependentDeclarationValue
  , makeAssignedDeclarationValue
  , namedSlotTypeValue
  , namedSlotAssignedValue
  , evaluatedIdentifierNameAndUnderlying
  , identifierExpressionLang
  , identifierIsPrivate
  , identifierMember
  , identifierNameLang
  , identifierTypeValue
  , identifierUnderlyingValue
  , identifierValueFromStringValue
  , makeIdentifierExpressionFromString
  , requireNonPrivateOptionalName
  , stripOuterIdentifierValue
  )
import Evaluation.OrdinalIndexedFamily
  ( OrdinalFamily (..)
  , OrdinalIndexedFamily
  , OrdinalIndexedProductFamily
  , ordinalIndexedValueFamily
  , ordinalIndexedProductFamily
  , ordinalIndexedProductOfFamilies
  )
import Evaluation.Specification
  ( contextuallySpecifyValues
  , validateFunctionInput
  , specifyValues
  )
import Evaluation.Specification.Subfederation
  ( decideValueSubfederation
  , requireValueSubfederation
  )
import Evaluation.Specification.Decision (Decision (..), decisionNotRefuted, decisionProved)
import Evaluation.Value
  ( SyntaxCategory (..)
  , NamePrivacy (..)
  , BinderName
  , ParameterSlotTag
  , ParameterSlotIndex
  , MatchedNamedBinding (..)
  , MatchedArgumentBindings (..)
  , PreparedFunctionArgument (..)
  , PrimitiveFunctionBodyKind (..)
  , FunctionBodyIdentity
  , makeClosedBlockBody
  , makePrimitiveFunctionBodyIdentity
  , opaqueFunctionBodyIdentity
  , functionBodyClosedBlock
  , functionBodyHasEqualityEvidence
  , FunctionInvoker
  , FunctionKind (..)
  , EvaluatedFunction (..)
  , functionIsValue
  , functionIsSignature
  , functionInvoker
  , functionValidatesResult
  , functionBodyIdentity
  , functionClosedBlock
  , functionHasEqualityEvidence
  , functionSignatureExpression
  , CompiledTemplateResult
  , NonEmptyStringLang
  , EvaluatedFunctionInvocation (..)
  , functionSyntaxEquivalent
  , makeFunctionValue
  , withFunctionSyntax
  , makePrimitiveFunctionBody
  , interpretedFunctionBody
  , makeExpressionBlockValue
  , makeEvaluatedExpressionBlockValue
  , EvaluatedExpressionBlockClosure
  , makeExpressionBlockClosure
  , blockClosureSource
  , blockClosureInputs
  , blockClosureProviders
  , BlockScopes (..)
  , blockDeclarationsScope
  , blockResultScope
  , EvaluatedExpressionBlockOrigin
  , makeExpressionBlockOrigin
  , blockOriginScopes
  , blockOriginDeclarations
  , blockOriginResult
  , EvaluatedExpressionBlock
  , makeLiveExpressionBlock
  , makeClosedExpressionBlock
  , foldEvaluatedExpressionBlock
  , evaluatedExpressionBlockSource
  , evaluatedExpressionBlockInputs
  , evaluatedExpressionBlockProviders
  , expressionBlockTypeValue
  , interpretedExpressionBlock
  , makeDeclarationExpressionValue
  , declarationExpressionTypeValue
  , interpretedDeclarationExpression
  , makeListDependentSumValue
  , makeStreamDependentSumValue
  , attachExistentialDependentSum
  , dependentSumView
  , dependentSumElementType
  , orderedAtlasMapView
  , CoalizedMapView (..)
  , withCoalizedMapView
  , interpretedCoalizedMapView
  , withDependentSumAccess
  , withDependentSumReservationTarget
  , decideClosedPublicResultContract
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
  , DeclarationHeadRule
  , DeclarationBodyRule
  , CanonicalResult (..)
  , InterpretedMap
  , InterpretedValue
  , ValuePresentation (..)
  , NamedMember (..)
  , PreparedDependentSlot (..)
  , preparedDependentSlotName
  , preparedDependentSlotOptional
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
  , clearDeclarationCanonicalEvidence
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedDependentDeclarationBranch (..)
  , DependentDeclarationBranchApplication (..)
  , makeDependentDeclarationBranchValue
  , dependentDeclarationBranchApplication
  , withDependentDeclarationFamily
  , EvaluationIdentity
  , IdentityFork ((:&))
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , forkIdentities
  , slotEvaluationIdentity
  , indexedEvaluationIdentities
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
  , interpretedCanonicalValueWitness
  , interpretedFunctionInverse
  , withFunctionInverse
  , withCanonicalValueWitness
  , interpretedDependentDeclarationFamily
  , withSpecificationTargetEvidence
  , interpretedExplicitOrdinal
  , interpretedSpecificationSourceValue
  , interpretedSpecificationValues
  , interpretedFederationSpecificationBranches
  , interpretedFederationSpecificationSourceValue
  , interpretedInteger
  , interpretedFormulationLevel
  , interpretedMap
  , interpretedMapPageCount
  , interpretedMapFinalOrderType
  , interpretedMapValueAt
  , interpretedMapValueAtChecked
  , AtlasPageCountTag
  , AtlasPageCount
  , emptyAtlasPages
  , singleAtlasPage
  , flatAtlasPages
  , nestAtlasPages
  , isEmptyPages
  , isFlatAtlasPages
  , atlasPageCount
  , FormulationLevelTag
  , FormulationLevel
  , dotFormulationLevel
  , naturalFormulationLevel
  , isNaturalFormulationLevel
  , formulationLevelFromNatural
  , formulationLevelNumber
  , interpretedRangeDescription
  , interpretedValueHasTotalMap
  , uniqueInhabitant
  , requireNonSingletonTypeAnnotation
  , interpretedValueKind
  , interpretedStringTemplate
  )
import Numeric.Natural (Natural)
import DatraOrdinal
  ( finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omega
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

positiveInfinityValue :: InterpretedValue
positiveInfinityValue = makeIntegerLimit PositiveInfinity

data RangeDirectionTokens = RangeDirectionTokens
  { rangeUpwardsDirection :: InterpretedValue
  , rangeDownwardsDirection :: InterpretedValue
  }

integerRangeFunctionBody :: RangeDirectionTokens -> IntegerRangeKind -> InterpretedValue
integerRangeFunctionBody tokens kind =
  withFunctionInverse inverseProof
    (makePrimitiveFunctionBody (IntegerRangeBody kind) applyRange)
  where
    applyRange argument = case extractRangeInputs argument of
      Just (origin, second) ->
        integerLimitRangeForTarget kind origin (classifyRangeTarget second)
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    extractRangeInputs value = case unpackPositionalArguments 2 value of
      Just [origin, second] ->
        Just (snd (suppliedArgumentValue origin), snd (suppliedArgumentValue second))
      _ -> Nothing
    classifyRangeTarget value
      | valuesProveEqual value (rangeUpwardsDirection tokens) =
          DirectionalRangeTarget RangeUpwards
      | valuesProveEqual value (rangeDownwardsDirection tokens) =
          DirectionalRangeTarget RangeDownwards
      | otherwise = BoundedRangeTarget value
    endpointValue (IntegerRangeBounded limit) = makeIntegerLimit limit
    endpointValue (IntegerRangeDirectional RangeUpwards) = rangeUpwardsDirection tokens
    endpointValue (IntegerRangeDirectional RangeDownwards) = rangeDownwardsDirection tokens
    inverseProof = Right (FunctionInverseProved FunctionInverseEvidence
      { inverseInsertionId = PrimitiveInsertionId (PrimitiveFunctionInsertionKey (IntegerRangeBody kind))
      , inverseCodomain = rangePrimitiveTypeValue kind
      , inverseRecoverInput = \probe -> case recoverIntegerLimitRange kind probe of
          Nothing -> Right DecisionRefuted
          Just (origin, endpoint) ->
            Right (DecisionProved (packPositionalArguments [makeInteger origin, endpointValue endpoint]))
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
      case Strings.decideStringElementsIn decideValueSubfederation source elementType of
        Just (DecisionProved ()) -> pure ()
        Just DecisionUndecidable ->
          Left (AtlasMapFederationOperationUndecidable
            (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSubfederation))
        Just DecisionRefuted ->
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        Nothing -> case interpretedValueKind source of
          MapValueKind -> validateMembers source
          _ -> case interpretedCoalizedMapView source of
            Just view -> validateMembers (coalizedMapOrdinalValue view)
            -- Atlas normalization erases a singleton sequence, so @T; ()@ is
            -- represented by the element itself.  This is the one-element fibre
            -- of the same recursive list, not a separate special case in source.
            Nothing -> () <$ specifyDependentSumElement source elementType
      pure source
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
        checkedView = case interpretedDependentDeclarationFamily sourceView of
          Just sourceFamily ->
            withDependentDeclarationFamily
              (mapDependentDeclarationFamily
                (\(NamedMember k v) -> Just . NamedMember k <$> specifyDependentSumElement v elementType)
                sourceFamily)
              checkedMap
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
        Just fields -> withDependentDeclarationFamily fields evidenced
        Nothing -> evidenced)
    else specifyValues source target
  where
    namedFields schema value = case map fst (argumentSchemaBindings schema) of
      [] -> Nothing
      names -> Just (indexedDeclarationFamily
        [(binderNameDiagnosticLabel name, binderNameLanguage name) | name <- names]
        (interpretedMapValueAtChecked (interpretedMap value) . finiteOrdinal))

    structuralMapView value = do
      count <- maybe
        (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        Right
        (naturalAtOrdinal orderType)
      members <- traverse memberAt (naturalsBelow count)
      pure (makeFlatAtlasMap members)
      where
        sourceMap = interpretedMap value
        orderType = interpretedMapFinalOrderType sourceMap
        memberAt = requireArgumentPage sourceMap

formulationValue :: FormulationLevel -> InterpretedValue
formulationValue = makeFormulation

skipValue :: InterpretedValue
skipValue = makeSkip
