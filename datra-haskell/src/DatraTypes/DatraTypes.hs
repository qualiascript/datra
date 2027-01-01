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
  , MatchedSlotBinding (..)
  , MatchedArgumentBindings
  , makeMatchedArgumentBindings
  , matchedGenericBindings
  , matchedSlotBindings
  , matchedNamedBindings
  , matchedSlotValues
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
  , CodomainValidation (..)
  , EvaluatedFunction
  , functionDomain
  , functionCodomain
  , functionSyntax
  , functionPrepare
  , functionIsValue
  , functionInvoker
  , functionValidatesResult
  , functionBodyIdentity
  , functionPrimitiveBodyKind
  , functionClosedBlock
  , functionHasEqualityEvidence
  , functionSignatureAttach
  , FunctionSignatureAttachment (..)
  , CompiledTemplateResult
  , NonEmptyStringLang
  , NativeDeclarationHook (..)
  , functionSyntaxEquivalent
  , makeFunctionSignatureValue
  , makeCallableFunctionValue
  , makeTemplateCallableValue
  , primitiveFunctionBodyParts
  , withFunctionSyntax
  , interpretedFunctionBodyValue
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
  , CapturedSyntaxExpression
  , capturedSyntaxOrigin
  , capturedSyntaxExpression
  , makeSyntaxExpressionValue
  , interpretedSyntaxExpression
  , makePrimitiveFunctionBody
  , makePrimitiveFunctionBodyWithIdentity
  , declarationModifierFunctionBody
  , parseNaturalFunctionBody
  , RangeDirectionTokens (..)
  , integerRangeFunctionBody
  , positiveInfinityValue
  , WithExpression
  , makeWithExpression
  , withExpressionOperands
  , withExpressionBody
  , ExistentialPackageView
  , makeExistentialPackageView
  , dependentSumElementType
  , orderedAtlasMapView
  , withDeferredCoalizedMapView
  , OrdinalFamily (..)
  , OrdinalIndexedFamily
  , ordinalIndexedValueFamily
  , ordinalIndexedProductFamily
  , ordinalIndexedProductOfFamilies
  , makeLazyMapValue
  , makeCheckedLazyMapValue
  , coalizeValue
  , coalizedUnderlyingValue
  , coalizeMapMemberAt
  , syntaxCategoryTypeValue
  , SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  , syntaxCaptureCategory
  , syntaxListElement
  , isDeclarationExpressionTarget
  , isBlockCaptureTarget
  , isLazySyntaxCaptureTarget
  , functionAlternatives
  , isFunctionFamily
  , anyTypeValue
  , ordinalTypeValue
  , rangeTypeValue
  , valuedRangeTypeValue
  , interpretedFunction
  , InterpretedValue
  , ValuePresentation (..)
  , PresentationOutcome (..)
  , foldPresentationOutcome
  , canonicalValueText
  , presentValueWith
  , selectValuePresentation
  , presentationValue
  , renderValuePresentation
  , renderPresentationOutcome
  , requireCanonicalValueText
  , EvaluationIdentity
  , IdentityFork ((:&))
  , rootEvaluationIdentity
  , hostEvaluationIdentity
  , moduleEvaluationIdentity
  , rewriteEvaluationIdentity
  , forkIdentities
  , slotEvaluationIdentity
  , indexedEvaluationIdentities
  , DynamicScopeLabel
  , ScopeActivation
  , initialScopeActivation
  , enterScopeActivation
  , currentScopeLabel
  , activationContains
  , occurrenceScopeLabel
  , Decision (..)
  , decideAny
  , decisionProved
  , decisionRefuted
  , decisionNotRefuted
  , decideValueSubfederation
  , neverValue
  , SymbolicTermF (..)
  , SymbolicTerm
  , makeInhabitantValue
  , makeOccurrenceInhabitant
  , interpretedInhabitant
  , inhabitantBound
  , symbolicTermOf
  , symbolicTermFreeOccurrences
  , valueFreeOccurrences
  , valueContainsOpenInhabitant
  , canonicalLessThanTerm
  , canonicalLessOrEqualTerm
  , negateSymbolicTerm
  , TruthPolarity (..)
  , ConstraintOutcome (..)
  , registerOccurrenceBound
  , imposeConditionConstraints
  , refineValueWithConstraints
  , decideSubfederationWithConstraints
  , narrowFederation
  , excludeFederation
  , coverFederations
  , ProtectedOutcome (..)
  , dischargeProtectedResult
  , protectWithOccurrence
  , protectWithOriginsOf
  , valueIsScopeProtected
  , valueAccessibleIn
  , handoffProtectedValue
  , withProtectedContainer
  , withProtected
  , withProtected1
  , withProtected2
  , withCheckedProtected
  , withCheckedProtected1
  , withCheckedProtected2
  , verifyProtected
  , ValueSemantics (..)
  , InterpretedValueKind (..)
  , InterpretedMap
  , NamedMember (..)
  , PreparedDependentSlot
  , preparedDependentSlotHead
  , preparedDependentSlotBinding
  , preparedDependentSlotTarget
  , preparedDependentSlotPositionalDomain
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
  , DeclarationCanonicalEvidence
  , DeclarationCanonicalWitness (..)
  , DeclarationNameSelector
  , PreparedBranchCache
  , makePreparedBranchCache
  , preparedBranchCacheValue
  , DeclarationNameEvidence
  , makeDeclarationNameEvidence
  , withDeclarationDerivedEvidence
  , declarationNameSelector
  , declarationBranchCaches
  , declarationPreparedBranches
  , declarationBranchSlotTarget
  , declarationCanonicalEvidence
  , declarationMemoizedImplementation
  , clearDeclarationDerivedEvidence
  , DisjointnessDecision (..)
  , decideFederationDisjointness
  , interpretedCanonicalValueWitness
  , interpretedFunctionInverse
  , withCanonicalValueWitness
  , projectDeclarationSourceName
  , projectDeclarationBranchText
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
  , LazyMember (demandNamedMember)
  , lazyMember
  , mapLazyMember
  , NamedNamespace
  , OrdinalMemberProjection
  , OrdinalAvailability
  , DeclarationFamilyEnumeration
  , DependentDeclarationFamily
  , makeDependentDeclarationBranchValue
  , interpretedNativeDeclarationHook
  , withDeclarationGroup
  , interpretedDeclarationGroup
  , withDependentDeclarationFamily
  , emptyNamedNamespace
  , singletonNamedNamespace
  , namedNamespaceFromSelector
  , mapNamedNamespace
  , filterMapNamedNamespace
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
  , enumeratedDeclarationFamily
  , indexedDeclarationFamily
  , dependentDeclarationFamilyNamespace
  , dependentDeclarationFamilyEnumeration
  , mapDependentDeclarationFamily
  , filterMapDependentDeclarationFamily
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
  , CallPreparationFailure (..)
  , toCallPreparationFailure
  , callPreparationError
  , AtlasMapFederationOperation (..)
  , AtlasMapFederationRefutation (..)
  , AtlasMapFederationUncertainty (..)
  , naturalValue
  , integerValue
  , booleanValue
  , booleanTypeValue
  , eitherValue
  , optionalValue
  , justValue
  , liftMaybeResult
  , unconsList
  , justUnderlying
  , maybeUnderlying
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
  , IntegerLimit
  , zeroLimit
  , oneLimit
  , minusOneLimit
  , positiveInfinityLimit
  , negativeInfinityLimit
  , integerLimitFromNatural
  , integerLimitFromInteger
  , integerLimitToFiniteInteger
  , integerLimitToFiniteNatural
  , integerLimitIsPositiveInfinity
  , integerLimitIsNegative
  , integerLimitIsNegativeInfinity
  , integerLimitIsFinite
  , integerLimitIsInfinite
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
  , NumericalFailure (..)
  , liftNumericalFailure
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
  , lessThanValues
  , lessOrEqualValues
  , greaterThanValues
  , greaterOrEqualValues
  , BooleanValueView (..)
  , classifyBooleanValue
  , makeBoolean
  , makeBooleanType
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
  , extractSlotFromValue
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
  , functionArgumentValue
  , argumentPresentations
  , makeAtlasExpansion
  , concatenateValues
  , mapLengthValue
  , ArgumentSchema
  , CompiledOrdinarySlot (..)
  , argumentSchemaFromValue
  , argumentSlotSchema
  , argumentSchemaOrdinarySlots
  , prepareDependentSlot
  , preparedDependentSlotArgumentSchema
  , preparedDependentSlotExpectedType
  , preparedDependentSlotsArgumentSchema
  , PreparedDependentSlotApplication (..)
  , PreparedDependentSlotCapture
  , preparedCaptureSlot
  , preparedCaptureRawValue
  , preparedCaptureSlotValue
  , preparedDependentSlotRawValues
  , prepareDependentSlotApplication
  , prepareDependentSlotCapture
  , prepareDependentSlotWitness
  , prepareDependentSlotWitnessCaptures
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
  , prepareGenericBinders
  , collectGenericReferences
  , checkForwardGenericBoundReference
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
  , contextuallySpecify
  , contextuallySpecifyValues
  , contextualSpecificationValue
  , decideCaptureSlotSubfederation
  , specifyCaptureSlot
  , identifierGivenValue
  , identifierIntermediateValue
  , interpretedValueKind
  , interpretedStringTemplate
  , interpretedDependentDeclarationFamily
  , interpretedValueHasTotalMap
  , uniqueInhabitant
  , requireNonSingletonTypeAnnotation
  , interpretedSemantics
  , valuesProveEqual
  , decideValueEquality
  , interpretedExplicitOrdinal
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
  , CallPreparationFailure (..)
  , toCallPreparationFailure
  , callPreparationError
  )
import Evaluation.GenericNames
  ( prepareGenericBinders
  , collectGenericReferences
  , checkForwardGenericBoundReference
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Access (accessValues, unconsList)
import Evaluation.Construction
  ( makeIdentifierExpression
  , makeFormulation
  , makeSkip
  , makeNatural
  , makeInteger
  )
import Evaluation.Coalization (coalizeMapMemberAt, coalizeValue, coalizedUnderlyingValue)
import Evaluation.SyntaxCapture
  ( SyntaxCaptureDecision (..)
  , prepareSyntaxCapture
  , syntaxCaptureCategory
  , syntaxListElement
  , isDeclarationExpressionTarget
  , isBlockCaptureTarget
  , isLazySyntaxCaptureTarget
  )
import Evaluation.Boolean
  ( BooleanValueView (..)
  , booleanAndValues
  , booleanCondition
  , booleanNotValue
  , booleanOrValues
  , classifyBooleanValue
  , equalValues
  , greaterOrEqualValues
  , greaterThanValues
  , lessOrEqualValues
  , lessThanValues
  , subfederationValues
  , makeBoolean
  , makeBooleanType
  )
import Evaluation.Constraints
  ( ConstraintOutcome (..)
  , TruthPolarity (..)
  , decideSubfederationWithConstraints
  , imposeConditionConstraints
  , refineValueWithConstraints
  , registerOccurrenceBound
  )
import Evaluation.DependentSum
  ( listTypeValue
  , specifyDependentSumElement
  , streamTypeValue
  )
import Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  , makeEitherValue
  )
import Evaluation.ValueImage
  ( projectDeclarationSourceName
  , projectDeclarationBranchText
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
  , packPositionalAggregate
  , packPositionalArguments
  , unpackPositionalArguments
  , unpackPositionalArgumentsChecked
  )
import Evaluation.Federation.Lattice
  ( coverFederations
  , excludeFederation
  , narrowFederation
  )
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Optional
  ( justUnderlying
  , isNothingValue
  , liftMaybeResult
  , makeJustValue
  , makeMaybeValue
  , makeNothing
  , maybeUnderlying
  )
import Evaluation.Presentation
  ( ValuePresentation (..)
  , PresentationOutcome (..)
  , foldPresentationOutcome
  , canonicalValueText
  , presentValueWith
  , selectValuePresentation
  , presentationValue
  , renderValuePresentation
  , renderPresentationOutcome
  , requireCanonicalValueText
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
  , PreparedDependentSlotCapture
  , preparedCaptureSlot
  , preparedCaptureRawValue
  , preparedCaptureSlotValue
  , preparedDependentSlotRawValues
  , prepareDependentSlotApplication
  , prepareDependentSlotCapture
  , prepareDependentSlotWitness
  , prepareDependentSlotWitnessCaptures
  , prepareDependentSlotWitnesses
  , concatenatedArgumentSchema
  , projectedArgumentSchema
  , orderedArgumentSchema
  , overloadArgumentSchemaComplete
  , overloadArgumentSchemaCompleteWithTrustedGenerics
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
  , NumericalFailure (..)
  , liftNumericalFailure
  , compareIntegerLimitValues
  , ConstantNumericalOperation (..)
  , IntegerLimit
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
  , RangeDirectionTokens (..)
  , integerLimitRangeIsSubfederationOf
  , integerLimitRangeValue
  , integerRangeFunctionBody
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
  , extractSlotFromValue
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
  , ordinalIndexedValueFamily
  , ordinalIndexedProductFamily
  , ordinalIndexedProductOfFamilies
  )
import Evaluation.Specification
  ( contextualSpecificationValue
  , contextuallySpecify
  , contextuallySpecifyValues
  , decideCaptureSlotSubfederation
  , identifierGivenValue
  , identifierIntermediateValue
  , specifyCaptureSlot
  , specifyValues
  , validateFunctionInput
  )
import Evaluation.Specification.Subfederation
  ( decideValueSubfederation
  , requireValueSubfederation
  )
import Evaluation.Protection
import Evaluation.Specification.Decision (Decision (..), decideAny, decisionNotRefuted, decisionProved, decisionRefuted)
import Evaluation.Value
  ( SyntaxCategory (..)
  , zeroLimit
  , oneLimit
  , minusOneLimit
  , positiveInfinityLimit
  , negativeInfinityLimit
  , integerLimitFromNatural
  , integerLimitFromInteger
  , integerLimitToFiniteInteger
  , integerLimitToFiniteNatural
  , integerLimitIsPositiveInfinity
  , integerLimitIsNegative
  , integerLimitIsNegativeInfinity
  , integerLimitIsFinite
  , integerLimitIsInfinite
  , NamePrivacy (..)
  , BinderName
  , ParameterSlotTag
  , ParameterSlotIndex
  , MatchedSlotBinding (..)
  , MatchedArgumentBindings
  , makeMatchedArgumentBindings
  , matchedGenericBindings
  , matchedSlotBindings
  , matchedNamedBindings
  , matchedSlotValues
  , PreparedFunctionArgument (..)
  , PrimitiveFunctionBodyKind (..)
  , FunctionBodyIdentity
  , makeClosedBlockBody
  , makePrimitiveFunctionBodyIdentity
  , opaqueFunctionBodyIdentity
  , functionBodyClosedBlock
  , functionBodyHasEqualityEvidence
  , FunctionInvoker
  , CodomainValidation (..)
  , EvaluatedFunction (functionDomain, functionCodomain)
  , functionSyntax
  , functionPrepare
  , functionIsValue
  , functionInvoker
  , functionValidatesResult
  , functionBodyIdentity
  , functionPrimitiveBodyKind
  , functionClosedBlock
  , functionHasEqualityEvidence
  , functionSignatureAttach
  , FunctionSignatureAttachment (..)
  , CompiledTemplateResult
  , NonEmptyStringLang
  , EvaluatedFunctionInvocation (..)
  , functionSyntaxEquivalent
  , makeFunctionSignatureValue
  , makeCallableFunctionValue
  , makeTemplateCallableValue
  , primitiveFunctionBodyParts
  , withFunctionSyntax
  , interpretedFunctionBodyValue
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
  , CapturedSyntaxExpression
  , capturedSyntaxOrigin
  , capturedSyntaxExpression
  , makeSyntaxExpressionValue
  , interpretedSyntaxExpression
  , makePrimitiveFunctionBody
  , makePrimitiveFunctionBodyWithIdentity
  , ExistentialPackageView
  , makeExistentialPackageView
  , dependentSumElementType
  , orderedAtlasMapView
  , withDeferredCoalizedMapView
  , decideClosedPublicResultContract
  , makeLazyMapValue
  , makeCheckedLazyMapValue
  , syntaxCategoryTypeValue
  , functionAlternatives
  , isFunctionFamily
  , anyTypeValue
  , ordinalTypeValue
  , rangeTypeValue
  , valuedRangeTypeValue
  , interpretedFunction
  , DeclarationHeadRule
  , DeclarationBodyRule
  , ValueSemantics (..)
  , InterpretedMap
  , InterpretedValue
  , NamedMember (..)
  , PreparedDependentSlot
      ( preparedDependentSlotHead
      , preparedDependentSlotBinding
      , preparedDependentSlotTarget
      , preparedDependentSlotPositionalDomain
      )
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
  , DeclarationCanonicalEvidence
  , DeclarationCanonicalWitness (..)
  , DeclarationNameSelector
  , PreparedBranchCache
  , makePreparedBranchCache
  , preparedBranchCacheValue
  , DeclarationNameEvidence
  , makeDeclarationNameEvidence
  , withDeclarationDerivedEvidence
  , declarationNameSelector
  , declarationBranchCaches
  , declarationPreparedBranches
  , declarationBranchSlotTarget
  , declarationCanonicalEvidence
  , declarationMemoizedImplementation
  , clearDeclarationDerivedEvidence
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedDependentDeclarationBranch (..)
  , makeDependentDeclarationBranchValue
  , interpretedNativeDeclarationHook
  , withDeclarationGroup
  , interpretedDeclarationGroup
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
  , DynamicScopeLabel
  , ScopeActivation
  , initialScopeActivation
  , enterScopeActivation
  , currentScopeLabel
  , activationContains
  , occurrenceScopeLabel
  , neverValue
  , SymbolicTermF (..)
  , SymbolicTerm
  , makeInhabitantValue
  , makeOccurrenceInhabitant
  , interpretedInhabitant
  , inhabitantBound
  , symbolicTermOf
  , symbolicTermFreeOccurrences
  , valueFreeOccurrences
  , valueContainsOpenInhabitant
  , canonicalLessThanTerm
  , canonicalLessOrEqualTerm
  , negateSymbolicTerm
  , interpretedSemantics
  , valuesProveEqual
  , decideValueEquality
  , interpretedCanonicalValueWitness
  , interpretedFunctionInverse
  , withCanonicalValueWitness
  , interpretedDependentDeclarationFamily
  , interpretedExplicitOrdinal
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
optionalValue = makeMaybeValue

justValue :: InterpretedValue -> InterpretedValue
justValue = makeJustValue

nothingValue :: InterpretedValue
nothingValue = makeNothing

charTypeValue :: InterpretedValue
charTypeValue = Strings.charTypeValue

naturalLiteralTypeValue :: InterpretedValue
naturalLiteralTypeValue = Strings.naturalLiteralTypeValue

parseNaturalFunctionBody :: Either InterpretingError InterpretedValue
parseNaturalFunctionBody = Strings.parseNaturalFunctionBody <$> naturalTypeValue

positiveInfinityValue :: InterpretedValue
positiveInfinityValue = makeIntegerLimit positiveInfinityLimit

formulationValue :: FormulationLevel -> InterpretedValue
formulationValue = makeFormulation

skipValue :: InterpretedValue
skipValue = makeSkip
